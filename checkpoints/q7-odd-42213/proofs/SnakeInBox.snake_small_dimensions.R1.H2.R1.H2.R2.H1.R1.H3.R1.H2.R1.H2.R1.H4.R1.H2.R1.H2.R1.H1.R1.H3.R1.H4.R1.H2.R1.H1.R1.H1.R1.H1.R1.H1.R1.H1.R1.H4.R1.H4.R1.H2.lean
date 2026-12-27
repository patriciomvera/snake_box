import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (lf 128104447402149) (lf 12027664488512300269574) (lf 1941613)) (node (node (lf 11342585993) (lf 3506557) (lf 11342585993) (lf 11342585993)) (lf 35737416622121) (lf 16040714383) (lf 9445818464106941382832)) (node (node (lf 5838659591) (lf 2031779) (lf 5838659591) (lf 5838659591)) (lf 12819308711) (lf 16711950489) (lf 1711436586065690684)) (node (node (lf 15101075617) (lf 14227955796) (lf 15101075617) (lf 15101075617)) (lf 139101174472877) (lf 106993846205060452603936802) (lf 3424537))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 1712265) (lf 139104127590605)) (node (node (lf 6493974569610265067656) (lf 123154966773776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783081) (lf 16174948497) (lf 2023635)) (node (node (lf 1261025489527685128) (lf 138549740404776) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953526425) (lf 68725987057749) (lf 9335178535360133824700)) (node (node (lf 55528894308389) (lf 15772418144) (lf 55528894308389) (lf 55528894308389)) (lf 12953575599) (lf 8707908163813707907236) (lf 3457321))) (node (node (node (lf 1006706695) (lf 3408231) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 1794243) (lf 7449927727)) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 51132995510293) (lf 16443547861)) (node (node (lf 14832378005) (lf 116561118134336) (lf 14832378005) (lf 14832378005)) (lf 4094124059) (lf 16980353237) (lf 141303956250817)) (node (node (lf 8412490009117514285188) (lf 16108052592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557171361) (lf 9076843046387410583718) (lf 3522869))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 8707854109071898083468) (lf 1657386792662171696)) (node (node (lf 10268876933) (lf 14227767331) (lf 10268876933) (lf 10268876933)) (lf 1387141674136125476) (lf 1761493) (lf 141303956185273)) (node (node (lf 10551960982613844475918) (lf 15301640259) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 68723839311925) (lf 778327) (lf 3416479)) (node (lf 127005338427527) (lf 1859779) (lf 16712016101) (lf 3227975)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168319113) (lf 15503909063) (lf 68727060930637)) (node (node (lf 11611021453) (lf 3408255) (lf 11611021453) (lf 11611021453)) (lf 62126769446959) (lf 53331750412305) (lf 1007667)) (node (node (lf 14429642899) (lf 105564391079976) (lf 14429642899) (lf 14429642899)) (lf 12819161239) (lf 6376104027) (lf 141304224768237)) (node (node (lf 303139) (lf 138552693194836) (lf 303139) (lf 303139)) (lf 16980091061) (lf 55531981545509) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 630851) (lf 9298240007368016167116)) (node (node (lf 7674638256168252850312) (lf 16644177936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607919) (lf 6107603027) (lf 2056371)) (node (node (lf 10805780629) (lf 116560312827956) (lf 10805780629) (lf 10805780629)) (lf 16711622809) (lf 12839366271999406669900) (lf 210014909087806)) (node (node (lf 55528894275589) (lf 126459138850916) (lf 55528894275589) (lf 55528894275589)) (lf 35738356260897) (lf 1892455) (lf 3195179))) (node (node (node (lf 1543626759) (lf 3539303) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 6241787981) (lf 132507192058031)) (node (node (lf 46732801122323) (lf 131951596797976) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 1531274456545656852) (lf 16712130775)) (node (node (lf 990895282853200020) (lf 126456722931776) (lf 990895282853200020) (lf 990895282853200020)) (lf 12685107355) (lf 6510338139) (lf 1157563659344150720)) (node (node (lf 25841275035655) (lf 16913358972) (lf 25841275035655) (lf 25841275035655)) (lf 9445602264933595545776) (lf 136904835916005) (lf 3375425))) (node (node (node (lf 22541666164741) (lf 3391859) (lf 22541666164741) (lf 22541666164741)) (lf 7449468943) (lf 7449747535) (lf 141303419363565)) (node (node (lf 117110136316053) (lf 15033172003) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 15101255833) (lf 1024123)) (node (node (lf 6509830169) (lf 1597547) (lf 6509830169) (lf 6509830169)) (lf 11658900736126696767532) (lf 123160269340878) (lf 3547567)) (node (lf 26940786663461) (lf 11953868503918561476612) (lf 136905372803241) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 1630405) (lf 110016382146554406048989228)) (node (node (lf 918828891648401540) (lf 3539327) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695672361) (lf 12396716465226540220432) (lf 1666398938913718322)) (node (node (lf 18143619768341) (lf 117659019165736) (lf 18143619768341) (lf 18143619768341)) (lf 1107986675349635222) (lf 104576584825608357357961242) (lf 141304224653533)) (node (node (lf 1351843) (lf 14362173526) (lf 1351843) (lf 1351843)) (lf 4362592315) (lf 1603336999258325028) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 92369177608216) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 14430150867) (lf 9224480056518695862450)) (node (node (lf 6789122479188201341064) (lf 126455917625396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 12839492374438441812044) (lf 1720442135247568958)) (node (node (lf 99517145063557) (lf 16644866148) (lf 99517145063557) (lf 99517145063557)) (lf 11806208975238779502624) (lf 1612349146651181094) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 7315628109) (lf 1080995317913600174)) (node (node (lf 46732801122309) (lf 11275624488) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 9003002017000365523092) (lf 2023639)) (node (node (lf 2214813719) (lf 16644571200) (lf 2214813719) (lf 2214813719)) (lf 12550824091) (lf 6510338135) (lf 3187075)) (node (lf 10847144907794593103878) (lf 9445602263833815416992) (lf 16175145191) (lf 3506497))) (node (node (node (lf 9731907719) (lf 3449251) (lf 9731907719) (lf 9731907719)) (lf 12819226791) (lf 5302181903) (lf 141303419347153)) (node (node (lf 117110136283269) (lf 15435874339) (lf 117110136283269) (lf 117110136283269)) (lf 103915996881045) (lf 1843413) (lf 1007675)) (node (node (lf 35736342700049) (lf 2031683) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472891) (lf 1585320401457348688) (lf 3211535)) (node (lf 10920688686960707141640) (lf 15369674949) (lf 893035) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3195229) (lf 1335443) (lf 1335443)) (lf 385069) (lf 1712325) (lf 132507057823949)) (node (node (lf 95667176464518) (lf 105562780467216) (lf 95667176464518) (lf 95667176464518)) (lf 62126769446953) (lf 16174948557) (lf 2007251)) (node (node (lf 10330320810210796666888) (lf 11275165736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416622761) (lf 53332555817045) (lf 9445872513900345131228)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 532543) (lf 130307766132901) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 1925325) (lf 62129856897071)) (node (node (lf 10403111059) (lf 13087473688) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 14698569875) (lf 16712114357)) (node (node (lf 14698373275) (lf 16644472884) (lf 14698373275) (lf 14698373275)) (lf 136902151184537) (lf 15101305045) (lf 141304224686305)) (node (node (lf 125905692565637) (lf 131956831289446) (lf 125905692565637) (lf 125905692565637)) (lf 106115691389105) (lf 127008828350631) (lf 3391797))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 13758931085) (lf 62129856946225)) (node (node (lf 99516071190675) (lf 12886237248) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 1540278906820018198) (lf 141303956283577)) (node (node (lf 6375530511) (lf 14362001475) (lf 6375530511) (lf 6375530511)) (lf 35738222026805) (lf 6376087639) (lf 3260675)) (node (lf 15503532199) (lf 811075) (lf 15638257833) (lf 3227973))) (node (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (lf 16040583343) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 1677910023) (lf 1925283) (lf 1677910023) (lf 1677910023)) (lf 9002839869819446395028) (lf 1745049) (lf 1135045110511911098)) (node (node (lf 10805780625) (lf 117661971955796) (lf 10805780625) (lf 10805780625)) (lf 106115557138605) (lf 1585320401323032608) (lf 3178773)) (node (lf 1333091880732508168) (lf 8412670172895966150788) (lf 1941739) (lf 3293521))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 286725) (lf 286725)) (lf 97318121824393) (lf 12027736546106338197510) (lf 68727060930661)) (node (node (lf 11342651529) (lf 3539325) (lf 11342651529) (lf 11342651529)) (lf 26941189333009) (lf 8781650092566125265038) (lf 9445818463007429755056)) (node (node (lf 10268893331) (lf 16912449571) (lf 10268893331) (lf 10268893331)) (lf 12416508055) (lf 2039961) (lf 1711436586065559612)) (node (node (lf 106113677861009) (lf 15772319828) (lf 106113677861009) (lf 106113677861009)) (lf 16980123837) (lf 15504023779) (lf 3473689))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 1908873) (lf 139104127590573)) (node (node (lf 7674566190327676371080) (lf 9664552976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 132506252353681) (lf 2023603)) (node (node (lf 1261025489527668744) (lf 105565196386356) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711688377) (lf 68725987057741) (lf 9445872510601273245884)) (node (node (lf 55528088969221) (lf 131956428636256) (lf 55528088969221) (lf 55528088969221)) (lf 105565935583406) (lf 9003056068993060733092) (lf 3506473))) (node (node (node (lf 1543577607) (lf 3424615) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 1925339) (lf 7449731119)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 8855301943827497320616) (lf 1531274456545771588) (lf 16443547829)) (node (node (lf 14832377997) (lf 117660629778496) (lf 14832377997) (lf 14832377997)) (lf 8254890043) (lf 16980353229) (lf 141303956119745)) (node (node (lf 8412526037914533249156) (lf 2031723) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197695665) (lf 9076870068535266164902) (lf 3178813))) (node (node (node (lf 13745036271623) (lf 3506545) (lf 13745036271623) (lf 13745036271623)) (lf 3154436111) (lf 1695823) (lf 13577312605488510795824)) (node (node (lf 12147957909) (lf 14228414548) (lf 12147957909) (lf 12147957909)) (lf 1387141674136125460) (lf 16711868629) (lf 17249018041)) (node (node (lf 1318945) (lf 15302418532) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 778319) (lf 3449251)) (node (lf 15503515783) (lf 1613893) (lf 136904835899561) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (lf 128105521160357) (lf 15503777927) (lf 68727060930605)) (node (node (lf 13758505101) (lf 3441023) (lf 13758505101) (lf 13758505101)) (lf 62125695688721) (lf 62128917192781) (lf 811091)) (node (node (lf 14429642887) (lf 11274838056) (lf 14429642887) (lf 14429642887)) (lf 855785096216887446) (lf 6241869907) (lf 139105067180253)) (node (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (lf 16980091053) (lf 59930162274341) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (lf 1433763) (lf 745549) (lf 9298240007368016167084)) (node (node (lf 7674638256168252833928) (lf 138548129792016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 5704933395) (lf 1859795)) (node (node (lf 12416393365) (lf 117659824472116) (lf 12416393365) (lf 12416393365)) (lf 106115288703145) (lf 12839492374438441861204) (lf 210014908956734)) (node (node (lf 99517413531813) (lf 15301697636) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779502624) (lf 61029808365639) (lf 3244331))) (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 7315529805) (lf 132507191861423)) (node (node (lf 29138736029701) (lf 16644243480) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 14295916693) (lf 2040055)) (node (node (lf 990895282853200012) (lf 12885778496) (lf 990895282853200012) (lf 990895282853200012)) (lf 16845873339) (lf 6510338139) (lf 1157563658807279808)) (node (node (lf 56628003282983) (lf 16644964464) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 15638257893) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 3424627) (lf 22541666230281) (lf 22541666230281)) (lf 11879702695) (lf 5436465167) (lf 141303419363537)) (node (node (lf 12147925125) (lf 15033720928) (lf 12147925125) (lf 12147925125)) (lf 101716973740197) (lf 2040023) (lf 8389615707)) (node (node (lf 4362346513) (lf 1925315) (lf 4362346513) (lf 4362346513)) (lf 11658900734477227950124) (lf 1843297) (lf 3383707)) (node (lf 22542605918217) (lf 11953940561512599404548) (lf 16175145129) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 1712327) (lf 110016824881924623630434348)) (node (node (lf 3154255887) (lf 83572547584016) (lf 3154255887) (lf 3154255887)) (lf 35737416605713) (lf 16174948559) (lf 2023669)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (lf 1107989974287171734) (lf 14698569883) (lf 139104664527069)) (node (node (lf 1368227) (lf 15772336214) (lf 1368227) (lf 1368227)) (lf 4362592315) (lf 13134568224772871192612) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 1695949) (lf 1957999)) (node (node (lf 5570224147) (lf 98966247473176) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 14698586323) (lf 16980582645)) (node (node (lf 1270064576834265106) (lf 12080472116) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 136901614280873) (lf 139103322218715) (lf 141304224751857)) (node (node (lf 125906229469349) (lf 138553766936676) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047604256) (lf 1612345298024710182) (lf 3227955))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 15906513101) (lf 1076488969238724782)) (node (node (lf 10182836929063844724740) (lf 12080021539) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12148170899) (lf 1761367) (lf 141303956299961)) (node (node (lf 4228128791) (lf 138551351017536) (lf 4228128791) (lf 4228128791)) (lf 16845856923) (lf 6510338127) (lf 3195139)) (node (lf 11745435815) (lf 565315) (lf 132506789404841) (lf 3522881))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (lf 11745419407) (lf 7449862223) (lf 141303419347121)) (node (node (lf 1237015) (lf 15436374118) (lf 1237015) (lf 1237015)) (lf 6936804533563976614036) (lf 16711950549) (lf 16980599003)) (node (node (lf 53328528744465) (lf 2031811) (lf 53328528744465) (lf 53328528744465)) (lf 12685107381) (lf 1585320401457348640) (lf 3244303)) (node (lf 1333091880732508196) (lf 14295801989) (lf 909419) (lf 3359055)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (lf 483375) (lf 1908933) (lf 132507057823917)) (node (node (lf 113261375774854) (lf 13087408144) (lf 113261375774854) (lf 113261375774854)) (lf 62125695639569) (lf 14027432081) (lf 2007219)) (node (node (lf 10330320810210796666888) (lf 15771959336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416622745) (lf 68725987057755) (lf 9445872513900345131196)) (node (node (lf 29140078370853) (lf 125359358771296) (lf 29140078370853) (lf 29140078370853)) (lf 516155) (lf 130307497435301) (lf 3375401))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 1695939) (lf 7584211023)) (node (node (lf 12013723795) (lf 116558433779736) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 8043744303020015894674) (lf 16980549861)) (node (node (lf 119859250946194) (lf 138550545711156) (lf 119859250946194) (lf 119859250946194)) (lf 136901614182553) (lf 139103322218701) (lf 141304224686273)) (node (node (lf 125906229436549) (lf 16644882534) (lf 125906229436549) (lf 125906229436549)) (lf 141300197744825) (lf 131407143297191) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 15906611405) (lf 62129856716849)) (node (node (lf 12147925139) (lf 548899) (lf 12147925139) (lf 12147925139)) (lf 33538661834789) (lf 1540282755446259734) (lf 16712114409)) (node (node (lf 6375858199) (lf 14362894422) (lf 6375858199) (lf 6375858199)) (lf 68723839311931) (lf 6376087639) (lf 3293443)) (node (lf 127004935774343) (lf 1614019) (lf 136905372803301) (lf 3293509))) (node (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (lf 16040452239) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 5838675991) (lf 16107044899) (lf 5838675991) (lf 5838675991)) (lf 9002857884217955877012) (lf 16711852185) (lf 2072701)) (node (node (lf 12953329817) (lf 123159530176596) (lf 12953329817) (lf 12953329817)) (lf 12953559221) (lf 17248821469) (lf 3277077)) (node (lf 1333091880732491784) (lf 1630279) (lf 1958123) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 15503843527) (lf 62129722662989)) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (lf 62125695688745) (lf 1712209) (lf 1007715)) (node (node (lf 10268893319) (lf 16912769148) (lf 10268893319) (lf 10268893319)) (lf 12819259559) (lf 1117015867253227672) (lf 14020088513050138345532)) (node (node (lf 123708011454617) (lf 131955623329876) (lf 123708011454617) (lf 123708011454617)) (lf 12685058221) (lf 1876069) (lf 3490073))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (lf 1417379) (lf 1044949476048404616) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 15771762704) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 1728595) (lf 2056419)) (node (node (lf 10268893333) (lf 12080144436) (lf 10268893333) (lf 10268893333)) (lf 12416524441) (lf 68725718556749) (lf 7449862207)) (node (node (lf 29140078338053) (lf 16644833376) (lf 29140078338053) (lf 29140078338053)) (lf 1581121) (lf 9003074083391570215076) (lf 3522857))) (node (node (node (lf 2617319431) (lf 3457383) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 1053962173398220994) (lf 110620845065368920025317422)) (node (node (lf 29138736029715) (lf 10201423896) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497320592) (lf 1531274456545771540) (lf 16443416757)) (node (node (lf 846764701211852940) (lf 123158187999296) (lf 846764701211852940) (lf 846764701211852940)) (lf 4228341811) (lf 9298167940976811344076) (lf 141303419248833)) (node (node (lf 8412526040113556504708) (lf 2031851) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197695649) (lf 9076870067985174806694) (lf 3326269))) (node (node (node (lf 22541666164743) (lf 3539313) (lf 22541666164743) (lf 22541666164743)) (lf 7449468967) (lf 5436465223) (lf 1657386792661942320)) (node (node (lf 14295441557) (lf 14362001443) (lf 14295441557) (lf 14295441557)) (lf 1387137825643986964) (lf 1843415) (lf 9445854497302812360888)) (node (node (lf 2214797329) (lf 15436636262) (lf 2214797329) (lf 2214797329)) (lf 68723570810925) (lf 123160269373654) (lf 3482023)) (node (lf 8486285992611741450374) (lf 55531042086981) (lf 15638241449) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 127008023109831) (lf 68726792429645)) (node (node (lf 11610988677) (lf 3473791) (lf 11610988677) (lf 11610988677)) (lf 35737416605737) (lf 62128917192721) (lf 811059)) (node (node (lf 963853893275631750) (lf 13087604776) (lf 963853893275631750) (lf 963853893275631750)) (lf 1107989974287270054) (lf 8255152219) (lf 141304224719085)) (node (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (lf 9298023808194401697964) (lf 1603340847750594628) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 745551) (lf 8855504637150434525356)) (node (node (lf 1204243) (lf 10200834072) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 6107619411) (lf 1859763)) (node (node (lf 10805780617) (lf 123157382692916) (lf 10805780617) (lf 10805780617)) (lf 106115288703129) (lf 12839492374438441861196) (lf 1720442135247568958)) (node (node (lf 95119098552453) (lf 15772450916) (lf 95119098552453) (lf 95119098552453)) (lf 1441187619047702576) (lf 61029808136231) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 6241755205) (lf 131407143362735)) (node (node (lf 46730922074117) (lf 138548666662936) (lf 46730922074117) (lf 46730922074117)) (lf 11289668610479358230546) (lf 14832804037) (lf 16577781975)) (node (node (lf 990895282450497676) (lf 15772155968) (lf 990895282450497676) (lf 990895282450497676)) (lf 12819325083) (lf 53332690001999) (lf 1157561459784024256)) (node (node (lf 56627600613383) (lf 138554572243056) (lf 56627600613383) (lf 56627600613383)) (lf 9445602264933595480224) (lf 128108608659625) (lf 3440961))) (node (node (node (lf 9739988966106397196292) (lf 3506547) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819243183) (lf 6375989319) (lf 141303419363505)) (node (node (lf 14295408773) (lf 15301640227) (lf 14295408773) (lf 14295408773)) (lf 103916265447589) (lf 1761433) (lf 8389615675)) (node (node (lf 6509830161) (lf 16107044931) (lf 6509830161) (lf 6509830161)) (lf 106115557187765) (lf 53332690051153) (lf 3178761)) (node (lf 26940786663433) (lf 14295867589) (lf 16712016041) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 1908935) (lf 110016824868412175078228012)) (node (node (lf 9961593105863934074886) (lf 10939924496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446957) (lf 14027448465) (lf 2056437)) (node (node (lf 18143619768329) (lf 125355600674856) (lf 18143619768329) (lf 18143619768329)) (lf 1107989973884518550) (lf 9224371956933029675162) (lf 139104664527037)) (node (node (lf 1466531) (lf 131955757547606) (lf 1466531) (lf 1466531)) (lf 4362592303) (lf 1603340847750348836) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 1679555) (lf 7584211047)) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 14295916691) (lf 16712114405)) (node (node (lf 12550627475) (lf 15772057652) (lf 12550627475) (lf 12550627475)) (lf 106115288604825) (lf 14832853205) (lf 141304224751841)) (node (node (lf 125905424130181) (lf 15435915366) (lf 125905424130181) (lf 125905424130181)) (lf 1441187618913386528) (lf 1612349146650951718) (lf 3277107))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488437388) (lf 14832738501) (lf 1974385)) (node (node (lf 10182981059645083369476) (lf 12080930868) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1532083) (lf 1540282755446358086) (lf 141303956283625)) (node (node (lf 4228079639) (lf 14227767363) (lf 4228079639) (lf 4228079639)) (lf 9224227824150620029082) (lf 6510338127) (lf 3227907)) (node (lf 127005338443943) (lf 581699) (lf 16712016103) (lf 3547567))) (node (node (node (lf 11342520455) (lf 3219847) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 7449731087) (lf 132507057660081)) (node (node (lf 1677910035) (lf 876579) (lf 1677910035) (lf 1677910035)) (lf 9002857885867424759972) (lf 15101239449) (lf 16980598971)) (node (node (lf 53330676293657) (lf 16912449603) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021045) (lf 12986944728738600452128) (lf 3326223)) (node (lf 10920688686960707141640) (lf 15369543813) (lf 876643) (lf 3178833)))) (node (node (node (node (lf 873787397950718084) (lf 3293533) (lf 873787397950718084) (lf 873787397950718084)) (lf 876591) (lf 1613961) (lf 139104396091597)) (node (node (lf 44531361898505) (lf 116557896908816) (lf 44531361898505) (lf 44531361898505)) (lf 62126769446929) (lf 132505178579089) (lf 2056439)) (node (node (lf 1261025489527685140) (lf 131952670539816) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16711622837) (lf 68725718605909) (lf 9445872513900345000124)) (node (node (lf 55528357437477) (lf 126458870415456) (lf 55528357437477) (lf 55528357437477)) (lf 516143) (lf 9003074085041039229124) (lf 3408169))) (node (node (node (lf 7231862348606289805445) (lf 3539301) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 1794255) (lf 7584210991)) (node (node (lf 14161207443) (lf 117657945423896) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 1744981) (lf 16980549845)) (node (node (lf 14832378011) (lf 12885450816) (lf 14832378011) (lf 14832378011)) (lf 9150449853405299277976) (lf 16980386013) (lf 141304224555201)) (node (node (lf 6641602578041397330052) (lf 138553901154406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744817) (lf 9076870068535266394310) (lf 3473717))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (lf 3288719375) (lf 14832738445) (lf 62129722499121)) (node (node (lf 14295408787) (lf 1335363) (lf 14295408787) (lf 14295408787)) (lf 33538661834773) (lf 14430036119) (lf 136905641238713)) (node (node (lf 10551960982613844508694) (lf 15033172035) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 68723570860085) (lf 778331) (lf 3326211)) (node (lf 11745419399) (lf 1630403) (lf 16175145189) (lf 3342661))) (node (node (node (lf 11342520453) (lf 3441021) (lf 11342520453) (lf 11342520453)) (lf 8781505959783715618958) (lf 13893165199) (lf 8892402629997261095088)) (node (node (lf 47830433718279) (lf 16107462768) (lf 47830433718279) (lf 47830433718279)) (lf 9002857885867424645268) (lf 2040033) (lf 68726792364093)) (node (node (lf 12953329809) (lf 125358553464916) (lf 12953329809) (lf 12953329809)) (lf 139101174472885) (lf 1859683) (lf 3375385)) (node (lf 97318121824421) (lf 56630687948871) (lf 1925347) (lf 3375445))))) (node (node (node (node (node (lf 286727) (lf 3539285) (lf 286727) (lf 286727)) (lf 101716705222821) (lf 13893165191) (lf 62129722662957)) (node (node (lf 9731940485) (lf 3383707) (lf 9731940485) (lf 9731940485)) (lf 35737416622097) (lf 62128917192783) (lf 1007699)) (node (node (lf 14429659287) (lf 98967321215016) (lf 14429659287) (lf 14429659287)) (lf 12013854871) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 1008911880453030032) (lf 16644735060) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 139100905971885) (lf 59930162520133) (lf 3522841))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 647245) (lf 139104127393965)) (node (node (lf 7674638256168252850316) (lf 131951059927056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 5839167571) (lf 2056403)) (node (node (lf 10805780631) (lf 13087703092) (lf 10805780631) (lf 10805780631)) (lf 16711622825) (lf 105181121531399715726983244) (lf 210014909087838)) (node (node (lf 55528894341157) (lf 138553498501216) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260913) (lf 9003074085041038983332) (lf 3162411))) (node (node (node (lf 4764803079) (lf 3506535) (lf 4764803079) (lf 4764803079)) (lf 11879686285) (lf 5436448837) (lf 132507192058063)) (node (node (lf 46730922074131) (lf 15771828248) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 1531270608053633044) (lf 16712130791)) (node (node (lf 990879889287708812) (lf 125357211287616) (lf 990879889287708812) (lf 990879889287708812)) (lf 12819341499) (lf 53332690034775) (lf 1157563659344281824)) (node (node (lf 1368103) (lf 16912449643) (lf 1368103) (lf 1368103)) (lf 7121298999747529801888) (lf 132506789404901) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 3359091) (lf 13745036271621) (lf 13745036271621)) (lf 7449600047) (lf 6376005711) (lf 1657386792527724592)) (node (node (lf 99516071190661) (lf 14362632278) (lf 99516071190661) (lf 99516071190661)) (lf 11363464594523139899412) (lf 16711950551) (lf 2056315)) (node (node (lf 4362346521) (lf 1925187) (lf 4362346521) (lf 4362346521)) (lf 11658630518499585720364) (lf 123160269373646) (lf 3514795)) (node (lf 1384489) (lf 55531042021381) (lf 16712081641) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (lf 8560118009301034123428) (lf 127008023044231) (lf 68726792429613)) (node (node (lf 13758734477) (lf 3506559) (lf 13758734477) (lf 13758734477)) (lf 26941055115281) (lf 12396644407632502292496) (lf 679987)) (node (node (lf 1253401) (lf 116559507521576) (lf 1253401) (lf 1253401)) (lf 1107989974287270038) (lf 6241869851) (lf 141304224719069)) (node (node (lf 811043) (lf 126458199326806) (lf 811043) (lf 811043)) (lf 1564735) (lf 1603340847750594596) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 745539) (lf 9298240007368015970476)) (node (node (lf 1543675923) (lf 10939990040) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 5839151123) (lf 1728691)) (node (node (lf 12416458905) (lf 125356405981236) (lf 12416458905) (lf 12416458905)) (lf 136902151184565) (lf 12839492372788973043788) (lf 210014103650366)) (node (node (lf 125905692598437) (lf 131956697071716) (lf 125905692598437) (lf 125905692598437)) (lf 1441187619047702560) (lf 1612349146651181126) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 7315497029) (lf 1080995317913796814)) (node (node (lf 46732801155093) (lf 11274616867) (lf 46732801155093) (lf 46732801155093)) (lf 1482931) (lf 14832803989) (lf 2023655)) (node (node (lf 990895282853150860) (lf 131954281152576) (lf 990895282853150860) (lf 990895282853150860)) (lf 16845889723) (lf 6510338135) (lf 3162371)) (node (node (lf 10846892702916925472774) (lf 16913465468) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9445602264933327044768) (lf 136905372803303) (lf 3473729))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040468655) (lf 7449731143) (lf 141303419347177)) (node (node (lf 14295670933) (lf 15302156388) (lf 14295670933) (lf 14295670933)) (lf 101716973625493) (lf 16711868569) (lf 1007707)) (node (node (lf 6510092321) (lf 16107724912) (lf 6510092321) (lf 6510092321)) (lf 12953559227) (lf 53332555735073) (lf 3326217)) (node (lf 26940786647049) (lf 15369609413) (lf 1925227) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 1630345) (lf 139104396091621)) (node (node (lf 113811198713999) (lf 98965710602256) (lf 113811198713999) (lf 113811198713999)) (lf 35737416572945) (lf 132505178595473) (lf 2007267)) (node (node (lf 18143619751945) (lf 126455112319016) (lf 18143619751945) (lf 18143619751945)) (lf 12953526453) (lf 1810525) (lf 139104127525053)) (node (node (lf 1859747) (lf 16644751446) (lf 1859747) (lf 1859747)) (lf 4362592303) (lf 130307497681061) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 1794253) (lf 62129856897103)) (node (node (lf 14161191059) (lf 10201096216) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 14430134419) (lf 16712114389)) (node (node (lf 14698111123) (lf 131953475846196) (lf 14698111123) (lf 14698111123)) (lf 136902151184553) (lf 16980353243) (lf 141304224751809)) (node (node (lf 125906229502117) (lf 15772467302) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421873) (lf 128108608413863) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 15906480325) (lf 62129856946257)) (node (node (lf 10268876947) (lf 12885426211) (lf 10268876947) (lf 10268876947)) (lf 1466515) (lf 1540282755446358038) (lf 17249018101)) (node (node (lf 4228046863) (lf 14228676692) (lf 4228046863) (lf 4228046863)) (lf 1548349) (lf 794719) (lf 3252619)) (node (lf 11342766215) (lf 680003) (lf 136904835915945) (lf 3178821))) (node (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (lf 12819226767) (lf 100949364644900102929432590) (lf 141303419117745)) (node (node (lf 47830433718291) (lf 1335403) (lf 47830433718291) (lf 47830433718291)) (lf 9002857885867424759956) (lf 2040021) (lf 16846119099)) (node (node (lf 53330676293649) (lf 16913031292) (lf 53330676293649) (lf 53330676293649)) (lf 16980091067) (lf 1585320401457250336) (lf 3440913)) (node (lf 1333088032240467976) (lf 125908377182341) (lf 1007723) (lf 3211601)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (lf 876603) (lf 1908945) (lf 139104396091565)) (node (node (lf 82209907429036952849055752) (lf 117657408552976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 91882494582086001678942224) (lf 16175079633) (lf 2023651)) (node (node (lf 1261021641035644936) (lf 16644374568) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12953526441) (lf 53332555767885) (lf 9445872513899808129212)) (node (node (lf 29139809902597) (lf 15033262176) (lf 29139809902597) (lf 29139809902597)) (lf 12953575611) (lf 9003074085041039229092) (lf 3424553))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 1925327) (lf 7449927759)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (lf 132504104607889) (lf 51132995625029) (lf 16980549813)) (node (node (lf 10805747853) (lf 13087801408) (lf 10805747853) (lf 10805747853)) (lf 4228358203) (lf 14832804045) (lf 141303956250849)) (node (node (lf 8412526040113757855906) (lf 16107044971) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 141300197744801) (lf 9076870068535266394278) (lf 3506485))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 15906480269) (lf 1657386792662171728)) (node (node (lf 117110136283283) (lf 1597603) (lf 117110136283283) (lf 117110136283283)) (lf 33538661720085) (lf 9076798001593970114710) (lf 17249018089)) (node (node (lf 10551960982613844508686) (lf 15033983072) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 35738221977645) (lf 6376054863) (lf 3350935)) (node (lf 15503581351) (lf 1728707) (lf 132506789388457) (lf 3211591))) (node (node (node (lf 10268844169) (lf 3473789) (lf 10268844169) (lf 10268844169)) (lf 1450033) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 5838659603) (lf 2031651) (lf 5838659603) (lf 5838659603)) (lf 12416606375) (lf 1843353) (lf 1711436586065690716)) (node (node (lf 15100813457) (lf 126458065109076) (lf 15100813457) (lf 15100813457)) (lf 12953559213) (lf 6913040483) (lf 3408153)) (node (lf 101716168335525) (lf 56630687883271) (lf 2056427) (lf 3391829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27461fe854d09a9 0xd5c4e9c5410e41 0xc2c351831293ab 0x1e0443888268617) (w 0x148408e85730627 0x1a6c17e49d7819e 0xb3c18742f385e6 0x3ac0d882f293b3)) (q (w 0x2776374872a93b7 0x5124efc4a709ad 0x130a4f0c24b049a 0x1caa4f1c6ff0d0e) (w 0x176421249e58d0e 0x27a643d883493cf 0x202426d49eb90b6 0x4844f6c77d0ed6))) (q (q (w 0x2424f8c55113df 0x1a5438f49f388b2 0x154426d471f8e46 0x27d606782e28e47) (w 0x27de1bd832d05ed 0x21e24fcc8871011 0x27f641289fb90f6 0x148c4ffc5730dfe)) (q (w 0x11540a64a018c1a 0x1a40044a0388b2 0x1a5c2d34a0580ca 0x1ab42df45a18b42) (w 0x18d439445a78d46 0x53c1a4813a940f 0x27e43be4a09828e 0x135a506c4d71417)))) (q (q (q (w 0x129c2624a0f8d1e 0x284e44388849423 0x1c0c3958a1590ee 0xbda50bc6e90ac2) (w 0x216a104c2fb0412 0x286632f86ff13f6 0x1cc2391c0fb0e45 0xcec4844a1b8d0a)) (q (w 0x2214397433b92a2 0x1afc4e74a1d8ed6 0x1cd44a24a1f8d72 0x1d0c4a94a218e6e) (w 0x1c62511ca21134e 0x13dc4944a258d3a 0x13dc4a04a279272 0x261a515c9511453))) (q (q (w 0x22ea516c50309f2 0x28c64658a2f89ee 0x13fc4d24a33945a 0x22fa51bc503146b) (w 0x28e651b88cb09fa 0x28ee1d58a1d0f91 0x28f640488870ff9 0x1f2a50dca1b0b5d)) (q (w 0xce419d4a3f90f6 0x290e43a87e89483 0xcec5208335123d 0xcee4438822866b) (w 0x29162bb8a41910a 0x219e3b588670d21 0x1f243b588850e55 0x292643887ba948f))))) (q (q (q (q (w 0x203a525c8750f51 0x1c9a526c84510c2 0x1ffa527c76b110a 0x294e4128a5190f6) (w 0x295646085e11195 0xcd4458831f1169 0xcee19d8808866b 0x28744114a5789aa)) (q (w 0x296e3b587b694b3 0x20aa52ec4090b81 0x29863e88a5f905a 0x28fc3dc4a638aee) (w 0x1d843dc82e494cb 0x29a6374872694cf 0xb92535c8711001 0x29b640287670f7e))) (q (q (w 0x1f0a537c6870e4d 0x1d9c4474a7190e6 0x29d6522872a94e7 0x8d253bc7cb0769) (w 0x6440d581b3135a 0x29ee44387c894f3 0x22143b587c90765 0x21da53fc72914fb)) (q (w 0x29241744a81910e 0xbda1d5c3ab0f9a 0xab411a4a838d46 0x2a1e2818938950b) (w 0x1ba44a7873312a5 0x2a26397872b0c6a 0x2a2e28b86010e41 0x2162546c6890e4d)))) (q (q (q (w 0x2a4641f8a8f910e 0x2a4e35c86b31275 0x2a5649c80e9130d 0x1c6a54bc6170e3d) (w 0x261a54cc69b0d52 0x216a54dc6b30d7a 0x20843f74a9d90f6 0x2a7e11084310f5a)) (q (w 0x2a8635f86b31271 0xc3a551c2d305ed 0xdf438e4aa5871e 0x1eba554c6bf154f) (w 0x13523d7c2210ebe 0x75c1854aab93ca 0x2abe16b830e955b 0x1c72558c68d0b21))) (q (q (w 0x1352559c3890d7e 0x1bd411a4ab587f6 0x2ae62a78576956f 0x5640ab8a630765) (w 0x38c072892882af 0x298e31a872e82b3 0x1ee255dc2430469 0x25cc00e4abd90f6)) (q (w 0x187438f49739202 0x20b43df4abf8a86 0x29b42634ac1900a 0x2b1628189969587) (w 0x21844014ac789da 0x16442638ac99072 0x2b3636785c29597 0xe2417b4acf83b2)))))) (q (q (q (q (q (w 0x1af407782cf15a3 0x2b5630188c095a7 0x1cba56bca7b1109 0x29941da4ad994fa) (w 0x180c31a8a1895b7 0x20b44024add8dd2 0x2b8629088cc95bf 0x85a571c3330dc9)) (q (w 0x64c1094ae58576 0x180438f4ae78322 0x2bae443883e95d3 0x19e2576c6ef0e55) (w 0x1abc1884aef8c2e 0x1a243954af18d42 0x2bd629b844495e7 0x88257bc68f098d))) (q (q (w 0x2a3c44247ad8f5a 0x1cbc57cc665151f 0x2bf6547872895f7 0x2bfe2ec81db0429) (w 0x1452580c53d1565 0xb9209bc4b9026e 0x1ee4581c72b0d12 0x1f2c3b58761110a)) (q (w 0x29f45034b058f92 0x22144f284d6960f 0xc42584c76b1012 0x93c33d4b0b8da2) (w 0x2b42586c5eb042e 0x852568c2cf0d7e 0xf42587c5eb0576 0x21f2588c17b0706)))) (q (q (q (w 0x21c443e4a499492 0xa6456d82e89627 0x19f43a54b158342 0x2c663748702962f) (w 0x1c0258dc59f12f9 0xc744594b1d942a 0x9ac1e34b1f8652 0x28fc43c4b2184e2)) (q (w 0x2c8e43d879c947f 0x1352592c3f10b45 0x2ca64048b278a9e 0x1a3c1714b2b8ed6) (w 0x1dac43b8b18965b 0x5bc2b94b299652 0x2094598c54f165f 0x214a599c8790ec2))) (q (q (w 0x214e32284311486 0x21c44064a43872e 0x135459bc88b166b 0x2cee1cc83b29673) (w 0xe644f24b3d82de 0x2d0619188b4967f 0x1eac5a1c86f0ea9 0x167456a4b458012)) (q (w 0x168c127862e95ab 0x93c10b4b478b3a 0x8d25a4c62f0492 0x1a3c1724b4b870e) (w 0x1d8440487b909aa 0x7cc3cd879d0ed6 0x21c43cf4b4d8342 0x2d2a5a8c85d169f))))) (q (q (q (q (w 0x2d4e17b8b4b86ea 0x10c40048b430fd5 0x27f64fe87029687 0x1faa5aac8790e01) (w 0xb3c17c4b5790de 0x2d6e59587fc96b3 0x28a5aec6210b39 0x155c2bb4b5f8116)) (q (w 0xddc1c5823496c3 0x2bd62a18af486ef 0x1642139c2730135 0x29043954b638342) (w 0x5bc2ab8a7496cb 0x1d7c3ae4a758732 0x1d7e16980c08ebb 0x20d4261868b0b19))) (q (q (w 0x725b3c7610ffe 0xb543584b6981b6 0x2db652f857096d7 0x27e443b4b6f911e) (w 0x22d41b08b2896e3 0x15ac3a54b298e82 0x13545b886fe96e7 0x2324301854f0dd2)) (q (w 0x22cc46085211652 0x1acc35c86b5119a 0x195c3934b29894e 0x21dc44585710dfe) (w 0x20343b587631046 0x1ba429084d51012 0x129c39b88cd0a9e 0x2b563008ad496eb)))) (q (q (q (w 0x2dca5bbc82d1021 0x102445e88c916ea 0x2dce1fd84f71176 0x2a8a5bccb311179) (w 0x36c5684aa381b6 0x2df6373872a96f7 0x2dc18786b1071e 0x5225bfc2d7016a)) (q (w 0x1b9c0b186b1017e 0x2e061cc872b0766 0x23025bfc2d716fe 0x1c242ce8b83969a) (w 0x2dc26386b107c6 0x2dfc58f8b810186 0x1ff43e481c705ae 0x1d8c44588090ed6))) (q (q (w 0xddc25384d5101a 0x2dfe14c8193118e 0xe401b85a31705 0x6840f940398186) (w 0x53428986b09703 0x18840198709088a 0xfd45c1c5a30b3a 0xbfc01c8b811182)) (q (w 0x71c1fd83dd163e 0xb5411a42ff918e 0x16743118b83170b 0xf7401c8b811182) (w 0xe6463837707f6 0x22ca5c1c0eb15a1 0xbfc2088b830072 0xddc14c8b7f003a))))))) (q (q (q (q (q (q (w 0x145c0ec81df1162 0x1dac3cd882316f2 0x2dcc2a784d51012 0xf744648b75116a) (w 0x16dc02e81c70326 0x129c20288c70b72 0x22ec20488bd1652 0xe61fd86c709ee)) (q (w 0x15cc38183a913b9 0x1d8c41188771116 0x1354404880d0ed6 0x153c374852105ff) (w 0x1d0439988b5119a 0x102445e84a70072 0xe627b88bb07f6 0x148437484a705fd))) (q (q (w 0x2ca637486fe85ff 0x1bd422286270469 0xddc38f871d0de6 0x2bd60ef862795ea) (w 0x23225b9c8c70326 0x1bfc3008ad50cf2 0x2dcc46685210dd2 0xf7420284110826)) (q (w 0xe42dc85bb0b6e 0x1354404876b10ee 0x22ec25383fb0a9e 0x161c3484ad589ee) (w 0x1bfc26284c305ba 0x230429086e90e06 0x2b5435986b5119a 0x20243b588770ffa)))) (q (q (q (w 0x1354405876110d2 0x22ec25383fb0a9e 0x2c7c3724ad589ee 0x1b1c56a88b30d72) (w 0x165201cc0390b6e 0xe7c1e54ad58342 0xe420488bc96e7 0x15cc53083ae8073)) (q (w 0x295e52b857296eb 0x29961718a65075d 0x15ca4fec9fd0ae5 0x5a43918b798676) (w 0x104c340898496ff 0x28fc3804b8789ee 0x2e2e1b083b51713 0x15da5c6c4f712f1))) (q (q (w 0x20ac39387010cae 0x1d843b3888510f2 0x1f243e587d10ed6 0x13dc4874b8f8dd2) (w 0x2e3c1da82991723 0x153c0ba8a2706c2 0x3ec4f84b8f9456 0xed25c9c16913e3)) (q (w 0x2e5e3408b9584fe 0x1f2c300876116a9 0x9fc4c283b50cf2 0xd842098b8709ee) (w 0x5d42dd85b7144e 0x1ba418e8b8f1452 0x2d560ec8b8d0646 0xb840cc81a11635))))) (q (q (q (q (w 0x18043e587610f72 0x2c6e1b08b8b076a 0x2d523c3c7690f0d 0x180c5c54b558812) (w 0x2d5401c4b8f8532 0x2e66209867896ab 0x18045c5827f170d 0x2e6e5c789851732)) (q (w 0x5d45cd81d9121d 0x2e6e37485bb0b6e 0x2e025cec36f0795 0x3cc0904b9f84fe) (w 0xe7c0b9806b061e 0xad415f8235113a 0x10244bc4ba19306 0x15b434584d51747))) (q (q (w 0x180c37f86670b1e 0x21743c18ba1130a 0x1d94404883510f2 0x1e843b587610ec6) (w 0x2e7c3cd879d0f3e 0x64c1fd827f04d6 0x1e7e48781a1038e 0x155c41ac48d0aed)) (q (w 0xf440b1817d113a 0x20a443f870106ae 0x26c0544ba18dd2 0x1014209817d0137) (w 0x7dc14d8061113a 0x2e843b287a11702 0x68402e81c703be 0x2e1c0ec890f0c06)))) (q (q (q (w 0x1a6c2dd81d90f3e 0x25f45cd89410dd2 0x1adc35c89290d6a 0x2d542db86c70dca) (w 0x1ae457147658072 0x2d56535887c95c7 0x18041f186ff0992 0x13125c3c59f0b46)) (q (w 0x21f440287030d0e 0x1eec3df87630ece 0x1d5c3aa80089737 0x2e9635a8b869743) (w 0x1a3c3b188010989 0x2e6c38182e310fa 0x2ea635a859c974f 0x265435a86031319))) (q (q (w 0x250c1918b990dca 0x21f437f8601164e 0x20043b587631012 0xfec34784c50ffa) (w 0x26325d5c6e90a42 0x180c0cc85a1164e 0x1efc37f82e50c02 0x1d8c3b3880910fa)) (q (w 0x1ff440088050ed6 0x20063748521098a 0x18043018ba91319 0x6845d2898c975b) (w 0x1eec1728ba58332 0x2eb437f887d0ec6 0x1ba42908801094e 0x129c5ad84c49003)))))) (q (q (q (q (q (w 0x2e644008994975f 0x1bfc264860107c6 0x1d8c3b3887d100a 0x2e9417287bb0f7e) (w 0x16dc36384091756 0xfec5d785b90b76 0x14843748ba706c2 0x201659187fe8f77)) (q (w 0xb94591c68f0989 0x7da5ccc7b90ffe 0x33c3dd4ba5838e 0x19e23ddc7650072) (w 0x10244884bab890a 0xfec0678baf0f76 0xe43b281d90a42 0x1a0422986308f77))) (q (q (w 0x155c2b94bb18cf6 0x45c2c581f69767 0x21dc26185730dfe 0x1dac3cd87fd1046) (w 0x153c5d78b271012 0x1024374892b094e 0x1ae435a8907125e 0x2ed629081c707f6)) (q (w 0x2dfa5dbc3570e05 0xfec204892b0a9e 0x2eb44ca4b7f8a42 0x1b9418e8b7e975b) (w 0x1d940ec87bb176a 0x1d962db86c70072 0x2e9a3ddc06b0241 0x215a5bfc0cf06c2)))) (q (q (q (w 0x180433e4bb98f5e 0x1bfa5dec4851777 0xdc5b44bbf889e 0x77c5c2830e96d3) (w 0xb3c17a4bc18326 0x2f161a786b09787 0x1f023d2c7690f49 0x2d1411047698ed2)) (q (w 0x2d6618e8b58968b 0x168a5e3c0cf1731 0x2f1c264819907c6 0xb8a5e3c0cf0ffe) (w 0x33c5cdc6891736 0x8825bfcb7f06c2 0x2d542624bc98f56 0x1a1c37f4b558dfe))) (q (q (w 0x1ff443b84c51797 0x1a243478b54979b 0x2f463f58430979f 0x8d21b6c36d0469) (w 0x1c0a1c2c38506e6 0x1ffc43c84c30d0e 0x218442f4bd38ec2 0x199c5eac82910bf)) (q (w 0x1aa417d4bd78af2 0x21ec3bf4bd99566 0xa645c04bdb8f72 0x2f7e4f4879c97bb) (w 0xbda5f0c03705ed 0x33c1724be38496 0x2f9e044825497cb 0x15da5f4c31d1785))))) (q (q (q (q (w 0x5a45b04beb82d2 0x2fb619186e496c3 0x167a5f7c31d13b1 0xf8c2634bf18c46) (w 0x2fd6528877e97e7 0x1d3c0044bf7898e 0x6844d94bf98ea2 0x13125fdc6b51526)) (q (w 0xbda3ffc7610ffe 0xc741c28be916d2 0x27245b4c1df059e 0x2ff61ee819300ba) (w 0x1e0c3d0c8610f41 0x30061fd8b2697ff 0x1df4601c0fb0239 0x5d460088090ed6))) (q (q (w 0x33c253832312a6 0x26645fe893b1803 0x2d0a602c0390812 0x121c032806901ee) (w 0x5a42bb8123023a 0x7643be88231242 0x147c28c88090ed6 0x153c5d78b27139a)) (q (w 0x240c4e389530e82 0x1b9406784a712ea 0x29cc3934c078d8e 0x1a2459384691022) (w 0x6842a68be50aee 0x1f5c3f583eb0862 0x1d3c3aa87510eae 0x19403480f70012)))) (q (q (q (w 0x208c091811d098e 0x129c3be87b70ffa 0x146428f8175019e 0x6842d189b294e7) (w 0x129c5934c098332 0x2e62606c3fb1817 0x202c3b5876114e6 0x24846048c0d1012)) (q (w 0x30142088c0703b2 0xfec5fe893b019e 0x266401c85b90b6e 0x25d448189c70812) (w 0xe3c2a7872a97fb 0x5a408e80f3061e 0x1edc4458be50d12 0x20343b587630efa))) (q (q (w 0x300459380cf1012 0x2a4c0ec892117f6 0x26642538bfd0d36 0x102401c86c707f6) (w 0x2ff60678bae97f7 0x153c17f4c018a42 0x301607984da85ff 0x7641fd8c011769)) (q (w 0x301e3b48be4976b 0x180c37f8bcf1106 0x250c3a089950dd2 0x26340678b7f0342) (w 0x7645da892b1222 0x2ed635a86b90a42 0x30262628bf50239 0x19141b38a7110a1)))))))) (q (q (q (q (q (q (q (w 0x17c413384690cae 0x27743938241067e 0x222c2b887030dfe 0x1dac3b1882310ee) (w 0xbfc5938809101a 0x16a41fd86e90a9e 0x2f92428c4a70a42 0x2142538c189031a)) (q (w 0x2002428c3fb1802 0x24442088bad179e 0x16e42db83fb03b2 0x250c3a08995019e) (w 0x1d94428852116fe 0x26a400c0390812 0x2da204dc3bf077a 0x2eb602e819307ba))) (q (q (w 0x20044958993176a 0x10245fd876510a2 0x64c5b448018072 0x2ea41f184c290a3) (w 0x6842d1894696d3 0x28145c94bb58332 0x10c43f587570eaa 0x1a2416587270c76)) (q (w 0x131c1f18bb517ca 0x14644288923019e 0x16dc02e83dd0a3e 0x252c49e88d70b72) (w 0x1ff43db854f129a 0x1d8c44588090ed6 0xfec2538b27101a 0x248a5dac1d91212)))) (q (q (q (w 0x253c5da885117fa 0xfec1ee8943129a 0xe420486b300ba 0x214640087330e6e) (w 0x2f1c5cc81a11319 0x56c2b94b99819e 0x1f2c412811d0766 0xa645cc87610efe)) (q (w 0x16e42db81d91222 0x265406781750d66 0x33c1fd8baf0e66 0x29cc5ee89be82b7) (w 0x1d443eb83eb0f36 0x1edc53880090e9e 0xf4c08e80f701fa 0x1df409180250a3e))) (q (q (w 0x33c3fe84c702ea 0x26fc2184a73894e 0x29cc037848d0912 0x1d443ab876d0fd6) (w 0xf4c004874f0eaa 0x15dc07b80fd004a 0x4740918a71098e 0x1df43db87fd1046)) (q (w 0x153c59388090ed6 0x1ccc0e383fb094e 0x146428f80cf02ea 0x1f2459d474f82b6) (w 0x1e02539c2990ea3 0x2ed63e68b9990e2 0x3d41d98bc7823a 0x55c08e4bfb8732))))) (q (q (q (q (w 0x15dc41387630f02 0x154c31d848708ee 0x1d543ab87eb0862 0x1dac3f98bfb140a) (w 0x23944c880cf14e6 0xfec14c817512b2 0x11de16a835482af 0x1d8c3f5c7cd1675)) (q (w 0xa640ab81230f02 0x1d3c4ca81d91222 0x33c0ad851f0a32 0x241a0abc1750e66) (w 0x20240ec876b14e6 0x24ac49b84a7164e 0x720adc17507f6 0xf7418e8b7b1706))) (q (q (w 0x55c0ad805d0326 0x1024400873310a2 0x153c52b41578072 0x1d3e0cc81f082b7) (w 0x1c64253851702b5 0x189c2fc85ff1326 0x64c1fd83dd03be 0x20043598157080a)) (q (w 0x1fce01c81750812 0x2bd2428c3231285 0xc8c3598193129a 0x16dc35986e507ba) (w 0x55c20287f30d8e 0xe4c5dc41579002 0x1c9c39582670c8a 0x13dc4c186268fe7)))) (q (q (q (w 0x1acc0c983dd080a 0x48c5ed82e48c4f 0x77c0ab86269003 0x29ce53d88088c4f) (w 0x1d4253dc3fb0e45 0x25e453d88090ed6 0x76448782990812 0x25040ba8733130a)) (q (w 0xe40ab86270e6e 0xb3c5a9462789ee 0xfdc2d147518326 0x2bd62a7857294f7) (w 0x1f443b3c7671056 0xdec17b482b876a 0x260c5d64b538186 0x2eb60ab84f70d72))) (q (q (w 0x2ea25fdc6b50b3d 0x1804301897d0822 0x16dc2dc86271312 0x4345e04bfd82ae) (w 0x8d40de839f001a 0x10445d485a3049e 0x1740c986c70d6a 0xc8c0ec85b90b6e)) (q (w 0xf1c0be889c9803 0x1ac45a683050536 0x3401e84bb0186 0x134c0e383fb07ba) (w 0x2fc05b814c860b 0xc1400e82d70d62 0x89c124824f0df2 0x18a4315845f086e)))))) (q (q (q (q (q (w 0x260c02e819307ba 0x2f02182c97d0caa 0x1ac1cf89ef01e6 0x23c44e823502e6) (w 0x260c0c984610116 0x1dda047c1d9121e 0xa6c04f81f1169e 0x22740b9806b091a)) (q (w 0x8d412a80850112 0x1e7c25c86b10dee 0xf7400e81c305ae 0x16e402e81c70326) (w 0x24a44be81a11306 0x27c2042c1d9121e 0xfec44e817300d6 0x9fc0618b4c813f))) (q (q (w 0x5f41e38087029e 0x1114042809f0136 0x10142088305011e 0x1b1c1ee8413082e) (w 0x25f42a7832300ba 0xd5c1b089411802 0x2ff437f85170e02 0x764487898309a6)) (q (w 0x26245d689290eca 0x71c2dc80390c4e 0x1c8a042c15707f6 0xe3c4ee888f16ee) (w 0x1ac4f7408f8a9e 0x58c0be80f3113a 0x1e7c04783c7061e 0x30044be80850d36)))) (q (q (q (w 0xd844a083230a9e 0x260c363870106ae 0x26240ec890f09a6 0x2eb449483fb0c4e) (w 0x2165fe803902ae 0x20241fd87230071 0x1ba404288770ed6 0x2160ab86271312)) (q (w 0x23e34d86d9061d 0x1e0404dc0cb0245 0x1d543b18009140a 0x1eac2bb8757104e) (w 0xa343f9822108d2 0xe4c1cb808f1636 0x16a44ee8727071e 0x26044aa88e10d8e))) (q (q (w 0x1ba43a0894102ea 0x9fc5de408f930a 0x21dc1da85770e02 0x23a04fc7c91046) (w 0x1a3c25780f301fa 0x202444284d509b6 0x1ba42a7809f0ed6 0x1d044a0817506c2)) (q (w 0x77c042408f930a 0xfec0ec890f011e 0xe42dc85bb0b6e 0x26243b28bad1252) (w 0x55c5d1862702ae 0x21634487028073 0x1d843dc887905c6 0x27e3e583ae811f))))) (q (q (q (q (w 0x55e26d833b0aed 0x1c12182c54f1221 0x13dc01c45b78dd2 0x16e653085788073) (w 0x1e6a01cc5030071 0x1ccc3404627910e 0x221c3e48b3c8c53 0x180c37f462b9012)) (q (w 0x19140c78bb88e0b 0xb7423482670d22 0x17c4120865706ba 0x1c0c2b8872713ba) (w 0x208c445886d0dfe 0x221c438882d10ee 0x2ebc404880d1022 0x148437484a71816))) (q (q (w 0xd4c1a886b08eab 0xd4e2a7875486a3 0x1d5630583650e01 0xdb21a4c3490719) (w 0x2f425d436d86f2 0xdbc1bf8234871b 0x1c9c547866086df 0x1d8631e82850eaf)) (q (w 0x1d8e35c831d0dc9 0x1d962d184570b3d 0xed23b5c7a503e5 0x221c4194777978e) (w 0x15841cc872a8f03 0x1eae346858e8f3f 0x1f0441b87b985ca 0x220c43e87d510e2)))) (q (q (q (w 0x1a3426082e48f83 0x20cc37f858f0b2a 0x180c0d088770f6e 0x209e57e8660901b) (w 0x17f44b5838d0d61 0x4321c6c5ff0886 0x16ba4f8c019002a 0xbd2502c4d90d16)) (q (w 0x92438d86a90486 0x2c6e31a872695fb 0x1c9a3c0c7811109 0x21c44454af995f2) (w 0x8845258792969b 0x89c1d14a4b83a2 0x160c2e04ba38446 0x4325d6c6c70b92))) (q (q (w 0x20da5dcc00d0016 0x2f845f44b139626 0x4244b94bbd859e 0x2f8634286fe978f) (w 0x1312404c6271011 0x211a51ec9df147a 0x204640885b5105a 0x16c43808a81107d)) (q (w 0x1362540c57f0c06 0xbd22dac5b5149a 0x2ff611382d10382 0x300602d805d0621) (w 0x2f0c05a803712e5 0x1942606c2cf05ee 0x9340a74c0f88f6 0x18fc3208a9e9823))))))) (q (q (q (q (q (q (w 0x30562c185be9827 0x210c330887110b9 0xc3c13881e490bb 0x16c260bc6af15e2) (w 0x3066301885d90ba 0x2a0637486351501 0x30662bf86351831 0x16ba60dc9eb0cc1)) (q (w 0xe841b74c1d8c6a 0x2dca60fc3cf07a2 0xad4154823506de 0x18d43304b73983e) (w 0x18d440884d49843 0x308e34285ae9023 0x270241bc871106d 0x2b242c64c258bce))) (q (q (w 0x221652d88849593 0x2be252dcb4d1085 0x21844224af98dd2 0x189e313883e908b) (w 0x1c0241fc5e71309 0xfec2e24b4d8c06 0x2662614c633184f 0x218441c4c2b8ac2)) (q (w 0x218635482f69073 0xe7c1d082b50469 0xc32616c3cb07a2 0x14f438e4c2f83be) (w 0x30ce1cf82349863 0x16f261acb3713bd 0x185c38d4c378c66 0x30ee38d89c89873)))) (q (q (q (w 0x30f64c2863512fd 0x2aea61fc6350b61 0xbf41688abb84da 0x168a17ec3d105ee) (w 0x1ab417a40318062 0x1ab417c4c418d2e 0x1d740044c438d2e 0x3116154836c8ebb)) (q (w 0xdb2623c1e30621 0x31261e883cf0742 0x285a625c3470745 0x6ec17c4a178732) (w 0x9d41864c4d8d86 0x27641388310989f 0x18d451d4271859e 0x31462bf85b09477))) (q (q (w 0x2762617c6cf185d 0x9c46254c538d9e 0x2f8c17c4c4b93b2 0x315614c8a3a97c7) (w 0x28ee2b083991475 0x315e0e3838f0615 0x2a743304c598e5e 0x180c5c4487990f2)) (q (w 0x1f4e3ea87d2953b 0x53a5c4c4a30155 0x2cdc26b4c5b8066 0x1ba459bc5610f3e) (w 0xbda62fc0f318bb 0x22a2630c2cf1896 0x15c0504c63852e 0x16418640a180a6))))) (q (q (q (q (w 0x319e52d872e98cb 0x1672421c8711085 0x8d2634c61907de 0x30da635c38106e2) (w 0x160c2de4c3787f6 0x28f62538a3c98db 0x27723c8c7d50f21 0x1ba43cf47d5963a)) (q (w 0x10c45ab87d8963b 0xe6453e4b5787d6 0x31146164a7d963a 0x1a942d24c459892) (w 0x1aa42fc871a9893 0xdf41e582f705fa 0x31be2b089dc85fb 0x31c6019824d0381))) (q (q (w 0x9ca01ac03513e5 0x644638405780ae 0x1be62ff86f884e7 0x193a329c5fb0ca5) (w 0xf7c25d464f8bf6 0xfe61ed83f88977 0x19420f2c19303c9 0x17e431646518bf6)) (q (w 0x18be2fc862e8c5b 0x702318c5f90c61 0x6440de41c18322 0x70e0c881c2837b) (w 0x6fa0e2c1910389 0x1ae45f441bf8322 0x2fa63658bee93e7 0x1d8a5acc6b916b1)))) (q (q (q (w 0x64455d47638d96 0x2fbe2fd8c0e9577 0x18524fbc0e313ed 0x17c430946158be2) (w 0x18462f886108c27 0x7420e7c18b039d 0x63416641d18316 0xfae1e983ea859b)) (q (w 0x100a200c3d50801 0xf4c1f4440387aa 0x19162f9864487d3 0x2bfa2c0c5f50b01) (w 0x1b045924aff80ea 0x2fc635d8bf0964b 0x29ea5dec31d1779 0xe1c57e4a7b8d82))) (q (q (w 0x2c361588b0c95fb 0x2d225e0c6cf1781 0x8c45fe4b498bf2 0x303e3508c1697fb) (w 0x1d424eac6bd13a9 0x17cc60947518d7e 0x1d6e3ad80089827 0x223a9c7530011)) (q (w 0x1e9c11040098eb2 0x8863d482208eb3 0xb323d3c7b30599 0x1f9c21842cd8f6a) (w 0x1ece3f484308f53 0x10c23dac7ed0861 0x1fc421847e78fde 0x144640a85108863)))))) (q (q (q (q (q (w 0x1a422c0c8310b01 0x21ac34847e990d2 0x1a4643686908fdb 0x14423c7c8870f1d) (w 0x21ec3f4451190f6 0x1fb643887ec8fd3 0x1d623c2c82d0f09 0x21cc3d4475990e6)) (q (w 0x1fbe43a88188f53 0x8823a9c8750ea5 0x21d43d9422190ea 0x1e5643787948f67) (w 0x1f823ecc86f0fb1 0x21bc3d347e190de 0x160643785808f4f 0x1ed2004c8550011))) (q (q (w 0x20843ed47b590aa 0x1f8e41087e28fb7 0x20723f8c8210ff1 0x20843ad47f99042) (w 0x1f9e41087e68eb7 0x1e323bac7c70ee9 0x1f1c3cc478d8f8e 0x1dbe3e3876e8f33)) (q (w 0x723e2c7c70f89 0x10ec00e47c792d6 0xf7e1ef801c8877 0x721edc3db0039) (w 0xf7400e481592d2 0xf861f0801c87bb 0x7221ac4350039 0x243400e44418882)))) (q (q (q (w 0x20764b1801c9033 0x72410c9570039 0x25dc00e482d927e 0x21564b7801c9063) (w 0x72434c95b0039 0x22e400e486b92ca 0x21be4af801c90db 0x72438c9270039)) (q (w 0x6c222401d9136 0x21ce46f84448037 0x1112008c0110889 0x23e44394017802e) (w 0x1f1e47c87c6888b 0xf8240ac8f71029 0x1ae45de43e1832e 0x16060c7858090e7))) (q (q (w 0x207240cc8d11031 0x238c410481d91de 0x20b646c882c9043 0x2152418c9051061) (w 0x239c434485591fa 0x21ae479886a90d3 0x21ba436c8af10d9 0x2354438486f91d6)) (q (w 0x7644a801c90e3 0xc2a43ac6bf15f9 0x6843dc487b9782 0x414081882c8f73) (w 0x68455882e0910f 0xb2c1648b44912b 0xba4171819f1137 0x2af44f488949173))))) (q (q (q (q (w 0x5c00d8972912b 0x163a46fc9c50022 0xed434287cb13d2 0x23e60d08603171e) (w 0x2436082810312e5 0x1da441b87ab05c1 0x180c380888310fa 0x1b3c2e047ab8342)) (q (w 0x314249fc1d9124f 0x1c724abc63518b2 0x7124adc62d04a2 0x176457f82130486) (w 0x113c54f41db83b6 0x163c2c885f1047a 0x24dc31a893092bf 0xb3c0d882f892c7))) (q (q (w 0x75c1ef49658d7e 0x256c38c496995e2 0x25ae0ec85be92b7 0x12340fd8b510ccd) (w 0x163a4b7c29b00d6 0x2ac63de89779072 0x6843d582e10d0a 0xacc6194afd8c06)) (q (w 0x2d461e883cb054e 0x15ca5c7c3a1079d 0xd8447c4bbd8a2e 0x1a2457e48f98532) (w 0x28418847ab8f56 0xbd2050c6d10216 0x2ff41688afd806e 0x21d413682351783)))) (q (q (q (w 0xbf617e83d10796 0x68c5fec7d707d1 0x121c2c7858d0f52 0x1a1437585210a46) (w 0x217c5a687070cce 0x1f2c3e789e913f6 0x305e14c8603076a 0xe5c022857f1495)) (q (w 0xecc0f981fb0b1e 0x21f43e987a5106e 0x9cc0a74a4b9106 0x292c37f4c3385e6) (w 0x2f842c74a4b8dd2 0x292a5f0c9e913f6 0xd8c14c860311fe 0x25c40ba8c1706b6))) (q (q (w 0x12a45a14a4b9386 0x99c3d74c598956 0x217c21883b30cc2 0x201c40186eb0fa6) (w 0x48c5fa84c898e3 0x18142458bd697eb 0x98419f8a9e98e7 0xed41d984a9033a)) (q (w 0x1f3426281fb03f2 0x1e0c5cc8a510f42 0x164263ac1230efe 0x30c34582f30332) (w 0x18b263bc4c90986 0x27a463b4c79849e 0x5d460b4c7794a2 0x31ec1bd894298f7))))))))) (q (q (q (q (q (q (q (q (w 0x26444ac83891332 0x116c63c4c7b86ae 0x1c6c38e82f518f3 0x219a63ec69d0d46) (w 0x19462c84c518e2 0x2f345e78c7500d2 0xb8a5e7c6030532 0x31c655e8a5115ee)) (q (w 0x1c7c38e8249156d 0x2e6e5cd8ba6956f 0x2e9e0e581cd1689 0xbf61be86bf05f9) (w 0xbdc01b824f0381 0x1c7c38e86a905ea 0x31fe0e381f298eb 0xb3c5e1830d0332))) (q (q (w 0xb445e082f69903 0xacc15382349783 0x32161c783c69907 0x10c2576c54915d9) (w 0x2082643c4870916 0x1d746434c8981b6 0x18b435487209917 0x9cc044808b05f6)) (q (w 0x197a646c6bf029e 0x196c3974c8f8c0a 0x15e454586669923 0x152e2a585729517) (w 0xdae3ac87c306d5 0x1982649c2990769 0x7ca64ac5f10be6 0x22a264bc18b0312)))) (q (q (q (w 0x326648089c51906 0xc3c64dc10b1819 0x185264ec2cf062e 0x15ca64fc7e7109a) (w 0x15245768ca19482 0x3e43ae4ca38a32 0x48c09080cd018e 0x3d408e4ca58f0e)) (q (w 0x2846064ca7818e 0x1ac0e388a90622 0x32040fd81f3077e 0x2f0c0cc82cf0da2) (w 0x146464540a1862e 0x15dc034806501ea 0x297c091811d0ae6 0x90c05087a30f0a))) (q (q (w 0x9cc01b81c10186 0xc5c2ab8bc305ee 0x5a435f81e7059e 0x270c47f8971130e) (w 0x14642a540a1932e 0x303628b8ae88a97 0x1312640c3171785 0x208c5288a1313ca)) (q (w 0x145c645c573104a 0xf2438f838f1953 0xdc0e08875049e 0x155c17b82f50186) (w 0x79c167831702d2 0x2864c380a10d7e 0x1a40328ca71741 0x152c5e88c87194a))))) (q (q (q (q (w 0x32ae24584870f0e 0x32b6061819905f5 0x1c72657c6f50e39 0x5d435f8bbd16fa) (w 0x1f445098a5f0aae 0x1d341cc83b30f92 0x25440ba86550ad6 0x2ef628f8c7296fb)) (q (w 0xd2050c0a116f9 0x53c2688c8d04a6 0x1afc2a080ef0e42 0x9cc17d4b7d8d52) (w 0x1afc2a080ef029e 0x243bd4b7d96fa 0x1ea440b852e98e7 0x32c62708996991b))) (q (q (w 0x32744a840a18142 0x3276368838f0732 0x28260ec57f1839 0x1dc05540a18712) (w 0xc5c1874cb3810e 0x32de2458578996b 0x155c65cc39b0e55 0x3e40904cbb8de2)) (q (w 0x163c4764cbd80ca 0x52a476c189031e 0x1bcc0be80db0276 0x93c64585170e42) (w 0x9cc01b81c10186 0x155c17a82f71782 0x1afc1678317193a 0xa6c45481e706fa)))) (q (q (q (w 0x32760b4829912a2 0x2df61be817d16f9 0x2df265fca130ef9 0x265c64e89870962) (w 0xa644a8829b1152 0x2860f386550142 0x15e25bec6030b19 0x1ba45a64c9d8a42)) (q (w 0x33064c4897d169b 0x321a661c7c306cd 0x15e437583430f5e 0xf42662c7070dfe) (w 0x14845f04cc78e8e 0x4442624be18c06 0xd0c3d48cc29993 0x1bfc243848b0dd6))) (q (q (w 0x180c0ce86670e0e 0x148464a89fb17c2 0xecc1338cc49997 0x180c665819d0cc2) (w 0x148464a89fb17c2 0x332e16782fa998b 0x1c0a666c3950765 0xc5c6634ccf8dda)) (q (w 0x19542b5837b02fa 0x254414d88a904fe 0x2ca2668c0a10532 0x18408c4b298c06) (w 0x2094655883c8233 0x180c47f8be10b1e 0x334e4b889c30d0a 0xe94669819d06cd)))))) (q (q (q (q (q (w 0x1f14383834305b2 0x270c37f86eb190e 0x25c4301816917ae 0x21943e78cc486cf) (w 0x32943ce87a1105e 0x1d7403281c903f2 0x2f3c0d187af018e 0xd9c4a88a4b06c6)) (q (w 0x1a143758343190e 0x23fc16c87070dfe 0x121c5de89711386 0x273c301816917ae) (w 0x220452f8caa8393 0x5a45eb81c91106 0x180c4b889c311fe 0x42c5e341c9939e))) (q (q (w 0xd0e270898683f3 0x2844d889970392 0x14841a141c999a2 0x265c4e781c906cf) (w 0x97c39440a18142 0xf4c26141c984b6 0xc5c5684a4b87ae 0x48402581f6977b)) (q (w 0x2f1e3d2878700ca 0x184a5e7c1691765 0x32962f887a91096 0x32ae24887a90fe9) (w 0x1f72662c23d0c25 0xf4c01483e90eba 0xb3c18b82f699a3 0x17d62fa858e99a7)))) (q (q (q (w 0x1e9e1a287a71791 0x64c2fd82751695 0x335611d87069697 0x2d9e30683e516cd) (w 0x35266bc35b199d 0x1342d94c7398e6 0x97c12c8c5099b3 0x1a4066812284bf)) (q (w 0x13241f28c5899b7 0x16ba525ca4b098a 0x11b62368cdd88e6 0xfa266cc04b19b1) (w 0x4cc0af4cdf888e 0x48407a875299c3 0xdf45e14ce3997a 0x1242672c3170d7e))) (q (q (w 0x1652673c42d0856 0x14ba674c44d08a2 0x1ed45d0881b018e 0x1ebc4274ceb97a2) (w 0x1c9a662c5f1198a 0x1caa676c5f70be6 0x1632677c3930de2 0x1afc5ec4cf188a2)) (q (w 0x33ce362898897b3 0x16f267ac13302b9 0xd040af4cf78812 0x2e845e48391075e) (w 0x11a43934341997a 0x17d21c8c5530aee 0xe4c1d745f58be2 0x32d61678cb499f3))))) (q (q (q (q (w 0x33e267dc03b07b5 0x9746704cf986b6 0x2f1c656812299c3 0x13125e3c78700ca) (w 0x2072059c0c70166 0x32b6008801b002e 0x7ea66ac23d19a9 0x33ca67ec1a300d2)) (q (w 0x1e1408e4cf38d7e 0x34063688cb499ff 0x340e0918bff03f5 0x1caa682c0ef09a1) (w 0x64467d4d07871e 0x34261bd8cd299f7 0x278e223844b13c5 0x342e3f3884d0c21))) (q (q (w 0x2f42322c8570c89 0x329c5a248578fc2 0x1e1c67c8cdb197a 0x343614682810fa6) (w 0x335c4f18467153d 0x220c2bc85730a96 0xa046868807105e 0x2d12686c521051a)) (q (w 0x329c1ca8b4586c6 0xed467c8cdb197a 0x20bc3e987870766 0x482687c5210ae6) (w 0xa343d64d118626 0x77c2df4d138502 0x15044cc4d158c92 0x4400b88689a2f)))) (q (q (q (w 0x334a68cc9930036 0x346e362837b01de 0x265a68ec3a10791 0x28fc67c4d1f86ce) (w 0xe9c4ee4d2199ae 0x208c3e98a131676 0x155c2b989fd105e 0x347e4a88d1f0dd2)) (q (w 0x2eae31986011755 0xeba691c7d3075d 0x33bc54f4d25948e 0xbec025874e99df) (w 0x48c66d80c319d6 0x1d3e5cc8b4f0242 0x1cb25dacbb50245 0xebc23a836b0de2))) (q (q (w 0x1f4c1cc8ca70682 0x284c41787910f0e 0xb6414682811046 0x349e4b889c311fe) (w 0x261c41787d31676 0xd02694c06909c2 0x1cb444887d30f22 0x329c5d08bc90de2)) (q (w 0xa34140806500d2 0x28743be472d8732 0x270c47f83990e5a 0x11a42358ad912e2) (w 0x261c1cc8d290aee 0xa34677472d89c2 0x1f4c50983b30502 0x32ac2bb882f1046))))))) (q (q (q (q (q (q (w 0x146428f83990e5a 0x261c4b889c311fe 0x322a396c06b09c2 0x2541a04a1d8732) (w 0x1dcc4e18281051a 0x2cec47f89711742 0x1e4450e80c71a52 0x15cc41787d30f0e)) (q (w 0x1a4032806b0e5a 0x2844a88d1f0aae 0x1cb64cb84e1130e 0x349c3b9c78719b5) (w 0x329c1a04a1d905e 0x1f4c3c3879119b6 0x11ac1cc872f1122 0xa3450e857708d2))) (q (q (w 0x25c44e188ff0502 0x71c0ce81f0943b 0xe5c079831506d6 0xed4090838f0726) (w 0x1f4c3c387a50766 0x349e37a87209677 0x15dc234839915b1 0xb6450e8b3b105e)) (q (w 0xb3c36889c311fe 0x33ba50ec4e1130e 0xa041468cab148a 0x1d3c3f54d29852e) (w 0x146428f83891a52 0x273c4b889c311fe 0x2523a7c2cf143e 0x32f467183410ee2)))) (q (q (q (w 0x2cec14b8281051a 0x29440908cdb0166 0x20943e987870f22 0x28743a78573105e) (w 0x155c27089870e5a 0x23fc16c86d1059e 0x347c4d889711386 0xd064a889970142)) (q (w 0x1cb62c88bdf03ed 0x1d3e2908d1b130d 0xbcc18881991749 0x48c09080c301e6) (w 0x20bc1ab87870f4a 0xc5c3a7857313fa 0xc423a7c6d1059e 0x1e840fb81c71936))) (q (q (w 0x30c0cc81230f06 0xb3c18b8bbd19ca 0x273c50f837d0da2 0x1bfc589858c8ee3) (w 0x1eb23f5c60d088e 0x1d6c307839b073a 0x284c65386ff0e56 0x2094411878713f6)) (q (w 0x1ba41b38573105e 0x270c47f873b139e 0x2876270898712e2 0x240450e817d1889) (w 0x1a44d88317138a 0x272c03588a900ca 0x1dc4374874e943b 0x18cc393474f943a))))) (q (q (q (q (w 0x16f413a82348ee3 0x187c35286f50b82 0x237a50ec71f0e3a 0x1d3c4cb4b138c8e) (w 0x2862ab83410142 0x237a1a0c4330acd 0x2822b3c4930932 0x343468740a182d2)) (q (w 0x32a438f474f8aae 0xbdc0e0824f0186 0xb3c35c8bc310e6 0xd2c5e04b3b863a) (w 0x1bd438d4ba58df2 0x326e65089dc97bf 0x702650c4670ae5 0xc7435c8bc310e6))) (q (q (w 0x338e32485c29953 0x343636485cf09ba 0x2e825dacbb50765 0x32f665e8ca719b6) (w 0x155c687c6e913f9 0x312c5d18ca89a3f 0x5c67d4c4b97d2 0x154c2a487e69a53)) (q (w 0x154c2a48bd09a57 0x298653085729a5b 0x2b425ffcbff0241 0x14842b94d2f8186) (w 0x34ce2908c8a9a63 0xad615a82a90469 0x34d60ca819105e9 0x15da69bc17d07a1)))) (q (q (q (w 0x34ee0918d398626 0x1bfa69ec37b1a69 0x28fc1da4d3f8dd6 0xe642ab8ad89a83) (w 0x15cc52984c49a87 0x2bf657e82f69a8b 0x2c1a6a3c24f0e41 0x18d46a14b078dd2)) (q (w 0x7a43304d498532 0x352e42f858f18a2 0x1c9a6a6c7871091 0x18d4520c5731482) (w 0x13ac0504d4f8dd2 0x3bc1c282f69aa3 0x2564472874e9aa7 0x26645c681751322))) (q (q (w 0x1d3e0508d511286 0x2d4186805910d1 0xb3c3658c4b1746 0x32a443982f7063a) (w 0x1d8c399899518f6 0xb3c4c686b903ce 0x35443a780a1063a 0x314442187cc8e9f)) (q (w 0x26546a4898e9897 0x250c0ba85e70baa 0x1d3e3a78d510142 0x326a6a4c7630141) (w 0x35226aac38f0aae 0x2843a787410bce 0x29ac66d8a4a9a93 0x21f42a98787178e)))))) (q (q (q (q (q (w 0x1bfc4ff80c31106 0x25e463d852119a6 0xb3c4c888e509ee 0x5a435c86e90c06) (w 0x1d3c4c68d49132a 0x2cea5e3c0a11aa2 0x155c4bc83c9071e 0x32a40b184cf10ea)) (q (w 0xdf417e8bbd18ea 0x79c5e389990e6e 0xcbc47389930d72 0x2866a880a10e9e) (w 0xeca3a7c2871999 0x11b42bb425f84be 0x2cee027840088db 0x18441f587db1099))) (q (q (w 0x20ec56f84c2909b 0x31ee6508578978f 0x328623484650b5d 0x15542bb446d88da) (w 0xf9c06684c88aab 0x352631985b0999b 0x12ea6a8c3610e01 0x38c17b4d57817a)) (q (w 0x18d43748a189ab3 0x18d437487569ab7 0x180c37488269abb 0x357e30b8718904f) (w 0xdc463582b5171d 0x1b3c6234d61985a 0x358e4fc84d6988f 0x1a1c26b4d659046)))) (q (q (q (w 0x35966b285729acf 0x17413a85bb03c9 0x358639d8d608b77 0x298a6b4c38f1915) (w 0x2bd26b5c3990aae 0x35b62628a51104a 0x35be4fe86871ac9 0x35c65fc87d707d5)) (q (w 0x35ce17c8be30381 0x2a7a6bac0890155 0x1cac237863d0de2 0x27e450984d50e5e) (w 0x35e625984d09aef 0x1b926bdc6c505ed 0x173c3724d7d8d8e 0xe42df4d7f8d8e))) (q (q (w 0x176c3724d818b7a 0x17242c18ba89b07 0x313e13c8c4e9b0b 0x2eb26c3c38f18dd) (w 0x31945f44d8983c6 0x360a632c2cf0d96 0x1a1c6b14d838e66 0x358e2bb8a751046)) (q (w 0x19fe30084850cfd 0x15ca02cc05903c9 0x160c6c04b6596ca 0x13126c5c6c70b92) (w 0x17243724d8d819e 0x18ec3934d8f8d8e 0x293652685ae9b23 0x28946c14d9389b6))))) (q (q (q (q (w 0xf42512c6b50c2e 0x2df26cac17d1906 0x2a3c32f4b7d8afe 0x365e31a8b1b151f) (w 0x28164fc8aeb1409 0x36665e1839f1575 0x131a6cdc49f0d05 0x3ac6264d9d9592)) (q (w 0x36862bf858e9b3f 0x146c2a384ad1ac9 0xd8c66a83b49b47 0xf2c1a68aba99ab) (w 0x160c3584da587a2 0x33fe67f87be9b4f 0x2a9a6d4c3610f55 0x2b041714aa78e6e))) (q (q (w 0x36b60b688349b57 0x33da6d7c4050b79 0x1ba44334db18d9a 0x36d612781bc9b67) (w 0xbca6dbc3830e3d 0x166c2684da59b4a 0x274e35e89d28b37 0x20f26dcc3810e35)) (q (w 0x32442bb476b8ed6 0x1f4c411888f0766 0x153c40989f916ee 0x1da441e4c919816) (w 0x219c3db82e29b77 0x36fe19782f69b7b 0xeca6e0c2970765 0x115c3164dc382ce)))) (q (q (q (w 0x371e30b859e9b8b 0x27ae2c689eb0cbd 0xf4c1eb80cf098d 0x372e176859e9b93) (w 0x2c9a6dfc6b91b7d 0x20d26e6c3d707aa 0x1aec6af4dcf82e6 0x37460b383ae9abf)) (q (w 0x18ba5efc61717bd 0x160c2d14dd384a6 0x30e635d8c389bab 0x1c626d5cdab098d) (w 0x10242e14dd78d4e 0x94431745c38d9a 0x376e1218bf09bb3 0x2d526eec2990cc9))) (q (q (w 0x198a6efc0cf0dd2 0x29143974de190be 0x379604580aa9bc7 0x379e35c832f0dc9) (w 0x83a6f4c389152d 0x38c0a44deb838e 0x1ad46c14ded82f6 0xd0621b83409b07)) (q (w 0x16726f7c38f0629 0x1a6435585a31b6a 0x37c60ec82129b6b 0x1b926f9c50312e1) (w 0xc426fac6b30e66 0x1b1417c4df783b2 0x1ab41884df981d2 0x173c6fa4dfb927e)))))))) (q (q (q (q (q (q (q (w 0xb3c36182f89bfb 0x380618c82f69bff 0x380e18c81b31bfd 0x2d4a702c13506a9) (w 0x84a5a9c317059e 0xd841d74e0780fa 0x4400d88209c13 0x1942705c983002e)) (q (w 0xb4417a4e0d84de 0xff46054e0f8366 0x2a161508a849c23 0x2daa709c6cf0619) (w 0x1ba44ff4b6b8d9e 0xec0de4e158a42 0x167c5d4824b1c2f 0x185c54b87190d4a))) (q (q (w 0x160c49f4e198e66 0x14843748a409c37 0xe0c39d871e9c3b 0x8d41bb8d269c3f) (w 0x324068875c9a4f 0x388e2908bd29c43 0x4400b801b10d9 0x226c1714e25918e)) (q (w 0x389e03f81309137 0x100a70dc5cd1c35 0x2ddc4ef4e2988ca 0x129c2a786911c57) (w 0x472716c18f031a 0x204c3c381751a5e 0x28f2697c54f13be 0x2ef455380c30a2e)))) (q (q (q (w 0x1ba44818d2f11ae 0x1ae42a78e2d0dce 0x13ac4724aa7863a 0x1fb4445872a91cb) (w 0x238407d8aa68fdb 0x2382553c8e509ee 0x129c62e4d2f89ee 0x13f455388e89c5b)) (q (w 0x1ac14b8bb4954f 0x2a409f80a4976b 0x4fe28188ac8153 0x2592553c8ff154e) (w 0x84a4b2c31901ce 0x2792016c1b1005a 0x77c60a4e2f9426 0x29be53784d6982b))) (q (q (w 0x48a718c17d078d 0x1abc17c4e3380d6 0x38de0db8bf09c6b 0x2fba67bc58319ed) (w 0x319c2d84e3984de 0x38ee419858e98cf 0x38f6374854f1635 0x62e0c7818b187d)) (q (w 0x30fe374854f0e4d 0x338a71fc5211421 0x1cc09841d583aa 0xfc42684ce3820a) (w 0x13dc47f4e418d82 0x5a457a48e191c2 0x390e0d6821695eb 0x62e2ea818b11e1))))) (q (q (q (q (w 0x852478c2d50619 0x140c47f4e458572 0x234c3db8a709c8f 0x63c0c68db3154e) (w 0x238472388ad094e 0x36ce1ab8ae891c3 0x391e22f82530c59 0x32da724c0830261)) (q (w 0x21040c54cb78a3e 0x63c0c686e70fd2 0x23b46dd8a708317 0x234c28185e1115a) (w 0x1c6c30088ff154e 0x179c47d83830316 0x129c36583230dca 0x238448188ff0d66))) (q (q (w 0xc9c2f686e48317 0x5d460148ed8d96 0x1e1406784fd11d2 0x2a9c4698a710f7e) (w 0x1b2c3728329115a 0x23fc47089030d66 0x4fa6ddc18b11ae 0x1e7455e813f94e2)) (q (w 0x179c47d8299192e 0x235c47688cf1b76 0x1acc55388d30316 0x62e470890311fe) (w 0x4fe553813f11a5 0x4fc3de87a1192d 0x321a09fc8fb0532 0x20d42bb806f0ede)))) (q (q (q (w 0x1e1452f86ef0246 0xb943db87bf10ce 0x63445680cf02ea 0x63c0c480070006) (w 0x234c25388f511b6 0x4fc2a788fb154e 0x1cd4474873711ae 0x62c47089030e66)) (q (w 0xe47f850311fe 0x34ba003c6cb0dc9 0x1a9c26840038006 0x62637787e8827f) (w 0x23fa0c5c4490a5d 0x1a1c59340038006 0x30520c6c39108ca 0x1124333418f8d9e))) (q (q (w 0x30a4537476f88a2 0x92431648ad89b6 0x234e0ba83b4919f 0x1b9246bcac10989) (w 0xc47248db864e 0x23862908b9a8007 0x19ec34184790ca5 0x23a618f83c691cb)) (q (w 0x23fa47aca5b1635 0x37cc45b40038006 0xf661ec8580916f 0x31922c0c45f1ba5) (w 0x372445b48fb863a 0x240e3638d8091ff 0x2892538c6bb17bd 0xdec6f64a258e66)))))) (q (q (q (q (q (w 0x2f7e3618e0e954f 0x338a0eac5d303a9 0x14945b34c15864a 0x1d3e0b5874e96cf) (w 0x76a614c3171889 0x1a4c63e41db8016 0x31962f88c9e988b 0x354a3f5c4490fd5)) (q (w 0x1afc63a4c7d8d8a 0x325e0b78d4298eb 0x2ed264fc6b51c31 0x153c6b14bb582e2) (w 0x159421e856899c7 0x76e03a81da8acb 0x278a2b4c5db193d 0x20445449e38a4a))) (q (q (w 0x1d44b94c9f923e 0x11640a54d2f923e 0x147c218445988aa 0x15fc5b14d438a32) (w 0x354e29e8de896c7 0x1c7c5ec86a70b35 0x3bc1c485410e3a 0x34a600d8d288b37)) (q (w 0x81c20c86810c96 0x115c0e0862d0416 0x134417b82350076 0x1bd43798191049e) (w 0x1c7c2ff86a70d52 0x3bc1c48ab317b2 0x53a103c6bd0a82 0x6a4172420b9c8e)))) (q (q (q (w 0x73403281f68c5b 0x35c60018d709ac7 0x1a0a46dc6cb11b5 0xba26c0c61f056e) (w 0xd5c2628ac19582 0x36ee38c871b0a2e 0x2aca6e4c6471205 0x1d8a6e9c6f30a6e)) (q (w 0x37b63998de98bce 0x13626f9c4570e3d 0x236a707c4af01ee 0x282c4ef4e198bd2) (w 0x18f43d64a0b823a 0xb2c16487270eb6 0x181c2c582e50d12 0x153c26b4e478006))) (q (q (w 0x32b64d68cac9c97 0x3342198c3311ab1 0xc0918121015e 0x393607b84d69ab3) (w 0x393e03981d70425 0x135407b83fd1685 0x13425a1c00313be 0x2a741da4e518822)) (q (w 0x10c428e84c2953b 0x394e001875d1ae2 0x29442928bbf0985 0xa45a24e5593f6) (w 0x294426284c30e06 0x34a5a2c00313f6 0x34e0018bf90ef2 0x37da3bcc54f132d))))) (q (q (q (q (w 0x395e34d8693064a 0x5c008801b0039 0xcec4ef48a5914a 0x199272cc5210ae2) (w 0x364272dc25904ca 0x27a43dc4d918d0e 0x199411e8c649cbb 0x291458d4e5f8cbe)) (q (w 0x38061678e009cc3 0x163c2278607153d 0x1c9a731c0030b22 0x29ba732c6ef0ab2) (w 0x135a733c0fb0ac2 0x100a2adc0fb0ab6 0x1f4c1d64e698fca 0xb244fa4e6b9106))) (q (q (w 0x1a5c35584d093eb 0x15dc22485729cdb 0x1fce00187f29cdf 0x22e2609c0031825) (w 0xc5d348b98006 0x257e001895e974f 0x225fcc00317f1 0xc3a940098006)) (q (w 0x31660018c588ea7 0x2e823aec0030eb9 0xc3ad4ba18006 0x1eb600187ac8eb7) (w 0x2f223d7c0030f5d 0xc3ac4bc98006 0x88600182208eb3 0x33ba525c0031495)))) (q (q (q (w 0xc54f4cef8006 0x1e9e00187a6953f 0xdaa689c0031a25 0xc65e436b8006) (w 0x33ae0018cea997b 0x3342639c00318e5 0xc6624cd18006 0x35de0018d76998b)) (q (w 0x388244dc0031135 0xe646e840038006 0x388606b89729ba3 0x1cc738c1d70429) (w 0x39d65d181c49ce7 0x39de4c487331309 0x39e631d863f1371 0x25ca73dc7331c31))) (q (q (w 0x299273ec0d701c2 0xe642ab8af302de 0x3a0673784309cff 0x62c741c7b51035) (w 0x574024815e9d0b 0x62c06480030266 0x10c43d4878d102e 0x15cc2bb8e6f08d2)) (q (w 0x297c3e4878f0be6 0x172c67b40498fa2 0xebc4b8804899ef 0x2bb44ee872f02de) (w 0xe642ab872b0de2 0x1d6c3d64e879cfe 0x32ac1498a9e9d13 0x3a2e08084d68527))))))) (q (q (q (q (q (q (w 0x23fc4ac84e312a9 0x1244fc8a511b9a 0x3a1c1d787c90f96 0x2bb439586f11cfe) (w 0xe64397816f13ba 0x169c18840498aae 0x7642e685be9b9b 0x6844884e7f8b06)) (q (w 0x12040524e87931a 0x3a3630f824d0cfa 0x124691cd231121 0xc42024c16f0732) (w 0x349c34e86a903a6 0x74c11a4e8f8e42 0x1a7435486f50622 0xcc09d814c9d23))) (q (q (w 0x19f2749c00d006e 0x319a74ac24f0486 0x1db274bc57f0c6a 0x1be037876d97f2) (w 0x3a66172862d0342 0x2e843d6878919c1 0x1e540e74ce18eb6 0x1acc73d4e9b9792)) (q (w 0x3a762a78c8a9cf7 0x3a7e2a385191a89 0x21ba750c54f0e5d 0x268400d8011002e) (w 0x1fa416e80d29d47 0xa42c380af009a 0x1c0c37f84d513be 0x27ec59a84c50986)))) (q (q (q (w 0x30fc444888b14a2 0x153c25388b70dd2 0x161e3ae843085bb 0xf94057804d08ca) (w 0x13544ef85710052 0x2cd452f84c50986 0x2224445888f14a2 0x3892014c54f094e)) (q (w 0xf32752c5430a6e 0x11546f94ea782fa 0x37ce0d082e488ab 0x3aa610a802f041d) (w 0x1ab435185d90b7d 0x94c128814e9d57 0x1ea440b85289d5b 0x3abe07d8a0a8a53))) (q (q (w 0xc645e14eb182ce 0x34e05780d29d67 0xc2c18781d31709 0x31325c2c3270d96) (w 0x37da073c0e70636 0x14845974c4d8d9e 0x1b1407884d0965f 0x3ad607d84d69bef)) (q (w 0x17544814eb78ac2 0x3aee2fe85fb1d73 0x3aec75ec4fd1341 0x3afe27b89829d77) (w 0x17e42ff86bb0e35 0x3b0e3678e7e9d83 0x25aa762cebb1389 0x25ae2fe85fb0d9e))))) (q (q (q (q (w 0x3b1e2df805d0b79 0xbdc35880b70f8d 0x3b262fe85ff15fa 0x3b2e5e887e10805) (w 0x3b3634986a315f9 0x1ca2767c6b30e35 0x140c4e24ed19826 0x3b5661289c49da7)) (q (w 0x284c76bc6e9140d 0xfc4360859c9db3 0x209a76dc5fd0bf2 0x26dc1c7827f0c6a) (w 0x17fc76748279d8a 0x30943724ecf8bf2 0x15746094edd8d96 0x9041f2872913ba))) (q (q (w 0x2d8c2c786890592 0x27a45098be505d2 0x7ec3ce879b157a 0x24d44c181a1019e) (w 0x1ac76e86b90d6e 0xafc15d88a51236 0x259c13f88271382 0x3b4c71283b9071e)) (q (w 0x15fc21c843f0886 0x3b3c4e48ec5136e 0xede1de83b7138a 0x157636585e10dc9) (w 0x27141db89ad0d6a 0x19e21dbc3b9077a 0x1d042ed8ba90832 0x209e2fe85f90bf6)))) (q (q (q (w 0x1672762c1650241 0x71c1864edd8bba 0x209e41389c49dbf 0x3b864d686b51389) (w 0x167c771c5e11389 0x17f42fc81f30332 0x1b2c4e24ee59236 0x167c70b82cf1dbe)) (q (w 0x17f42fc82291dc6 0x27e45098e669dbf 0x3b7c771859c9dcf 0x2be276fc5fd0bf2) (w 0x1e1c08f4ee38aae 0x3b8476f8ee49dd3 0xf0c4d683b704fe 0x3b862758d189dbf))) (q (q (w 0x27247518635187e 0x284c4e287370e86 0x10fc21c8edf0f36 0x26b441389c10886) (w 0x3b962ab87269dbf 0x3b064e483831d81 0x58c4fd8bb70795 0x153c61f8e1d1112)) (q (w 0x264c5dbc5210dd2 0x260c1978bb69dd7 0x2ea476d859f1c2e 0x17f42fc82290bc2) (w 0x10e477086b5076e 0x271476f8443087e 0x26b441389c10c6a 0x218a413c9c51d7a)))))) (q (q (q (q (q (w 0x209c760486396da 0x3342413c9ad1dbe 0x1cdc7674b6d818a 0xc3402c830e976f) (w 0x10fc2218ee09d83 0x3b864e28edf8872 0x27223b5c76b0b1d 0x1cdc776c9c11832)) (q (w 0xdec17a4eef8e82 0x32d402c830c9de3 0xdec7664059859e 0x3b340e08ef09d9b) (w 0x8a416780590d26 0x16142d483b7045e 0x153c6ae4ecd904e 0x275c75f4ef18c06))) (q (q (w 0x3bce75e856102d2 0x27245dbc383176d 0x4147128ef31deb 0x3cc221843f0872) (w 0x3bcc281810c9de7 0x306477a4ef389a6 0x71c77786e5184a 0x1a6c16b8ef30616)) (q (w 0x9fc4e286cb1d82 0x3b842d483b7045e 0x209e4138ecd126a 0x209e41383231389) (w 0x2edc4e24c19863e 0x3bac4c14ecd9392 0x13f427b84eb1d46 0x18d4221843f0872)))) (q (q (q (w 0xaec4e08c19138a 0xede76683b7104e 0x1d0c751848d1dc5 0x10e4221843f114a) (w 0x9fc4e289c10c6a 0x3b3441382bb0572 0xac17443b7876e 0x3aec4db443996ae)) (q (w 0x1d7473443b7876e 0xc541fd8c04887f 0x229636785c5104f 0x27123e3c0eb0f8d) (w 0x274c4e443b7876e 0x30663018660980b 0x17e42ff86b30e31 0x167c70b859c9cd3))) (q (q (w 0x17f42fc82291d9b 0x3b8e25787e89dc3 0xb0a775c0e10261 0x8bc11485d10bb2) (w 0x128c33c4eef876e 0x240c251c9a10e7e 0x27142fe85f90bf6 0x8bc11482c10586)) (q (w 0x167a779ceef076e 0x8cc11789ad14f2 0x370a119c5fd0bf2 0x284c5554a798732) (w 0x3bbc4b54aab93f2 0xd846024dc39de6 0x30162fc85ff06ae 0x3a6a6f7c0f31bdd))))) (q (q (q (q (w 0xb3c1864eef8c0e 0x8fc120858e9de7 0xb3c1c683109deb 0x271277bc6cb0d72) (w 0xd7c3d74ef989fa 0x18fc6a18efb86b2 0x2b646458a650c82 0xc2c188838f058e)) (q (w 0x24d40678a0b01e6 0x13ac4c98ef70a9e 0x9fc4b385ef02ea 0x25344d08dc3136e) (w 0x1b2c1938983076e 0x231a77cc9c51df2 0x271477c8efd8a06 0x272277cc9c509ee))) (q (q (w 0x18d464b4e699cd2 0x3c0634d830c9dff 0x3c0e16482cb174d 0x2684782c52116fd) (w 0x3c2625086789e0f 0xb042fc85fb0dc6 0x8bc1db82290586 0x14845bf89348dc7)) (q (w 0x19e439989c91dee 0x13dc27584a11306 0x17e42fd8503118e 0x8a416182c1129a) (w 0x3be4371822f076e 0xb042fc85fb0946 0xedc1148ef90586 0xd8c54f44a3845e)))) (q (q (q (w 0x128e25189c48dc7 0x39a2036c76d00d9 0xeca3b6c5170a42 0x147437f4e6982ea) (w 0x3ec4ef4ef98dd6 0xb0c32a8c249e17 0x128c11783b70452 0xbd2251c4a30bda)) (q (w 0x30ea786c6930d46 0x17e42ff835706c2 0x128e25189c49877 0x792787c0870145) (w 0x167a101c0530406 0x17f42fc820503fa 0x18e454f4f118946 0x1ac405b87c68c73))) (q (q (w 0x17fc36582cf16b2 0x271435c81fd0bfa 0x7f625181d70946 0x3c1a3e3c2df0769) (w 0x2724783c98309fa 0xedc4a686b30d6e 0x231c0fe8935138a 0x8144e288db1da6)) (q (w 0x13ac4e242058946 0x25340ba8d6c9e27 0x7f449a80cf076e 0x264c2538ed3118e) (w 0x312c1da41fd9e26 0x1c844e083570c6a 0x145c29089c90e66 0x9fc2fc85ff03fa)))))))))) (q (q (q (w 0x3c444d684a3038e 0x26dc10289c50dae 0xedc4a681751b86 0x271475f8ed3118e) (w 0x1cfc39a8eec83fb 0x3c444d681fd1342 0x370c4db827f0dae 0x81425189c5038e)) (q (w 0xb0c32a8ed483fb 0xedc0fe822f0452 0x17e42fd8f08840b 0x8bc1db82c30582) (w 0x312e102822903fa 0x1ccc4d08f051391 0x27144a68c4b0e7e 0xedc11481fd0586))) (w 0xc4b845e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,1153058410180968632),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(20,7768425352015874300990411751727170),(22,70124486754712069675851909),(24,73753035317191151377784965),(26,108313439240333),(28,1121523314164293729),(36,53330676514869),(43,13825794191),(44,609136019684333933976219926696),(54,19948161548430509430849540),(55,19948751844240868136501252),(66,1711436584052031539),(71,15385147558008749203476),(77,10330415389651463372805),(79,1873533183275270176),(80,8412530502476195242009),(84,7674638250120938897544),(89,12544200348019135275027),(105,19949194593124084025966596),(115,1031423832416788613),(140,10330793692020162609172),(155,1126021967399051411),(159,9261364524271848161428),(171,29319919505397767626555414),(172,84122639433780),(173,3579082729299630407712),(196,1878054926790836274),(197,12839492372788973043793),(198,945892588104166460805685567520),(199,1071984270167023791),(222,810742502202318980),(223,1026919682631073957),(224,1026915284316102788),(225,1026919682362613892),(226,1026919682631049348),(228,210014908588079),(231,1324083581899038726),(232,1324114368627269638),(234,9076883578782177681577),(237,8523422683936004055175),(242,1035923583082487942),(252,136353871487108),(254,15772033193),(257,1035925232752582793),(258,15772491953),(259,1153060608130326709),(260,73751411787513494880026761),(261,72544293960510362747142292),(272,1769972931565568044),(281,9003069581438190166116),(303,886461785994385625646570528800),(312,1107986675551035542),(313,125355601207437),(329,152464114477142015958780054190553332850734),(346,8892384591956164354210),(358,1801471740275482642),(366,309518259008063673663643885592),(377,846777897163456660),(382,42540427894171886084087061399695802528),(383,4612122915425703477313),(386,963862685744357416),(389,104465954029718),(393,2892057),(408,9002857884217955917977),(410,101709120864280),(413,2892119),(416,15034212557),(417,16644759636),(420,9298023808193998979227),(424,9076897086833086128283),(425,37782695435645196773670965),(435,1117010913477271645),(437,37480611392548597437677612),(438,8633945525140149616802),(439,1053948428361777314),(443,1139539361270186146),(450,1053946228801650850),(454,74357940975871238910394519),(456,14094897806459651350560),(469,160950945671151468505186172948),(475,15772164273),(492,218259904036963),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(500,1459212463857246212),(501,1459221259950268420),(508,1026937276964839556),(512,1468220762757849094),(513,1468229558850871302),(536,15053020595190753755202),(538,923326993851793540),(540,419245490346004150271289601012829079904276),(541,932334193106534532),(543,30830486412040401280090116),(544,986377388634980484),(546,119860593524899),(554,1153060606586691772),(556,923346238124064922),(566,108211847827261846859669536),(571,1126004373065261210),(593,15772033190),(605,981902380739747986),(648,126035018123768025208995866),(660,262472305979671137239970709570),(677,1585320401255964704),(682,1585320400517718048),(685,1540281106178916377),(686,1153058410180944056),(690,15034212566),(691,136355616866513),(692,76473745654667421699965096),(704,138554573168781),(707,262470492037476332790507159556),(717,9445872510600803426485),(720,1062977070777794724),(723,1071984270166614182),(730,33249260460539738727956502),(731,1711436585126035516),(732,1445708812874547232),(733,131404995559591),(737,1071984270166909094),(762,195720251220004),(776,13429734148748914294828),(777,13429788193594314162220),(778,13429788191944442740780),(787,2941225),(788,76473745654672370307825840),(789,188572754255920),(790,11363649242107861958661),(791,1135039063399170220),(792,1135037413527748780),(796,18777597050402363529304283675741339692),(802,15053047628335000698926),(807,131957436235982),(808,131957436039342),(809,131407076245678),(831,9445818464103182475345),(840,1927607717301207090),(881,20771337592410081520240230993746149422),(892,138555311210682),(898,14020088513050473963612),(911,1153060608667254972),(913,1540284404713701401),(918,30528992813375150933442568),(935,175926222905361),(936,76473191995613640287117460),(937,1769950938648330244),(938,14020088513050473570349),(939,4501514521223411515440),(940,1751958533056086060),(941,1823994134176776196),(942,1842008532686258180),(943,7748447747163028619411),(944,4501514520122959978537),(945,140754200363189),(946,9003056068993060806820),(947,1932097572630618144),(948,3547445),(949,32644723813277031559643172),(950,9445854491245632266325),(951,1657386791521067056),(952,210022760923230),(953,15975263196342934249477),(954,3350799),(955,19647258394216945212899348),(956,136353803935839),(960,3137893),(962,3514649),(963,3547417),(966,3350811),(967,3383583),(968,3547423),(970,3252519),(972,3350823),(975,210014908899393),(976,3481897),(978,3547433),(979,32038858743756181790359570),(980,14352044320389790793794),(981,4612194980714644938793),(982,1819512527466643500),(983,1842030525603495980),(985,14499618272979467206722),(986,14794766178158820032578),(988,107605761626495690282967060),(989,10330361346455935041553),(992,14056905428455328612372),(994,3350845),(995,96716463884617087231197205),(1001,3547457),(1002,4612235516961863745596),(1004,3252549),(1005,3318085),(1008,3252551),(1009,3318087),(1011,14942340130748496445506),(1012,1878068121400131634),(1013,4612235513113841639501),(1014,4501446958431162843186),(1015,3219805),(1016,3318097),(1017,7748182559818357853107012967604268),(1020,3318109),(1023,1878051627853299732),(1024,16020111946448387969286152),(1026,2793769),(1028,2810153),(1030,1020100375804530819952653279273),(1032,34155954856778657585217574),(1034,80273342496875),(1036,756685010740740136),(1038,1026900988382969956),(1040,954843394345042004),(1043,846825343151766330858523050071),(1045,29319845718413225780183072),(1046,864771401797632064),(1048,1134987379439861884),(1050,12987016787982039646225),(1051,3449189),(1052,3481957),(1055,1121524414547886164),(1057,3449191),(1058,3481959),(1062,33853944789819434383802372),(1064,1121513967375269952),(1065,2271904730338006202848682145497134),(1066,1080944183911415920),(1067,12064648055249806393410),(1070,34156213174254881468710950),(1071,3481969),(1072,9261364506677715837076),(1073,1661881595122647120),(1075,1860053722890649650),(1076,963850593599782998),(1077,1035908187637710950),(1078,684627416702812184),(1079,1008886589873487968),(1080,810728206269186100),(1081,136901815607429),(1082,9445872477612233072813),(1084,1715933587817988144),(1085,8634116662475946819734),(1090,3137845),(1091,864775251229179968),(1098,15385039458423552778281),(1101,51177427936563469212387987540404125700),(1106,6937173413731375992848760355668055),(1110,7748727293939270622022410609287190),(1115,548888),(1116,51177427936563469212387987541813526534),(1127,1080994217999302833),(1129,11806353092076122800153),(1131,1391662868097286164),(1133,1153058410180968617),(1135,136354073264332),(1136,4612122914324513988628),(1138,77380144848956866029813934),(1140,7121298999746992873632),(1142,140754200461481),(1144,1107989974488645798),(1146,1616859344019447902),(1148,37783101282017120117661728),(1149,136901949825159),(1151,186922681524277),(1153,9187550532977523703905),(1158,136349710737540),(1171,1044962122311188646),(1183,1044962122311188649),(1195,945894395663963460532607688798),(1197,633901773896676373164203933900),(1199,59152694578462176571797440854736879652),(1201,1080990366486618164),(1202,1139510222869700741),(1204,63777626147688221615734916),(1205,129208187412649),(1207,34156139337704901708029969),(1209,136349240836228),(1211,1914089222039158820),(1256,12618036870511105556559),(1257,1139548160517644476),(1258,1139548160517644349),(1259,309514329740841444447195701270),(1260,1107989974287294614),(1261,846777897163497605),(1262,210015110283326),(1263,1540282755446382614),(1264,779213455983067284),(1265,14021056788617746849869),(1266,210013029818430),(1267,8523332619641111781512),(1268,3416421),(1269,34156213174253781957345348),(1270,1265563178176659478),(1271,28412966809682178847457288),(1272,117658684162199),(1273,136901815607460),(1274,11363577188362718978073),(1275,1098984424098644121),(1276,3383639),(1277,3416445),(1278,37783433305411993916112928),(1279,37783433354953239219109920),(1280,37783433323428041827393568),(1281,923346238124015764),(1282,15237506057473788264470),(1283,1720442135448969278),(1284,8117549265121833009292),(1285,28412966877236173258014740),(1286,1265563178176757782),(1287,1540282755446104086),(1288,1531274456680013844),(1289,3383679),(1290,3137917),(1291,563000536795193404),(1292,37783433377478385121067088),(1293,115465624137406452391788606),(1294,2854839792045954126928880629707672437950742690),(1295,16443154556),(1296,1157564209166024768),(1297,1157562001754161216),(1298,9335174030110769250488),(1299,12080283700),(1300,136902083248192),(1301,12885590080),(1302,1253460),(1303,136899398893592),(1304,10201235480),(1305,688152),(1306,16644251744),(1307,1253472),(1308,786456),(1309,34155954825241364089143328),(1310,3468402264857574031380),(1311,3121473),(1312,4501501003276764282912),(1313,18611443550928946813736404135912677439),(1314,1724931989905735712),(1315,176479804309566),(1316,3121461),(1317,6896281739058667973788143892611076),(1318,1544795152240623686),(1319,227057339318366),(1320,3416405),(1321,2892117),(1322,128103306002456),(1323,29319919527919614859722784),(1324,194071185047614),(1325,3137895),(1326,9076843046387410722982),(1327,3514721),(1328,1445708813008863264),(1329,1720437186975481918),(1330,19647332235247982129446932),(1331,1878030185027371028),(1332,210015110414430),(1333,3449173),(1334,1535756613347213332),(1335,14094852763866106617878),(1336,9445872508951535780027),(1337,2810177),(1338,67076719509569),(1339,1873533183140954144),(1340,175926222913561),(1341,8560320698775009263749),(1342,562997786539589664),(1343,4501500985682430394400),(1344,4612194981816908087334),(1345,9113790554088039424148),(1346,8633945523490613698722),(1347,12080848948),(1348,945863872685284066414375206974),(1349,500954135271504628011421978270503304298528),(1350,210014103650355),(1351,1724940787072729168),(1352,3023207),(1353,136905640345652),(1354,1116976830227316788),(1355,9445872508951536042172),(1356,1153060608666992819),(1357,16980549716),(1358,309521886228262374873487507488),(1359,262470492037476332793191841836),(1360,16980549684),(1361,1098981675520925843),(1362,1107986675349504063),(1363,990898033041555609),(1364,9445872513898734166197),(1365,1860038328989564990),(1366,855785095612776583),(1367,1107989974287040659),(1368,1391671665264181284),(1369,1153060609606779061),(1370,1540340480276619346),(1371,5192923329947815094563755007525026),(1372,1585320400987488288),(1373,1053947328648847525),(1374,3416373),(1375,1153060609002676412),(1376,1535760461839237140),(1377,25692699239112873404039188),(1378,14362550358),(1379,1253462),(1380,1535786853340037188),(1381,30528992889958886600376340),(1382,1071984270166769830),(1383,1071984270166769833),(1384,139100570427540),(1385,139102516609205),(1386,13134568224770857803817),(1387,3137857),(1388,4058707070319363227680),(1389,1391648023012311072),(1390,4612194981816908349520),(1391,3514709),(1392,9297843613625530097688),(1393,9445854497302006636713),(1394,72846340790327503502999688),(1395,1044936279962443912),(1396,1153060607593250925),(1397,3383655),(1398,210013231210558),(1399,77380587593335931865440464),(1400,116010826121366),(1401,210013029646387),(1402,1585320401323089945),(1403,1531270607113969684),(1404,4612194985664729186352),(1405,4169459608299785142320),(1406,9002857885867424759941),(1407,1040432680804884615),(1408,1153060609606820021),(1409,115463779390918944658587668),(1410,11843233067774922489876),(1411,37783101291024319976439840),(1412,1860038328989499414),(1413,968375086901149846),(1414,77380144857937673180225672),(1415,8892199939422498898056),(1416,9445872482560236716185),(1417,9150670559477277343948),(1418,279804976653788186213557207060),(1419,5213203261858073305844492354977968),(1420,208915598639164),(1421,1720442135448969310),(1422,210015110225985),(1423,136901613223960),(1424,7121289990348647751840),(1425,1531274456545517588),(1426,1044961022799683748),(1427,1540284404713799750),(1428,1711436585461653596),(1429,1860039978257104966),(1430,1387154318989631508),(1431,12987070831177568526401),(1432,1585320401323089985),(1433,1715924790516834369),(1434,3449175),(1435,549486988798468118),(1436,1724930340168548422),(1437,1468220762757849127),(1438,175928370536496),(1439,210013029818433),(1440,1121498022241894424),(1441,31240779577655527425639675988981227375052806209540),(1442,38091780385586974664184160368549709326000882597894),(1443,5111771407403575510474127448834244),(1444,623994324093810174514053849224),(1445,1139542110049312935),(1446,1711436585461653564),(1447,3449129),(1448,633896029395852146902847193233),(1449,134153372082197),(1450,37783433354950489835978772),(1451,262473514794756239832709087236),(1452,136901345706132),(1453,1535780805086429254),(1454,76473561146694288360972484),(1455,7674768860557446594696),(1456,193520556703769),(1457,13134545706772720951337),(1458,4501442454832206561312),(1459,1878069770868924493),(1460,6896635830716315741480853397217362),(1461,9224471042172615540923),(1462,25390246427783929545269254),(1463,1724931989905834064),(1464,3121495),(1465,77380144839928223211208864),(1466,29319919527907518889558048),(1467,3514711),(1468,1544788004811014176),(1469,139100570427539),(1470,13134644792563942072388),(1471,4612100396326712680473),(1472,10920927384338698674214),(1473,139100570427525),(1474,75264266203015660738723990),(1475,40546159957512829663711936759556907028),(1476,72846082459336082153635976),(1477,37783433354935644281241632),(1478,136903559659604),(1479,9445602261634255282336),(1480,136900472635432),(1481,436896997308571656),(1482,1441249191900184608),(1483,6491004971315210977273829407555616),(1484,3449113),(1485,4612100396326377136148),(1486,9445602264933528436896),(1487,10921269684298993442854),(1488,1787965337157812228),(1489,12886466733),(1490,623997648898050525074290024616),(1491,2150190453584585897409895756611588),(1492,9187541525778134745284),(1493,9445818460800285515857),(1494,1121523316177813670),(1495,3579082729299831734292),(1496,5192920853161189796119410466226348),(1497,193520556802080),(1498,2398355975300804935697),(1499,139104932946113),(1500,117657945956485),(1501,8892402627796626964589),(1502,139101174407316),(1503,14020088513049064480837),(1504,73752887558569537844977832),(1505,1098981675520925860),(1506,74357940935336641831592114),(1507,1607835650211070020),(1508,1783483730447679532),(1509,1711436585126035539),(1510,15200680126069894455316),(1511,193520556802073),(1512,14610298737421724516418),(1513,15385147558010427047996),(1514,3023201),(1515,34156139337732942207516704),(1516,77380587498732848476881044),(1517,2531609),(1518,89464680070542517336350758),(1519,8449455565305607004329),(1520,126035128889805808591347748),(1521,9002839869819446468756),(1522,11363577184513824161817),(1523,8707709976289488437393),(1524,136901949825174),(1525,1585320401457250329),(1526,9445854497302812360897),(1527,131957435981998),(1528,9335097462319832473764),(1529,1531332180906229780),(1530,27808430103891370167140360),(1531,1265558230038773780),(1532,1751936540138848260),(1533,9187541525778134745252),(1534,1747442840008957956),(1535,1337586683192983560),(1536,1107994922089595015),(1537,1261055726567235604),(1538,1058463014783000629),(1539,15975263202941212065817),(1540,27808430166941764950343700),(1541,1540284404713824326),(1542,1153060605445120093),(1543,69521019982594984262156422),(1544,8117414164280978440340),(1545,33551491928950896100589612),(1546,761196308224704647),(1547,20771479608898340437291402634765606944),(1548,13577366650333441073200),(1549,1607847196761096240),(1550,1612350795918647366),(1551,77379886400858658216100000),(1552,1657386792527913008),(1553,1612356293946564678),(1554,136904970150000),(1555,9076870067985174544455),(1556,77380144839928223009882272),(1557,138552827412575),(1558,633898146528692006746722680992),(1559,1040435979876712623),(1560,9445872513900345041084),(1561,564567155771016743521914978452),(1562,1724930340168572950),(1563,9076843046387409870919),(1564,9445872513900143747260),(1565,9445831973245347668021),(1566,1080990368634101844),(1567,1720443784515035223),(1568,1022420481855627428),(1569,1022418282630906004),(1570,633901773785977887723682726069),(1571,1040432680938946695),(1572,9261364533069014925476),(1573,1058443224915812377),(1574,1040432680939102358),(1575,1108016912322150575),(1576,1612349146651205670),(1577,1040435979876737174),(1578,279805582186631672750512873504),(1579,101165136601127),(1580,262468981064678267941168398340),(1581,8117414159882596286597),(1582,562997787680579606),(1583,680112269048823873),(1584,74357940782199960178442388),(1585,1116971876787560489),(1586,307042076661112988414421516332),(1587,4058747620860099018790),(1588,9003096603039176081613),(1589,9335106449725394895010),(1590,9076870068535266418886),(1591,210015110225982),(1592,15384967400829514850324),(1593,25389877416323669033009156),(1594,633901773084911518939671339176),(1595,1032498819066746063026261762116),(1596,1080994217999442085),(1597,1585320401323024416),(1598,70730019589193056174588066),(1599,1333157302144147492),(1600,1098984424568430756),(1601,8633945523490613641361),(1602,7121289990348714803263),(1603,123314603042287727034376258),(1604,7822234720708013883476),(1605,29319919527918514005606420),(1606,307041169708493863709275947074),(1607,13577312605488041033805),(1608,279803768539737910165746728992),(1609,11806425149670160670752),(1610,202317723689008),(1611,60479649620016),(1612,1116998822943662096),(1613,4612122919274463871008),(1614,12987070831176964505632),(1615,136348636086288),(1616,1612345298024800335),(1617,436899197338763296),(1618,307042983687519092713074475052),(1619,1261054627055607827),(1620,9187505472788638302376),(1621,277330608654923736974124138512),(1622,1026940575633997924),(1623,9445872510600199241915),(1624,16644743254),(1625,936845490254913669),(1626,1107991623957389462),(1627,12987016787981436035104),(1628,210014908956731),(1629,25636380731),(1630,119996218156275477900427289),(1631,3137817),(1632,114857251049340192068108348),(1633,14314961665113761153068),(1634,307042983687456031321362907180),(1635,5111781310923520682971924176175264),(1636,102762089251004092925550615),(1637,1098981675319459988),(1638,12544240884268098854917),(1639,1711436584052031547),(1640,3099395315889445421062),(1641,1098984424568430740),(1642,114859759342597481028755488),(1643,1711436584052072507),(1644,1612345298024325127),(1645,10330559509787811454981),(1646,13208332681420103868486),(1647,1459212464192790532),(1648,26125523834746536901935366280785028205212256485380),(1649,3579060207452061696022),(1650,139101174407332),(1651,1513271053555212304),(1652,1603336998922854436),(1653,168797668150216573936684183442075429158916),(1654,25636462686),(1655,63472786966907651102848931733105393708),(1656,13134536697925876686916),(1657,134702322122836),(1658,5801467373239612149856075180589074),(1659,1108016365720871127),(1660,1441220604597854240),(1661,108312969494662),(1662,10920927381589449711621),(1663,1391629878721429524),(1664,968380035508904086),(1665,14508622630536774728974344),(1666,9003002017000365523125),(1667,210019539697758),(1668,134153372082324),(1669,2271899778577775274351287710793772),(1670,75264524642103917297320087),(1671,4612122919274463854624),(1672,1589788262325731336),(1673,14905446628855839596585),(1674,9076883579334148505775),(1675,995413179688255574),(1676,981902380337037398),(1677,14295769269),(1678,9445602263833815417007),(1679,563003285909766176),(1680,563000535318749216),(1681,1724914395572043808),(1682,4501428928088392564768),(1683,626471413061316077540284399778),(1684,8634058124478226407589),(1685,14942340134597927993410),(1686,14610298741271156064322),(1687,1116972981131706408),(1688,12987070831177568526368),(1689,37782510954692559740600340),(1690,1098981675520925859),(1691,9445602263833815416977),(1692,1265564827913945120),(1693,29319919473846178935898120),(1694,1098984424299995299),(1695,1711436585126035547),(1696,1715907196182986784),(1697,123314344747336099095494722),(1698,29319919527918515347783700),(1699,76473782561661418051313829),(1700,1612420065151172646),(1701,70622499260159227230391533803200593961),(1702,2941209),(1703,37783101291041914310328352),(1704,14020088513050138124341),(1705,9445872508951536083125),(1706,860256254814814240),(1707,981902380739747991),(1708,693271812246240726328182636550),(1709,4612194984565821636688),(1710,4612194984565821653040),(1711,9445872513900143747292),(1712,76473450475217251330179232),(1713,10920936384940078211079),(1714,29319919527919614859411478),(1715,1540298698834763798),(1716,57729786978337790957453332),(1717,1720437186975506497),(1719,309514329740872988338164072470),(1720,30225949706249592599789572),(1721,604183654732200676539210301572),(1722,7674638263316085088392),(1723,562165247648998981496703378317034425663532),(1724,9003002020299101733012),(1725,7859159753297432559764),(1726,9445854496202495418552),(1727,9445854496203099398328),(1728,77380587593332631719485585),(1729,9335174032860353700024),(1730,1121526065091354820),(1731,210019539722327),(1732,1121523316177813639),(1733,1121527164602982497),(1734,12544200348022960726041),(1735,9445854496202428293304),(1736,1720437186371412047),(1737,33249260510085932839911446),(1738,633896029395852148003835232401),(1739,4501514520123564343376),(1740,604185468453016533304650145969),(1741,9445818463007429894320),(1742,32644723813297375276466196),(1743,1031425481885761669),(1744,1603340847884836900),(1745,4612122917624860639254),(1746,5192876272810820787438569567510676),(1747,75566940623003906559590578),(1748,4612194980714980483113),(1749,25692699239116721896177684),(1750,1585329197751713809),(1751,9076870068535266394319),(1752,1071984270166999255),(1753,1153060607592603709),(1754,70126147096801536703266948),(1755,1153060608667254977),(1756,77380587633871627314798765),(1757,42540427933790804630471768255534235668),(1758,36875853429412795251048468),(1759,9187347846801680384148),(1760,11806208975237504303121),(1761,15772475569),(1762,1080994217999245484),(1763,76473561187228334476247204),(1764,75264524646616316440600673),(1765,604186074354943536045479108789),(1766,74357719601440899483353238),(1767,12987016787982039588881),(1768,175926223011865),(1769,140754468692149),(1770,9003056070092773687460),(1771,9445872510601273245907),(1772,1135039063399170237),(1773,9335097462319832506541),(1774,13577312605486631624745),(1775,37782916774054983438344217),(1776,15680241429891399680048),(1777,4058720597062372016160),(1778,7674768869354546274440),(1779,9445854497302006735029),(1780,140754200436917),(1781,8560118009301034106919),(1782,139104932995253),(1783,1107983376008601623),(1784,8560329682881567031432),(1785,11363649242107862130708),(1786,9335174032860353724600),(1787,8117526774614708363397),(1788,7859141737249454194841),(1789,609136625549232319688946794646),(1790,9335174032860353716408),(1791,1031425481885646996),(1792,1098981675319500948),(1793,125906229469332),(1794,9224227824150620029075),(1795,8560118005452542083205),(1796,11806479192865823432736),(1797,981901280825409620),(1798,131957436039345),(1799,1540278906014343187),(1800,12618036870511105581135),(1801,1040435979876712614),(1802,4612172460519766794272),(1803,887308094182588581),(1804,1153058410181042345),(1805,127008962560169),(1806,4612181467719021535264),(1807,1139543212715376833),(1808,1116976830227726468),(1809,15385147560759206117436),(1810,981897982155882520),(1811,6789122479188201341073),(1812,1468229559052197894),(1813,1932095923027615766),(1814,562997787881906198),(1815,227055460048958),(1816,7121298999747529801873),(1817,10330361346455935025169),(1818,9002961468658854166676),(1819,9335097462319832539309),(1820,131957435982001),(1821,1855542426883342372),(1822,14093875484396838723671),(1823,12544348973408069525524),(1824,1031445275242807444),(1825,70124486732196270763475077),(1826,70124818809616195329859720),(1827,34896786059861623617969037133244302518922451664900),(1828,6789163015433339715732),(1829,1540284404713799702),(1830,12617996332616565071891),(1831,8560118005452407775367),(1832,9003002017000365547668),(1833,3791296842547965798877896812522907600360095748),(1834,15385147574503101579341),(1835,1103508913641431190),(1836,37782510954693660796125206),(1837,1657386790648406055),(1838,126041880375618785197236244),(1839,61147003104704680988997221355635703874),(1840,36876406926330942429200416),(1841,484580867991042345405566264820243863289892),(1842,210014103625815),(1843,1720563081526566937),(1844,11806353092076257017881),(1845,1715907196317302832),(1846,1022438075987951764),(1847,1585320401457225760),(1848,8560118009301033877639),(1849,8560118009301034016903),(1850,8412580093755452072068),(1851,9482747966750479745108),(1852,131956831281231),(1853,139104932995241),(1854,136349710721158),(1855,1108016365720871081),(1856,8276094660117651752209828521984032),(1857,12876304794493026664514),(1858,2515281262251981731508037960171586),(1859,8412679160296561352741),(1860,262463237744553761983627837444),(1861,1540282755446358023),(1862,42041724001879494541936253008205717640),(1863,344406301565089253857095330189712253272214),(1864,626473528607488220476518711446),(1865,8117549280517546090629),(1866,8892402627796626940069),(1867,4169428086951623770150),(1868,51177326524513335223053969876603445254),(1869,32038674249289998237229062),(1870,29319845718424221030547476),(1871,29319808824936074953621524),(1872,1720435537305329726),(1873,1008926177124515936),(1874,1139532215585275928),(1875,9445602264933595480209),(1876,8560118009301034123397),(1877,1071983716921057446),(1878,1067474069577007252),(1879,3468379745756368805908),(1880,3468379745758583398420),(1881,1098981675319500964),(1882,1540282755446358041),(1883,188022327492633),(1884,1121527164602957921),(1885,16712032487),(1886,16712032352),(1887,16712032340),(1888,74357424264358696855126184),(1889,130857387729065),(1890,1261021641035620360),(1891,9076870068535266394247),(1892,609140252474220080170679025798),(1893,262474119257666047147430658054),(1894,604186074354943536044875022504),(1895,1153060609539793084),(1896,7748182557097684346054754070642732),(1899,1720443784716410942),(1900,1860055373164896318),(1901,129208187396309),(1902,9003096605238199337156),(1903,16712032342),(1904,9003069581441411481768),(1905,15385134050510213890067),(1906,210014909087841),(1907,227056533823513),(1908,1950072384023330824),(1909,6789122479188201242757),(1911,2292182188181463694130599703142406),(1912,37783101291044113534869552),(1913,1107989974287294630),(1914,1603336999258267693),(1915,75264303204612190454063270),(1916,1711436585126027349),(1917,15089914069593136472110),(1918,16712032280),(1919,508963389251788848),(1920,1108020211259736230),(1921,2150190453584401461496005454520324),(1922,4612122914324849532953),(1923,75264303195557154456510489),(1924,9445818464107210014865),(1925,1540282755446382617),(1926,1112492474403037348),(1927,7674566190327676338309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8439f80491341 0xb0c1948df51392 0x8bc0fe86cb0452 0x3c241db894d138a) (w 0x17ec1028c4b118e 0x8a416182c10bf2 0x81611781fd076e 0xb3c35884eb0975)) (q (w 0x12f410289350d72 0x4c2fe84430bfe 0x8bc0fe86cb03ca 0x3afc4e28dc30946) (w 0x17e45fd41fd938a 0x189c62842058bfa 0x33c58a42c39702 0x13dc4d0898302ea))) (q (q (w 0x19ec4e08c3b09fa 0xede2fc85fb03fa 0xedc3598da91391 0x17ec0fe867b1382) (w 0x24d4191894d0bf2 0x246c19488c70ec6 0x1ad477043b7864e 0x1d8c19383b7135a)) (q (w 0x128e29e8718876f 0x328476b8261153d 0xd941ae85b10916 0x356c5758a130952) (w 0x2d545cd857f0c6a 0x240c3b689b7179a 0x180c4b385fd0bde 0x19ec4e086b5135a)))) (q (q (q (w 0x17ec37485f903fa 0x231c06786b31392 0x260c3b189350a06 0xedc36586e50d6e) (w 0x29445b443b79d7a 0x30fc16e8889135a 0x26dc31a85f9094e 0x27042fe85fb1206)) (q (w 0x1d0c4d085210e82 0x189e1db87371392 0x264c31384fb1305 0x277a313c8c709de) (w 0x14842538e1d1992 0x294459a84f71306 0x153c61f88891116 0x26dc31a87371392))) (q (q (w 0x17ec3a189a11206 0xedc3a089c10bfa 0x8ca313cedf0c4e 0x4c1c781e51d2e) (w 0xe340e384bb17d2 0x17fc1678ef70d62 0x27043598443045e 0x268448189b70e66)) (q (w 0x17f42fd83b70e6a 0x20d474c40138d96 0x1e1c3b48a5f0246 0x255c3448849108e) (w 0xf9c5a141e59636 0x2cd428f84c7045f 0x2224445802914a2 0x3a7c4b385ef03ca))))) (q (q (q (q (w 0x3dc07e80f3094e 0x7962a780cf1416 0x284c5f286891635 0x131c40387fd0ed2) (w 0x2ea410283e30332 0x24d406781e5135a 0x13dc4c184a70026 0x26dc2fc84d30a9e)) (q (w 0x27042fe85fb1206 0x140c46381750e66 0x1cd44d08627129a 0x3682009cedf076e) (w 0x1f2c5d389e90c0e 0xb0c06280cb0726 0x68458a8c55076a 0x246c4d68c050532))) (q (q (w 0xc741938edb126a 0x18d44b385ef0a9e 0x17f42fd8903136e 0x231c0ba87331382) (w 0x2684313894d0a06 0x79600983b70e6a 0xbac48d82050141 0x231c39a89a10666)) (q (w 0x264c25886b10a06 0x1b4c2fe85ff03ca 0x79635983b70026 0x189c4a68c050091) (w 0x1cd44d081e5126a 0x1a2460341e5876e 0x8162b98a41105e 0x34ac643860517ad)))) (q (q (q (w 0x1ebc28b82050a92 0xd7c0e587210f5a 0xb0c0d0835706b2 0x33c14c89ad162a) (w 0xc9c49a891b1dc2 0x4c0f28983063a 0x18d428188c702ea 0x26844e08903136e)) (q (w 0x17fc35987350e66 0x17f42fc85ef0bf6 0x189c4a683b712ce 0x7961b080488027) (w 0x3b22102cca31da1 0x8141c782cf11f6 0x284c58c8cd506ae 0x208c3e989fb16ce))) (q (q (w 0x12142bc882f104a 0x1d2c4db8d210cfa 0x15ac48181750a42 0x259c2fe85f90bf6) (w 0x189c4a683b703fa 0x27243748503118e 0x3af427b89830026 0x13f420c8b16840b)) (q (w 0x17ec10289ad1752 0xedc0fe85fd0bf2 0x3c1a102c0130c4e 0x272428188c709ee) (w 0x24d4313894d0026 0x2a02102c6cb040a 0xba44db81991bd6 0x246c441876912d6)))))) (q (q (q (q (q (w 0x180c3d586e90e02 0x33c4d0873f1382 0x26b44c183611e0a 0x1ae435a86b7126a) (w 0x25341db81fd040a 0x231c00989c90c4e 0x81618e81fd8a06 0x272410281e51269)) (q (w 0x8ce3138013129a 0x26b410283271dc1 0x1eac193891a871b 0x2534102893506c2) (w 0x4c4e481fd0c4e 0x8cc4d0873f1382 0x7f436c838d076e 0x7f66128013876e))) (q (q (w 0x16c42f681e91235 0x222c4f488431b42 0x18d458d8d5d1112 0x1ba42a781fd0c06) (w 0x272476f857f0026 0x81675d89b7176e 0x210c6d081e90b61 0x20dc6a541e993d2)) (q (w 0x21dc43e887f15d6 0x17b448d42338afe 0x8161028ebc871b 0xede2ab81691cc1) (w 0x814221c5e11359 0xcfc54f42058026 0x15261cc872e8963 0xed21c6c38d0025)))) (q (q (q (w 0x3bf40ba85ef94c2 0x1c641ab85170a9e 0x17e42ff86b31d9e 0x8144a6838d0532) (w 0x27222fdc99303fa 0x7f414c85fb1de2 0x26dc1c68205129a 0x4c2f089ad0baa)) (q (w 0x3cc4ab45fb9326 0x1a1c5758a131aca 0x18d42b98a411046 0xd5c51d45fd8a9e) (w 0x5bc2fe85170e42 0x264c2fd86d50e96 0xa6432a85f90bfe 0x8144a6856b071a))) (q (q (w 0x26b42ea89b703fa 0x17ee27580130bc2 0x2a7a2fece930381 0x32a2313c6070c0a) (w 0x23e454e893506ae 0x128a369c9c90dd2 0x128e4d085f90bfe 0x4c36d86df0bf6)) (q (w 0x7f414c82290da6 0xe340f38205129a 0x59c00985e1135a 0x2c6a114c205129a) (w 0x1404463438d9672 0x8a62fd89a10452 0x8a22fcc1a105c1 0x33c5b645fb864e))))) (q (q (q (q (w 0xc7449a8b15112a 0x16c4330804f0c0a 0x26dc2bf8635183a 0x1f3c575885f0baa) (w 0x5d41da87c90f96 0x1b847678357118e 0x246c14c80130452 0x7f4102894d0bf6)) (q (w 0x8a437086dd0946 0x110e00984430026 0x26b46d4831d1269 0x272400982290b92) (w 0x25342fd891b0886 0xeb2251c1fd040a 0xe642ffced715ae 0x26dc18e89351876))) (q (q (w 0x17ec48d82990946 0x8144a684431392 0x8a436e86e103fa 0x271411483290026) (w 0x16618b80588027 0xb820fecc130e4d 0x18fc39342058592 0x32c1f442298aa6)) (q (w 0x128e3ac884a8887 0x17ee0ce828d03f5 0x1b4e0d183e70b21 0x33da36ac3571ba1) (w 0x32f45e846d98d9a 0x1b7631d86648db7 0x152c36d46e188ce 0x1db650782e48db7)))) (q (q (q (w 0x15cc2bb851b190d 0x3dc07e875c9093 0x23e60348ba0918f 0x246e376835d0e01) (w 0x121c54f4935953e 0x255e3748b1a929b 0x399a4b3cc870aed 0x5d4704496b8c6a)) (q (w 0x1ed440d852c9307 0x1eb24c9c44d1037 0x281a4d0c3970726 0x129c72a49ad9846) (w 0x1cf429e8db6936f 0x271634285b09383 0xda24e4c6351636 0x3baa530c7590f86))) (q (q (w 0x99c2d84a8180f2 0x5dc6e04a9d84c2 0x2ce635d859e962f 0x2d9e03280fd023d) (w 0x13625b4c75b1341 0x2db6463875d07fe 0x2ede39c83891861 0x2f361f28cf10985)) (q (w 0x17dc10f82cd10cd 0x2d0c1fe8cdc843f 0x13542378a6897af 0x2f5c5e84bfb8abe) (w 0x129c0048ba1043e 0x14b210fcaeb13f2 0x9ec5f74bd7885a 0x301e3078700980b))))))) (q (q (q (q (q (q (w 0x350a612c3e50985 0x13c0fb4c3b918e 0x31560e385c09897 0x354a664c6e70e4d) (w 0x1bb43804cd58e72 0x337611f81fa8ddb 0xda2678c0251ae1 0x69c1744cf78592)) (q (w 0xea45794d4b86be 0x17ee2fd89a09aa7 0x30ca6adc363180d 0x35b619680e306f6) (w 0x399420185ab10cd 0x100e509842d0a1a 0x370630b85dd0d05 0x370e071831b15a1))) (q (q (w 0x37ae1fe81cb153d 0x298a6b6c17b1ad9 0x350a62bc9c918ae 0x78c2e04e098eba) (w 0x1b9c683830e9cab 0x64c11a4e678d3a 0xc3c188839f0742 0x9c0fd4e938026)) (q (w 0x11bc32f4e998042 0xa0c5e44ebb88ca 0x66c1af82e89d7b 0x32e63788cb89d7f) (w 0x1cac23786ef0861 0x9043094ec98e5e 0x184e0d087b905d2 0x3b3e378833f0e55)))) (q (q (q (w 0x2f22768c4650aed 0x1852769c291050a 0x14745e8461588a2 0xa3c75e4ed58a4a) (w 0x185c2ee85a0851f 0x96403681f69d7b 0x22dc5d08bc9051e 0x8161ae820484b3)) (q (w 0x7ca147c42717ad 0x96645b8ba704b2 0x1314263844d1ae1 0x3b5e19682f297af) (w 0x40426c80471895 0x3b6e22786669897 0x1b84284876f1035 0x321c76d84308dc3))) (q (q (w 0x3b6e16d88668edf 0x3b7e0ca81930619 0x14b667485090a59 0x1672770c1051061) (w 0x171c2ce4eed8d4a 0x3bde31181bc9de3 0x8d2778c5831de1 0x4c43d42358026)) (q (w 0x2ec60098bb090f7 0xe121bbc01306ed 0x4c5a343858026 0xdb6009836c968f) (w 0x1d421b7c01306dd 0x4c60f47518026 0x30a60098c28983f 0x30b255dc0131575))))) (q (q (q (q (w 0x4c6354c2d8026 0x46009801098d7 0x2d4217ec01305f9 0x4c55b4b518026) (w 0x320e0098c82956f 0x6a00bc013002d 0x4c50e401b8026 0x31f60098c7c943b)) (q (w 0x358215ac0130569 0x4c5b94d618026 0x36960098da496e7 0x36526ccc0131b31) (w 0x4c5424d958026 0x349e0098d26950b 0x2e12694c0131a51 0x4c7474b858026))) (q (q (w 0x4e0098e909d1f 0x7ca4fbc6c313ed 0x1d146144e9184fe 0x22dc08080d29dfb) (w 0x3c1e14c866681a7 0x20c2661c7591985 0x6c40c4f098036 0xe7c5424f118022)) (q (w 0x2e3a789c3d10796 0x3c4c1b88c6b150a 0x2a0e3498a8286e3 0x1362383c3610e0d) (w 0x1a241704b8f808e 0x3c56040842498d7 0x3c226eac5cd1ba9 0x1eb2784c011002e)))) (q (q (q (w 0x24b278bc35906be 0x1c0a78cc8bf019e 0xb1c3f44c6b98d6 0x6540c882f89e37) (w 0x3c7e2bf85909e3b 0x3c8649780cf1181 0x125624a840513cd 0xc422cac6030b29)) (q (w 0x2ab24f3c19313e2 0xac411a4105820a 0x6cc75949f1854a 0x6ac7494aad8d86) (w 0xdc2759c2f31506 0x241a791c31f0302 0x114c2124f259b86 0x36c075886c9e4f))) (q (q (w 0x3cae37585109e53 0x3cb624f85eb0d01 0x832797c02b17ad 0x5c7884f3180a2) (w 0x3cce1cf82349e23 0x313279ac3e70b0d 0x1ab449f4f37859e 0x10c279cc5d9189a)) (q (w 0x152c73788c708ca 0x153c08880cd0aee 0x2b444a94f3b87aa 0x3cfe07d88b29e7b) (w 0xc327a0c1d91c25 0x71c4e44f438d5a 0xdf44308aa89e8b 0x1cf479148618d7e)))))) (q (q (q (q (q (w 0x3c8e4f882149553 0x1ca2799c3a11e65 0x15fc5e64f478c7a 0x206a7a4c9e914a2) (w 0x3d2e1fe8b1b0dde 0x1b3c70d8bef1cfd 0x105c16a8f229cff 0x17ac0ec8f39189a)) (q (w 0x3d3604481c49e47 0xeb27a7c74516e5 0x18f43304f518392 0x65462688f29ea7) (w 0x185c35d8eec91e7 0x23327aacd5f0bbe 0x1e545e84f5781f6 0x124c3294f59839e))) (q (q (w 0xac2c48d709eb7 0x162626382e5089a 0x3c4c60f82a106dd 0x24027aec17b1e27) (w 0x3d7e0c888d516b2 0x10927b0cbef0b7d 0x160401e4f6387c6 0x3d9e5ea86649ecb)) (q (w 0x9c4f48f1f1375 0x34c4448f3707ce 0x31743cf80f301f6 0x1ba470189b1094e) (w 0x9e0618ad1139e 0x2094057835b1689 0x34c46b289fd0c82 0x148437484a71c3a)))) (q (q (q (w 0x273a069c2ff07fe 0x3cc486896518ba 0x233457a89a692cb 0x1644260850309fa) (w 0x277439589b30d0a 0xe140e9830d071e 0x1b2c7018f5f15a2 0x66416786b905ee)) (q (w 0x208c44780c316b2 0x202c4fc8b7713d2 0x1ae463080f313be 0xe9406180270d96) (w 0x129c62f40278ac2 0x3c7e07e875a968b 0x3da601384fd1271 0x5d47b5c5031165))) (q (q (w 0x34e492893101a6 0x34c2eb81d91bf5 0x129c17f83fb18be 0x32e467a40d38d96) (w 0x152c643878d0732 0x22cc06381750aee 0x1e44411888f0a06 0x277c40989f916ee)) (q (w 0x39ec49b892501e6 0x9e45f74c5f9276 0x3134755830b19eb 0x13526fdc1d91e72) (w 0x2ddc52f89df1e76 0x211c62b4eab894e 0x37ec4988eab111e 0x24dc62f8a871166))))) (q (q (q (q (w 0x24b4069893b1cf6 0x9c49c85611ed2 0x8d4702810c804f 0xe3c18681d303ae) (w 0x277c5bb888f13ba 0x6ac74980f3121a 0xbcc54189db0d2a 0xb3c269837b1c02)) (q (w 0x2544069cbbd139e 0x1caa62fc5610186 0x277c1c78b77111e 0x74c37480f3061a) (w 0xdec1c2895318c2 0x381616782f715a2 0xb3c5f18e9318c1 0x1b2c35c8e049e73))) (q (q (w 0x30c7af856118be 0x6043a18f1298bf 0x3da61208cc29e77 0x1c0c37f833f04ce) (w 0x1ba429089dd14d2 0x17b454988da9edb 0x3db47b7c93b0e6e 0x24b47558881111e)) (q (w 0x158428188b31e76 0x3d7c62f89391246 0x3a72013c0270186 0x392429081630732) (w 0x129c4b284ff134a 0x31724b2cad1139e 0x3dc64658c5f81f6 0x129c56889cf12ca)))) (q (q (q (w 0x143c4c94965804e 0x574263872f08ea 0x1e44528888f02c2 0x2ddc62e839902ce) (w 0x28f44ef88131016 0x264e4b884a701e6 0x21144478c571395 0x273c4078b77176e)) (q (w 0x1a7407d8c5f13be 0x3cdc18889bb0d26 0x129c2b585611326 0x25cc28281d7059e) (w 0x38c06d80eb1196 0x9c26984bd12ca 0x11d4342895e92cb 0x40c62e8ee092bf))) (q (q (w 0xe140d8827101e6 0x370c1988f5f16b2 0x1ae436582cf01c6 0x5d42908e9c8663) (w 0x1cbc287895e9327 0x5740b0879f1972 0x1e444f4888f0762 0x204c4058b770fa6)) (q (w 0x30ac51e89df02ce 0x38b446689b312ea 0x95c0e9830d071e 0xbdc0cc8357070a) (w 0x3d7c7018ad116b2 0x1ae436582cf09a6 0x4324afc4a70662 0x74c186826d1e62)))))))) (q (q (q (q (q (q (q (w 0x2ede36582cf070a 0x264c701c4fd10dd 0x3b7c1c78905002a 0xe241788bb7115e) (w 0x3ac06d86cb09a6 0x18f431d8e629dbf 0x32e439786850dde 0x2ddc4f4888f0f3e)) (q (w 0x158446489df1016 0x22dc46688c11cf6 0x338c04e80949dc3 0x1134218881b0eea) (w 0x143c134847507a6 0x5740b084c70e5e 0x1e44528888f0236 0x204c4058b770f0e))) (q (q (w 0x15840b38a3d13be 0xe3c7708095894e 0x2d14086803f11f6 0x3b7c4f98aad0332) (w 0x134c079895f01b6 0x129c4b28331004e 0x25a41f08bc4813b 0x3ce406d80eb0746)) (q (w 0x9c4188819303ae 0xe94167809d17d2 0x2764b286b90d96 0x57606d82f1176d) (w 0x34e480856101a5 0x1a4c50f8d870619 0xe747774331859e 0x26ec53189c91b42)))) (q (q (q (w 0x6640d58f331c26 0x2c3c4e5833105ea 0x27a4422888f1972 0x277c405880f16ee) (w 0xfc0eb80510ac2 0x3cc06980db12e6 0x276c48082cf03ce 0x34e1bd8aad1362)) (q (w 0x3cca198c2cf1d65 0xc2c78684758356 0x36c4b981d70622 0xdec4ed80d30662) (w 0x34e167890112a2 0x1b2c7af85611c09 0x2a244a443318d72 0x17b43198763159a))) (q (q (w 0x277c5bb888f0e5e 0x75c02d838f0ac2 0x143e079882d11f6 0x143c79988fb0219) (w 0x5744f981ab09a6 0x3ac06d80e309a6 0x143e69e88d882bb 0x75c4f984751059)) (q (w 0x2fa41388311070a 0x36c075850f02ba 0x34c36586b90662 0x28f204ec09d059e) (w 0x24b42a780d38a42 0x277c19d883482bb 0x153c0ba889704e3 0x13f4754892d0546))))) (q (q (q (q (w 0x252198c9390bda 0x256079803f0732 0xec2198c331126d 0x24bc0b78ef5052a) (w 0x1434761881b153e 0x258c31d863d0d0a 0x1cac65c844d0c66 0x27a444784c70e5e)) (q (w 0x202c5bb87d314a2 0x158451e89df1026 0x39ec49b8925094e 0x2d1419dc9391276) (w 0x3cc04e8027071e 0x17a41528ea88763 0x381a198c9390662 0xcc411a81ad0bda))) (q (q (w 0x140c459809510e2 0xc3416b82d5168a 0x1b2c46a80270762 0x256079809d1272) (w 0x2ddc422888f1391 0x24b42a789df101e 0x236c73d8735126e 0x17b45a28a931276)) (q (w 0x764498893901e6 0x25604e8095038e 0xcec49c84fd02b9 0xc2c1c7809d004e) (w 0x3c8c5f7415d812a 0x175c2d3893f04f2 0x1b2c18886ad0616 0x129c62f8f6a8663)))) (q (q (q (w 0x225a19dc09d1272 0x15dc41a84851e2a 0x13540ba83e307f6 0x2cd452f88b3098e) (w 0x223c2f6850314a2 0x153c53188891116 0x140479f43b1894e 0x39ec49b83b1125a)) (q (w 0xcec49d4475871e 0xcc4498815d08ea 0x27449c88d5004e 0x3daa0aec0950616) (w 0xe3c27e892d1326 0x1b2c34d8a93061e 0x8dc54f44759272 0xe5c1c9851f170a))) (q (q (w 0xec46b28e9f071e 0x22cc49681750a9e 0x236c54383fd0e6a 0x249425385ed0b6a) (w 0x258c49b893111aa 0x11d419d893b1cf6 0x24e40138095038e 0x11d604e815d03b2)) (q (w 0x2684286c01f0eb5 0x2e1416b823710e2 0x3f41d8838f061e 0x13f4459892d01ee) (w 0x39ec49b84750a06 0x2494013833b1276 0x25449c86cb11aa 0x5740ec893103ae)))))) (q (q (q (q (q (w 0x22047b64095813a 0x13143fe8adf1426 0x1cdc476415d8a42 0x24b40ae8f6e8677) (w 0x23542538f3b0ac2 0x27449c80951246 0x175c6be4027804e 0x2760d78bf0812b)) (q (w 0x57619383191271 0x19242df4027804e 0x15440b78d648763 0x143e1f2881a88eb) (w 0x22a22dacf491049 0x5a46b2477582e6 0x257e31a8c22912f 0x2f7c6208bf10469))) (q (q (w 0x84c10b826b0712 0x25a65e3859092cb 0x25960d98ae712c9 0x204a4c9c3e512d1) (w 0x6ac11a49db9dd2 0x287e17b82f305a2 0xff40ab4a89870a 0x3022573c54d090e)) (q (w 0x11446ce4b0f8a42 0x36c4374b4587ca 0x2b2656484c2970b 0x398a44bc551112d) (w 0x12344544bb78d0a 0x21144478a1a978b 0x18fc26a880f16ee 0x3c4a50dc3fd0abe)))) (q (q (q (w 0x75c4b94bc78302 0x308e0d98f0c97bf 0x6a444d83971ea1 0x201c3b482e91a96) (w 0x131c63887cb1112 0x361e1448f529a7b 0x33c2698c2b1d61 0x140446680271857)) (q (w 0x38160ec83309b3b 0x131c5658edb0ff9 0x3ace61588cc9c0f 0x3b6e2af83fd1b25) (w 0xfd410b86730b41 0x3b7e2ef807d036a 0x273c25384ff1ee1 0x6d41fa85a09dc3))) (q (q (w 0x129c62f4ee98bca 0xfd47b28ee89ddf 0x317c51c4ee9836a 0x3b846ce856b094e) (w 0x1a4c34f85a29b3b 0x36741d287489dc3 0x2c645b889de9e1b 0x28da5b8c5210aae)) (q (w 0x9a78ac02703ca 0x3bbc45f4f3183ca 0x36767988f151b3a 0x3c3278acc0107b9) (w 0x36740138eb30a06 0x3ace1b783c69b3b 0x2a7a786c5cd1be1 0x32e41ce8f318c76))))) (q (q (q (q (w 0x223c3aa8c6f0e4e 0x2ddc292851d13f6 0x15844ef8a3d1016 0x2a7a79fc6e9019e) (w 0x3cfa7a8c5250a3a 0x1d144e58f3f81f6 0x9c4b889511196 0x1cfc79f894e9ea7)) (q (w 0x9c6ce8743127a 0x36747a98743116a 0x1d0479f89a29ea7 0x26944ae8945117e) (w 0x36740138a371ea6 0x3d4c51189ce9ea7 0xd5c6424f539b3a 0xcd4642c70313ba))) (q (q (w 0x2ddc06789fb111e 0x28f415d81631016 0x153c3a38d6513be 0x15ac0f384a70dd2) (w 0x3d7e4e7852112a2 0x76448685d91d51 0x3cc7af4f65863e 0x3d7e7a98d9d004e)) (q (w 0x2b7c50988811909 0x392406184c50ffa 0xaec0bd86e9094e 0x14842b587470a9e) (w 0x79c19a88cb139e 0x3d7c6ce89511ea6 0xd5c0b188e8990b 0xaec3818d31071e)))) (q (q (q (w 0x1d1c374854f13ba 0x1ff450989510ad6 0x2b7c4408a51104a 0x273c29080cf098a) (w 0x36740138c85094e 0x128c3084c859ea6 0x184628188b48947 0x33c7afc0fb1479)) (q (w 0x3214013854f0c22 0x3d4c6ce89530a42 0x3db628188c89b3b 0x195c37f4f6f8e82) (w 0x27ec44786e9187e 0x277c72c880b16ee 0x396629080f30aae 0x38143748b1b1185))) (q (q (w 0x2ddc4478503115e 0x3dc619b854f13be 0x2d527b9c63b087d 0x129c3748c3f0cae) (w 0x284c41285710a42 0x3dd626287fd14a2 0x394a7bbc5031909 0x26dc26280c901a2)) (q (w 0xb74444804d14a2 0x18d458d838d07fa 0x22bc70286e91186 0x39647b8854f1eee) (w 0xcdc01384a71ede 0x148445b8c851b3a 0x129c7ba49b79ea6 0x3ddc4664e598a42))))))) (q (q (q (q (q (q (w 0x140c46649b7936e 0x39662a78e589edf 0x1314528882515e9 0x3dc606784a70a42) (w 0x2ac2c28f4d042d 0x22ac5ab82b902fa 0x1840128485090e 0x5a408d8577106a)) (q (w 0x208c26385ed1772 0x147c28c878714a2 0x28f4409880b13f2 0x129c26980f313be) (w 0x33c087833705b2 0x3dc42a789cd12ea 0x32146ce8741136e 0x315a7a6cf53004e))) (q (q (w 0x203c5bb8845111e 0x38144de8f0b1eeb 0x273448283371e9a 0x1d044db8f710a9e) (w 0x9c7a98c851b3a 0x2a141de88f0936f 0x321651a88ca91e3 0x9c4e7895103ca)) (q (w 0x367477789ce9b3b 0x24047ae4d9d92a2 0xe940f38f0b866a 0x294c2b84f4d9196) (w 0x3d346ce4a53898a 0x18cc33f4f4d936e 0x153c61f86ff0ae2 0x209456f88810dd2)))) (q (q (q (w 0x13143fe8a1314a2 0x269429084a7019e 0xe3c18f83ce8cff 0x277c5bb888f0e62) (w 0x1ba40c080fb0ac2 0xaec79686330576 0x26dc15d89cf0cfe 0x19fe0138f4d1b3a)) (q (w 0x26dc480831f178d 0x39644d247319b3a 0x33c33f89cb0e62 0x19fe4e780271e9a) (w 0x59c08e473189fa 0x178c35a88da978f 0x9c0f28a389b3b 0x15c2796c67f0c22))) (q (q (w 0x153c61f8b551756 0x3d3629084a70dd2 0x1ba47a68705129d 0x284c6ce89470bda) (w 0x220452888250ffa 0x251429084c515be 0x3cb40678eef094e 0x1cc433f89b7004e)) (q (w 0x3d3635a86e49e5b 0x19fa7a9c54f1479 0x3cb47aec8cd0a06 0x3de62a88eb09eef) (w 0x9c4a98c2b1eed 0x148416e4c2b9e5a 0x240c796c63305bb 0x140c46180950d2e))))) (q (q (q (q (w 0xb727bbc3370bda 0x108458642dd8c6a 0x3cb4586c6811762 0x28e42f685850576) (w 0x19fc4db8c2b066e 0x3cb416e88c89e5b 0x26dc51c8f770a06 0x83a16ec67f1856)) (q (w 0x852796c1910326 0x3dde0ec893f082e 0x17a415d80950d2e 0x353408d4095866e) (w 0x1840e380fb18a2 0x30b410b820f02c6 0x1a0c3188251049e 0x161432984330926))) (q (q (w 0x18cc15d8f2d019e 0x236c34d8c4f133a 0x17a458680950d96 0xcdc27e85850576) (w 0xb7433f8c2b136e 0x257479f4095804e 0x19fc04a84fd1346 0xb747b8802705ba)) (q (w 0x140c4604095804e 0x266c4778f3a85bb 0x30ac04a83371b3a 0xb72477c9b70cfe) (w 0x25433f89b71b3a 0x2547b888ee812b 0x23be7ae8095804e 0x314442380fb1c55)))) (q (q (q (w 0x18c4127820f038e 0x26f421984930d06 0x3ddc3198c4f0ca6 0x2c362c282bb161a) (w 0x5f445580fb04e1 0x27347898c2d82c6 0x236c34b869b161a 0x17b42a789050d96)) (q (w 0x5a45054b0d866e 0x367458689b29a9b 0x26dc4778731134e 0x25433fc67f1856) (w 0xffc1fe8586812b 0x39fc13c830a8b0f 0x33ba398c1d91d86 0x584397846b04d2))) (q (q (w 0x204c5bb8791111e 0x338c23a89df0892 0x5bc651854f094e 0x39d4727446b8732) (w 0x2a0406b8973020a 0x280c1fc48ef9c92 0x19dc4f88425026a 0x2404727821712e6)) (q (w 0x264a33bc5eb0106 0x71c6338c130a3e 0x6640e28ba30616 0x304a4c9c57f0b0a) (w 0xfec6338a570a3e 0x264c1098677038e 0x20c4b884a7097a 0x328c2f5854f0b0a)))))) (q (q (q (q (q (w 0x16d42b946778afe 0x7c3ae8d430862 0x26ec50d81290cee 0x153c48084a71e46) (w 0xd5c1cc816f1946 0x23bc07f810106b2 0x1241af846b01e6 0x26943a685eb12e2)) (q (w 0xb642c284ff074a 0x9847ac45b5804e 0x272476d8e6507fe 0x18d47a48c1d14c6) (w 0x202c0f384a70afe 0x2ddc447880f108a 0x23c47b2467793be 0x19dc4dd86cf03b2))) (q (q (w 0x153c480897101e6 0x264e04a873b1396 0x2b2c26283e71c11 0x834444819914a2) (w 0x75c1c783bd14c6 0x3a2c4e880ff020a 0x15fc7ba867712e6 0x39244dd80c301ae)) (q (w 0x5ec4c98dfb1502 0x153c0418971094e 0x1cec4e584ff134a 0x16d604a85b512a2) (w 0x24324c9c48d0cc9 0x26ea4dbc74d1dbe 0x6d478682131e8a 0x26dc39d89cb121a)))) (q (q (q (w 0x203c5bb8845111e 0x179404180f313be 0x26de27f89a50a9e 0x14dc26185671ec5) (w 0x1a9404e49f18a2e 0x27635d87211d1e 0xfec4128a5113e1 0x27428b857302b6)) (q (w 0x129c0b7804906ae 0x153c2f280831202 0x131a04ec9a50c2e 0x29441728bd70056) (w 0x2743a649f1957a 0x2764d884ff12a2 0x280e08283bd1ce5 0x5ec7248a811c41))) (q (q (w 0x17944db809d1406 0x25401385b51362 0x5dc14e83b2813b 0x27604e88ca8b6b) (w 0x27604e83251195 0x2944263850f0989 0x26de1f28f348a1f 0x298c21881891111)) (q (w 0x8d20c4c57f1436 0xed2501c2af0546 0x3a7c4b34a1b82ee 0x129c1af83a90f5e) (w 0x1cf42a789a4961b 0x381c69e4c2b92a2 0x26dc671c68d0d12 0x18146c34d3d8596))))) (q (q (q (q (w 0x1d745d084311792 0xd7c1ac87690c5a 0x26dc2638dab100e 0x202c5c7811e936f) (w 0x30ea5c7c0fd0efe 0x129c26384c507ce 0x381e14486669b57 0x34f4287885b136d)) (q (w 0x16244d087ec8a1f 0xf9c3ad84c51a96 0x100c26a4589898e 0x1f942c487b713f2) (w 0x131c26283e7118e 0x3f407b80cf094e 0x2da439544038dde 0x1da45098d4b0c5a))) (q (q (w 0x33c20188070ffa 0x100e37780fd01ee 0x2b6457d8171091d 0x1eb44d082890c7a) (w 0x9c0678eb08b13 0x2544d2873d12a2 0x15ca3f2c09d0ac2 0x1da4412862d1876)) (q (w 0x33c6d5880714a2 0xa1c56c47ed82ea 0x38267688c0a936f 0x2740678f790fc9) (w 0x381c3d64e21804e 0x131c3ad83590b16 0x352c31682e317ca 0x20a43b48a5110be)))) (q (q (q (w 0x121c2bb882f104a 0x5d406784a70fda 0x1ea23f6c0fd01ee 0x162c3e1865f0c76) (w 0x2f94767823f06d2 0x23a22c5c0cf05c6 0xae42c58af3071e 0x58c0b9856f1152)) (q (w 0x217c44784c71416 0x203c5bb876914a2 0x147c28c88131016 0x33c4b88a3d13be) (w 0x158404e87e50706 0x272c37d84a7004e 0x25471089510e76 0x282a2c5c09d01f6))) (q (q (w 0x2d5a474c0cf02ea 0x46c2bb8025090e 0x208c26381691c0f 0x202c4fc878714a2) (w 0x277c28f85191026 0x254439d8a3d1396 0x129c067897111d2 0x134c2b5850491d3)) (q (w 0x388625e8505821e 0x38ae07e80f719e1 0x1f942c580fb11d1 0x254013809d0ac2) (w 0x162e27f88ca813b 0x11ae024835f08d5 0x272a3f2c02712e2 0xae415d88a91b5a))))))))) (q (q (q (q (q (q (q (q (w 0x277c4fc88231622 0x79c3f28951066a 0x1584465809d012a 0x1e3c0af43359472) (w 0x1d3c3c7c1330f92 0x2e843d687890126 0xd7c1ac8ca30eb6 0x22a402483990202)) (q (w 0x3244b8816302f2 0x3d24444409381a2 0x6262538a630312 0x30c04983251c91) (w 0x23ba3c4c02701e6 0xe942c282d90bd6 0x361c0e747e5804e 0x350c38f87990c02))) (q (q (w 0x294442f84c50a2e 0x9dc444888d06ee 0x274402f8a631d2e 0x75c7ba8415071e) (w 0x79c25388ef020a 0x2744808971012a 0x76c4dd803f074a 0x392406b897300e6)) (q (w 0x161401382d91502 0x319a02fc7e51396 0x26ec0e3857f1826 0x1a4c34d8e570622) (w 0x88c1d1410592e2 0x1aa437a8013061e 0x147c082871d0d3a 0xd7c1ac8c8b0a2e)))) (q (q (q (w 0x3a7c024839906ae 0x1e24192805f02c6 0x240404a8027094e 0x4e1d280f3013a) (w 0x161c31b8a4d13a1 0x129c28f85191a86 0x416785895080bf 0x158451c83350026)) (q (w 0x4e465809d03ce 0x32120edc39914c5 0x95c3d742778a9e 0x188c53a8235190e) (w 0x1c7c37386f51396 0x24044b8871d152e 0x24c72443358d76 0x359474e80f30186))) (q (q (w 0xd7c1ac83350a2e 0x1241cc8ca306ae 0x25401384a702de 0x321400989b1013a) (w 0x4e465832504ee 0x2bb42b8848b1aed 0x232c00981048127 0x3ac2009c09d03ce)) (q (w 0x9de06781058ac2 0x1c9a19ac0270026 0x34f431d8487148a 0x129c74f87ed0d12) (w 0x5d42a78a0b01fa 0x3cbc17443a3819e 0x105655e8a5118e2 0x1c623c4c3b50f96))))) (q (q (q (q (w 0x1aec31083ef1dda 0x1f9628b8d448f33 0xcd44a889011551 0x8fc53047ed812a) (w 0x2692474c33f047f 0x3ccc1e447ed8fda 0xc7c15d861f11df 0x145c4e5871f148b)) (q (w 0x5f44548a3d04e2 0xc7c1b881630706 0x33c07d854f1202 0x4c19a89510fda) (w 0x4e04a8027013a 0x140c78c8105117d 0x1bec511802705b2 0x27600980950e6a))) (q (q (w 0x5dc41a42718a9e 0x22dc235809c86e3 0x4c39b8611004e 0xa2464b47ed812a) (w 0xd643ad87ad0c7a 0x288e024810106be 0x3db2526c3271c09 0x25400987331446)) (q (w 0x34406488b7013a 0x1cdc30887ed004e 0x361a511c0950026 0x1d743d783e718ca) (w 0x131c2bb8c87090e 0x35dc3fe882310b2 0x322c1af83590a3e 0xe6408080ff1d3e)))) (q (q (q (w 0x9c253816f0092 0x9c404e80950df6 0xa747b3837094eb 0x29d47b64a81891a) (w 0x22dc04a80130e66 0x1cdc30887ed1446 0x9dc3f6c0950026 0x315c4a44a23804e)) (q (w 0x284c4ef80f3149a 0xc9c46c89f915d6 0x29d44118bea94eb 0x4c39b8733129e) (w 0x288c138809d0fda 0x2ee40e24beb812a 0x37c410a82af18cf 0x10944a480391bf6))) (q (q (w 0x226403085850cee 0x15bc246811b1c0e 0xb642698beb090a 0xc9c2f6893d021e) (w 0x131c1f188230efa 0x1ff426285190a3e 0x288c399894f14ea 0x4c04a873704e2)) (q (w 0x9c25387ed019e 0xe63f680fb013a 0x4c04ec6b311d9 0x3b2204ac0950072) (w 0x3ec5e340298052 0x197c5ea857684e3 0xe601c809c8cef 0x240a04ec6011bc1)))))) (q (q (q (q (q (w 0x9b455b47ed8ee2 0x2ddc26a48998796 0x288e53684c491db 0x29b646185d51af9) (w 0x130438f860115a9 0x3b3c1b44a758a2e 0x1acc1918a6c86d3 0x2f1e377858694db)) (q (w 0x364c4058f490fd2 0x2f562bf84a713be 0x54c1f28bc71481 0xc6a1818912d2) (w 0x3dd45938e1107fe 0x22dc2538bd501e6 0x15fc2a780c901a2 0x181c12c41898c6a))) (q (q (w 0xffc3d289e91b42 0x2c6c1c688911112 0x6840c486890592 0x153c2f38a551192) (w 0x62606480d1094e 0x14f444cc899183d 0xe0c0c48f190302 0xc8c37288af05b2)) (q (w 0x62653686cb0d66 0x135c4b4c0f318ad 0x2f1e4fc8aeb1426 0x1a2416585870719) (w 0x36841c18ae897ab 0x1ff441984c50a2e 0x295446481a1178e 0x1b94253854f0bce)))) (q (q (q (w 0x29b436586b30646 0x62645881891472 0x62252ac04d1ee5 0x399a0c4c0390a06) (w 0x1bc46f54a6d8d52 0x6260c4861097d7 0x1c6c2f085e718f1 0x36fc54186a91bce)) (q (w 0xcbc1be886105e6 0x2a1a430c6b31166 0x39942c34c57977a 0x315c4304c79964e) (w 0x1f92430c1890186 0x153c17e8c7502c6 0x129c3728a390bc2 0xdf419788af0d66))) (q (q (w 0xf423f2c8b30d96 0x4a41be83cb1b32 0xce43598c57150e 0x62401c88610fca) (w 0x1cdc30841298c22 0x5cc3dd41298252 0xce607d8d4c8313 0x332438e47bb819e)) (q (w 0x28f45bb8517111e 0x153c3dd47e593be 0x2fb262bc12910c3 0x2fb639b85d50d66) (w 0x332655e89e90c25 0x1a0a6a6c1731c65 0xc4c6a64d878942 0xce241ac173106a))))) (q (q (q (q (w 0x161c60e4d998a9e 0x31c44788471cca 0x31d26f3c54f1d56 0x34d45de82fd0282) (w 0xc8c39b86b306fa 0x3f47ba8b4285fb 0x14641c187e501e6 0x2f343698de7098a)) (q (w 0x15fc5e387fd1066 0x24944b1892f126e 0x178417e8931120e 0x315c19186e50bce) (w 0x1acc253854f17da 0x258e39b81290072 0x277a5f6c68d1595 0xd5c17449db93b6))) (q (q (w 0x22843b48b511bcf 0x282c035881302c6 0x23ac06789db13be 0x266c0d080fb0ac2) (w 0xc8c37284fd0bc2 0x244a702c7370d66 0x38167028e0789fa 0x1b9449685e105f9)) (q (w 0x13f439b86b30646 0x4a401c89631c0a 0x20e43dc42fd8d96 0x258e40388030ed2) (w 0x1da44f486010f71 0x145c409880b0e3e 0x38162538a3d09ae 0xdda724c9630989)))) (q (q (q (w 0x1ee2727c8b904ae 0x27a444784c71c8e 0x1a4032876914a2 0x276c409880b16ee) (w 0x395e06784a709ae 0xd5c409876905d1 0x399e0d08e0513be 0x181c62882c9174d)) (q (w 0x1ff44b18aeb10ce 0x36cc3dc4e738afe 0x13f44a24e7585d2 0x315e17e8c571d1f) (w 0x3ac62538517112d 0x1c7c37a824f0bf9 0x374c1c48ab317b2 0x17f606185851d62))) (q (q (w 0x17f44a385e10ec5 0x315c49180390252 0xc7417b403985fa 0x1acc4a28b010d52) (w 0x315c49183890186 0x252201cc03905fa 0x18cc31a86a51d72 0xe2428b87e51566)) (q (w 0x253c359854f147a 0x248c01c8e8f1bda 0x4a407d82fd18ae 0x1942438cea8073) (w 0x35942bb8cb70a96 0x1e1c06684a70242 0x277c4fc88231026 0xc7479e45fd8a9e))))))) (q (q (q (q (q (q (w 0x4a46cc86fb0186 0x288417e8c571246 0x223c67640398072 0xe42a789df16ee) (w 0x140c07d88c48253 0x267a094c1290072 0xe601c812909fa 0x22c2094c6471599)) (q (w 0x92c0de42fd8a06 0x248e6f689228fcb 0xad4510c6470d01 0x1bcc37a88df0ace) (w 0x191c33c4b019202 0x1c4c5ecc8df0ace 0x235c31647138a6e 0xc8446548d781a2))) (q (q (w 0x36e2675c03918af 0x167c1f78e171602 0x160c35d86170b3a 0x1c440a74b018b96) (w 0x1c462d1859d0066 0x35da6dccebb1d95 0x208c28b8a51184a 0x328c2bb871f104a)) (q (w 0x5b424682370492 0x272c454838f1e66 0x2c446b08b510796 0x153c48084a702f6) (w 0x232c45b8383184b 0x27026e9cceb0072 0xf2c1e88f330492 0x26941c181851202)))) (q (q (q (w 0x33ac01c8dd31196 0xf2c6ed8f329383 0xe0c480817b1622 0x172c2c18ceb1196) (w 0xe44dd89c11362 0x25cc03d8eea9383 0xc2c18781e305ae 0x18f454f4b118d9e)) (q (w 0x2bb439783e5090e 0x223c26185711972 0x27e45bb8a511046 0x2fb446b4dd39016) (w 0x2eda46bc0d107ce 0x1cbc395863d0c76 0x6fc01e4bb79972 0xf8c45482b3010e))) (q (q (w 0xb646b284c302da 0x277c4058a51094e 0x21c6d688a8807b 0x208c01e8517029e) (w 0x277c03d80e113f2 0xf1c58880f3121a 0x109c2168028807b 0xa60688003087e)) (q (w 0x284c41c8aed176d 0xa203dc7fd1006 0x13147458b270192 0x952014c4a71ba6) (w 0x389c04480e10386 0x2bec300829b1152 0x3cc31d84871d76 0x3a2c59384d71d96))))) (q (q (q (q (w 0x21645db888b166a 0x147c28c8d771066 0x3ccc11b807b0052 0x129c01e838f077a) (w 0xb644d289bb1202 0x4c48f81a10b0a 0xfd407087108053 0x2094049403d8d76)) (q (w 0x1ff452880939426 0x4ea0dfc4a70986 0x53c0a586f301ae 0xf8c0df85170e42) (w 0x188c5f8859d049a 0xe3c799839f046e 0x172c01e890d1622 0xa44d886bb0b06))) (q (q (w 0x232c45b817b0706 0x30ac67589bb1202 0x1cf44d2873b1396 0x2952014c0391382) (w 0x2c9c26b8665015e 0x27e442f84c507ce 0x208c4148a5118ee 0x35e2538571104a)) (q (w 0x35a09dc5171ad9 0x9fc64c80d7891a 0x35e14d80d68297 0x30c0cc807b0989) (w 0xf1c1c78bbd19ca 0x161409d837d094e 0x22a40c18013134a 0x2f0409d814b01ae)))) (q (q (q (w 0x2694009891f0b0a 0x7842e0407b86fa 0xb444b982350816 0x5ec551803d0d46) (w 0x160c2e58e3713ee 0x24e41be807b1362 0x232c45b80291542 0x30ac67589bb1202)) (q (w 0x270439e873b1396 0x3bdc2d140298072 0x358203dc6bb0b3a 0x269419081851202) (w 0x6ec2d140d79196 0x124c341413b87ea 0x1bcc15a83ef1a52 0x371a0a5c59f0b3a))) (q (q (w 0x1a940a541838d76 0x185c35d8c3914e2 0xfd40da8dd48297 0x70e4128570837f) (w 0xa601c89c30051 0x22dc06b89c31849 0x35e4d88c571196 0x35a0f0c9010296)) (q (w 0x22a206bc1e10bba 0x2d4442c827f1326 0x129c0bd8bc707a2 0x272c51a86351202) (w 0x232c62b856101ae 0x37aa06bc0390052 0x223c6288e651972 0x364c4078b77108a)))))) (q (q (q (q (q (w 0x14420f0c57f13be 0x22242b986ef02a2 0x31e4708805f0862 0x40407f8f750eba) (w 0x163c30381e101e6 0x15fc0d086d3179a 0x4c48f86351362 0x20cc41187fd1386)) (q (w 0x17e25389cb178e 0x71c1c7869f1e85 0x24344e48a63007a 0x2ddc7ba8845111e) (w 0x30c5f9403d901e 0x80c2428131084a 0xc2c13f8b210cca 0x1a9403d4131878e))) (q (q (w 0x131c28b83e30e42 0x1aec06180e1098a 0x4c47138f330c46 0x2c9c26b83fb01e6) (w 0x269448085a9007a 0x270c00986350e7a 0x272c5e388590ffa 0x1dba01ec4a70e76)) (q (w 0x9fc51e84c30006 0x53c1e38edb0a2e 0x21c0e6838f0d0a 0x298c732872701c2) (w 0x2114447890d1392 0x277c4078b771eea 0x270c009891f0c6a 0x2f1c3fe885902f6)))) (q (q (q (w 0x71c0fa40e1894e 0x4c61e3830b04fe 0x5461de8d751e65 0x147c678819f0262) (w 0x107c26284c717ae 0x40407f8e270186 0x1fc01e80e101e6 0x17c2c28dad1152)) (q (w 0x2f1c3cd87fd1046 0x22dc25382d902f6 0x1cf44d289011196 0x315c4e18013123e) (w 0x272201ec73b1396 0x24e202fcaeb1426 0x30ac465803d1b86 0xe0c014803901ae))) (q (q (w 0xf6009891e8053 0x35e0c08d991349 0x27a42628c0d0f71 0x63a070cabd14a2) (w 0x33c06b413184de 0x7867b085c081af 0x30220fac0c31779 0x145c7af420381f6)) (q (w 0x1eec49c441f98ea 0x1cf44d28c2b0052 0xce60fa8338885b 0x1bd47998c990799) (w 0x1aec38f871d0c46 0x28f44d8806b0a2e 0x33c4808e0513b6 0x24e406b80fb1272))))) (q (q (q (q (w 0x35e2b080390052 0x52a261c6bb1361 0x58c757414b8bba 0x107c0db8f330796) (w 0x7d467281e71202 0x158418b80390052 0xe44e1803d01ae 0xce401c842d007b)) (q (w 0x1cf44d28c2b0052 0x3702014c039007a 0xe0c014403d893e 0x23fc1658bd68053) (w 0x7d65ed82e881af 0x2d72094c4050251 0x124c510433987de 0xe40148950883f))) (q (q (w 0x8d47528cae8053 0xe645786490c8e 0x107c3d281c71d21 0x163c752883d0252) (w 0x240c352857d0e3a 0x140c300861f0072 0x3a943528dc88073 0x68401c871f0e36)) (q (w 0x287201cc5031166 0x1bcc38588df080a 0x15f43b5442d9202 0x107c2de81c704fe) (w 0x237c3238129080a 0x1804216871d0a6e 0x14dc5ec441f957e 0x1b3c55f841f0e3e)))) (q (q (q (w 0x28e401c89390342 0x107e34e842c8073 0x192432384450469 0x1a9437986f51206) (w 0x3592216c61d0c3e 0x10b438e851701f6 0x10b60148175094e 0x1b9c48186331481)) (q (w 0x1c7c38d85170d4a 0xa42a78175085a 0x10b478c8104885b 0x1446014810f09fa) (w 0x2afc38f841f0e39 0x153c0ba8d450a2e 0x1a8e0678029094e 0x107e30e841f1861))) (q (q (w 0x19e429d85331625 0x269424f841f0e3e 0xe428889390d46 0x107e30f82348073) (w 0x1a9437a8d150e3e 0x10b44cd45118e3a 0x26c428184fd1182 0x36aa01cc5d10072)) (q (w 0x2c9c67688ff1da2 0x27e45098adf14be 0xba450587b70f7e 0x153c25381a1019e) (w 0x14ce0828028885b 0x2b3413f84130d01 0x1f4432481df076a 0x5d41ab8eab06ee)))))))) (q (q (q (q (q (q (w 0x24cc29980290a9e 0xa40ba842d11aa 0x19241bb453b86ae 0x2e5431446a391d6) (w 0x48c03588a10942 0x2af43e587bf0f0a 0xaac31446d385d2 0x5c445084a106ee)) (q (w 0x1a8c47583570da6 0x14ec4968f190342 0x14ee27e85030052 0xaac3e98a1b1125) (w 0x2c9c314881304fe 0x77c56683fb0826 0x28e445783770c92 0xa425385030a76))) (q (q (w 0x10b2209c3570ba2 0x1e14138442d82ea 0x14ee06782e90f7e 0xa2314c1a10052) (w 0x1b4e1ab86a38092 0x24e431480491909 0x104e1ab80290826 0x140c79081051181)) (q (w 0xa401c84131362 0x19a43248d268073 0x10ec04380988827 0x237c0f184050906) (w 0xd3409a8139062a 0x1b3c480823505aa 0x7c09b89728133 0x2b343ad88df0816)))) (q (q (q (w 0x95c0ef87ad0252 0x1c24338861d0132 0x26639989711386 0x1c8469386a51a29) (w 0x2640a744838d9e 0x120c09780998292 0x40407f85170826 0xd7c1ac8e9d01e6)) (q (w 0xe64024816f08d6 0x270c269812b0aca 0x3884465890112e2 0x1ccc0148739134a) (w 0x1f241fd8b2a8257 0x22a401a8b17084a 0x2640a68179025a 0xd3418881e31cfa))) (q (q (w 0x159436789a505aa 0x1ccc1cc873909a6 0x373204cc67110f6 0x26411a412d8d9e) (w 0x104c241812d03be 0x3cc08080ff0a2e 0x11ac1af83591d3a 0x4ac1cc804902de)) (q (w 0x24044b889c3094e 0x1ce44d28e211196 0x1e3a04cc7330052 0x1e2c64b8b3d04d2) (w 0x1d6c0048d130f5a 0xd7c1ac8ca30202 0xe64024816f08d6 0x4ae06480d10a9e))))) (q (q (q (q (w 0x26944b889c30132 0x26639980290e72 0x2cf426383e719c1 0x22243e9879114a2) (w 0x1c84373879f1122 0xd6408080ff0a2e 0x5bc2358ca31d3a 0x270c25383990092)) (q (w 0x8dc014854f12e2 0x25c44e1812b0c3e 0x1ce44d280990052 0x24e439985d11362) (w 0x12204cc0390e66 0x269404c80ff86ae 0xe439987391272 0x4e428a40398052))) (q (q (w 0x36ba04cc6990d2a 0x159404c412f8c8e 0x237c38f861f046a 0x134c2b58abf0e26) (w 0x345409786b31202 0x232a134c6930d2e 0x2a8401484ff04ee 0x1acc13489a50d66)) (q (w 0x9ac33d42698ba2 0xddc32483b10827 0x1a4c2e882690e2a 0x9a635989010d2e) (w 0x22a403f81791bc9 0x18cc3368c97052e 0x1fc0bc8b5e8907 0x16fc33e80570582)))) (q (q (q (w 0x2642b388df0906 0x4bc48083a5046a 0x32ca02bc6930d2e 0x4dc454844102f2) (w 0x120c64b88df052e 0x2404319866b0cda 0x1da44478b028133 0xfec26a881316ee)) (q (w 0xc540f180990b7a 0x11ac07980571746 0x34542b283990256 0x1a541d284a709a6) (w 0x6844b889c30d36 0x153c3498697025e 0x26c44d28e211196 0x9a439c870f0e1a))) (q (q (w 0x174401c86b31542 0x13f44ce40398052 0x33c0ba8d4480af 0x2b7c09584c48133) (w 0x153c04c88b71076 0xadc4494137894e 0x192c520823502ee 0x1a0c37386f50c66)) (q (w 0x163c300871b0cf2 0x15fc0d08493026e 0x230446288af1d4a 0x129c28b80991186) (w 0xa42a787330d66 0x5e613b8028826f 0x1dac59385ad0e4d 0x20cc13f89f91426)))))) (w 0x124c325858f0d02 0x22bc712857f046a 0x129c0d081791186 0x1798a9e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(3,1153058410180968632),(4,1805979735667294212),(8,119860593524869),(9,1116985623434682453),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,761166616981053492),(20,139094060081216),(22,70124486754712069675851909),(24,73753035317191151377784965),(26,108313439240333),(28,5132046386646686779333900090646569),(30,9445872508951536083120),(36,53330676514869),(43,136904633532512),(44,74357424277872794473447592),(47,1860048775423967270),(54,19948161548430509430849540),(55,19948751844240868136501252),(61,626467786025566774630070681732),(66,1711436584052031539),(71,15385147558008749203476),(73,4639117166542018619849775450111034540006293548),(74,92915846799445),(76,240188780772708477731258933273),(77,10330415389651463372805),(78,15680799877894595280944),(79,1873533183275270176),(80,8412530502476195242009),(84,7674638250120938897544),(89,12544200348019135275027),(105,37782510954693660795650068),(107,6896266878942124191754822730432516),(112,69291202203601757821288934124799991828),(115,1031423832416788613),(127,103910358917173),(130,391859901187694612),(140,10330793692020162609172),(148,1085495069048955046),(149,2150175604651971249095767331512341),(150,8781695141205238923414),(151,9076883579334148505807),(152,1044962122512343215),(155,189339823400082419268469598217380060626645954704351273),(157,9003056068993060610181),(159,9261364524271848161428),(165,77380587593330981445533858),(168,636364051456608911067129716872),(171,29319919505397767626555414),(172,84122639433780),(173,3579082729299630407712),(174,12416524340),(188,862822383615745513525302888946353600485732602168432176914983723376681),(193,9335137996365948010660),(196,10330613552982870114321),(197,12839492372788973043793),(198,945892588104166460805685567520),(199,1071984270167023791),(222,810742502202318980),(223,1099005318040723589),(224,1026915284316102788),(225,1873550777609060432),(226,1026919682631049348),(228,210014908588079),(231,1324083581899038726),(232,1324114368627269638),(234,9076883578782177681577),(237,1720437186975481921),(240,74357793388417197140197542),(242,68725986828341),(244,8539926918379562255679575762018345),(250,1265544484197007380),(252,136353871487108),(254,7748182557097831983063236356816940),(257,27808503967456346931142676),(258,1387177408666705956),(259,1153060608130326709),(260,73751411787513494880026761),(261,72544293960510362747142292),(271,37726159635387299315964970111592729404921029378052),(272,1769972931565568044),(276,1720442134777831503),(279,255924466300163609241788862052647153520837195420868614),(281,115154353777909426801123369),(282,102266259734690),(287,37480611406061045989883941),(300,402911936794567094396327479338964495679492),(303,886461785994385625646570528800),(312,1261055728781828116),(313,125355601207437),(315,391859901187923993),(327,1567320846489067599),(329,152464114477142015958780054190553332850734),(346,1085473625552068770),(353,33249260523574189116170278),(358,1801471740275482642),(366,136904499298328),(377,846777897163456660),(382,136900472274968),(383,4612122915425703477313),(386,963862685744357416),(389,104465954029718),(393,2892057),(408,75264155495527971248423062),(410,9150346227176918655041),(412,9335151507164830122189),(413,1139547611298537641),(416,15034212557),(417,16644759636),(420,9298023808193998979227),(424,9076897086833086128283),(425,37782695435645196773670965),(435,1117010913477271645),(436,115464074673949705756975148),(437,37480611392548597437677612),(438,869298644079460514),(439,106115557081250),(440,12987016787982039916561),(443,139100905914530),(450,103915996954786),(454,36876406926329292692013126),(456,14094897806459651350560),(465,18777495625973131378719994504240603161),(469,160950945671151468505186172948),(472,74357830281905344559308966),(475,4501514517374382506009),(492,218259904036963),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(500,1459212463857246212),(501,1459221259950268420),(508,1026937276964839556),(512,1468220762757849094),(513,1182076985218633950814585025006037300599267351),(521,77380144857966264442020007),(522,69288037731723697135210547218877661190),(527,9335137999111840972962),(534,2048763556633712892469682668642329),(536,15053020595190753755202),(538,923326993851793540),(540,419245490346004150271289601012829079904276),(541,932334193106534532),(543,30830486412040401280090116),(544,986377388634980484),(545,97926090784100854744162325),(546,119860593524899),(554,1153060606586691772),(556,923346238124064922),(566,108211847827261846859669536),(570,3579082729299630366742),(571,1126004373065261210),(586,8523328114940160647304),(593,277331515939669825596911108140),(600,2150158270771006118244577354039340),(605,981902380739747986),(609,139104865919076),(642,1117009262330699801),(646,1824030971037630470),(647,760202354591784956098117784225106885692974515652588093446),(648,42540427923887284501318277863484915874),(660,262472305979671137239970709570),(662,881518489092744675091643342884),(665,1139458540185002004),(669,26297272815877679858614297),(676,210014103650369),(677,1585320401255964704),(682,1585320400517718048),(685,1540281106178916377),(686,1153058410180944056),(691,136355616866513),(692,76473745654667421699965096),(704,138554573168781),(707,2150190460839210870385628521054212),(708,4505207888381823229477933825966911830408658969),(709,16644841496),(714,13134644792563807584292),(717,9445872510600803426485),(720,1062977070777794724),(723,1071984270166614182),(730,11806425167262682431505),(731,1711436585126035516),(732,1445708812874547232),(733,131404995559591),(737,1071984270166909094),(759,29319919527907518755242016),(762,195720251220004),(764,11363649245956354228265),(765,1000345016164403387604566089736),(766,1382800027552985452269648450711185615348744213),(767,37783101291024319976538160),(776,136902083084312),(777,60487095108641117244522027164792856596),(778,13429788191944442880044),(787,2292182188181463838263381710028846),(789,188572754255920),(790,11363649242107861958661),(791,1135039063399170220),(792,1135037413527748780),(796,18777597050402363529304283675741339692),(802,15053047628335000698926),(807,131957436235982),(808,131957436039342),(809,131407076245678),(827,34156213174251582665654304),(831,9297920189663474802773),(840,1927607717301207090),(849,9334489398295348609077),(873,9334903734958759256117),(874,175934544551961),(876,130857387729111),(877,479164097754709432659233210419005488365593),(878,1657386790648668208),(880,7464233777429623036575461338005552),(881,20771337592410081520240230993746149422),(886,1711436585125773371),(892,138555311210682),(898,14020088513050473963612),(899,14020088505352482988085),(911,1153060608667254972),(913,1540284404713701401),(918,30528992813375150933442568),(920,8855477612800938156182),(935,175926222905361),(936,9334881263145949913236),(937,1769950938648330244),(938,14020088513050473570349),(939,4501514521223411515440),(940,1751958533056086060),(941,1823994134176776196),(942,1842008532686258180),(943,7748447747163028619411),(944,4501514520122959978537),(945,140754200363189),(946,9003056068993060806820),(947,1932097572630618144),(948,3547445),(949,32644723813277031559643172),(950,846844077627690162641904517140),(952,210022760923230),(953,15975263196342934249477),(954,1116971878934913049),(955,19647258394216945212899348),(956,136353803935839),(960,3137893),(962,3514649),(963,3547417),(964,1115152969557210032933933118475665126310690822),(966,3350811),(968,3547423),(970,3252519),(972,9445872504003733717197),(975,210014908899393),(976,3481897),(978,3547433),(979,32038858743756181790359570),(980,14352044320389790793794),(981,4612194980714644938793),(982,1819512527466643500),(983,1842030525603495980),(985,14499618272979467206722),(986,14794766178158820032578),(988,107605761626495690282967060),(992,14056905428455328612372),(994,3350845),(995,96716463884617087231197205),(1001,3547457),(1002,4612235516961863745596),(1004,3252549),(1005,3318085),(1008,3252551),(1009,3318087),(1010,851279296895164548),(1011,14942340130748496445506),(1012,1878068121400131634),(1013,4612235513113841639501),(1014,945861454206631246657212915806),(1015,3219805),(1016,3318097),(1017,7748182559818357853107012967604268),(1020,3318109),(1023,1878051627853299732),(1024,16020111946448387969286152),(1026,2793769),(1028,2810153),(1030,1020100375804530819952653279273),(1032,34155954856778657585217574),(1034,80273342496875),(1036,756685010740740136),(1037,307041169819187842248950251586),(1038,1026900988382969956),(1040,954843394345042004),(1043,846825343151766330858523050071),(1045,29319845718413225780183072),(1046,864771401797632064),(1048,1134987379439861884),(1050,34155733495824480477544465),(1051,3449189),(1052,3481957),(1055,1121524414547886164),(1057,3449191),(1058,3481959),(1060,8276094665860639745236720700375072),(1062,33853944789819434383802372),(1064,1121513967375269952),(1065,2271904730338006202848682145497134),(1066,1080944183911415920),(1067,12064648055249806393410),(1070,34156213174254881468710950),(1071,3481969),(1072,436896998315434009),(1073,1661881595122647120),(1075,1860053722890649650),(1076,963850593599782998),(1077,1035908187637710950),(1078,684627416702812184),(1079,1008886589873487968),(1080,810728206269186100),(1081,136901815607429),(1082,9445872477612233072813),(1084,1715933587817988144),(1085,1040435979876663446),(1090,3137845),(1091,864775251229179968),(1098,15385039458423552778281),(1099,3579082729299630039062),(1100,5192923329947298464132501670740128),(1101,51177427936563469212387987540404125700),(1106,6937173413731375992848760355668055),(1110,7748727293939270622022410609287190),(1115,548888),(1116,51177427936563469212387987541813526534),(1123,15089828501747556081668),(1127,1080994217999302833),(1129,11806353092076122800153),(1131,30528771529030001079123973),(1133,1153058410180968617),(1135,136354073264332),(1136,4612122914324513988628),(1138,77380144848956866029813934),(1140,37480611406062145702838309),(1142,1932095923027591238),(1143,77378373745326615896096930),(1144,636375536251863733093839192226),(1145,828755251108692070),(1146,1616859344019447902),(1148,119988322751631005075972102),(1149,136901949825159),(1151,186922681524277),(1153,9187550532977523703905),(1158,136349710737540),(1165,1711436585125765173),(1169,9335174030108284944436),(1171,1044962122311188646),(1178,517249969098023311461261407400700556984364),(1183,1044962122311188649),(1190,18777495616067495222851165422361100332),(1195,1720443784716410974),(1197,633901773896676373164203933900),(1199,1612356294147891270),(1201,12581165902558564524052),(1202,76473118411300978417803400),(1203,8276094662233603991441755060322336),(1204,115465624470678322979520535),(1205,14094852765515978039321),(1207,34156139337704901708029969),(1209,136349240836228),(1211,1914089222039158820),(1217,96718677692073663508422681),(1232,1819512527936544812),(1238,115465624150921100168577086),(1243,33248928320056223494045713),(1250,1612356293946564646),(1256,12618036870511105556559),(1257,1139548160517644476),(1258,1139548160517644349),(1259,309514329740841444447195701270),(1260,1107989974287294614),(1261,28412966877232324765974536),(1262,210015110283326),(1263,1540282755446382614),(1264,779213455983067284),(1265,14021056788617746849869),(1266,210013029818430),(1267,9076761955752373149848),(1268,3416421),(1269,34156213174253781957345348),(1270,1265563178176659478),(1271,28412966809682178847457288),(1272,69288037731723697135179020372218626054),(1273,136901815607460),(1274,11363577188362718978073),(1275,1031430429688086681),(1276,3383639),(1277,3416445),(1278,37783433305411993916112928),(1279,37783433354953239219109920),(1280,37783433323428041827393568),(1281,837766848812695697),(1282,15237506057473788264470),(1283,1720442135448969278),(1284,8117549265121833009292),(1285,28412966877236173258014740),(1286,1265563178176757782),(1287,1540282755446104086),(1288,1531274456680013844),(1289,3383679),(1290,3137917),(1291,563000536795193404),(1292,37783433377478385121067088),(1295,604171565474004528048507207828),(1297,27808430166953311500271636),(1298,9335174030110769250488),(1299,12080283700),(1300,136902083248192),(1301,12885590080),(1302,1253460),(1303,136899398893592),(1304,10201235480),(1305,688152),(1307,1253472),(1308,786456),(1309,34155954825241364089143328),(1310,3468402264857574031380),(1311,3121473),(1312,4501501003276764282912),(1313,18611443550928946813736404135912677439),(1314,633901773564603428798832386210),(1315,176479804309566),(1316,3121461),(1317,6896281739058667973788143892611076),(1318,1121523312150986902),(1319,227057339318366),(1320,3416405),(1321,29319919527918515348176916),(1323,29319919527919614859722784),(1324,194071185047614),(1325,3137895),(1326,9076843046387410722982),(1327,3514721),(1328,37480611406061045989883948),(1329,1720437186975481918),(1330,19647332235247982129446932),(1331,1878030185027371028),(1332,210015110414430),(1333,3449173),(1334,1720513058714075230),(1335,14094852763866106617878),(1336,9445872508951535780027),(1337,2810177),(1338,59155838735741774290433435736448770069),(1339,1873533183140954144),(1340,175926222913561),(1341,8560320698775009263749),(1342,562997786539589664),(1343,4501500985682430394400),(1344,4169459609949992132625),(1345,1112492474403037332),(1346,869296994543542434),(1347,12080848948),(1348,73751264213558706180472980),(1349,500954135271504628011421978270503304298528),(1350,210014103650355),(1351,1724940787072729168),(1352,3023207),(1353,136905640345652),(1354,1116976830227316788),(1355,9445872508951536042172),(1356,1153060608666992819),(1357,16980549716),(1358,1612345298024652847),(1359,262470492037476332793191841836),(1360,16980549684),(1361,1098981675520925843),(1362,1107986675349504063),(1363,990898033041555609),(1364,1139534413736255650),(1365,1860038328989564990),(1366,125906699329705),(1367,1107989974287040659),(1368,1391671665264181284),(1369,1153060609606779061),(1370,1540340480276619346),(1371,633901773675207329297907171490),(1372,1585320400987488288),(1373,105015844151461),(1374,3416373),(1375,1153060609002676412),(1376,1535760461839237140),(1377,25692699239112873404039188),(1378,14362550358),(1379,1253462),(1380,32644723813301223768604740),(1381,30528992889958886600376340),(1382,1071984270166769830),(1383,1071984270166769833),(1384,139100570427540),(1385,139102516609205),(1386,13134568224770857803817),(1387,3137857),(1388,4058707070319363227680),(1389,1391648023012311072),(1390,4612194981816908349520),(1391,3514709),(1392,9297843613625530097688),(1393,9445854497302006636713),(1394,72846340790327503502999688),(1395,34155954870289456265691158),(1396,1153060607593250925),(1397,3383655),(1398,210013231210558),(1399,77380587593335931865440464),(1400,116010826121366),(1401,210013029646387),(1402,1585320401323089945),(1403,1531270607113969684),(1404,4612194985664729186352),(1405,4169459608299785142320),(1406,9002857885867424759941),(1407,1040432680804884615),(1408,5192923331156999218157553079189672),(1410,11843233067774922489876),(1411,37783101291024319976439840),(1412,1860038328989499414),(1413,968375086901149846),(1414,2157838287861430990707775815834360728180639118827907825684),(1415,309514329408786528776199782420),(1418,279804976653788186213557207060),(1419,11806353092076256960529),(1420,208915598639164),(1421,1720442135448969310),(1422,210015110225985),(1423,136901613223960),(1425,1531274456545517588),(1426,1044961022799683748),(1427,1540284404713799750),(1428,1711436585461653596),(1430,1387154318989631508),(1431,12987070831177568526401),(1432,1585320401323089985),(1433,1715924790516834369),(1434,3449175),(1435,549486988798468118),(1436,9335115478367811158180),(1437,1468220762757849127),(1438,175928370536496),(1439,210013029818433),(1440,1121498022241894424),(1441,31240779577655527425639675988981227375052806209540),(1442,30528992925989333826641940),(1443,623995533130310267332200071364),(1444,623994324093810174514053849224),(1445,1139542110049312935),(1446,1711436585461653564),(1447,3449129),(1448,77378373745326614956474513),(1449,134153372082197),(1450,37783433354950489835978772),(1451,262473514794756239832709087236),(1452,136901345706132),(1453,1535780805086429254),(1456,193520556703769),(1457,13134545706772720951337),(1458,4501442454832206561312),(1459,10330568516986596392967),(1460,262463238002884740209226858500),(1461,9224471042172615540923),(1462,8296352310013454361379438493581316),(1463,1724931989905834064),(1464,4612122915425703395350),(1465,9445818439364708155552),(1466,29319919527907518889558048),(1467,3514711),(1468,1544788004811014176),(1469,139100570427539),(1470,13134644792563942072388),(1471,4612100396326712680473),(1472,10920927384338698674214),(1473,139100570427525),(1474,8264956578477043122272),(1475,40546159957512829663711936759556907028),(1476,72846082459336082153635976),(1477,37783433354935644281241632),(1478,136903559659604),(1479,15348082927575582801927),(1480,136900472635432),(1481,436896997308571656),(1483,6491004971315210977273829407555616),(1484,3449113),(1485,4612100396326377136148),(1486,9445602264933528436896),(1487,10921269684298993442854),(1488,1787965337157812228),(1489,12886466733),(1490,623997648898050525074290024616),(1491,2150190453584585897409895756611588),(1492,9187541525778134745284),(1493,9445818460800285515857),(1494,1121523316177813670),(1495,3579082729299831734292),(1496,633901471333153050184327233708),(1497,193520556802080),(1498,2398355975300804935697),(1500,117657945956485),(1501,8892402627796626964589),(1502,139101174407316),(1503,14020088513049064480837),(1505,1098981675520925860),(1506,1116971880009179217),(1507,124828379785992976454049874),(1508,1783483730447679532),(1509,1711436585126035539),(1510,107606942186589563183054925),(1511,193520556802073),(1512,14610298737421724516418),(1513,15385147558010427047996),(1514,1260136400556271900494315907447956051419619332),(1515,6896266878942124250284575321800708),(1518,89464680070542517336350758),(1519,1116985627528806532),(1520,126035128889805808591347748),(1521,9002839869819446468756),(1522,11363577184513824161817),(1523,8707709976289488437393),(1524,136901949825174),(1525,167436538885356918839430505925276181274663),(1526,30528513261094473547677716),(1527,131957435981998),(1530,27808430103891370167140360),(1531,1265558230038773780),(1532,1751936540138848260),(1533,14094852772111974023247),(1534,1747442840008957956),(1535,1337586683192983560),(1536,1107994922089595015),(1537,1261055726567235604),(1538,131957435981967),(1539,14020088513049668321325),(1541,1540284404713824326),(1543,69521019982594984262156422),(1544,8117414164280978440340),(1545,33551491928950896100589612),(1546,761196308224704647),(1547,20771479608898340437291402634765606944),(1548,13577366650333441073200),(1549,1607847196761096240),(1550,1612350795918647366),(1551,9445602261634255175840),(1552,1657386792527913008),(1553,9113723000093628866729),(1555,9076870067985174544455),(1556,9445818439364506828960),(1557,9482766000938252165184),(1558,41874596770932528288563307745362223129),(1559,1040435979876712623),(1561,564567155771016743521914978452),(1562,1724930340168572950),(1563,9076843046387409870919),(1564,9445872513900143747260),(1565,17614238568164834107961725334996574212),(1566,1080990368634101844),(1567,1720443784515035223),(1568,1022420481855627428),(1569,1022418282630906004),(1570,633901773785977887723682726069),(1571,1040432680938946695),(1572,9261364533069014925476),(1573,103374078441400680801665031),(1574,1040432680939102358),(1575,1108016912322150575),(1576,1612349146651205670),(1577,1040435979876737174),(1578,9076843046387410583591),(1580,262468981064678267941168398340),(1581,8117414159882596286597),(1582,562997787680579606),(1583,562997787680579609),(1584,74357940782199960178442388),(1585,1116971876787560489),(1586,307042076661112988414421516332),(1587,68916667735239912647229591),(1588,9003096603039176081613),(1589,114859316620739711664037924),(1590,9076870068535266418886),(1591,210015110225982),(1592,15384967400829514850324),(1593,25389877416323669033009156),(1597,1585320401323024416),(1598,7859141737249454276770),(1599,1333157302144147492),(1600,1098984424568430756),(1601,869296994543485073),(1603,123314603042287727034376258),(1604,7822234720708013883476),(1605,29319919527918514005606420),(1606,307041169708493863709275947074),(1607,13577312605488041033805),(1608,279803768539737910165746728992),(1609,11806425149670160670752),(1610,202317723689008),(1611,60479649620016),(1613,4612122919274463871008),(1614,12987070831176964505632),(1615,136348636086288),(1616,1612345298024800335),(1617,436899197338763296),(1618,307042983687519092713074475052),(1619,1261054627055607827),(1620,9187505472788638302376),(1621,277330608654923736974124138512),(1622,1026940575633997924),(1624,16644743254),(1625,936845490254913669),(1626,1107991623957389462),(1627,12987016787981436035104),(1629,25636380731),(1630,119996218156275477900427289),(1631,3137817),(1632,114857251049340192068108348),(1633,32038895677780574549164076),(1634,307042983687456031321362907180),(1635,5111781310923520682971924176175264),(1636,8458666062552179257257493067538452),(1637,1098981675319459988),(1638,12544240884268098854917),(1639,1711436584052031547),(1640,3099395315889445421062),(1641,1098984424568430740),(1642,1139543212245655733),(1643,1711436584052072507),(1644,1612345298024325127),(1645,10330559509787811454981),(1646,10920747237604623458312),(1647,1459212464192790532),(1648,26125523834746536901935366280785028205212256485380),(1649,144296506802132552102375228945347467444230),(1651,1513271053555212304),(1652,1603336998922854436),(1654,25636462686),(1655,63472786966907651102848931733105393708),(1656,30225949706249592599814150),(1657,134702322122836),(1658,131957435982015),(1659,95509714830349899584135212),(1660,1441220604597854240),(1661,108312969494662),(1662,10920927381589449711621),(1663,1391629878721429524),(1664,968380035508904086),(1665,14508622630536774728974344),(1666,9003002017000365523125),(1667,210019539697758),(1668,134153372082324),(1669,2271899778577775274351287710793772),(1670,75264524642103917297320087),(1671,4612122919274463854624),(1672,1589788262325731336),(1673,14905446628855839596585),(1674,9076883579334148505775),(1675,995413179688255574),(1676,981902380337037398),(1677,14295769269),(1678,9445602263833815417007),(1679,563003285909766176),(1680,563000535318749216),(1681,1724914395572043808),(1682,4501428928088392564768),(1683,76473561164703735578198178),(1685,14942340134597927993410),(1686,14610298741271156064322),(1687,1116972981131706408),(1688,12987070831177568526368),(1689,37782510954692559740600340),(1690,1098981675520925859),(1691,9445602263833815416977),(1692,1265564827913945120),(1693,29319919473846178935898120),(1694,1182076984553898246082989165493461736971468806),(1695,1711436585126035547),(1696,1715907196182986784),(1697,123314344747336099095494722),(1698,29319919527918515347783700),(1699,76473782561661418051313829),(1700,1612420065151172646),(1701,11363649248705133256724),(1702,10330613552982870097937),(1703,37783101291041914310328352),(1704,14020088513050138124341),(1705,14093735846417292222497),(1706,860256254814814240),(1707,981902380739747991),(1708,693271812246240726328182636550),(1709,14020088513049668362285),(1710,4612194984565821653040),(1711,9445872513900143747292),(1712,9335137974922450845856),(1713,10920936384940078211079),(1714,29319919527919614859411478),(1715,1540298698834763798),(1716,57729786978337790957453332),(1717,1720437186975506497),(1719,309514329740872988338164072470),(1720,30225949706249592599789572),(1721,604183654732200676539210301572),(1723,562165247648998981496703378317034425663532),(1724,9003002020299101733012),(1725,7859159753297432559764),(1726,9445854496202495418552),(1727,9445854496203099398328),(1728,77380587593332631719485585),(1729,9335174032860353700024),(1730,1121526065091354820),(1731,9445818463007429492881),(1732,1121523316177813639),(1733,1121527164602982497),(1734,12544200348022960726041),(1735,9445854496202428293304),(1736,1720437186371412047),(1738,77378373745327715944513681),(1739,4501514520123564343376),(1740,436896998315204628),(1741,9445818463007429894320),(1742,140754200338601),(1743,1031425481885761669),(1744,1603340847884836900),(1745,4612122917624860639254),(1746,633883637721715640168799756436),(1747,75566940623003906559590578),(1748,4612194980714980483113),(1750,1585329197751713809),(1752,1071984270166999255),(1753,1153060607592603709),(1754,70126147096801536703266948),(1755,1153060608667254977),(1756,61146779985818431575736114653050716166),(1757,42540427933790804630471768255534235668),(1758,36875853429412795251048468),(1759,9187347846801680384148),(1761,16980025497),(1762,1080994217999245484),(1765,604186074354943536045479108789),(1767,12987016787982039588881),(1768,175926223011865),(1771,9445872510601273245907),(1772,1135039063399170237),(1774,13577312605486631624745),(1775,37782916774054983438344217),(1776,15680241429891399680048),(1777,4058720597062372016160),(1778,7674768869354546274440),(1779,1387212592636002324),(1780,140754200436917),(1783,1107983376008601623),(1784,8560329682881567031432),(1785,11363649242107862130708),(1786,9335174032860353724600),(1787,8117526774614708363397),(1788,7859141737249454194841),(1789,1080990916511342742),(1790,9335174032860353716408),(1791,1031425481885646996),(1792,1098981675319500948),(1793,1121476580557750368),(1795,136900472733736),(1796,871613154393576500822507380768),(1797,981901280825409620),(1798,131957436039345),(1799,1540278906014343187),(1800,12618036870511105581135),(1801,1040435979876712614),(1802,4612172460519766794272),(1803,887308094182588581),(1804,1153058410181042345),(1805,127008962560169),(1806,4612181467719021535264),(1807,1139543212715376833),(1809,15385147560759206117436),(1810,981897982155882520),(1811,6789122479188201341073),(1812,1468229559052197894),(1813,247614304797868557028076740617),(1814,562997787881906198),(1815,227055460048958),(1816,7121298999747529801873),(1817,10330361346455935025169),(1818,9002961468658854166676),(1819,9335097462319832539309),(1820,131957435982001),(1821,1855542426883342372),(1822,14093875484396838723671),(1823,12544348973408069525524),(1824,1031445275242807444),(1825,70124486732196270763475077),(1826,70124818809616195329859720),(1827,34896786059861623617969037133244302518922451664900),(1828,267425577257171169379289997332),(1829,1540284404713799702),(1830,12617996332616565071891),(1831,3434659157735337366759192435423953352583708678),(1832,9003002017000365547668),(1833,3791296842547965798877896812522907600360095748),(1834,9076843046387410583687),(1835,153825244167964464614238482690491751276566),(1836,4612194978517433884692),(1837,1657386790648406055),(1838,126041880375618785197236244),(1839,61147003104704680988997221355635703874),(1840,36876406926330942429200416),(1841,484580867991042345405566264820243863289892),(1842,210014103625815),(1843,42540427564839332708063147832373329940),(1844,11806353092076257017881),(1845,1715907196317302832),(1846,1022438075987951764),(1847,1585320401457225760),(1848,8560118009301033877639),(1849,255177639075003496002554748259127502044652448673579012),(1850,59156893428488453847937601113900220436),(1851,9482747966750479745108),(1852,131956831281231),(1853,139104932995241),(1855,1080990919531282601),(1856,8276094660117651752209828521984032),(1857,12876304794493026664514),(1858,2515281262251981731508037960171586),(1859,8412679160296561352741),(1860,262463237744553761983627837444),(1862,42041724001879494541936253008205717640),(1865,9076667380160198443158),(1866,8892402627796626940069),(1867,4169428086951623770150),(1868,1333091880732368901),(1869,32038674249289998237229062),(1871,29319808824936074953621524),(1872,1720435537305329726),(1873,1008926177124515936),(1874,1139532215585275928),(1875,9445602264933595480209),(1876,8560118009301034123397),(1877,1062184593820167800035664404501),(1878,1067474069577007252),(1879,3468379745756368805908),(1881,58337681387912967446872224),(1882,1540282755446358041),(1883,188022327492633),(1886,1139543212245418148),(1887,11363487112520941248532),(1888,74357424264358696855126184),(1889,130857387729065),(1890,1261021641035620360),(1891,9076870068535266394247),(1892,1010274528383776625181474701374),(1893,262474119257666047147430658054),(1894,604186074354943536044875022504),(1895,210013029638203),(1896,12986944728737727963168),(1897,14610330271413866733609),(1898,119688268305299409180672066),(1899,7121289988698641997972),(1900,1860055373164896318),(1901,4058747620859629395990),(1902,9003096605238199337156),(1904,1112516666678870180),(1905,15385134050510213890067),(1906,210014909087841),(1907,227056533823513),(1908,76171182104294251924881541),(1911,562997787881906201),(1912,9003096605238333579460),(1913,1107989974287294630),(1914,1603336999258267693),(1916,1711436585126027349),(1917,15089914069593136472110),(1918,8892344059559182352544),(1919,508963389251788848),(1920,1108020211259736230),(1921,2150190453584401461496005454520324),(1922,4612122914324849532953),(1923,13577312604387119996969),(1924,1135026966690889852),(1927,7674566190327676338309),(1928,981897982156013608),(1929,9445602261633785413792),(1930,74356280539201229489848452),(1931,14905446628856040955950),(1932,8264952076524132671509),(1933,1878099459092267090),(1934,1098979476296196244),(1935,122406949266701350246432772),(1936,8412526029114077519893),(1938,1139503074969550888),(1939,8744801638765108428936),(1940,815235105438089240),(1941,126035128804232467466305562),(1942,1044936280432255139),(1944,2292187139941215088357867306467372),(1945,106115691282594),(1947,1040432681140428950),(1948,9076897063741395484820),(1952,1040435979876712617),(1955,1720442135448633391),(1956,15385048483766427336781),(1957,4259611131750837436435789586578192525781688386),(1958,9445854497302007029944),(1959,8892344059559383679136),(1960,2535563671855448907461402672087084),(1961,3579082729299831341076),(1962,77380587593330983257538729),(1963,1134990677303287831),(1965,1085498917272559790),(1969,1044949476047913029),(1971,1589832798251384880),(1972,32947139582506186584784942),(1973,136901277679640),(1974,136905304703000),(1975,138555176222744),(1979,8560329705972317946025),(1980,3579060210200840708116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e4134c8611181 0x187437386f30dea 0x1c7c38e86010c3e 0x1acc3728329026e) (w 0x184a09bc7330d96 0x1da441c8b6d109e 0x288c40388030596 0x2b2c1f283e7098a)) (q (w 0x33c25381a10afe 0xb2c1648e8882f3 0x95c3b488671d7e 0x163c11a883d1066) (w 0x180430f86e70dea 0x5e428b871f0e3a 0x2b2c4058b8f07ce 0x267c0d0857f01c2))) (q (q (w 0x266c4ce895d11d6 0x1acc32a86fb094e 0x13f406780290e66 0xe42f381371472) (w 0x284c2fd8ec8826f 0x231c089875b0f4a 0x20bc41180c701fa 0x35940ad83e707ca)) (q (w 0x145c56485731a8a 0x129c38d871d0c02 0xb0601481750a9e 0x2476483450599) (w 0x231c7a487e91426 0x208c06380cd01fa 0x35146b2815b104a 0x153c2bf84a70ae6)))) (q (q (q (w 0x130441d858c8013 0x1c7c30081051d56 0xb0437380090a2e 0x13f4496854f02ea) (w 0xa436586e5163e 0x249449987330d66 0x24bc498857f0bce 0x3682004c039026e)) (q (w 0x36ec3de86011072 0x19e209bc1a105d2 0x9d420942c18c96 0xc541c783aa859b) (w 0x14b473380f3022a 0x344c0fd81f3038e 0x2db42fa875b103e 0x2e3c16582c902f2))) (q (q (w 0x36f44fc87a11072 0x1ef455e83d307ce 0x2b2c35486e70f6e 0x6842bf813705d2) (w 0xa41ab86fb094e 0x13f44cd4137819e 0x28e402b8137068b 0x195436986cb0d66)) (q (w 0x15e00487330072 0x208c407884508d9 0x2e8410f8b4317a2 0xf9c5654137894e) (w 0x3dc28f81370346 0x282c74f8d4501fa 0x16ca09bc57f094e 0x344c5d3875b07fe))))) (q (q (q (q (w 0xebc1da8393051a 0x33475587d1108e 0x5d42a78137018e 0x1b9458f84fd125a) (w 0x1ccc35980290d96 0x179c492893306ae 0x2b5c57941378afe 0x24bc09b89308347)) (q (w 0x2601c800900ae 0x3f428f880b045d 0x2640708acb1d3e 0x129c06781751416) (w 0x15e2bf81a10052 0x146441c8ca51b41 0xb2c1728a230f7a 0xf9c1af835904b2))) (q (q (w 0x15fc0d08acb07ca 0x33644e886a3026f 0x399c3ce880b1082 0x15fc37d84a701c2) (w 0x15e2a7802900ae 0x270c32a80290256 0x344c3b5421f92e2 0xd64165875b174e)) (q (w 0x1da41748ebf17ca 0x1c7c3008da1107a 0xf9c37d81790a2e 0x202c625857f1596) (w 0xa4070879d0342 0x270c32a858b094e 0x162a0bcc9a512e2 0x26940bc822f819e)))) (q (q (q (w 0x344c1614179843e 0x3dc6098ba70eb6 0x3a7c1af835901fa 0x153c0ba842d1416) (w 0x68456583e507ce 0x329210fc57f094e 0x27a43dc84c50a32 0x4dc3ce8abd14a2)) (q (w 0x1bec59389d1009a 0x129c0d08acb07ca 0x4de014835f0afe 0x212c66c82cb17f1) (w 0x1da4664884505ca 0x684409880b101e 0x4dc02442598afe 0xf941f386fb04b2))) (q (q (w 0x15fc25381a11596 0x329209bc029043e 0x1ee41ac8c131db6 0x1da44f482e91d7e) (w 0x28f4409880b0a32 0x2b2c1f2813713be 0x68401486fb094e 0x2694095854f0afe)) (q (w 0x270c32a80290e72 0x14cc2c5413792e2 0x4dc0bc86d3134a 0x24e44d880391376) (w 0x1b4c4d2822f0012 0x26c449c813702f2 0x2601c80091376 0x106401cc2430d05)))))) (q (q (q (q (q (w 0x167a09bcecd0b3e 0x1a7c61c8ecd0496 0x1ccc30b86bb0d3a 0x2cc401441798bb6) (w 0x129c2628a51104a 0x2ea210fc5690a2e 0x393a09bc5db026e 0x4dc3528c3906ae)) (q (w 0x13f44ae88eb133e 0x3afc35d87330c2e 0x1da410f8a3916ce 0x129c26288070f0e) (w 0x2401485690a2e 0x30e43258376843f 0x4dc24986a50cf2 0x87c06788af1d4a))) (q (q (w 0x360c2b486170652 0x176c35d873302f2 0x37bc5ba421f8012 0xddc166854f1aca) (w 0x1ab40ba8c3906ae 0x13f409b892d0d4a 0x87c54388d51166 0x176c2b4851702f2)) (q (w 0x1aec01484a70e66 0x167a0bcc0090c2e 0x1a942b38ecd0072 0x1aec38f871b0a6e) (w 0x237a01cc5dd0c2e 0x150c29b85670582 0xddc76686a51abe 0x185c35d80390716)))) (q (q (q (w 0x5e400485dd1202 0x1bcc29b87208073 0x145c0b78d44843f 0x1ff2117c739134a) (w 0x3a542638633149e 0x3b342ce859f07c6 0x8bc39086a50dce 0x185c35d821f0ace)) (q (w 0x153c25380ff0bba 0x24e439c89a50052 0xa44b889c30256 0xe449c8739134a) (w 0xbf2004c00902f2 0x247c483802904ee 0xe4c60940098012 0x8d201cc72b0e4e))) (q (q (w 0x5e635286f51a2a 0x143a117cebf1171 0x7ec45f804501ee 0xa642818bdd0342) (w 0x268c4cd895d133e 0x13642a7855f0ab2 0xa437d84a709aa 0x1ff44fc88070f4a)) (q (w 0xb0604c88c084b3 0x3512166c4a71c91 0x1ff4509854f1aa6 0x31521d5c4a7098a) (w 0xeac4d18bdd0baa 0xb34300871b0d4a 0x1acc0d082e91446 0x201c3b487a50d8e))))) (q (q (q (q (w 0xa41fd84a7098a 0x140c2a782c08827 0x96420982c19336 0x96601484a7098a) (w 0x3c82209c5031c49 0x114036446b8a06 0x5dc3d28bdd03f6 0x22dc26a815b1026)) (q (w 0x1b614c854f0342 0x1345c0880909ad 0xa64036843f009e 0x3c62036c54f116e) (w 0x3db4036846d8a06 0x324209846308d6 0xa425380cf01a2 0x234c46044138b52))) (q (q (w 0x26bc4cd85030532 0x1f4c3b482e90342 0x131412c880706ae 0x96601484a70826) (w 0x1da417483ab1445 0xeae25384c5100e 0x2c6c02f8e6517d5 0x26bc4d486350916)) (q (w 0x33b42b883ab0342 0x284c5d7854f07aa 0x3afc52888250ffa 0x129c26288070ed2) (w 0xb2c73944138052 0x235c51186350d12 0x25744cf899d0342 0x131420989a31336)))) (q (q (q (w 0x140c4614413894e 0x130614c8efe8907 0x28e406784831eda 0x104c28ac0cf0052) (w 0x145c29b854304b2 0x129c16042598012 0xb346d982e88583 0x201c3b482c10342)) (q (w 0xb0601484a7098a 0x312c5938c951b71 0x3843ce880b10b6 0x366445b8f6d0532) (w 0x16a4253851f0a32 0x104e30081a10052 0x71c319838f1149 0x2f7433086e10e56))) (q (q (w 0x1e74405885b1112 0x25744cf829901c2 0x1aa437384131346 0x1c7c38e86010d4a) (w 0xa435986fb094e 0x3b2c2b786dc8827 0x3db40268299162a 0x10b459389df19da)) (q (w 0x16a4253854f0a32 0x399c08a88be8a5b 0x2c5428181fb0dc2 0x14b44d1899f0532) (w 0x2b7c47f84c707ca 0x27e450987a110be 0xba43db87bd0f7e 0x129c0d0841306ae))))))) (q (q (q (q (q (q (w 0x2f5a08ac0290df6 0x22243c38a5119b6 0x1b9c3f644139122 0x140c134452d8d4a) (w 0x2416081151336 0x15c4dc411584b2 0x36e202bc9bf12da 0x312c5938c951636)) (q (w 0x202c42d888911fe 0xa6407089630f3a 0x153c28f851900ae 0x15e0d08029094e) (w 0x384134c85b0cc1 0x268c4ce82990c6a 0x180437382cd00ae 0xa4253871f0e3a))) (q (q (w 0x199473c862680af 0x15bc1c983971e0e 0x3db414c8b15075a 0x153c28c842d19da) (w 0x1ef442f87b71426 0x131447f8abd0f96 0x68417487bf15be 0x1b847a542c1894e)) (q (w 0x267c4ce8299183a 0x131c1f282c11346 0x217c56f88ff098a 0x1ef43df8aeb1426) (w 0x15c1ab82e90f6e 0x1acc37d84a70342 0x1b9c3ab40578052 0xb0638f871d0c02)))) (q (q (q (w 0x66c02687691171 0xeac5d78a3d100e 0xf962a784a7098a 0x26bc4cd84c11351) (w 0xa4004811500ae 0x27e4625405784b2 0x20f441980030f4a 0x18ec0368a751a86)) (q (w 0x129c2a782c10be6 0x33c45b80c901a2 0xe01482990342 0x121c31d88630cc9) (w 0x1b62a7829900da 0x3db423680ff0005 0x1acc01485a908d6 0x96402b8515019e))) (q (q (w 0x180413440038012 0xa02bc71f01c2 0x306c6d0400389fa 0x24641d182fc81c3) (w 0x247401489151216 0x41428088b081ff 0x3fe07f89130052 0xc07f80cf05f9)) (q (w 0x1e042fa40038012 0x18ec76540ff99da 0x217c5938c4b0cca 0x1edc3de89f90f42) (w 0xd7c6bb87c8822b 0x153c0248b3d0732 0xba42b7811484b3 0x4560d08299162a))))) (q (q (q (q (w 0x20e470883931cc5 0x1edc3de89f91aee 0x72c3038bd505ca 0x2b2c16180e107ce) (w 0xa64253857f0c6a 0x146428f854f01fe 0x9620e5c1a10756 0x3fc12cc51f0a32)) (q (w 0x153c25381a10756 0x14cc7b68299116e 0x10b629982dd0052 0x338c3b48a131c8d) (w 0x288c46b88070ffa 0x68425384c5059a 0x1ac0b88d02859b 0x207c14785888a2b))) (q (q (w 0x3f4463875b0ff6 0x2014263456581ee 0x352a2c4c3e719fa 0xb2440985650ed2) (w 0x10fc215840309aa 0xb3440f828f0a1e 0x395c07e80f7118e 0x16244cf895d0df6)) (q (w 0x129c01489a30532 0x29445c78d3c8807 0x157c25384c51446 0x27a4674450f8ab2) (w 0x143c370881b10b6 0xa437d855f0ab2 0x181c4d08afa8a1f 0x2d14070828f091e)))) (q (q (q (w 0xb343ad87fb103e 0x3dc463857f0c6a 0x143c72b840301fa 0x1bec25385150b12) (w 0xa414c899f12ba 0x3c5a147c9a30342 0x140c45f42cd8eb6 0x1cd4216899b051e)) (q (w 0x268a147c0030012 0x1cd401489bf0256 0x312a201c0cf116e 0x3cc2216c79d1016) (w 0x129c12c450f8c7a 0x153c0d080ff0532 0x1b212cc0cf116e 0x34425382591dfe))) (q (q (w 0x11b414c80cf0192 0x11ac39a80290806 0x1b60018009051e 0x247448589190745) (w 0xbf40148913122a 0x24001873500da 0x118c12b8a9e8007 0x31c43e5406d846a)) (q (w 0x9663c483b507a6 0x962147c77f1a99 0x129c3bb80fd01ee 0x14b401c89b884b3) (w 0xd5c1af871d0dce 0x2c9a1d1c96d0d66 0x202c4128cef1da2 0x96420a8281051a)))))) (q (q (q (q (q (w 0x26fc4b684130746 0x26428f85171d3e 0x282c07b80fd094e 0xe8e2a7802902ea) (w 0x1cac73c87e71341 0x104c676852d0e4e 0x23fa201c6e702ea 0x11ae25383d516b6)) (q (w 0xd5c1af84030e39 0x3f407b829904b2 0xe8c74f85170a3e 0x129c0ba80991416) (w 0x11ac014854f0d66 0x188c0368e248747 0x1c7438f86f30dea 0x145c28f85190f32))) (q (q (w 0x24a201c8af118a 0x35143fe8a510752 0xd7c1ac8403098a 0xa42a784a706ae) (w 0xa402488c508d6 0x18d46c588c28127 0x140c04944038c66 0xe8c7b685e10d66)) (q (w 0x3c42049c5e10b0a 0x1bcc37a862300da 0xd7c1ac871d0e3e 0x1b6468891906ae) (w 0xebc2bb83931299 0xa2414a87cb104a 0x1e640368259082a 0x145c28f80fd01ee)))) (q (q (q (w 0x5d404c8a0b1d3e 0xa42a78585094e 0x247417e891908d6 0x1b635985e10126) (w 0xa641d98cdb16d1 0x276a049c7870fa6 0x20421d1c0fd00ca 0x28e22b2c1cd07fe)) (q (w 0xc03685898a66 0x26fc095406d8012 0x7c2095c0cf116e 0x12c0218b271012) (w 0x100c64b404b809a 0xa6406784038a06 0xbf4014812b0052 0x33c51c812b819e))) (q (q (w 0x1b6001800900da 0xa428181051191 0x38ac0cf8d028b17 0x24c40384c717ae) (w 0x3dc1af841319da 0xe8c50582590a3e 0x153c25381750132 0x3782049c29908d6)) (q (w 0x212c64388290c2a 0x1ebc5868e9f1a8a 0x129c1cb83a90eb2 0xd7c235854f0df6) (w 0x100a209c02906b2 0x16142c580930532 0x15bc3ff40938052 0x298c57d8ad91112))))) (q (q (q (q (w 0x325a201c2990c6a 0x35122c5cd8b0c66 0xea43d7863b1a86 0x38ac26343a98826) (w 0x129c3be87fd0246 0xd7c532458d9416 0x16b65098d7715e6 0xd7c1d38f310825)) (q (w 0xa41cb839308d6 0x16ce3d789668827 0x96420a8295104a 0x16b41c983970826) (w 0x147c07e80f70b1a 0x5d404c8e9f1416 0x11ac2a78029094e 0x24c48c891d05fa))) (q (q (w 0xd7c1d440938b0a 0xe4c235854f094e 0x22fa04cc029072e 0x1cd404985030a66) (w 0x3c5c31e8c968127 0x22dc06480d10eb6 0x4ac0494259819e 0x1b439a809308da)) (q (w 0x482001c0090006 0x2a1c459406d80ca 0x33744d040938a66 0x44c1d983b50eb6) (w 0x17f43e887a301fa 0x5d475580c7019a 0x153c01482990df6 0x249449980931ed6)))) (q (q (q (w 0x13f44964093926e 0x241c00480930257 0x399454f40038006 0xea61448f168127) (w 0x10e2209c6370c71 0x27e455e8c7113a2 0x3a7c1da87c90f96 0x22c2304439894e)) (q (w 0x18841f785430936 0xb860cd82e088c3 0xd7c1ac850f00ad 0x147c28c811506ae) (w 0x129c0d083ab0a2e 0x2b6202bc0290532 0xe642a78c91186e 0x160c2e586cf02de))) (q (q (w 0x270c2d480571362 0x1d344e5829912e2 0x15e01483a50ad6 0x217c2b78e111cbd) (w 0x1edc3de843913f2 0xf94117851f0a32 0x159420183970132 0x15c4dd86350396)) (q (w 0x270c37d84a70a9e 0xa44e5829912e2 0x15c0828a3880af 0x2449c891f0052) (w 0x68c53240578006 0x12c31584d68133 0xa644e184a704b2 0x12401482df0a9e)))))))) (q (q (q (q (q (q (q (w 0x244e5891f00ae 0x28e400180291272 0xc49c8057019e 0x2fc28984ba8013) (w 0x15e08288ca8097 0x284c55e8af305c5 0x4161d687c90f96 0xb545b5804b06a9)) (q (w 0x39e16780e6822b 0x4a20d1c3191e6d 0x1b0c2cd41298ba2 0x8be04084948397) (w 0xf209dc6c30275 0x1b3c68a403d8e72 0x4be2e8812e84b3 0x331216fc3d718b1))) (q (q (w 0x12b42ad423d847a 0xeae1e98d7086ab 0x33c21d6c3d5087d 0x6544f343e587aa) (w 0x10e60c08f4e8807 0x2a2221fc31f1e25 0x1f4774446b9e3a 0x12562ab8dac88db)) (q (w 0x2d5a24dcd35143d 0xf54765451387a6 0xf0e1e188f08ab7 0x161a2b2c5d91eed) (w 0x1cec522458787aa 0x104e2f984128b1b 0x3a322cdc4ad1d3d 0x1ad409b45ad856e)))) (q (q (q (w 0x17d667687f2826f 0x81a16fc2df1ca5 0x11c1f241cb8396 0xf9624b85ac840f) (w 0x37f224bc0fb112d 0x179c6fa45ad8d8e 0x17f61c78e688bf7 0x302c2bb84650759)) (q (w 0x1e1c59a8a5f19b6 0x153c448888b111e 0x145c6a38ca88c27 0x29b43198d451b16) (w 0xe245e186130e5e 0x3cc07b8c53071e 0x129c0ba83a31416 0x153c2d4831d0d66))) (q (q (w 0x2e8c47d43a38052 0xe245688ca91e52 0x184e6e1831d074a 0x1bd45b580b70875) (w 0x1d445a5823510e6 0x19446c48bad0326 0x362c71b8c4f17de 0xe8c30985c90b06)) (q (w 0xb3c36580290d66 0xc2c4831d0b5a 0x184e7bc80288747 0x109230acdc31185) (w 0x1c460082c10dbe 0x1214794851707c6 0x2b4426284c71126 0x21645408ddd0712))))) (q (q (q (q (w 0x2f1c14c86350ffa 0x1acc25385fb1192 0x153c16786cb063a 0x184c30a8dc30052) (w 0xb0600183a30b12 0xb042998f251161 0x107a160c00305b2 0xddc38e871f0dea)) (q (w 0x124c32586808747 0x131c0408f62883f 0x12341fd8a511146 0x39841c68889090a) (w 0x17dc4da8ced137e 0x37ec04a854f094e 0x5d45058e7b01e6 0x14ce01485ed0a9e))) (q (q (w 0x14ce299899f0129 0x1626359873511b5 0x14ca2fbc933004d 0x14ce2f683270b12) (w 0x140c04ac8c50129 0x76a160c2c10a66 0x233c1e845338ac2 0xcd400445898e36)) (q (w 0xcd616089c30052 0x15e01482c100ad 0x15e02b8dc30669 0xeb2160c1671195) (w 0x198219ac63b0c6a 0x67c17246138482 0x26604c83ae8c2b 0xc061831d15a1)))) (q (q (q (w 0x3b3c1b5400380ae 0x39a41d78281051a 0x223c1cc862182ea 0x232c0678eab0fa2) (w 0x247c4e180570df6 0x22313c0290a9e 0x269431386299b86 0x18421246278006)) (q (w 0x16d231bc1210c57 0x5de0bb848d0b72 0x2cda2dac63d15b1 0x2acc37385b981f6) (w 0x33c29e80291272 0x189c02b84a71196 0x260048dc30006 0xe641d98a7313bd))) (q (q (w 0x232c07d81670ac2 0x247c39e89510532 0x189c00487391396 0x281a001c6290006) (w 0x17dc0014009938a 0xa406780948053 0x280a014c00300ae 0x256186821505aa)) (q (w 0x2b42014c5030051 0xa402b80c30666 0xa243d740298006 0xe2424d4057852a) (w 0x270c00980028937 0x2ad42e040038052 0x1a7c356830e8053 0xc541c7872e8bef)))))) (q (q (q (q (q (w 0x170456686ad0c66 0x2c9c26b83fb01e6 0x153c36789f91426 0x126e35f849a8c4f) (w 0x18a635286970e39 0x3ad231cc2791cfd 0x13dc4bd46718a9e 0x15da35fc9a50d47)) (q (w 0xe446a68e6f1956 0x1efc509878514be 0x1b4e0d082e50f6e 0x270c49c891f1362) (w 0x2604369890e8dbb 0x1b4e51384f712fa 0x283236fc4f71041 0x28cc370c27101f6))) (q (q (w 0x1b72385c0030a9e 0x1a1c1eb84ad0da6 0x5d42a7870b0d1e 0x1b4e00186551466) (w 0x26236ec06b1151 0x13c44c3470b8732 0x1afc387c4fd0e1b 0x290a35fc0030da6)) (q (w 0x33b44f287270722 0x1a1c41788911cde 0x68440046d387ae 0x2af44f48e748e23) (w 0x283408e47138342 0x39a2395c0f30e2b 0x33fc1724751960a 0x17d23abc2cb01ee)))) (q (q (q (w 0x3afc17286890722 0x1e1c55e8a13105e 0x17d60d0877f0efa 0xd7c68989a10ea1) (w 0x29da3b5c1a106b2 0xba41c98abd1a26 0x1a43ad876b0132 0x26fc2fa812316ce)) (q (w 0x6843ab854f12da 0x14bc52b45f582ea 0xf541eb8429085e 0x19403487f90eb6) (w 0x2c5407f8d030ed6 0x6843ab85f50532 0x153c0ba80030df6 0x3c5c56d8ebe87af))) (q (q (w 0x1d443ad83971342 0x1942a781750eae 0x16d43d6442980d2 0x3dc38a442f9342) (w 0xd64082452f895e 0x66c3ad89a1085e 0xa6403280690852 0x4160ba854f0a5e)) (q (w 0xa643c287d11679 0xd7c2174429935e 0x41409145b586b2 0x25844d589af0852) (w 0x10a60ba85a907ae 0xc1401183990ea1 0x1c564f6811c8beb 0x1d6a3a8c0fd008e))))) (q (q (q (q (w 0x242c0ba85b50bea 0x17d648e83051232 0x1a3c4f288850c59 0xe9c78b875b0dc2) (w 0x246448585f50512 0xc143a8852f123a 0x226a1d3c17509a6 0x17d66a582e90352)) (q (w 0x121c32d82950125 0x1f2c7378577076a 0x1efc55e8a1314be 0xe4c1cb85f50f6e) (w 0x5d43a883a70132 0x134c18289191216 0x142c26a4093923a 0x1f8c3f38e29074f))) (q (q (w 0x16d61d485b48beb 0x17d428580fd09ad 0x268404c45f58fce 0x15dc24385f50b6a) (w 0x20bc6a585731cde 0x1df43c38abd13f2 0x247404981230efe 0x242c48c8915060a)) (q (w 0x5d42d484d30852 0x10a655e8e5c8127 0x196e1d982611701 0x2b643e483351555) (w 0x1d462a781751cd2 0xa6403280690732 0x121c2fa476b926e 0x2a2c2b98e6f085e)))) (q (q (q (w 0x217c417852d1d9e 0x1e1c0ce89f91426 0x48c681877d0f06 0x24cc2d483570ed6) (w 0x5d42978299124a 0xe9a296c9370a9e 0x231c2438c87075a 0x2d3c52f8cfd0aee)) (q (w 0x1f343e880fd13f2 0xed43bb85ef0f92 0xa642a7852f0a5a 0x241c499892f124a) (w 0x16a40498939126e 0x1afc0ba80031536 0x272c27e89a28127 0x1f2c3028428874f))) (q (q (w 0x15642af83b30862 0x1d6c3ae85b51342 0xd7c14c899f12ba 0x194034870f162a) (w 0xc0d087571a06 0xd144d8452d8532 0x9a62148268868b 0x25ea296c1670a59)) (q (w 0x1dae4c385b589fa 0xd161d3852d0689 0x247c48784f31225 0x24a4279892c874f) (w 0x24c1d383451272 0x26c2049c6bf0006 0xd162d485d507ae 0xd141d3c5d5123d))))))) (q (q (q (q (q (q (w 0xf5e2ea8938868b 0x14b44e54345868a 0xe9c1a285d51362 0x24e35f809307ae) (w 0x28ba022c04503a1 0x24e04988cb0006 0x160c3998617026d 0x3afc73285b2826f)) (q (w 0x1e1c55e8a13105e 0xe4c1cb877f0efa 0x153c0828ad90246 0x26044c28299020b) (w 0xc09b84f712aa 0x7466c5863302ea 0x41614c81750209 0xc0e884f70ed5))) (q (q (w 0x12cc46f41d18126 0x8d420286f516d6 0x1b3c480818f0b7a 0x1674592824f0672) (w 0xd162e5858307e2 0x272c1a286330209 0x172c1f8859d0c2e 0x25c44e185831536)) (q (w 0x2692082c003130e 0x261c08283a789e2 0x24e04981d10006 0xc0498b91123d) (w 0xc5188003144e 0x1cdc1918d7c8127 0x3d9c2bb41059282 0x284c54682e483a3)))) (q (q (q (w 0xf5e41788230ed2 0x2a6c2ea84f70209 0x2ae2202c0930006 0x14b60918787105e) (w 0x3ec2bb83130239 0x36da189c1690aa2 0x192434045b38a82 0xd5c28b85108d7f)) (q (w 0x2af441782e90ae6 0x300c367877f0f0e 0x24040018a9b0ba2 0x5a44e581a10a9e) (w 0x24e44e58b011362 0x1db23b7c91f1196 0x1dfc3be8abd13f2 0x26c40d080fb023a))) (q (q (w 0x3014051476d8a9e 0xf5c2bb8485084a 0x18cc0cc802f0066 0xfc41a28b2500f6) (w 0x28e2c189390b96 0xf0428b813f0e39 0xf5c799887b15ea 0x66412780371772)) (q (w 0x28c03d859d0c66 0x172c1f88345164a 0x1db42c188351152 0x261c4808a9b09a6) (w 0x232c48f89390006 0x5a43b786550a9e 0x1145c043459196 0x10a432c863d0f26))))) (q (q (q (q (w 0x20941eb87530f4a 0x15dc0328069105e 0xda2022c1a11a76 0x10a444a888f0c0e) (w 0x12b426a880b16ee 0x1f0c3eb8c8719be 0x1a45fc875d075a 0x14bc00186fb00ca)) (q (w 0x19742144369890e 0xda40918d030efe 0x270c4d881a1008a 0x21ea022c52f12e2) (w 0x1ec2ce824f1772 0xfc459283c5077e 0x1142c180a30b96 0x261c54d85a909a6))) (q (q (w 0x20d445489390006 0x1cec4e5891f1856 0x232c0498951068a 0xdc62d4045880a) (w 0x172c1f88b2500f6 0x11203dc5830a82 0x11620288cb02d2 0x24e1e682a7156d)) (q (w 0x28e4d280030e19 0x28a1a2c3a7130d 0x321a022c405008a 0x64c18843698eba) (w 0x6342bb43c1832a 0xf1623783ac831b 0x26841d783a90765 0x160c2e58b248753)))) (q (q (q (w 0x1e7c2b08d6687af 0x18f42fa8f16880b 0x15cc737857705c6 0x20bc5078a6f1b22) (w 0x2af44fc8a130c4e 0x4743bf877d0f0e 0x26146fd854f01e6 0x175c73d832702ea)) (q (w 0x26044c3897b1282 0x76400185a912aa 0x19662eb88da8beb 0x16a419388f30661) (w 0x284c456433183b2 0x5d408e877d13f2 0x153c07d865912a2 0x1b3c0018a9b0c52))) (q (q (w 0x12b4369465d83b2 0x153c26b86550e1b 0x27e43a9c9510e9a 0x3ec08e877d0f0e) (w 0x197427b895102ea 0x1142fa85a90a82 0xc541c780988cbb 0xb8c163868f0e56)) (q (w 0x1db613682348e57 0x764367854f0e55 0xd5c27b895102ea 0x197602285f50cba) (w 0x2a6c32c827112a1 0x1c34313472b8006 0x16a43a686550ba6 0x5d42a7895103b2)))))) (q (q (q (q (q (w 0x1e1439584f712a2 0x19743db87bf0ed2 0x269232ec0450bea 0x17d432e870d89ee) (w 0x17d60018a27008a 0x27e4509863314dd 0x15dc1fd8823159a 0x196232ec54f02ae)) (q (w 0x1b54288472b8e6a 0xed236ac9010d9e 0x38bc3be476f95ae 0xe642b082710dc2) (w 0xc54d872b12a2 0x19622fac0450bea 0x163434146e18e6e 0x327c722458d8576))) (q (q (w 0x16344e5848d1152 0xc7c0f3865d090a 0x2a6c370890103b2 0x1b844d283830006) (w 0x327a2c6c0031536 0x272c32e8215091a 0x79c2c6873b0786 0x24040ec86cf063e)) (q (w 0xc54d86e1134a 0x269407d81690bb2 0xc54d86e10b1b 0x2a6c37089011552) (w 0x11602285f50006 0x209a2fac2951341 0xe3c3198acd0b4e 0x189c34389e50e4e)))) (q (q (q (w 0x284c4fc86cf0a9e 0xf841ee893e8c4f 0x18e631c8ec28eef 0x17d61d785f50769) (w 0x3c5a3c0c0250b21 0xea61d485f50432 0x27e420245f58eb6 0xb2417147899426)) (q (w 0x17143568e128f17 0x27941fd8633071e 0x284c26b84db14de 0x13522e2c6cf13f2) (w 0x1cbc4f28633184e 0xc0228a328f1f 0xba411c83b4808b 0x13c26d479386be))) (q (q (w 0x1a9c728893e8f33 0x22923cdc5d90d4a 0x1a9435486e70ee2 0x1b9c4fc8a131a0e) (w 0x176425280288d53 0x256c22b84d11cda 0xa635e85410e32 0x17d238cc1df0745)) (q (w 0x314065811700ca 0x189c2e68028822f 0x153c36781d90d52 0x1bbc2dc402993f2) (w 0xea424387e7095a 0x1f244118e6f0aee 0x25444e5802902ea 0xa62a789c312e2))))) (q (q (q (q (w 0x1b52354c1d90c4d 0x1aa43e489510a82 0x11406180290ba6 0x482014c6bd0146) (w 0x1df408b83a91e3e 0x1aa606280cb0f92 0x27e450980fb0809 0x272c48f81750d52)) (q (w 0x10164e1897112a2 0x171236ac1930e31 0x17442d3471981f6 0x9b42e886808ee3) (w 0x15dc24287711c26 0xe8c32487191046 0x25442a081750daa 0xa419e84051202))) (q (q (w 0x28c2a780450d7a 0x17d2014c003130e 0x31406580fd0222 0xa4278874c8147) (w 0x10140018986880b 0x101439c89a4880b 0x19a439044058052 0xec42df85f586ee)) (q (w 0x2b3238cc6a70d56 0x1e6c20881d50bea 0x24042a0871909a2 0x1af42e986cf03b2) (w 0x261c2b5874d0186 0x1941d645f58006 0x29bc3c3846f0242 0x27e4509875309b6)))) (q (q (q (w 0x25440ba854f0ad6 0x205c673818a8e33 0x15dc0328bf90fea 0x208c09081890ae6) (w 0xc37d87190efa 0x15ac3a686550a9e 0x3ec4a8817512e2 0x31406585a9123e)) (q (w 0x11401484050bea 0x62e0c088988053 0x3ab401a8f330125 0x25ba01ac383029e) (w 0x247c4e589b10342 0x22a43cd812f1c82 0xd40c0817d134a 0x1bcc268845511be))) (q (q (w 0x18a438e86010d4e 0x1b3c1c185410b66 0xc54d8901130e 0xd601480450186) (w 0x19402781a10e59 0xf8c72083351362 0x29bc252868b09a2 0x150454d84d709b6)) (q (w 0x284c4fc8003130e 0xa9c04b827c8127 0x349c46f81df0c9a 0x3ccc03d820b043e) (w 0x5f40a7808b0112 0x24c3be81891152 0x15042c6891f01f6 0x30ac4d289cb0706))))))))) (q (q (q (q (q (q (q (q (w 0x1cec54d8901130e 0xa41d280350e7a 0x30c00180cb018a 0x1941e24029808a) (w 0xd609084db14de 0x24e2036c0fd00d9 0x1cf40c540298052 0x13dc014407b8706)) (q (w 0x25413f85fc8117 0xdc4030889d042a 0x1f243be88230242 0x189c079854f02ea) (w 0x7641988e7712f6 0x238c46d83270e56 0xc37d808b1282 0x1acc37085d70d8e))) (q (q (w 0x1f1c0fd40938052 0x1e0c3c287a10fa2 0x1b4c08b82990242 0xd43c287870fa2) (w 0x33b406280cb02ea 0x12b426d83d51426 0xd64fc854f09ae 0x7c204ac0030b69)) (q (w 0x1f344d08b4f0336 0x44c051875b0ea2 0x189c0e3803501fa 0x2540ba86a90baa) (w 0x31406585a90532 0x2614487898112aa 0x14f403d40358006 0x1acc2ea810480f7)))) (q (q (q (w 0x25e001876a812b 0x27e45098b3f0ce1 0xd5c5cb40a38a9e 0x145c1d185110c92) (w 0x208c2bb8573090a 0x153c0ba80a30f92 0xd439985cf012e 0xc04588e3012a)) (q (w 0x11401486c70d66 0xc51340298126 0xe4c68940298052 0xb3201ac3b5075e) (w 0xfb4268404584c2 0x24e69c81208117 0x135a04acdd709a1 0x28e2ac8097895a))) (q (q (w 0x1d6a082c0291195 0x13dc08241138596 0x41601480031176 0x191208bc0f30f11) (w 0x3ccc43d418b8f5e 0x27e450782e28417 0x4743bf877d157a 0x1c4c14788a884fb)) (q (w 0xb3634584d4851f 0xdc63be89f9141d 0x9f20fac1f50245 0x308a13ec0c301f6) (w 0x372a1e2c37d0656 0x289454b85690d4a 0xf562ed86171abe 0x17ea1f6c44507bd))))) (q (q (q (q (w 0xeca202c6cb0646 0xfcc6fb44458502 0x11161cb844487e7 0x1a941c0837d1d99) (w 0xdf630b8d5f152e 0x115658d8687178d 0x231a288c1e31c25 0x1a404d458d80d2)) (q (w 0x284c4fc818c8b67 0x17d66688df2831b 0x135426b804d0ab5 0x17f60f18acc8bf7) (w 0x3992314c31b18c1 0xe7439746458c6a 0x32c062875c8ce3 0x17941f884248d53))) (q (q (w 0x1b8616d8da08da7 0x115238cc5e512c9 0x6a43c044559426 0x1794592472b8136) (w 0x17dc0ff83148e5b 0x379a0ffc6ad0d3e 0x1af473687210186 0x31429745f78d4a)) (q (w 0x3f41ff84da8d7b 0x12be2578e4c8e7b 0x1d4607e83ff1409 0x3bca23bc39f08ed) (w 0x1d4e0ec83190d9e 0x1dae399873b12a1 0x3f403283ff13dd 0x1e061c78e128ee3)))) (q (q (q (w 0x31b23c4c36f0791 0x13ac4c846478c8e 0x2cb4262479b9386 0x1e8e067811c8f3f) (w 0x1e223ddc6031c29 0x3a523c4c1d30576 0x88c21984990ca6 0x269c39f89cc8f87)) (q (w 0x328423382cc8f8f 0x17602e8314859b 0xe0630f83810e3d 0x1c7e49480031255) (w 0x3b32349c6931e01 0x37ca3f6c59f049a 0x13f44cb47f39562 0x1c3e38780030ff3))) (q (q (w 0x1c4c6f985171645 0x1fee3bf8abd14a2 0x3b12387c4e50e1d 0xc70547ff80d6) (w 0x18ec39748019a32 0x9426448058aa6 0x20bc3c380cd0246 0x472404c82514a2)) (q (w 0x2aa407c1210042 0x292a15bc4a1056e 0x333408e81230086 0x22240f4888a8087) (w 0x15fc4ab86351aba 0xd9417041e98c06 0xa1c1448caa85c3 0xb5c08480c0850f)))))) (q (q (q (q (q (w 0x122c64740c1896e 0xd5c0ac82f69023 0x1d04614415985b2 0x206e2e485a2902f) (w 0x77c43d82790259 0x1d045b9481f8446 0xf2a413c32902f6 0x432422c18106de)) (q (w 0x2a8c410484b816a 0xc340ef838515fa 0x238c167831d11f6 0x175c6f8484f8d96) (w 0x17a4572485b864e 0x64c0cb85c090c3 0x21ee47386cd0812 0x3cb2442c5db1e99))) (q (q (w 0x177459248938576 0x22ba44ac1970322 0x6400789730a06 0x6443b24897802a) (w 0x8942cf862f032e 0x10023b2c1970322 0x23dc46e840190ae 0x16c459d85ae90af)) (q (w 0x1f763ee83e89137 0x25ca451c51b1a7d 0x229600a800f0032 0x1d962f086b50ec9) (w 0x84c79680810589 0x22be3428976915b 0x6400780030dbd 0x22b236fc8a5002a)))) (q (q (q (w 0x8ac0c98191044a 0x5d414c8d02844b 0xc8c2758402915b 0x22e608788a50d96) (w 0xd5c1b089f311a9 0xc9c11248c38322 0x230c60b88d10bda 0x241441688f711ba)) (q (w 0x19544528765103a 0x89600a800f0032 0xa7410880810039 0x54007801904fe) (w 0x89200ec1930322 0x6445c882d02ea 0x72112c015001e 0x229414c88d10bda))) (q (q (w 0x175436f887a803b 0x13c42b429d914a 0x19942d785b10916 0x281c31a86851d42) (w 0xa744358aed100a 0x1f245098aeb044a 0x7473487cf10be 0x540078019105a)) (q (w 0x22e441683991172 0x225c00a800f0032 0x7427e88ea803b 0x8960b88e32803b) (w 0x64007801d12e5 0x13ac4b9401d802a 0x31c066875a853b 0x16f413a86508b5f))))) (q (q (q (q (w 0x19447c46858b82 0x7dc16582c91da6 0x1b7e0d08df31702 0x1d96167836d1b7d) (w 0xf42402c6b912e5 0x2d1a42bc3cb1576 0x237a435c5e10d6a 0x10d421d844109fa)) (q (w 0x180c4b1487b803a 0x21ac290881d098a 0x21b425380cf1062 0x13dc28188211002) (w 0x34641ed83e10caa 0x10ec43d8ea3053a 0x207600e8441086a 0x13145aa88af1005))) (q (q (w 0x207640e89729007 0x4a43dc4f712e5 0xf8432a8cad10d6 0x207440c83db102a) (w 0x21ec4008d191042 0x10ec21a8441053a 0x205400948a5803a 0x110414e88211a32)) (q (w 0x4e00e843b086a 0x3a8c43685211bbd 0x180c00984fd0a06 0x129c40e8819114a) (w 0x200441888211a32 0x10d4220829d10f6 0x2082009c01d0876 0x346440a84f7004e)))) (q (q (q (w 0x10d421d8441053a 0x3412013c013003a 0x25ca40ac6c50a2e 0x2e943584027804e) (w 0x21ac365831d059e 0xf6c1f0865511be 0x10d421d844107be 0x9c0098871003a)) (q (w 0x13dc46f40278df6 0x9c41888011033 0x10d421d8441053a 0x4c4388805003a) (w 0x16941258c108027 0x59c53e40279d5a 0x136634384d8900b 0x35e240ec27f14f9))) (q (q (w 0x75c10648718d8a 0xbc21248a58632 0x16741278453037a 0x3a46bd48af968e) (w 0x15fc54e825e9173 0x16dc51f8c9284bf 0x27ec04285f89187 0x27ec6354085957a)) (q (w 0x126c3a545f9957a 0x233e5ff81fa8937 0x2392468c5230af1 0x234e1118243049e) (w 0xc8c46ac7411109 0xa9c1b748d78d96 0x220c26c86fe854f 0x13663db876913f2))))))) (q (q (q (q (q (q (w 0x237674982d50469 0x238e29f85350021 0x239605a80b90289 0x15e42b984670921) (w 0x51c1a4814e88cf 0x1ad42c1881a828f 0x8ec11c82e88693 0x130e35984c28473)) (q (w 0x3d422bcc54f1a1d 0x9e411a481b8c76 0x34b43778b1a91e3 0x1f7e3ef87e10f66) (w 0x24ec25e84eb0e3d 0x2fbc096471f944e 0x23c2096c4dd103e 0xd1c341868104a2))) (q (q (w 0x14842538d4489bb 0x6242468d388d03 0xdbc1e648f182e6 0x1f7e3ef889a879b) (w 0x125a479caeb1426 0x22cc49588f7894e 0x289c54384eb0a42 0x24e409589390e3e)) (q (w 0x22ce35a8d8e8257 0xa9e60f82a716a1 0x134247cc6191de1 0x6d439644d181ba) (w 0x242e30d8ef0920f 0x26b248cc9d1153d 0x249631a8aeb1426 0x1a9c39086690e39)))) (q (q (q (w 0x1522494c6ab1b62 0xc1c26f45498aae 0x9d42e043078d5e 0x1b3420485830b96) (w 0x3a9a13ac64f0ca2 0x424188464f857e 0x1b4a495c6d105ae 0x1342203c075080e)) (q (w 0x134636083f1096a 0x197a47bc52111ed 0xdbc0a4465f9522 0xed41ca86e28293) (w 0xe560ba8cf91cd2 0x19421a6c34d0ed9 0x296c60e46e384f2 0x11443f341db83b6))) (q (q (w 0x1c04381855f1342 0x220c7328a690e52 0x1ba43db87691426 0xb3623282cc8e03) (w 0x1db20c6c54f0319 0x2d623b6c347048a 0x76418c85d7005a 0x3e45b4402d8362)) (q (w 0x3e45d0492d81ea 0x11341d5492f81ea 0x14aa498c4c7098a 0x3952295c5310856) (w 0x16fa298c6cf0816 0x45417b83010dc6 0x1d7a499c2cf0d9e 0xc0e16782f70606))))) (q (q (q (q (w 0x77c0c782790629 0x31a4499475f8d9e 0xc5423d83470036 0xb3c2c186cf124e) (w 0x12dc25a86a70d86 0x24ce25c80bd016e 0xb3c1a3830105ed 0x18bc097801a8603)) (q (w 0x24de2d1859f08ae 0x454629837505da 0x89c36185830d9e 0x2f425b84b50d4e) (w 0x24cc2df41158972 0x1b3c05b81150602 0x6a08ac6c30b06 0x16fc23d8bef18d2))) (q (q (w 0x45435886f7124e 0x1b0c3678583059e 0xbbc49b4301845a 0xc0418180b518a6) (w 0x1bd41a586f7069e 0x89c08a86b106a2 0x1b0c16785830d9e 0x94406d82fa822b)) (q (w 0x77c11a81b70b3e 0x6436182cf0b06 0x186c3714301822a 0xc4411a82ef0b3e) (w 0xb3c05a875f062a 0x11ec08a80190d86 0x160c18085bf124e 0x94417d42ef8d9e)))) (q (q (q (w 0xc0e36181b70b3e 0xce619c86f30035 0x2d1a1a5cb1d1315 0x1be421b834f8822) (w 0x1d7c05e86b10672 0xbbc18182350762 0xc0449385bf08f6 0x160c3678019022a)) (q (w 0x14c208ac6c3059e 0x4ec1ee42ef8b06 0x16fc2de819303c6 0x64e08a85830d9e) (w 0x1674334876312e5 0xf7421d83db0d0a 0x1b0c2c186cf05de 0x160c09d8193022a))) (q (q (w 0x19a43b18900822b 0x64400e88fd0b3e 0x1b0c2c18193022a 0x7444a88fc822b) (w 0x168c53d83da8327 0xc06009885485df 0xbbe36182ef0376 0xc0e367840f1ca9)) (q (w 0x45219cc01d11f9 0x10f432841158b96 0x6dc64043b18df2 0x103e3618f3306da) (w 0xc0223dc56115b1 0x22f225cc0db01d6 0x2442334c8bb0006 0x2282371c90f0006)))))) (q (q (q (q (q (w 0xc4cb416b82d6 0x8b437c475f930e 0x1474795422d97de 0xb3c19e44a98952) (w 0x242a42ac3150616 0x3da244ac6c107e2 0x1b45d0433f867e 0xbdc16980129217)) (q (w 0x249e17986c30376 0x64430b85dd1671 0x7600e88fd032e 0x29a20cbc6c11b4d) (w 0x131a47ec9dd04ce 0x224c19c49339582 0x218619b88609127 0x103a323c5c70c8d))) (q (q (w 0x1cec0a5440f8742 0xf5635a83d48297 0xcfa26ec76d09b9 0x17cc0c5433f8be2) (w 0x24de31f8eda8317 0xdf20bcc69d02f1 0xa5c28a437d8e76 0x1d5e06287568a2b)) (q (w 0x1e2249cc4491d09 0x8741434789863e 0x30d4637421d8526 0x33c49d42878ac2) (w 0x2ec7094293919a 0x76431c853107ba 0xce42c18e1b0e62 0xb5c0df83008177)))) (q (q (q (w 0x3ccc18f8f4087bb 0xaec18f820e8e63 0xdbc09c8476929b 0xfbc47c41398dee) (w 0x18ae1f1862a91f3 0x75434b831908d5 0xc020eac6cf127e 0xc4be43198022)) (q (w 0x2b5c6e8446b931a 0x2cd426b495b963a 0x2c6c520888b0222 0xc324b3c54f0c6a) (w 0x168a4b6c3171e66 0x29724bbc5cb07ea 0x264e36685830b96 0x168a4d6c32316e5))) (q (q (w 0x1b040da83f71cda 0x11ee1cc847a87ef 0x12ea4dacbed1585 0x36d4435800d086e) (w 0x38622f0c5e10d56 0x1f4721486b8e82 0xb5454285649383 0x7124e2c3270d5a)) (q (w 0xaec4a68ea911a6 0xf9c5fb809a929b 0x20bc0c6409b80d2 0x38224e4c77d0f0e) (w 0x276e2a78813105e 0x1bc5f48df31275 0x131c01289cf1262 0xe447508689071e))))) (q (q (q (q (w 0x1ff46058b77111e 0x63423284690912 0x153c25389750aee 0x24824f3c9db0ed2) (w 0x2fa4526893b1be6 0x1a242638207139e 0x26f46f18727071e 0x302c4e8846508de)) (q (w 0x208c52889f91426 0x276c3b489e7104a 0x81e2a784a7120a 0x85a393c4fd139d) (w 0x3dc1d5493b836a 0x131c3d1806d19b6 0x1f2c3e68a511732 0x161c60543ab894e))) (q (q (w 0x276e3bf880b19b6 0xd6454f89c919b5 0x294420a8ebf1262 0xeac22289db157a) (w 0x282c297851f01fa 0x129c0ba8d450b36 0x81c09143ab8a9e 0x3f4079852f1392)) (q (w 0x1c9c4d3854f1416 0x231c3b98812840f 0x147c10384310bf6 0x5d46a2859b1416) (w 0x153c2538975138e 0x273c7b78727134e 0x166e28189ce882b 0x10f432685450291)))) (q (q (q (w 0x33c75741498866 0x153c61689528ee7 0x24c639389a7139a 0x12e447d807102a1) (w 0x12141bd82a719a6 0x273c19189050aee 0x269c4ef89f91046 0x373c45581690e4e)) (q (w 0x3ec4ef89f91046 0x153c4e7871f1526 0x54639389a7139a 0x3abc3938169134d) (w 0x254c4988151019e 0x54639389a70a9e 0x544455c59b1199 0x544482882682a3))) (q (q (w 0x26b2413c953139e 0x283a498c741120a 0x2af44fc8df30aa2 0x3ec08e877f0efa) (w 0xc8c46a89b3019e 0x24c40b188cd0d96 0x24844a98151104e 0x209e39389a7139e)) (q (w 0x1d044138de90e3d 0x5464e7895302a2 0x209e4e785031ead 0xed41c985af1a25) (w 0x1e1c1ab862100da 0x204c17b87d1111e 0x282c4ef80c31d56 0x140c4668175104e)))))))) (q (q (q (q (q (q (w 0x2a4c18e82cf0a9e 0x269c4ba89c70e3e 0x5444e789210e4e 0x26c1038c3a8b5f) (w 0x10546a283ab0a3e 0x233414981751416 0x269c2538975138e 0x5442d782d90e4e)) (q (w 0x153c4e785031242 0x19fc04dc727134e 0x12cc0cb4151938e 0x8d478482d50dee) (w 0x24143678259025e 0x1b0447c88950b06 0x81e29a8e40832f 0x9661f78f270b39))) (q (q (w 0x38d2149c7d3162d 0xb3c58543ab8d32 0x4742c68122882b 0x10c464388d08b1b) (w 0x16be424854d0a8e 0x94e129845f0c61 0x2012310c54f11f9 0x39ac37646318532)) (q (w 0x2ff233fc35b0726 0x5d464e46ed8f52 0x1c7e7678cc28def 0x1c9e30188a3190d) (w 0x1ea626a83fb0d09 0x3d42413cc4f1d81 0x21267a389dd0ac6 0xe640b7855716c9)))) (q (q (q (w 0x1ffa468c6e91147 0x35046ad48d58f0e 0x111247cc363051a 0x297c0c6490595ae) (w 0x228a498c7c90fa2 0x169c18a48a38a42 0x271e40785868b4f 0x148c2b8844b0dfd)) (q (w 0x3ec25789c68ae3 0x271e2a881690e46 0x24ea4edc5211765 0x146c429493b80fa) (w 0x27b639c8aee93cf 0x2efa501c36d0255 0x156c7074a05889a 0x1a843144005800a))) (q (q (w 0x3d1c68546298d32 0x27743948473153e 0x294432b81c288e7 0x70e29084c516aa) (w 0x384a043c0870149 0x2c6a31cc1d90c72 0xc6c6fc465792be 0xdec0954699859e)) (q (w 0x14845a98f5286f7 0x26544c2800302a2 0x265407d895f9346 0x100c40b88c9140f) (w 0xcbc27e84eb09ee 0x205e28186cb0d72 0x28364cc81511311 0x10fa40bc8170255))))) (q (q (q (q (w 0xce4153443f8672 0x24746a688a70646 0x13144038787087e 0xc0a884a70a42) (w 0x13dc4ca8985019e 0x10fe4d188c909d6 0x2f3a453c4f71309 0x23dc4ca4a1b904a)) (q (w 0x268c46488a709d6 0x13f421f8737139a 0x265221fc8170a06 0x33c340881789d6) (w 0x155c0b484f7130a 0x1ba43ea4a1d939a 0x1f541c18a0c8fab 0x9e42ab867b0c02))) (q (q (w 0xd5c1a3838f046a 0x179c1e783d106fe 0xd1e275874109ee 0x2e721bfc0cf11c1) (w 0x1d041a382b5073e 0xad43658402856b 0x18046c342b589d6 0x1a0c13c8f5a868f)) (q (w 0xad213cc3b90cf6 0xad621f85030646 0x1d0427e88eb1359 0xee60678a3c873f) (w 0xad621f82b5073d 0xe3c1cfc5571915 0x148425382028807 0x243c4898911019e)))) (q (q (q (w 0x294441289da8407 0x1584507443f9c7e 0x1df455e89f91be6 0x266c07d811d0efe) (w 0x19ee0678163087e 0x2c3c3bf868f14cd 0xc3a470c0cf0f46 0x148447080f30806)) (q (w 0x33c33d8e871316 0x100e365832302c6 0x27243108c130315 0x1ba461f83551402) (w 0x284c1028a0f05c2 0x1dfc3be8abd13f2 0x5f444e85510312 0x25e44bd81a101f6))) (q (q (w 0x80c201895512fa 0x1b94275869b141a 0x58c19186cb09fa 0xad420285e70e82) (w 0x21820c4c4f711ae 0x204c46987870232 0x15843c489df1e66 0x224c0b180cf01f6)) (q (w 0x1d0419b82d9129a 0x32c2c3411991ae 0x2b403087230236 0x20844308787166a) (w 0x270446988911116 0x28041c78f3318de 0x3ec2a787891b46 0x25f44c0897b12fe)))))) (q (q (q (q (w 0xaec27e81630232 0x75c374889309ee 0xcdc16c85e7129a 0x1e22056c8d70e82) (w 0x25e44c585211aaa 0x13dc27e8163015a 0x179c4a684eb1126 0x235c3a0833705b2)) (q (w 0x46634b8564815b 0xcdc15d8e19015a 0x39ec50640ad8e82 0x13ac27b82b5015a) (w 0x13474440ad8312 0x2d941b2835d04ce 0x38746b280c901a2 0x10fc0ad86e90af2))) (q (q (w 0x56e29084a70a9e 0x28e445e866902a2 0x22dc27b88bb09d6 0x58c28180ad118a) (w 0x1a1c5b240ad856a 0x37a20c4c54f1aca 0x2b6056812b0e82 0x281a101c1811345)) (q (w 0x1ae427e84eb09ee 0x81628180ad1192 0x33c001843f1399 0x232415a88a702c6) (w 0x8140958503015a 0x205c05682b50406 0x113c4264203815a 0xad663d8042840b)))) (q (q (q (w 0x1a243438df313e1 0x329c65e8bd10722 0x3e42a585571cde 0x4aa170c169023a) (w 0xb2c7714317862e 0x42c0848300866f 0x40e08183008807 0xc2a202c2031395)) (q (w 0x4aa33dc05300a2 0x99c19f47899a36 0x21367378c8c867f 0x1942430ca13187d) (w 0x58c0a348938e82 0x160431788c308b6 0x4ac1b08ecd0c02 0x38fc43087fc828f))) (q (q (w 0x26b61ac89f4929b 0xd62228f170069 0x17240cb84eb1419 0x27063368564832f) (w 0x276e2c183271b3a 0x27c608a81e50255 0x65a4faca2d1175 0x1d2c459419793e2)) (w 0x281e3178ecc93e3 0x9462c082510299 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,6936846558568128991570603863646227),(3,1153058410180968632),(4,115465624150921100168511526),(8,119860593524869),(9,80273342496881),(11,119860593524871),(13,119860593524883),(14,16980418723),(19,604183958513357732669514055828),(20,9335092931777203462169),(22,1121523312956350597),(24,73753035317191151377784965),(26,122113314174702018944639008),(28,7748182557097831983063236356874284),(30,1139543212245655728),(33,56497869158021764166160151371535556628),(34,17613609744135224265723279428187897860),(36,53330676514869),(37,117661972979867),(43,15089945617330784911409),(44,74357424277872794473447592),(46,9076694405056497369223),(47,1860048775423967270),(54,10330568516987066195975),(55,19948751844240868136501252),(61,9335151503314123161762),(66,126035128835757662777286697),(67,7674638247921714266245),(69,9003002017000365596820),(71,15385147558008749203476),(73,29319919473846178935914504),(74,633901773675279404486547243156),(75,1540282755714834454),(76,28412155116929533650141204),(77,1134999473396310101),(78,15680799877894595280944),(79,1873533183275270176),(80,8412530502476195242009),(81,188022595969046),(84,7674638250120938897544),(86,136905372475504),(89,12544200348019135275027),(93,72544109506585372067700868),(96,118207835963539),(105,37782510954693660795650068),(107,6896266878942124191754822730432516),(112,34156213174254881670037540),(115,125906229338245),(127,58830650851364),(129,1080948033342980228),(130,1139537711398584407),(137,14942159966420623998980),(138,15504023733),(139,227059285286977),(140,1103508914648252585),(148,132506654990502),(149,1474612),(150,72544109506577676493062310),(151,1108018014988288207),(152,1044962122512343215),(155,76473745654668521815572648),(156,986394433817002146),(157,1044961022799421573),(159,9261364524271848161428),(163,12656132993797949050124330301643936416479546649451300200652841),(164,343044341228471325194626584727779363995796),(165,9335137994714264338594),(168,138546787311701),(171,29319919505397767626555414),(172,73751264213560904129347645),(173,309517049934625066598818816032),(174,12416524340),(181,1008885487811174433),(187,4169401060404111065105),(188,76473819441645366543745186),(193,9335137996365948010660),(196,3579082729298287919126),(197,33854018585804027250196524),(198,15238595925285077114912),(199,1071984270167023791),(201,15369674915),(203,76171514199764864521216065),(209,127005741097110),(222,810742502202318980),(223,1099005318040723589),(224,1026915284316102788),(225,2535603291982294453978966109339668),(226,1026919682631049348),(228,210014908588079),(229,140754468642997),(231,1324083581899038726),(232,34156213124710336557350944),(234,72846340961471986729820308),(237,4169428086951623835713),(240,74357793388417197140197542),(242,68725986828341),(244,4612194981816908365865),(250,18135842811238431282331656),(252,136353871487108),(254,7748182557097831983063236356816940),(255,1022421580360491158),(257,16711688304),(258,4132561619850535206916),(259,1031444725486993556),(260,73751411787513494880026761),(261,8523265057948509159574),(270,18611342099260499994968268333807779889),(271,1139544861982810300),(272,1769972931565568044),(274,10330469437794794242065),(276,1720442134777831503),(278,9298289548613520146631),(279,1040445326530781329),(281,115154353777909426801123369),(282,102266259734690),(284,1387137825576951828),(286,37480832969660160073408558),(287,37480611406061045989883941),(296,76171182140351088168222868),(297,138554371768461),(300,73753035317191154129748104),(303,108210667235642776568061984),(308,279807698323486957053413761044),(312,1261055728781828116),(313,125355601207437),(314,1080995317578129614),(315,391859901187923993),(316,633898146602654646517376737465),(318,45035955160376950640607257),(323,562997787881881622),(327,348491185592990003398932198676129231609876),(329,15975317252734615625745),(334,118207298977924),(339,9445602261633315635345),(346,479174070493839378320782106385083955093524),(347,8892109854234201129096),(352,136349642924065),(353,33249260523574189116170278),(358,13209409044479287631951),(366,136904499298328),(367,462804790350093481308189430282135533568004),(368,38094646344438330236559806722780034610093120233492),(375,4868352778273971378819967776604294),(377,846777897163456660),(382,136900472274968),(383,4612122915425703477313),(384,131951194325124),(385,1044962122311327879),(386,963862685744357416),(387,9076798001593164652711),(389,104465954029718),(393,436896997979660308),(395,12953526324),(396,8855419053362740609158),(408,136904701190294),(410,4169464099250867585028),(411,15385134050510213914643),(412,1966243),(413,1139547611298537641),(415,4095668111911504289844),(416,15034212557),(417,16644759636),(418,16643784788),(419,9445818460804647886957),(420,1121523316177797284),(421,14094321396286761992257),(422,860284847150874779),(423,623995533130310267332200071367),(424,9076897086833086128283),(425,37782695435645196773670965),(426,188022595969049),(435,1117010913477271645),(436,2292174757820739162940198124306436),(437,37480611392548597437677612),(438,869298644079460514),(439,106115557081250),(440,1265563178176503830),(443,139100905914530),(445,12953559092),(446,626471413245774516029014679720),(447,4612122914324513988633),(448,9445872508950931841197),(450,103915996954786),(454,36876406926329292692013126),(456,14094897806459651350560),(458,435582200996410978102041023924234304749593),(463,3579082728198776291348),(465,77380587606848379209236642),(467,16644743264),(468,122113314206249757130006560),(469,950360688592978068),(470,3763487110841554223108),(472,9298289548613519884462),(475,4501514517374382506009),(476,28413151353713248545480726),(480,135252279582870),(481,77682560577616235778588834),(482,9335165016312028504233),(486,77378373754329416970027168),(490,77380587629366377950445736),(491,127008962683044),(492,218259904036963),(493,887298196832829572),(494,73753330474105180259688582),(495,950348591616016516),(496,124804368744580),(498,626470506219255790949660500104),(500,1459212463857246212),(501,1459221259950268420),(502,65894242622850078675615876),(505,990909030104211589),(507,70126147137343278460076165),(508,1026937276964839556),(512,262470492332633250670230126598),(513,131955824976004),(514,16107708528),(515,8449568166842706763911),(519,1031430430359199906),(521,279808000370424893023302664236),(522,968375087102476438),(527,9445818460806728515759),(532,15385071001762416369684),(534,15348082927576656674823),(535,8194373286364155847656212084916256),(536,15053020595190753755202),(538,923326993851793540),(540,1085491218207932578),(541,932334193106534532),(543,4612122915425703165972),(544,986377388634980484),(545,97926090784100854744162325),(546,1441187618040913952),(554,15237839329344845758551),(556,923346238124064922),(560,139103590523025),(563,871611341558262914637088686096),(565,1139536064413335652),(566,9298240002965606924421),(569,4259612494375747470105333765986047986839797804),(570,3579082729299630366742),(571,1126006022332702874),(573,495443792129032224),(577,136904633532440),(586,193521630584849),(587,436899747228958745),(589,5213173547064266558391782328311956),(593,277331515939669825596911108140),(596,15385147559110341468186),(599,1540282755445891091),(600,2150158270771006118244577354039340),(604,131953543258246),(605,981902380739747986),(608,508963389251788841),(609,16980549732),(616,125908847075475),(620,93394131737687874263891990),(622,77380144830929270763659426),(642,1117009262330699801),(646,1824030971037630470),(647,279808000481105357465559973932),(648,1040435979876712583),(649,32040223973969267557703684),(650,2398261396959851085841),(660,262472305979671137239970709570),(661,1567320846489067604),(662,29319661219429147002175496),(663,3468379716618840866835),(664,127558852821127),(665,1720437186975424577),(669,26297272815877679858614297),(676,210014103674945),(677,1585320401255964704),(682,1585320400517718048),(685,32040297760945562395926534),(686,1153058410180944056),(690,1040455771085996201),(691,136355616866513),(692,76473745654667421699965096),(696,114860939934234693262360653),(700,4612122918174616682528),(704,138554573168781),(707,262474421489161483201370275844),(708,348491185633614272747026863485177120096416),(709,9187519006121870762032),(710,1012719580152844817852717539348),(714,13134644792563807584292),(717,16912687228),(720,1062977070777794724),(723,74357719601440899886006422),(726,1139547611097522360),(727,8276094665860639745236720230613024),(729,10330415394599735599109),(730,136903425523796),(731,1711436585126035516),(732,549486988798468121),(733,131404995559591),(737,1071984270166909094),(738,124830114099726113311481878),(752,41875732781496597018722297416554807464),(759,29319919527907518755242016),(762,51177326569086128661915355073256505350),(763,6247608626919592062976466960687140),(764,15385147558008749203492),(765,6936846558568276579038940627583052),(766,1071984270166769799),(767,37783101291024319976538160),(776,136902083084312),(777,13577312605485356417069),(778,11363433067675876753413),(784,1720443783642538031),(787,15238055567002373464151),(788,7785390789749957116052),(789,1044949476047364105),(790,11363649242107861958661),(791,1135039063399170220),(792,4612194973018398990361),(795,693316547372087957579322564630),(796,8855477612800938229929),(802,1720437186975457367),(803,9076883578784258318534),(807,9445818439365111021713),(808,131957436039342),(809,131407076245678),(811,14094924823110016024646),(812,1153058410180960425),(813,6491103964199566741502001280262176),(814,574473999819255121857583775766),(815,1616854396015837264),(820,1139528367697231896),(824,210014103650351),(827,34156213174251582665654304),(829,104465953792135),(831,563009331411771440),(832,37782510954693660795731988),(834,74357793388417197140459718),(840,1927607717301207090),(841,134702926594214),(844,117110136406169),(849,136904230830164),(852,15089733919008555704326),(862,3468379728164182761491),(863,77380144830941916288123055),(873,8449568166842102784136),(874,77380587606848379947810983),(876,130857387729111),(877,479164097754709432659233210419005488365593),(878,1116971875176751113),(879,419277059774614987902954369941925930410004),(880,107598382906348208862437427),(881,1139528367697362984),(886,262470492258846274375257702404),(891,106390084249001693230407705),(892,138555311210682),(896,6267574085787558647063809985314860),(898,14020088513050473963612),(899,14020088505352482988085),(901,3468280652822080651284),(902,15034130528),(903,2072801),(904,250079908047615781915729231880),(905,1032519373351505834276999733268),(906,28412966809682178847457300),(908,9335083926778918805640),(911,945818230016526467468202721324),(913,1540284404713701401),(915,8276163990502839726534314276036674),(917,881497936505247464562423439365),(918,1031448573777354916),(920,8523265054649974333602),(926,12618036868861837647879),(935,175926222905361),(936,15237506057473787895815),(937,127006345175209),(938,14020088513050473570349),(939,3209972179399069605907),(940,1751958533056086060),(941,1823994134176776196),(942,1842008532686258180),(943,139104865665236),(944,4501514520122959978537),(945,140754200363189),(946,9187347842952919793812),(947,1932097572630618144),(948,3547445),(949,141304224686144),(950,105016045478050),(951,1724914395437727776),(952,31133308234798268361678855),(953,3468379745757778149401),(954,1116971878934913049),(955,70126220694607953212260484),(956,136353803935839),(960,1040432680939077695),(962,3514649),(963,3547417),(964,14295769140),(965,1387141674538803220),(966,3350811),(967,7748727293939270622022410609287230),(968,3547423),(969,96725429056282854917668884),(970,3252519),(972,12617996332613679366151),(973,876630),(975,102770058275970783923052564),(976,3481897),(977,10330559516384881221654),(978,3547433),(979,32038858743756181790359570),(980,56829486886848996955495912120118861906),(981,4612194980714644938793),(982,1819512527466643500),(983,1842030525603495980),(985,14499618272979467206722),(986,14794766178158820032578),(988,107605761626495690282967060),(989,37783101282034715055530016),(992,14056905428455328612372),(993,8892375605099149762725),(994,3350845),(995,9482761497890326970464),(1001,3547457),(1002,563009333357953084),(1004,3252549),(1005,3318085),(1006,1837514832556367876),(1007,4259929636046356571905761915381018138847576130),(1008,3252551),(1009,3318087),(1010,851279296895164548),(1011,14942340130748496445506),(1012,1878068121400131634),(1013,4612235513113841639501),(1014,604186074354943536044874989709),(1015,3219805),(1016,3318097),(1017,267425577478387965482737369108),(1020,15101247574),(1021,695799682665346462352687833108),(1023,1261030437330010129),(1024,9335034403677772824780),(1025,309517654545131344502293037076),(1026,562997786539589657),(1028,13023815693936053395461),(1030,1020100375804530819952653279273),(1031,1261025489527685125),(1032,13577312605488041173069),(1034,959382182505652317),(1035,136905304703062),(1036,119861063303372),(1037,20771479621279251839931340023090495532),(1038,797205859360317472),(1039,1044962119492427926),(1040,954843394345042004),(1043,74357756485899307659444392),(1045,29319845718413225780183072),(1046,864771401797632064),(1048,1134987379439861884),(1050,34155733495824480477544465),(1051,3449189),(1052,3481957),(1055,1121524414547886164),(1057,3449191),(1058,77379554359468630516023458),(1060,519972228317361889616898506832390044205100),(1061,963853893275656326),(1062,479138177808791629520348145696749822427168),(1063,75264635322566711293943892),(1064,1121513967375269952),(1065,2271904730338006202848682145497134),(1066,614092615507860416647996309654),(1067,77378373745327715944538272),(1069,1121523312151003272),(1070,34156213174254881468710950),(1071,3481969),(1072,1860055372963520599),(1073,1661881595122647120),(1075,1860053722890649650),(1076,963850593599782998),(1077,1121530463808659625),(1078,684627416702812184),(1079,1008886589873487968),(1080,8117553797861740028052),(1081,136901815607429),(1082,9445872477612233072813),(1084,1715933587817988144),(1085,117107787350148),(1090,9445854497302611009720),(1091,864775251229179968),(1097,9482747981599390310574),(1098,1085494519158972589),(1099,1335320),(1100,5192923329947298464132501670740128),(1101,108210888628097960200814670),(1105,563017030140862529),(1106,6678514081137014407303),(1107,136905304703060),(1109,16912449560),(1110,279803767727882993844539785224),(1111,343045172178530189379176481680781819052197),(1113,1153058409308528824),(1115,548888),(1116,7859159753297432559769),(1121,309519165960660268824102510624),(1123,15089828501747556081668),(1127,14508622630536774728990728),(1128,68725987049537),(1129,9445818460808271995045),(1130,1950081180317696017),(1131,136905372770497),(1133,1153058410180968617),(1134,74356059178270146623193238),(1135,136354073264332),(1136,309514329408655926586499080214),(1137,121510330744965),(1138,846764701010518156),(1140,37480611406062145702838309),(1142,1932095923027591238),(1143,77378373745326615896096930),(1144,34155733495824480477560849),(1145,562165247730158334401667718816080211836994),(1146,1616859344019447902),(1147,563003285574426649),(1148,37783433323410446352719904),(1149,136901949825159),(1150,210015110283311),(1151,186922681524277),(1153,9187550532977523703905),(1154,1724914394565255200),(1155,1031448573777354885),(1157,8052809885368284702762095066890244),(1158,136349710737540),(1164,3813571725788089097428966604677465285943738412),(1165,1711436585125765173),(1169,9335174030108284944436),(1170,1860048775423770686),(1171,69217939977471082215030897),(1172,5132053817309384844316888987754684),(1173,118209849376915),(1174,262463238002884740209696759812),(1175,1787965337627713540),(1176,1445708812538994720),(1177,25692699239116721896062996),(1178,517249969098023311461261407400700556984364),(1179,463924643528040470),(1180,307041169708493863709477290050),(1181,8560320675682782093445),(1183,1044962122311188649),(1190,4612181467718551773204),(1195,1720443784716410974),(1197,562997786539687961),(1199,4949502222217606625727098387300374),(1201,12581165902558564524052),(1202,76473118411300978417803400),(1203,2474733777227801225469692737691669),(1204,115465624470678322979520535),(1205,14094852765515978039321),(1206,74356059164761546764370082),(1207,34156139337704901708029969),(1209,136349240836228),(1211,9003051565393433100421),(1217,96718677692073663508422681),(1225,127008962699430),(1232,1819512527936544812),(1238,11363577191111498047513),(1242,30528513261094473681895444),(1243,33248928320056223494045713),(1248,77682376317370772181418153),(1250,9187518986336165240994),(1251,6937277362911205783909408464011289),(1252,1265564827444174880),(1256,12618036870511105556559),(1257,1139548160517644476),(1258,1139548160517644349),(1259,309514329740841444447195701270),(1260,1107989974287294614),(1261,9187564047624696537257),(1262,210015110283326),(1263,1540282755446382614),(1264,779213455983067284),(1265,14021056788617746849869),(1266,210013029818430),(1267,170159794904020160678759362092146545410094),(1268,3416421),(1269,34156213174253781957345348),(1270,76473450493253093336817872),(1271,28412966809682178847457288),(1272,623997044287580282018906767544),(1273,136901815607460),(1274,14227767320),(1275,1031430429688086681),(1276,3383639),(1277,3416445),(1278,37783433305411993916112928),(1279,37783433354953239219109920),(1280,37783433323428041827393568),(1281,869298643609600052),(1282,1711436586065436741),(1283,41875631369449486008200257408884637864),(1284,8117549265121833009292),(1285,28412966877236173258014740),(1286,138552828133500),(1287,1540282755446104086),(1288,1531274456680013844),(1289,3383679),(1290,3137917),(1291,563000536795193404),(1292,37783433377478385121067088),(1293,228704928890905),(1294,76171514195195835093262361),(1300,136902083248192),(1301,12885590080),(1302,1253460),(1305,688152),(1307,1253472),(1308,786456),(1309,34155954825241364089143328),(1312,4501501003276764282912),(1315,176479804309566),(1316,3121461),(1318,1121523312150986902),(1320,3416405),(1321,29319919527918515348176916),(1323,29319919527919614859722784),(1324,194071185047614),(1327,3514721),(1328,37480611406061045989883948),(1330,19647332235247982129446932),(1332,210015110414430),(1333,3449173),(1335,14094852763866106617878),(1336,9445872508951535780027),(1340,175926222913561),(1342,562997786539589664),(1343,4501500985682430394400),(1344,4169459609949992132625),(1345,1112492474403037332),(1351,1724940787072729168),(1354,1116976830227316788),(1355,9445872508951536042172),(1356,1153060608666992819),(1357,16980549716),(1359,262470492037476332793191841836),(1360,16980549684),(1361,1098981675520925843),(1362,1107986675349504063),(1363,990898033041555609),(1366,125906699329705),(1367,1107989974287040659),(1369,1153060609606779061),(1371,633901773675207329297907171490),(1373,105015844151461),(1374,3416373),(1375,1153060609002676412),(1377,25692699239112873404039188),(1378,14362550358),(1379,1253462),(1382,1071984270166769830),(1383,1071984270166769833),(1384,139100570427540),(1385,139102516609205),(1386,13134568224770857803817),(1387,3137857),(1388,4058707070319363227680),(1390,4612194981816908349520),(1391,3514709),(1392,9297843613625530097688),(1393,9445854497302006636713),(1395,34155954870289456265691158),(1396,1153060607593250925),(1397,3383655),(1400,116010826121366),(1401,210013029646387),(1402,1585320401323089945),(1403,1531270607113969684),(1404,4612194985664729186352),(1407,1040432680804884615),(1411,37783101291024319976439840),(1412,1860038328989499414),(1418,279804976653788186213557207060),(1420,208915598639164),(1421,1720442135448969310),(1422,210015110225985),(1423,136901613223960),(1425,1531274456545517588),(1426,1044961022799683748),(1427,1540284404713799750),(1428,1711436585461653596),(1431,12987070831177568526401),(1433,1715924790516834369),(1434,3449175),(1437,1468220762757849127),(1438,175928370536496),(1440,1121498022241894424),(1443,623995533130310267332200071364),(1444,623994324093810174514053849224),(1446,1711436585461653564),(1447,3449129),(1450,37783433354950489835978772),(1452,136901345706132),(1456,193520556703769),(1457,13134545706772720951337),(1458,4501442454832206561312),(1459,10330568516986596392967),(1462,8296352310013454361379438493581316),(1463,1724931989905834064),(1464,4612122915425703395350),(1466,29319919527907518889558048),(1467,3514711),(1468,1544788004811014176),(1469,139100570427539),(1470,13134644792563942072388),(1471,4612100396326712680473),(1472,10920927384338698674214),(1473,139100570427525),(1474,8264956578477043122272),(1475,40546159957512829663711936759556907028),(1476,72846082459336082153635976),(1477,37783433354935644281241632),(1478,136903559659604),(1480,136900472635432),(1481,436896997308571656),(1484,3449113),(1485,4612100396326377136148),(1487,10921269684298993442854),(1488,1787965337157812228),(1489,12886466733),(1492,9187541525778134745284),(1493,9445818460800285515857),(1494,1121523316177813670),(1495,3579082729299831734292),(1496,633901471333153050184327233708),(1498,2398355975300804935697),(1500,117657945956485),(1501,8892402627796626964589),(1502,139101174407316),(1505,1098981675520925860),(1506,1116971880009179217),(1508,1783483730447679532),(1509,1711436585126035539),(1510,107606942186589563183054925),(1511,193520556802073),(1512,14610298737421724516418),(1513,15385147558010427047996),(1519,1116985627528806532),(1520,126035128889805808591347748),(1521,9002839869819446468756),(1522,11363577184513824161817),(1523,8707709976289488437393),(1527,131957435981998),(1530,27808430103891370167140360),(1532,1751936540138848260),(1533,14094852772111974023247),(1539,14020088513049668321325),(1541,1540284404713824326),(1543,69521019982594984262156422),(1545,33551491928950896100589612),(1546,761196308224704647),(1548,13577366650333441073200),(1550,1612350795918647366),(1551,9445602261634255175840),(1552,1657386792527913008),(1559,1040435979876712623),(1561,564567155771016743521914978452),(1564,9445872513900143747260),(1566,1080990368634101844),(1567,1720443784515035223),(1568,1022420481855627428),(1569,1022418282630906004),(1570,633901773785977887723682726069),(1571,1040432680938946695),(1572,9261364533069014925476),(1574,1040432680939102358),(1575,1108016912322150575),(1576,1612349146651205670),(1582,562997787680579606),(1583,562997787680579609),(1584,74357940782199960178442388),(1585,1116971876787560489),(1586,307042076661112988414421516332),(1587,68916667735239912647229591),(1591,210015110225982),(1592,15384967400829514850324),(1593,25389877416323669033009156),(1598,7859141737249454276770),(1599,1333157302144147492),(1601,869296994543485073),(1603,123314603042287727034376258),(1604,7822234720708013883476),(1605,29319919527918514005606420),(1606,307041169708493863709275947074),(1609,11806425149670160670752),(1611,60479649620016),(1613,4612122919274463871008),(1615,136348636086288),(1617,436899197338763296),(1619,1261054627055607827),(1620,9187505472788638302376),(1624,16644743254),(1625,936845490254913669),(1626,1107991623957389462),(1627,12987016787981436035104),(1629,25636380731),(1630,119996218156275477900427289),(1631,3137817),(1632,114857251049340192068108348),(1635,5111781310923520682971924176175264),(1637,1098981675319459988),(1639,1711436584052031547),(1640,3099395315889445421062),(1641,1098984424568430740),(1642,1139543212245655733),(1643,1711436584052072507),(1648,26125523834746536901935366280785028205212256485380),(1657,134702322122836),(1658,131957435982015),(1659,95509714830349899584135212),(1660,1441220604597854240),(1661,108312969494662),(1664,968380035508904086),(1665,14508622630536774728974344),(1668,134153372082324),(1670,75264524642103917297320087),(1672,1589788262325731336),(1673,14905446628855839596585),(1675,995413179688255574),(1676,981902380337037398),(1678,9445602263833815417007),(1679,563003285909766176),(1680,563000535318749216),(1681,1724914395572043808),(1682,4501428928088392564768),(1683,76473561164703735578198178),(1685,14942340134597927993410),(1687,1116972981131706408),(1688,12987070831177568526368),(1689,37782510954692559740600340),(1691,9445602263833815416977),(1693,29319919473846178935898120),(1697,123314344747336099095494722),(1698,29319919527918515347783700),(1700,1612420065151172646),(1701,11363649248705133256724),(1702,10330613552982870097937),(1703,37783101291041914310328352),(1704,14020088513050138124341),(1707,981902380739747991),(1708,693271812246240726328182636550),(1710,4612194984565821653040),(1711,9445872513900143747292),(1712,9335137974922450845856),(1713,10920936384940078211079),(1714,29319919527919614859411478),(1716,57729786978337790957453332),(1717,1720437186975506497),(1719,309514329740872988338164072470),(1721,604183654732200676539210301572),(1723,562165247648998981496703378317034425663532),(1726,9445854496202495418552),(1727,9445854496203099398328),(1728,77380587593332631719485585),(1730,1121526065091354820),(1732,1121523316177813639),(1734,12544200348022960726041),(1736,1720437186371412047),(1738,77378373745327715944513681),(1739,4501514520123564343376),(1741,9445818463007429894320),(1743,1031425481885761669),(1744,1603340847884836900),(1745,4612122917624860639254),(1746,633883637721715640168799756436),(1748,4612194980714980483113),(1754,70126147096801536703266948),(1759,9187347846801680384148),(1761,16980025497),(1762,1080994217999245484),(1767,12987016787982039588881),(1768,175926223011865),(1772,1135039063399170237),(1774,13577312605486631624745),(1777,4058720597062372016160),(1778,7674768869354546274440),(1785,11363649242107862130708),(1786,9335174032860353724600),(1791,1031425481885646996),(1792,1098981675319500948),(1793,1121476580557750368),(1795,136900472733736),(1798,131957436039345),(1801,1040435979876712614),(1802,4612172460519766794272),(1803,887308094182588581),(1806,4612181467719021535264),(1807,1139543212715376833),(1809,15385147560759206117436),(1811,6789122479188201341073),(1814,562997787881906198),(1816,7121298999747529801873),(1820,131957435982001),(1821,1855542426883342372),(1822,14093875484396838723671),(1823,12544348973408069525524),(1824,1031445275242807444),(1829,1540284404713799702),(1836,4612194978517433884692),(1837,1657386790648406055),(1840,36876406926330942429200416),(1842,210014103625815),(1844,11806353092076257017881),(1846,1022438075987951764),(1847,1585320401457225760),(1848,8560118009301033877639),(1851,9482747966750479745108),(1853,139104932995241),(1856,8276094660117651752209828521984032),(1857,12876304794493026664514),(1859,8412679160296561352741),(1865,9076667380160198443158),(1866,8892402627796626940069),(1867,4169428086951623770150),(1868,1333091880732368901),(1869,32038674249289998237229062),(1876,8560118009301034123397),(1877,1062184593820167800035664404501),(1881,58337681387912967446872224),(1883,188022327492633),(1886,1139543212245418148),(1887,11363487112520941248532),(1888,74357424264358696855126184),(1889,130857387729065),(1891,9076870068535266394247),(1894,604186074354943536044875022504),(1895,210013029638203),(1897,14610330271413866733609),(1898,119688268305299409180672066),(1899,7121289988698641997972),(1900,1860055373164896318),(1902,9003096605238199337156),(1904,1112516666678870180),(1906,210014909087841),(1907,227056533823513),(1911,562997787881906201),(1914,1603336999258267693),(1916,1711436585126027349),(1917,15089914069593136472110),(1918,8892344059559182352544),(1921,2150190453584401461496005454520324),(1922,4612122914324849532953),(1923,13577312604387119996969),(1927,7674566190327676338309),(1930,74356280539201229489848452),(1932,8264952076524132671509),(1933,1878099459092267090),(1940,815235105438089240),(1945,106115691282594),(1948,9076897063741395484820),(1952,1040435979876712617),(1960,2535563671855448907461402672087084),(1961,3579082729299831341076),(1962,77380587593330983257538729),(1974,136905304703000),(1975,138555176222744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287e2b985f91049 0x167c3f6824b0299 0xfbc2a28a0704a2 0x160c05f85e1016e) (w 0x1d2c32c84f70b92 0x1ad41d2856b032e 0x10cc5034251822a 0x1be411682270d0a)) (q (w 0x45436382510d62 0xb5c2e485831206 0x15ac0cb874b0cb2 0x1a12116c6b5074a) (w 0x8b421e8437069e 0x1ad436385310602 0x13ac0cb85c90b06 0x27347828984845b))) (q (q (w 0x5d43748b8a84a3 0x94612888c8869f 0x148478281471161 0xd3a0a3c12b074a) (w 0x51c45d890f0532 0x36140dc80370c02 0xfd44bb8251141a 0x140c27b81bf09d6)) (q (w 0x160c35a8197045a 0x51e08a812b0b92 0x162a0cbc7871979 0x51c27586e30532) (w 0xc9c0df80ba845b 0x2ee2e486b5045a 0x205a0dfc5bb0259 0x51c08a81050176)))) (q (q (q (w 0x4da05dc4f70a06 0x4540a380bb1cf6 0x51e0678e3e8177 0x30fc4448a511452) (w 0x254c2758943045b 0x276c2818137116a 0x18cc08a812b11ae 0x2ec2e485831206)) (q (w 0x4141168952869f 0x18cc08a812b021e 0x8b62e485831206 0x28b445980030e95) (w 0x15ac11688b50652 0x10de2758942845b 0x2ee05d834f045a 0x25e444f817311c1))) (q (q (w 0x148426c8be4845b 0x22742a788f089b3 0x29411684d9121e 0x283420b81990406) (w 0x16041fd812d0692 0x3cc300845708a6 0x3b345038bad058e 0x77c13d8c4f103e)) (q (w 0x1ad436382230262 0x4ac19188b30e6e 0x160c48184f7022a 0xefc0a440a58b92) (w 0x2fc05bc0b7061e 0x10ec16b86b1017a 0x15ac35a86c707ea 0x240c19188b30e6e))))) (q (q (q (q (w 0x89c1d885c90b06 0x10cc6c48a07168e 0x13dc052889317de 0x160c48181150d6a) (w 0x1cdc1a783390b92 0x29605d83231166 0xc8c19c89c50c71 0x355c02580b6817b)) (q (w 0xec435884eb0976 0x10cc21e8a07044e 0x4543638c4f1126 0x2f427b83390ad6) (w 0x22cc39b85831206 0x12e35a85c90646 0xfd44bb83fb115d 0x14c445e886d06a6))) (q (q (w 0x4ac2c185a90a06 0x1ad42e48f6f022a 0xc8c4598737017a 0xc1a05bc04b05ae) (w 0x6fc2e0868508fe 0x29402589f5016e 0x2ec19180bd09ee 0x160c3638903069e)) (q (w 0xdc0a6404b8b92 0x189411a81bd06a2 0x2d1c2f0845b0b02 0xdbc2088d850692) (w 0x1ad4363818f0b7a 0xce408a85c90b06 0xc8c459873711ae 0x82c5dc81bc814b)))) (q (q (q (w 0x36141a48b470c4a 0xce42e485830d6a 0xc8c459873711ae 0x3b9c3fe40b7822a) (w 0x18cc05b83e3098e 0x25ec06784a7014a 0x4540958a39021e 0xc8c45987431316)) (q (w 0x3542052c4eb09ee 0xb8c30080b78d12 0x6643b488810b3e 0x131c499880715be) (w 0x2ee1b080cf094e 0x268c4a28631117d 0x2f605284fd1226 0x2f405fc4fd134d))) (q (q (w 0x13f44c540bd8096 0x12c27580bd025b 0xca428089f0817b 0x2f602580a5017a) (w 0x28b40a4c0031315 0x414096418f8a02 0x45427580bd031e 0x45409b40bd8096)) (q (w 0x63e1b0895a826f 0x138c4a288bf1316 0x45409584fb09e6 0x6fe09b80bf014a) (w 0xba478c84ef0695 0x220c43b87691426 0x25ec1b086e91aa2 0x3542105c12b128a)))))) (q (q (q (q (q (w 0x13f4105422d9492 0x36141a486010332 0x4dc05f80a5022a 0x2ec51c420b837e) (w 0x25ec2e486b51316 0x6fc27e89450b06 0x2fc10583e3014a 0x13ac08a812b026e)) (q (w 0xf72025c04b017a 0x3b0c4ed86390a62 0x160c2e4804b064e 0x38e42b2404b8d6a) (w 0x175c363893f0b7e 0x3d02052c1d9064e 0x8ba05dc6ad1746 0x2ec1628bb907f2))) (q (q (w 0x10cc0ec83390786 0x2ee3568c4f0ca2 0xce4398849b0389 0x4de52c8572817b) (w 0x93412583bf11c9 0xf8405a80bd1746 0x2ec754820f15fe 0x1b1c27b81d9189e)) (q (w 0xcc446d84fd0a06 0x2943568f4109d6 0x2f205dc3270bae 0x85405a824304da) (w 0x105c5dc877710b6 0x3d0405d8acf0816 0x13ac19880a50d5a 0xce446d850309fa)))) (q (q (q (w 0x2960ec83270bae 0x1a4c49f8cf50b7d 0x175c36380a50d2e 0x29602581d9064e) (w 0x2d5205dcb7909b5 0x14843748e150222 0x6fe69583a8817b 0x27fa105c761153d)) (q (w 0x2d02117c6eb0a8e 0x8b4171424b8652 0x8b61b0868f0d0e 0x30ba05bc0b705c5) (w 0x2844d1426d8742 0x1d9213dcf6d123a 0x3ec136895f01de 0xb3c18e86b90672))) (q (q (w 0xb1613d84d31eda 0xc1e3a585d50ec5 0xc45343318df6 0xd2e1ab895a8693) (w 0xb141a483311399 0x10144a7427b84f6 0x4ac50e89a2858b 0x2941a484fd04f6)) (q (w 0x21441243318096 0x15441b08521165e 0x2324202894f145a 0x24744d189af0662) (w 0x273427e827b0256 0x205c02580a50692 0x36a408288cc810b 0x9ee460824b117a))))) (q (q (q (q (w 0xa44908f051721 0x29445889091222 0xc7409583230652 0xd2627b8a0c8663) (w 0x4ac6d4834f8052 0x4ac0678329171a 0x1d742d74351863a 0x2e6452f806d0753)) (q (w 0xd8464987cd0fa2 0x26ac4c680291366 0x32c0ba832906a2 0xd4618e812b018a) (w 0x25646d4802912e9 0xc4a1d8c12b12c2 0xca41a743bf890a 0x16342d7434f863a))) (q (q (w 0x1f445cc8a5f0787 0xd844d58c930f9a 0x5d4095834f1b52 0xd3e194831d0762) (w 0x1a342c882e107d1 0x27a42148df30c0a 0x1f243e58a13157a 0x24b41d942e18f36)) (q (w 0xa6408e82e107bb 0x5d458a835f0f36 0x112170c8ad00d2 0x37cc36f83b30596) (w 0x1e1455e87a10fa2 0x2c5414c877f0f06 0x196a022c06500d2 0x1ef455e87a10f96)))) (q (q (q (w 0x2fe43ac82cb05ca 0x2c541af83590532 0x20bc3e983dc880b 0x47420287d705c2) (w 0x22b40348065008a 0x2c541af879b0532 0x3a1c4c6804582ea 0x12c1d88351069e)) (q (w 0x4ac1948085014a 0xf0a170c331063a 0x10a43bf882502d2 0x254c301893d1296) (w 0xca44288029010a 0xc74095804b128e 0xd3e17083230662 0xb841a780cf1451))) (q (q (w 0x9ec18e812b0646 0xca4042804b0662 0x9ee275831d0256 0xdb2170c0a10255) (w 0xcc6167887304da 0x1f04412872716c1 0x1d843d781a10852 0xd742a786030dd2)) (q (w 0xcd21a7c7ab06ca 0x302c61f89df009a 0x222406480d10a9e 0x14845f088031016) (w 0x1ff40e18860866b 0x153c2538147019e 0x26cc16e81478dd2 0x13dc4c6897d0006))))))) (q (q (q (q (q (q (w 0x180c25383348387 0x165450283e885bb 0x7da19ac9e913f6 0xcd43ce880b0f32) (w 0x1f645d0806501fa 0x3141b2835d1792 0x25541a787ab0196 0x1ba43b082dd13ea)) (q (w 0x6842a780ff0c06 0x7de281810481ff 0x13dc16c80ff141a 0x12c04284eb0386) (w 0x33c022894281ff 0x140c6be88bd0e6e 0x70c0d085d50d66 0x25e44ac804b010a))) (q (q (w 0x116275827b09ee 0x15f448186331dc9 0x222443e88370b1e 0x1ba42908be11652) (w 0x25e40228a0d0c06 0x68427b85d501fe 0x12c04284eb0386 0x3fe0fb8910808b)) (q (w 0x13dc487814705f9 0x11448880ff1242 0x13ac04280a505b2 0x243c3dd8920808b) (w 0x245418284f70dc6 0x2e4207fc8b102ea 0x30c0b480fb1416 0x24241988d73060a)))) (q (q (q (w 0x244428188b101fe 0x3fe16786b90672 0x28605085031179 0x291a0e1c669060d) (w 0x268421783b30de2 0x340c03480650eb6 0x32a44f982370332 0x2b44061852f0712)) (q (w 0x25540ba82990a9e 0x1d2c00189411302 0x140c0e185d50ec6 0x70e07f84f70142) (w 0x27ec447871f1981 0x7de4c0880b16ee 0x364466085710961 0x284c52f887f13ca))) (q (q (w 0x163c419883b1072 0x7dc26b868b095a 0x180c2a786e90ec2 0x25f44c0895501f6) (w 0x1cdc5068e5913ea 0x8dc0cc85d50ec6 0xdb40618ca913e6 0xe94198826d1ae6)) (q (w 0xce427b80a10386 0x4ac07f82cf0d72 0x12c13d84eb008a 0x11604284fd014a) (w 0x28637d83a5060d 0x38ea07fc4a716a9 0x15841c7857d1aee 0x149425c88fb0a62))))) (q (q (q (q (w 0x25ec2538b550a3a 0x8dc0cc85d509ee 0xdb40618ca913e6 0x2844a2826d0eca) (w 0x257419c86030dd2 0x262c167899b133e 0x269c00186a28143 0x286275898b0142)) (q (w 0x2fec76a80051741 0x12fc275898b16ce 0x25742d4859507ce 0x2224405877f133e) (w 0x2ca42928ef90852 0x266c30181a10f82 0xc341c78848800b 0x2f9436f82c7038e))) (q (q (w 0x2ca4002883d0ed2 0x1eac48d83650dd2 0x10a43e0879d1112 0x180c28188bf1e32) (w 0x6844cf895d0d8e 0x244c4cd80a10256 0x286275898a800b 0x1a8c00289a70006)) (q (w 0x13f402580a5010a 0x59c45f4005808a 0x269c08280a08387 0xc8c09589451b52) (w 0x244c0028329063a 0x13f404280451336 0x28e2002c04b014a 0xc04d83610a76)))) (q (q (q (w 0x13ac4c581e712f6 0x13dc025899b0342 0x2164ad88be808b 0x195402280ad1289) (w 0x38b45164045800a 0x262c04280f30137 0x23ac1b084eb149a 0x1144898e7b017e)) (q (w 0xaec08c4085800a 0xc9c042894510d6 0x11600280451226 0x2160ec89c10b7d) (w 0x2b3c70080b51e29 0x1d4c167866d0eda 0x2cd426d40a18346 0x2c742b083fb1116))) (q (q (w 0x2d4084898b03aa 0x28410a805107c2 0xb40d180f3010a 0x19543e388eb03b2) (w 0xc7436386b90b5a 0x173c3b18741128a 0x19ac05488a0805b 0x14402a8acd176a)) (q (w 0x3c5445f839903c6 0x30c05a812510de 0xb3c475804b1ae6 0x251418e86c70d72) (w 0x244c2e787630e82 0x14022812b005a 0x262c04d810c80ab 0x21cc1c281df1a1a)))))) (q (q (q (q (q (w 0x3cc02a800d0016 0x1f1c3a0894511d6 0x16b432a85cf0ec6 0x14022812b063a) (w 0x311c0758b8480ab 0xc7435c86c718c2 0x3c542fe4085859e 0x23ac6b980b510de)) (q (w 0x30bc1c2409b859e 0x19b404d88730eda 0x1d04016808500aa 0x1ae418e82cf0ec6) (w 0x1b1c47580450256 0x13f400285cf0096 0x1160b3870a805b 0x6342b98a0113cd))) (q (q (w 0x1ba42a78c3f0c42 0x220452f88771426 0xac4633885a80ab 0x15946268409082e) (w 0x140c34b869b0b82 0x1b1c19381d90cb2 0x142e787630096 0x33c7a98942810b)) (q (w 0x30fa04dc5211e0a 0x25e40ba83610ede 0x25344a140a19456 0x284052cf05019e) (w 0xd842fc88888143 0x22d40d08521187e 0x22c44608a33117a 0x22741a38d508153)))) (q (q (q (w 0x5d4374829700aa 0x25545158979121e 0x9fc052897d1302 0x16a410180a90142) (w 0x1d8c09586550096 0x1a5c4818633010a 0x1acc35b8a0d005a 0x13ac28180050b9e)) (q (w 0xe443d78d4280ab 0x20bc75f84c5088a 0x2af45288a130fa2 0x1dfc3be87850f0e) (w 0x48c344868f0592 0x2860ba80cf0e22 0x1efc01a81131be5 0x19242d340a98fa2))) (q (q (w 0x1c741bb84dd0daa 0x1e8c07982b50a2e 0x2a43c28adf14be 0x227c2508d8102f2) (w 0x284034806500d6 0x25e442880cf02ea 0x239c3cd898d12b2 0x283408286690dc6)) (q (w 0x12c36384f709d6 0x173c3b1812b005a 0x1546bf8329010a 0x3c145c640a1800a) (w 0x1546bf802d10a2 0x173c3b1812b0142 0x22f2054c4eb000a 0x35fc19480a909d6))))) (q (q (q (q (w 0xeb2054c00500aa 0xd4c5fd84d7009a 0x34440588890a9e 0x129c5cd85f90192) (w 0x6841b08a330a42 0x16a445888c10496 0x1d8c095802d0096 0x35fc19480850b9e)) (q (w 0x2a4050800500aa 0x294c5d580bc809b 0x33c253809b014a 0x2162a784d30a42) (w 0x2a402681e51456 0x1546bf83230142 0x142e787630256 0x23dc4a0404d805a))) (q (q (w 0x250c016873312a6 0x14026874109d6 0x1343a0861109ee 0x3c141704055800a) (w 0x153c1828979117a 0x2860758c888137 0x30c79481751a66 0x3184623809b071e)) (q (w 0xb41e08a4d13b2 0x1b1c16780550e82 0x1ccc2758a0d0a06 0xc7427b8005009a) (w 0x3ac434409b8096 0x3cc06180b51ea6 0x155c59740a98a42 0xd5c58c888114be)))) (q (q (q (w 0x2d629082cf05ee 0x14442ab816f1ad1 0x148405a80c30152 0x35408d40a9859e) (w 0x156c3bd8001008e 0x12bc26d84650f6a 0x1974445877d166a 0xe3c18489dd0c4e)) (q (w 0x5d45008da3109e 0x26044aa897d0a9e 0x3cc054897913ea 0x13dc50686e90136) (w 0x16a416c831d09d6 0x1ccc01685cf0096 0x11e02a8005009a 0x260c025cad713b9))) (q (q (w 0x13ac0f28a0c8137 0x140268733005a 0x13dc023812b00aa 0xb61b08578800b) (w 0x1602686d70009 0x11e16980df05f5 0x25ea026c547012d 0x1d5449a405583ca)) (q (w 0x2a61af850e812f 0x25ea05ac52111a1 0x39448740bd8292 0x436071812a81ab) (w 0xc62089c01107d9 0x4aa08cc01b002e 0x5c0894125870a 0x52627589108227)))))))) (q (q (q (q (q (q (q (w 0x59e27b84eb12f1 0x25e20c6c35914c9 0x111c33341a39e0a 0x153c4bd41d595aa) (w 0x92e15c8d3683ef 0x2d3213dc3330255 0x104a15ac957142a 0xb7633086670892)) (q (w 0x286443b848b11e5 0x15fc31a86030e0a 0x3d4459443058dd2 0x197c3ef430793f6) (w 0x8a418285230ada 0x180c374857f12ae 0x129c4b38e58860b 0xc12184c6e90a42))) (q (q (w 0x69c07043058c6a 0x4aa0d3c2950c0e 0x19540564319865e 0x13dc184890e8653) (w 0x1448b82fd0292 0xcbe5b7895685fb 0x247427e82fd1225 0xc48742fd8652)) (q (w 0xbf4490814909ee 0x1ba42ab8a4085fb 0x285459443318c6a 0x1a1c5204305860a) (w 0x5f415f8de48667 0xce640a812a866b 0x2a7a09fc695027d 0x17442e143478952)))) (q (q (q (w 0xd46684812a869f 0x4aa1a9c6331775 0x24241b080ef81de 0xbf4468890886db) (w 0x243c1c2c9210a42 0xb2412d89188723 0x146c4c183b50d1e 0x27e43e882e30f26)) (q (w 0x1df43c28abd011e 0xeb60ba83610efe 0x11d407986cb18c1 0xec635c82fd1212) (w 0x38c09583611735 0xbf448489210a42 0x12a06ac0d50186 0x24246e883990aae))) (q (q (w 0xe1448782fd06da 0x12e06a88b11242 0x1dfc1d68523011d 0x3562718390811f) (w 0x27f2071c2d30255 0xec2169c6eb0a36 0x129c29088f7163e 0x13ec487436d8256)) (q (w 0xd2c17b436d86da 0xdb4458831d059e 0xbf4484812b0d72 0x244417e890903ca) (w 0x12e490804b01aa 0x312206ac8730255 0x72433242fd8d2a 0x1cec1c0434b8c7a))))) (q (q (q (q (w 0xcb6196812a86db 0x4aa0d5c1ab0255 0xbe409542f585ea 0xbde17b812a85f3) (w 0x4aa18ec31d0255 0x3a4095437986f2 0xbee17d812a81d3 0x4aa179c2f30255)) (q (w 0x36c09540eb81d6 0x36606c812a81b7 0x4aa06fc0df0255 0x1ae409540f181e2) (w 0xe16362812a8703 0x4aa1c8c6c30255 0x6c4095432b8656 0x826104812a8363))) (q (q (w 0x4aa18dc31b0255 0xbac09542cf859e 0xb46168812a85d7 0x4aa1b9c3730255) (w 0x6cc095437586ea 0x6de0db812a8367 0xcf20ddc1bb0255 0xb640de433d85b2)) (q (w 0x71616c81c4837b 0x4aa176c2ed0255 0xe2409542f185e2 0xe1e1c3812a8713) (w 0x4aa1d6cab30255 0x2f0c09543b195c6 0xfb65c1812a87bb 0x4aa202cb590255)))) (q (q (q (w 0x21d409544118ec6 0x10be5f1812a8827 0x4aa222cc610255 0x310c09544479882) (w 0x11d6622812a88a7 0x4aa24dccf30255 0x340409544a9996a 0x12ee5de812a8963)) (q (w 0x4aa25fcccb0255 0x31f409544d999a6 0x138e47d812a89bb 0x4aa277cc330255) (w 0x369409545019b7e 0x14466cf812a8a1f 0x4aa297c2d90ad1 0xb646da453b954e))) (q (q (w 0x151e6ff812a8a8b 0x4aa2adccd50255 0xb6470b41cb8396 0x16602c812a8acb) (w 0x4aa073c0e70255 0x3ce409545699b86 0x16064fb812a8ae3 0x4aa2c5caad0255)) (q (w 0x2a0c09545959dfa 0x16b6551812a8b4f 0x4aa2ddc9650255 0x2dec09545bd95a6) (w 0x4ee09d812a8b87 0xa21e2c3c50255 0x1c64095402985b2 0x5660ac812a8b93)))))) (q (q (q (q (q (w 0x4aa082c2d90209 0x22e409545cf9dae 0xb6616c87e48bab 0x4aa2ebc8a50255) (w 0x103c09545e190e2 0xbbe177812a881f 0x4aa25cc4b90255 0x45409545f9924e)) (q (w 0x17f64b6812a822b 0x4aa20ac4150255 0x1a6409543ab8756 0x189e314812a8c4b) (w 0x4aa023c0470255 0x28409543f387e6 0xf9c57b862c8143 0x131c3478be48257))) (q (q (w 0x8e012802307cf 0x131e4c3800512fd 0x18a62bf86351135 0x462316c19b05d1) (w 0x2ea208cc5350a7e 0x176c61c86170d4a 0x19461d288508c73 0x6fa30ac0cb0c29)) (q (w 0xc4c746598fa6 0xdcc17d465b898e 0x114c2d1465d85a2 0x2af44fd80b688a7) (w 0x11602288ca816f 0x17b41d883c508e9 0xf161c1832b0e6e 0x2e8432fce6f17a1)))) (q (q (q (w 0x542088c0cb0222 0x29443cf41518006 0x186476e4661957a 0xcc04843ef87de) (w 0x19ae1b08d168c33 0x19b600284c1131d 0x1a162f281b30b41 0x262a349c0b512f1)) (q (w 0x148418246958092 0x1a5e1c483dc860b 0x250a34cc2cf0b01 0xd8450b466b8cd6) (w 0xf7c24984068d37 0x64c25a81130a8a 0x81a1efc5dd07e2 0x3bc720420781de))) (q (q (w 0x12d42598112880f 0x14c02883148d47 0x16c02e46b1884a 0x186c0db85a080b7) (w 0xf7e25983de80bb 0x1ba4520835313fd 0x16e02d86b086a7 0x148c3c38b35138d)) (q (w 0x2344448888b0a16 0x28ac2ab89dd18be 0x64c02d838f1e66 0x26944e184bd1466) (w 0xfc4770805d09e2 0x13844cb83d71376 0x177459286ad09ee 0xd5c59985b68d63))))) (q (q (q (q (w 0x1aac19c8973008e 0x16dc3b38880808f 0x11c07882fb06ae 0x28cc3608a2b02ea) (w 0x1ab42708997097a 0x1ac419c85a10c02 0xfc427884f7134a 0x16de2ee8b250d56)) (q (w 0xc5c254884b0a8d 0x1ac42db86b9881e 0xfc477084f90326 0xfca2dbc5dd09c2) (w 0x30c32e46b191c6 0xc540ee8d4d046a 0x27741c7812101e6 0x20bc41187871426))) (q (q (w 0x1ac0b9854f0aee 0x7762eb891f1466 0x77435c80471455 0x108433a88a90d62) (w 0x16dc24284a10926 0x168435686ab0c02 0x64c25e8ee1164a 0x13c44d284f90d82)) (q (w 0x17427084f7132e 0x81a023c3f10bba 0x126424985670d46 0x153c4ff405d89ee) (w 0x28ac4cb81750dd2 0x12f451985170f12 0x138427b84f1134a 0x39042528c5e83bb)))) (q (q (q (w 0x77425e8a3301de 0x13844cb859d0c02 0x1b041f885dd09ee 0x7743c4895083bb) (w 0xaa433e41dd89ee 0x103c18b8059104e 0x1a0a02cc2cf022a 0x28ac0ba8749103a)) (q (w 0x77434f859700b2 0x12f4519819300ba 0x13844cb84f1134a 0x11c0d986fb0bba) (w 0x13843bc404789ee 0x16627b84f1134a 0x20bc1fd87870c6d 0x1c8202ec5730176))) (q (q (w 0x15043608e4105e2 0x3af42ce86a50d56 0x1b0402389cf0c2e 0x11e27b85dd07e2) (w 0x2ee1b081750af1 0x1ba42a7816913fd 0x17741f885a10c02 0x13c44d284bd1466)) (q (w 0x273c28b84e1132e 0x14320eec4f70a82 0x6f44fc873d0eae 0x208c133818b0f5a) (w 0x29041ae83650576 0x15e41a9857316ca 0x270c4b8865502d2 0x159c2a786e90332))))))) (q (q (q (q (q (q (w 0x22a20c5c8df08c6 0x12040b18173014e 0x90c74a824d06a6 0x14fc2b388df0316) (w 0x177428b854f0a6a 0x13c44d284bd1466 0x273c02384e1132e 0x29e0ee84f70a82)) (q (w 0xd840ba8551143d 0x7740cc80a71456 0x28cc28b8541139e 0x265c27889a5097a) (w 0x29e02384e109ee 0x390473683ef0d45 0x77605383f10d82 0x241c5dc833d181d))) (q (q (w 0xfbc09783df0016 0x390473681dd0d42 0x1b040c9805904fa 0x13844cb84f907e2) (w 0x26945198175014e 0x11c1b084f109ee 0x7fa005c4bd1456 0xb6408b83af071e)) (q (w 0x1c844ea80370f96 0x1a9473687b7157a 0x273c30b859d0bee 0x1b0451581750016) (w 0x12f451985dd07e2 0x13dc4cb84f1134a 0x664053804709c2 0xdf439d8f5480b3)))) (q (q (q (w 0x25cc6978e70822f 0xaec268831f03ce 0x17740538059036a 0xefc02d41ff89ee) (w 0x81c1dd8278840f 0x31bc65f811c840f 0x90e1c780fb02d2 0x13444b982071d81)) (q (w 0x1674356869f0446 0x6f444a82430c36 0x7fc2a28e410186 0x17740538117139e) (w 0x11c02c86c107e2 0x13c44d284e1132e 0x81e27b84bd1466 0x2f443c387571215))) (q (q (w 0x146c291881302d2 0x10941fd818b164e 0x12cc1f784630926 0x390473681dd094a) (w 0x7c01b81b9005e 0x273c0ff891f040e 0x1b040cc8059022e 0x12f451985dd07e2)) (q (w 0x13c44d289c312e2 0x11c27084f7132e 0x1b7469d4037814e 0x16602d84850942) (w 0x269425e81691465 0x16208bc4f109ee 0x3b44b9854f1e66 0x247c061899701ba))))) (q (q (q (q (w 0x12f45198193022e 0x3b8427084f1134a 0x39b42d0861b0d5a 0xfc42ee8037164a) (w 0x10c202cc4f7014e 0x23c40589d10b1a 0x2dc116851b0a46 0x28ac0ba80bb06c2)) (q (w 0x12f4519891f00b2 0x13c44d289c312e2 0x26ec02384e1132e 0x13dc75e89cf07ae) (w 0x39b406185a10c02 0xfc42ee8037164a 0x2c4e74047814e 0xfc401b84f71d7a))) (q (q (w 0x24ec2688bde8017 0x64c799831f061a 0x2c943568ee109ee 0xdc2d0861b014e) (w 0x11c15d85dd07e2 0x284c537400b8016 0x5a41d3403793f2 0x172023c4f91196)) (q (w 0x265c4d2855101f6 0x145c29c84230842 0x1c418084d109c2 0x232c00583f100ee) (w 0x2bd202cc04709f2 0x13844cb80fb1a22 0x145c02384f91196 0x1760308539134a)))) (q (q (q (w 0x30c1d3848d0625 0x265c454800b1396 0x13e4465805909c2 0x9c30c8b24814f) (w 0x29c7368a090846 0xfc4360805d09a2 0x9e21e843300b2 0x1764d2848d0a59)) (q (w 0x53c03a82d906f5 0x1674017845f12e6 0x39b421186a3164a 0x13441f886c11c82) (w 0x9e00580270232 0x9c06184f100b9 0x16445484e1132e 0x13e4465800b1396))) (q (q (w 0xc42013c061008e 0x14403a8053067a 0x150401689ce80a3 0x25ca016c9510a2e) (w 0x134473680ed00a2 0x13c44cb89a5005a 0x11c27c83f109c2 0x2d1a016c6ad0d3e)) (q (w 0x34bc268853f0a82 0xbc12781bd03ce 0xb42118b250b3a 0xb600583f10d82) (w 0x1b043428dd90411 0x12fa028c00b07e2 0x233a029c5971bb2 0x14c2d0819901f6)))))) (q (q (q (q (q (w 0x146028891f0532 0x38c29f8541168e 0x272c1f886c109a2 0x11c27c88cb0016) (w 0x13844cb895100c2 0x14e211802d01de 0x15045a386ad00a1 0x272c1f886c10a7e)) (q (w 0x11c27c88cb0016 0x13844cb895100c2 0x146211802d01de 0x1804697896f1151) (w 0x167409d80710332 0x14473682ef164a 0x13c421189a500a6 0x272c1f886c10326))) (q (q (w 0xb407784f91196 0x1544049402d8016 0x232c270899701f6 0x1234030804709f2) (w 0x5f4454800b1396 0xb40138181134a 0xb620184b0804f 0x2bc4028c0f31c95)) (q (w 0x27e45a781f3038e 0xa6464987c90f9a 0x6640d98357123e 0x129426583ab05ee) (w 0x272c02386c10d5e 0x265c3c489510016 0x101c27889a509c2 0xbdc1ab882a80a7)))) (q (q (q (w 0x145c02386c1059e 0x1e244a8829900a6 0x13c44d2800b1396 0x2d2202cccb101de) (w 0x179434285c908b6 0xfc40298059123e 0xbea029c0270016 0x116c6ec8059899e)) (q (w 0x16638b805880bb 0x1a1439686ad00ba 0x2c1f886c10366 0x376407782fa80bb) (w 0x116c00586c100b2 0x6dc2a0862e80b3 0x16622d800b00b2 0x24e35682eb1649))) (q (q (w 0x26ec18b84c112a1 0x24c02c859d0b06 0x2c4e583f10d82 0x247c27889a500a6) (w 0x153c6a7405980ba 0x272c28b89a500bb 0x13c44dd8047139e 0x172c27089970016)) (q (w 0x1662a080590127 0x7cc0e3805110a9 0xe3c1ab82fb0332 0x254414c83b31926) (w 0x1e843be89f9123e 0xc5c3c287d10f06 0x273c6d1839480a3 0x121402d85990e42))))) (q (q (q (q (w 0xecc2bb8e6f071e 0x204c4fc87d31046 0xfc4573855109ae 0xa6435389c312e2) (w 0x1a84252831712a2 0x14c27089971376 0x247c27c88cb008e 0x6ec4b9800b1396)) (q (w 0x12d435786c105f6 0x3ec02c80ef1c82 0x13e446584e1132e 0x3a642578c7280b7) (w 0x3c1c46183c30ada 0x27e45a7885f14be 0x1f343e787d10c02 0x324c2d289cf0f92))) (q (q (w 0x16c1ab82ed0712 0x1b418b89510532 0x25c436084bd00a2 0x232c02980471386) (w 0x272c270899709f2 0x1a841f88e6d0016 0x3bc72084a50d5e 0x1a8a028c91f00b2)) (q (w 0x3b1c212825908f2 0x64c2e582ef0816 0x1a8400583f10d82 0x6cc3964053896a) (w 0x3904736805300a2 0x16401383f101de 0x1b43544051874e 0xd544e340538b1a)))) (q (q (q (w 0x26ec02e8cb080b3 0xfc43608b470b06 0x273c1d380471396 0x24c29f800b0a2e) (w 0x55c032836880b7 0x24e07d85511726 0x208c053c0530b5d 0x2c9c40989f90f0e)) (q (w 0xfdc720891f094a 0x102c268830101da 0x172c5a3825907f6 0x25c41f886c10b06) (w 0x272c01380471386 0x265c02889cf0016 0x232c1d3805b09c2 0x203c1d440b789f2))) (q (q (w 0x247a05dc78514be 0x25cc04980ed08da 0x25c401f800107fe 0x3ec6d189bb1386) (w 0xe9c00589cb139e 0x265c05b84f91196 0x16c268804709c2 0x55c01083688003)) (q (w 0x154407d8b930e2a 0x18245e584968043 0xdc4172403f8a46 0xfc2c380cb101e) (w 0x405d88810042 0x15444dd89c312e2 0x2c4e580fb1b46 0x232c1d38757016e))))))))) (q (q (q (q (q (q (q (q (w 0x13844cb89cf09f2 0x2ea02dc04700a2 0x1efc4fc80938e7a 0x272c3ab805b0f6e) (w 0x11c4e189710016 0x2dc4dd8051139e 0x154427c88cb01f6 0x16e2708997074e)) (q (w 0x1b4a049cb770125 0x67c189891f090a 0x845d083fb0196 0x220401f8bd10002) (w 0x9c4e189710126 0x2b9c6d1855100a2 0x272c4e7804701f6 0xe9c27089970016))) (q (q (w 0x2dc4dd84f91196 0x14402386bd00b6 0xe9c2a884f91196 0x29ba000c4e1132e) (w 0x27e4509854f0c6a 0x27e42a78a6e8043 0x399464640279426 0x208c5bb8e6f111e)) (q (w 0x18d401b84d71aca 0x3ec01bcae70a9e 0x15dc2438939095a 0x12f4411854f0ae6) (w 0x1bec02389c312e2 0x26ec00589cb074e 0x232c00080510052 0xfe270899709f2)))) (q (q (q (w 0x284c4fc896b1395 0x14401489bb0016 0x265c27c88cb0002 0xb92014c03f09c2) (w 0xb8a01fc1eb1e06 0x220c3aa40478222 0x14637487690e02 0x16e58e83991a45)) (q (w 0x381a049c4f7123d 0x12e37d891f0096 0x243c0a88149123d 0x3a6a025c04b0126) (w 0x1ccc1ea4093809e 0xf8c0cc83e6816f 0x2ee067859d0b3e 0x1b4425b810909bd))) (q (q (w 0x446068812a81db 0xa2414a835b060d 0x6c417941179112 0x1d743ee41198656) (w 0x16442c780250c0a 0x4ae47a8c1c804b 0x4ee2d9875b0069 0x18d45758a130011)) (q (w 0x5260e38e968013 0x227a0c5c58b0095 0x8f20c9c89d0006 0x29444f48429179a) (w 0x1a3c164829b0506 0x1c44681877f0d1a 0xb840d080cf1a9a 0x1bec235817300d6))))) (q (q (q (q (w 0x1a9438d406b92f2 0x185c2ed87330b3e 0x22f406781668373 0x107c68c41bb958e) (w 0x1c741d186f30556 0x1a0a0eecabf11ce 0x1da4300803f173e 0x10c40389630f4a)) (q (w 0x145c29b8d1908c6 0x89444f84a103ba 0x2afc4ac89910246 0x59c0dd8005131e) (w 0xd7c35987330bce 0x2b1c45e817506ae 0x59c3fd84fd1316 0x159201fc7330376))) (q (q (w 0x140dc863911a6 0x25e2021c7330d66 0x294438981110cd6 0x32c2d9877f157a) (w 0xd5c021898d007e 0x22f427e898b02ea 0x1ccc1d281e70bce 0x1a40fa403f958e)) (q (w 0x358c09d40438196 0x48e3e987870f4a 0x36841f186010129 0x3a1c091883d16c6) (w 0x25e42a0852f131a 0x264406180cf018a 0x5d4002898f12b2 0x79c45e84fd1316)))) (q (q (q (w 0x2563598ac70e66 0x2b0c6098c5107d5 0xa340f687db0a3e 0xb2c05984ab0726) (w 0xebc1da80350a96 0x7d403280430276 0x297c56f87b715d6 0x1e1408e8abd0f96)) (q (w 0x59c0ba82e90f7e 0x144c789591322 0x2b1c45e84fd1316 0x19e2059c095007e) (w 0x106442081eb1a92 0x15f44bc866117ea 0x167c28b83e3099a 0x3a1c30b80b70b42))) (q (q (w 0xfc04a80b30332 0x1ccc002898f0d66 0x79c27e898b02ea 0x10442f38ac7117a) (w 0x12a01fc5e70e66 0x250a01fc03f1cf6 0xfe32a803f015a 0x194435987370ab9)) (q (w 0x365437a8588812b 0x254035889f02fa 0x2b1c45e85410a86 0xe0c39b804b007e) (w 0x239c359807b1316 0x12341db406b8ca2 0x2264373817d113e 0x1ec4c5806b0e3a)))))) (q (q (q (q (q (w 0x263c35988e70706 0x265456388bd000a 0x1ae3288737007e 0xfc4ca866d0095) (w 0x2192035c06b1286 0xa646ee81d10cb2 0x2561998d4480f7 0x11d2035c06b0259)) (q (w 0x227c04085bb0712 0xf14372894302ee 0x2654359898b0bda 0x145c035827b007e) (w 0x2b61d6853d071e 0x2b434e85ed0761 0x80434b40ad80d6 0x236c36582cf061a))) (q (q (w 0x1ac056827b0d66 0x2ce5478728815b 0x73c3cb87e30c51 0x3cc0b0826308e2) (w 0x13c3c888430622 0x3a5c448888b038e 0x26342ab8d6b03b6 0x79c365858b059e)) (q (w 0x9ec002898f132a 0xe6456388bd02ea 0x1cdc4a1806b007e 0xe2405687351316) (w 0x1ac359833a809f 0x250c27e869480d7 0x321a056c04f00d6 0x378c65182891df6)))) (q (q (q (w 0x26442ab8399192e 0x5d431a80ad12b2 0x250c27e898b02ce 0xfc4ca804f00d6) (w 0x144c78ac7117a 0x13e10b804a807f 0x12a016c40f0059 0xdec2e7406b8366)) (q (w 0x38c17c40ad821a 0xb4455d40b781b2 0x2b42c083d10796 0xd1a056c32d02f6) (w 0xe6c0aa846f04ce 0x15e450088250482 0x2d945208d6514ae 0x270c0b18d311c2a))) (q (q (w 0x1ba4253852112e2 0x92c04840d98a9e 0x514019827308ba 0x215c28782270a76) (w 0x5ec2e7832d015a 0x24428187468123 0x40c74940ad8976 0x6ac08c82cf182a)) (q (w 0x61419685cf0b4e 0x1a6427740e3815a 0x2440c2832d0af6 0x26c2048c0ad01c6) (w 0x2b64d2898701b2 0x385470e833f0af1 0x243206cc5211936 0xafc71384a11966))))) (q (q (q (q (w 0x155c06c816d1152 0xe444d280ad130e 0xe9416784d90baa 0x2442818ac7065a) (w 0x2b425d859a815b 0x2b40c28594815b 0xdec2e781910122 0x1cc0254091821a)) (q (w 0x2b6109804a80e7 0x2984172868d1de9 0x144c740d9847e 0x40e0b781c281c7) (w 0x25ea08cc56b146d 0x2fc27d8c5d094e 0x4640b789a50ad2 0x4b60838ac501e6))) (q (q (w 0x389a09dc16f02d5 0x464096813b021a 0x40c08cc1630636 0x40c27e82c08207) (w 0x7a44d841038232 0x4664e589cf1376 0x4b624f85dd13d9 0x240209dc2fd0e41)) (q (w 0x19e20a2c3db09fa 0xc042f3822b0ca6 0x20c20aac3db000a 0x23640aa8733016a) (w 0x21bc1ed80130406 0xc0424c8821028a 0x25cc1fc84570866 0x58e281897282ab)))) (q (q (q (w 0xf6c0b5c4f71201 0xbe20aac15502ef 0x2e1c06180cf063a 0xf6c0ca86b5112e) (w 0x21bc41085210dd2 0x5540c18831028a 0x5dc18083e119f6 0x25cc0aa83010bb6)) (q (w 0x55614e8868828b 0x5ae0b5882102a2 0x10d4220843b1031 0xa74400417782d6) (w 0x10ec21a844102ee 0x12a0b5c83102d6 0x6c08941778bd6 0x28607780a08227))) (q (q (w 0x52a0c2c2ff02a1 0x8c409c401d803a 0x52e21f81508273 0xcd20c8c0910c4d) (w 0x1ccc31c4195893a 0x6ee69881508367 0x5420e1c17d054d 0x23dc0a841c78d02)) (q (w 0x77616785fc83b7 0x23720a3c14702a1 0x17c425141eb8782 0x7ce1c8845283db) (w 0x214a0acc36102b1 0xf4c37641f58be6 0x8062a78eaa83ff 0x8ba0adc15b02a1))))))) (q (q (q (q (q (q (w 0x18140ea42078a36 0x8e066802283ab 0x12a066c5e90095 0xabc0254209855a) (w 0x85e158804a8427 0x12a0d6c1ad0095 0xa8402541ab8356 0x89615c804a8447)) (q (w 0x12a113c2bb0095 0x17b4025422b8bc6 0x8be2ef804a845b 0x12a118c5cd0095) (w 0x174c025423d8bca 0x9062ec804a847f 0x12a121c3270095 0xaf4025424b863e))) (q (q (w 0x98e152804a84b3 0x12a133c2a30095 0x20c02540818102 0x1e603c804a8107) (w 0x12a03ac0750095 0xc9402541b18362 0x5760ae804a84e7 0x12a0e9c1d30095)) (q (w 0x6bc02541d983b2 0x6d60da804a835f 0x12a03ec07d0095 0x83c02541d783ae) (w 0x836106804a841f 0x12a10ac2150095 0x79c0e0404b8422 0x6f60f381bc8383)))) (q (q (q (w 0x11ca047c361011d 0x54401b41e78be2 0x84620784a8806f 0x168c2ce824f0379) (w 0x9ee0ec85c084f3 0x175213ecf331d65 0x9ea141c2cf0636 0x80c416427b8d9e)) (q (w 0x21b40b580131e0a 0x139c437429582c6 0xdba14ac973052a 0x4c101429b83a6) (w 0x20b47828e02853b 0x21ec410816b053a 0xa764b9816310da 0x15e4061835705ed))) (q (q (w 0xe04167831d0296 0x5d40b58521053a 0x21bc0098203105a 0x4e0b1886d09fa) (w 0x25cc009887b1041 0x5fc5c4401382aa 0x35e34780d682ab 0x3cca041c0830429)) (q (w 0x92c0568e13035a 0x5ae1c282fa82c7 0x5fe4e182031295 0x32cc076814504f1) (w 0x9d423c847f0a62 0x160c36c85cb0d76 0x1a2c3f941458812 0x6844b184c50d1e))))) (q (q (q (q (w 0xa86002848284f3 0x85e10b82630469 0x195a151c76b152d 0x1c1a152c88f108e) (w 0x180c1f542a78a42 0xd8402242a98c12 0x3e407a8ce0808b 0x261c088854b0f46)) (q (w 0x294452f8b3d09c2 0x1f4c3c387910ed2 0x270c4488889111e 0xd7c1ac839912e2) (w 0x27e41aa40f58092 0x28ea156c8770223 0x75c33d820d04fe 0x74c044827c855f))) (q (q (w 0x9f6112820d0156 0x78c11a81350025 0x1ab43c7413583be 0x3cc1858311071e) (w 0x27e436781d90b8a 0x6d410741df9426 0x75c085830a83c7 0x31416582e48563)) (q (w 0x8d416a81628573 0x2b41048223038a 0x58e12081d9042a 0xaee1c2831b0ae1) (w 0x151a028c63500a1 0x140c4d242bd80d6 0x76411f82148583 0x30641328b8085ab)))) (q (q (q (w 0xd743c54265850a 0xbae0668df485b3 0xbb6186876d041d 0x772177c54f0e79) (w 0x7761bc8a0303a6 0xf32178c03b0379 0x4400942fb8302 0x952008c01b002e)) (q (w 0x5e0d780890426 0x6e124824f009d 0x1052109c1ab07b9 0x42e0ae81d70216) (w 0x2a840ae83870425 0x15e02b84308427 0x2f22124c4870aa9 0x3e4497806f0e9e))) (q (q (w 0x26b447f8023194e 0x5a011c0cf0f26 0x89471840178c46 0x93c14d8214849f) (w 0xa6e12582250102 0x6041e782231089 0x5a4737805885fb 0x7de4bd898103ee)) (q (w 0xbd2160c2c1117d 0x105c07642d185a2 0x1c603b8071052a 0x1de65b82490db5) (w 0x2f9a076c4b90bf1 0x6de1c481b70c46 0x7b2076c37b01d9 0x24446041ed889e)))))) (q (q (q (q (q (w 0x388c66b81ec8493 0xd844fd8521054e 0xa561ae8cce83db 0x4a124c249128d) (w 0x3e00c800f002a 0x1f411e81b5009d 0x100c557829c802b 0x2ac1268f328033)) (q (w 0x9f6112827d049e 0x5840af80b10265 0x1cec1c1864e8163 0x57e0d7804e8267) (w 0x6be6098671153d 0xa7617188e905c9 0x1e8a0c6c2c90319 0x1e1c3b48a510046))) (q (q (w 0x34ec41788250fa6 0x8e0ba80cf0aee 0x378c56c848700ad 0x2a60c680990152) (w 0xe6405484eb12e1 0x146406781750aae 0xb96269879b0a3e 0x13ac17ac4ed1195)) (q (w 0x272a172c2e505ff 0x144a172c2e509d6 0x90c6fa43018056 0x2c2183c6c9019a) (w 0x2b64448825d0f22 0x2c610c8641035e 0x130c30b80171a4d 0xc0212ec00f1362)))) (q (q (q (w 0x2af463882e91a96 0x2a7c77d809f0603 0x63428f85191a86 0x122414f8c96813f) (w 0x8843d8802308d2 0x27c2a9809906be 0x6344b889c30caa 0x5bc17f80cf0732)) (q (w 0xd3a04cc2e5060e 0x26ec64b81d90c66 0x155c01180b1043a 0x147c28c8d430f1a) (w 0x6344b889c30caa 0x8e17f80cf02de 0x122445480f504b9 0x154c3218de30e5e))) (q (q (w 0x26412b83770046 0xc1c0b782ff0732 0x8e00782e50a2e 0x217c1bb8ae90cc5) (w 0x15c3e782570c7a 0x154c2b681bf013e 0x146428b80a9031a 0xd0a04cc00f0a3e)) (q (w 0x273a011c4eb0046 0x1b92011c02303ca 0x8a04fc6b50456 0xe64054402389d6) (w 0x14640ba89711386 0x13844c380cf0a3e 0x1c9403d40a99396 0x15ac1d2874d0132))))) (q (q (q (q (w 0x272c28f89711386 0x33c0ba80a90ada 0x7944e784e1130e 0x18ac388407b8046) (w 0x3d44f28af3136a 0xe6406781750342 0x185c10f88de8133 0x128404c89b10c8e)) (q (w 0xd041ab8bb51152 0x33c2b580490732 0x2a62e884090d9a 0x26421283f51361) (w 0x137c250807103f2 0xd5c5da89291152 0x1b3406780490732 0x155c05485d10812))) (q (q (w 0x12842ab80988153 0x130c0d085151152 0x174420480cf0152 0x13844c3807b1376) (w 0x145c01181e5139e 0x22440cb8bc880f7 0x304c64b85490502 0x5d4024835f06b2)) (q (w 0x14644b889c30046 0x1ec27089870a3e 0x134c563402385ea 0x8e275802280f7) (w 0x1a940c182f10b39 0x1acc2ed86171abe 0xe2c00b40998e66 0x13ac27289a4802f)))) (q (q (q (w 0xc402540238046 0x7840098131036a 0x1aec11885830606 0x254a018c1d90da2) (w 0x2ca025c9450a42 0x297c03b40a98c6a 0x1de448888f0f0e 0x522058cae11175)) (q (w 0x89414d8215071e 0xa92059c00f0102 0xe74303805f0126 0x19dc4118a5f0de2) (w 0xa72049ce611bc6 0xd9431640f58ed2 0x1d5411c88788263 0x92c68e41498c16))) (q (q (w 0x76449541838446 0x27409d40318062 0xfd40da882904fe 0x642468495002a) (w 0xe0c14d82b11152 0x26ec31a86d10d76 0x8f44e5824b0062 0x5c5e24019801e)) (q (w 0x641c78f331bc6 0x26ec2ab81690c6a 0x254428b824b0062 0x26944e588cb0046) (w 0x26ea00bc00f09d6 0x284c0b187a312d2 0x208c030878715d6 0x33c2bb8d3b105e)))))))) (q (q (q (q (q (q (w 0x3c12589cb130e 0x327c0be827c8033 0xc6242848d1152 0x3c12589cb0032) (w 0x26941c1855702d2 0x34ba00cc02312a2 0x7640b1892b00fa 0x24c2bb409d801e)) (q (w 0x26ec01880938c6a 0x26c44e589c3013a 0x5c00c4031801e 0x5e27584e11196) (w 0x6627585571349 0x744333863b18c9 0x35c5f2819b03de 0x1943b48a5110be))) (q (q (w 0x20bc412882900d2 0x19606785771a76 0x17e1528b3b00bd 0x11dc09a80711e1d) (w 0x2adc23f84810e12 0x193405d8c830566 0x264c2e5814504ea 0x17c4dd86d90b06)) (q (w 0x1df43c28abd14a2 0x2f443f08cbd0efe 0x134c0328485090e 0xe0c37d89711386) (w 0x33c41a88a902fa 0x3c35d85851396 0x2694465898702d2 0xb241a580d880bf)))) (q (q (q (w 0x217c6f982e90d12 0x20a43b489e91426 0x15dc41788251046 0x181c67b40658342) (w 0x2af42148df305d2 0x2f443e28cbd0efe 0x8c0328487190e 0x146437d89711386)) (q (w 0x26c40d089cb0a3e 0x6402f8169019e 0x8c4a88517002e 0x261c465851f0a32) (w 0x5e27589a509c2 0xe0c113824b11dd 0xa3a00cc00f06da 0x26c400c8f330266))) (q (q (w 0x5c3b5836d0546 0xe0c46580cf0a2e 0x25444d284e1130e 0x5e007802309d6) (w 0x5c4e783671349 0x38340f1401789d6 0x24ac2df840d0026 0x160c0ec827b0606)) (q (w 0x139400b40198da2 0x661188018802f 0x10e2011c63d1035 0x3cca02fc00f0496) (w 0x1960078c1f0412 0x26ea00bc07b002d 0x643438a131636 0x2f3c0188d451046))))) (q (q (q (q (w 0x33c4e580170aae 0x13844c381690496 0xc64d288cb0706 0x5a44e580170661) (w 0x180c4ff40719376 0x6437485571362 0x5a412580171396 0x232c01889cf00e2)) (q (w 0x75c1884019934a 0x3040d681f90026 0x50c09e8a9904aa 0x3ccc1b6861f0282) (w 0x1b441258d610792 0x89c1d283830ed6 0x42018c00f0032 0x2f22038c53f0a6a))) (q (q (w 0x95203dc35d06ca 0x7ac009808d035a 0xc2c18781d305ae 0x23612586d10562) (w 0x18cc28385670cf9 0x26ec1148a41035e 0x270c4d8809d1402 0xd74125822712e2)) (q (w 0x27fc3008d1f06ca 0x5dc2ab80170dd2 0x322c1c7808c813b 0x2c00a898703f2) (w 0x284c1258227013a 0x27fc3008bcf1046 0x347c1ab85570dd2 0x27200ac01702d2)))) (q (q (q (w 0x5406789870016 0x5c5e788231426 0x6401889cf02d2 0xe7a00ac9a51196) (w 0x33c00cc1750732 0x5c27089870063 0x2694465801512a2 0x29445918df2802b)) (q (w 0x1a3c07a408d957a 0x322c6a2882f073a 0x33c4e18557179e 0x13844d28017130e) (w 0x26940b486fb1196 0x180c13c409d9196 0x294416f40bb9362 0x364430484ab01f2))) (q (q (w 0x35144eb88251012 0x155c5e7807713fe 0x1ba405d858502d2 0x25c44e1809d139e) (w 0x272c00b8987019e 0x232c00a84e1134a 0x5c01889a480ef 0x1dc46584e1130e)) (q (w 0x1a3c30a82048063 0x27ec26284c90dfe 0x1de0678abd14a2 0x744d8808d1435) (w 0x7606780170706 0x1ba4412808d00ed 0xdfc1b280cf179e 0x5c4a8801d139e)))))) (q (q (q (w 0x26940188655002a 0x6446584e1130e 0x5c2708987019e 0x5627289a51196) (w 0x49200bc00f0469 0x3c1b74019801e 0xc600784dc803b 0x3cca03bc00f1a4d)) (q (w 0x3c21c408d801e 0x2ee0078178813b 0x70a060c00f0745 0x3c20740d7801e) (w 0x3d6007876c81b3 0x3c5207cc00f0699 0x3c1084125801e 0xb6007802c826b))) (q (q (w 0xa6a09dc00f05f9 0x3c17d413d801e 0x50e00781628283 0x7720a2c00f042d) (w 0x3c1764163801e 0x57e11e815e801f 0x5e61638aa515e5 0x87a00ac4ed0029)) (w 0x6364d884c30c2e 0x5a431a85570129 0x604032813a812b 0xcb))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,138555109974229),(1,16979255381),(2,2040039),(3,1153058410180968632),(4,1860048775423705126),(5,16175112405),(7,609136623999642763803825045544),(8,14631420108),(9,9798992004),(10,16644759605),(11,12483674284),(12,12685000756),(13,8744801627218558124072),(14,12953559214),(16,15237519568273341603862),(17,2535581008456939921866618655162412),(18,59152937974807478700554955917302505478),(19,1860047125753815062),(20,16644874453),(22,8855468597905705697332),(24,959367887646474292),(26,122113314174702018944639008),(27,20605326109425830416182819005244112918),(28,7748182557097831983063236356874284),(30,1139543212245655728),(31,139104932773974),(33,18135842833758628912242693),(34,74959009189307051365802004),(35,2157984204184902108055627590249609728241708569649328832518),(36,53330676514869),(37,9298167925025503092800),(38,1540284404982276118),(39,8560118009300698333224),(40,51343966918199321262849399550065999925),(41,1012719580152844824450391343129),(42,8265096176867996082229),(43,2292174755704676234238833057022001),(44,846835615589746799793427546137),(45,562997786539687968),(46,37783101291041914176069664),(47,132506252222504),(50,1153045212618489896),(53,125905154768936),(54,10330568516987066195975),(55,19948751844240868136501252),(56,14832804046),(57,84121834545192),(58,9195020328),(59,9335151509363248971948),(60,84121834528808),(61,14610384314609596538926),(62,9195003944),(64,9731907624),(65,8560118009300832690216),(66,42540184500293999265374862395813830681),(67,7674638247921714266245),(69,9003002017000365596820),(70,12953575596),(71,382498151756759435198178190410558245904404),(72,12953264180),(73,2292174759634533792804754858246176),(74,34155954870292205447356436),(75,4237311749177297981555786200275051154778791982),(76,626472924403035518565576253481),(77,37782510954681564624494617),(78,132506252222648),(79,9445854497301805334568),(80,81922609545268),(81,188022595969046),(82,529896369865665727575628357657),(83,3925312291963820732886496538083335138504343577),(84,4501514520123564228670),(86,8560118003803140194344),(88,9298113859840010592280),(89,4705996928518289462159580687220776),(90,68725986992193),(91,9002839860471919697972),(93,9335183037310225408172),(94,1139533865390080096),(95,138555176222816),(96,9445872510601608790190),(102,136905372803112),(105,37782510954693660795650068),(106,136901815214132),(107,140750441873553),(108,125907034955828),(109,10000425012),(111,117107988783156),(112,34156213174254881670037540),(113,136903559790678),(115,125904350126132),(116,117108257234996),(117,10000310324),(118,72543998654959401602785332),(119,14295408692),(120,117107988668468),(122,12819341489),(124,105015240130715),(127,37783433354950489970221076),(129,4362502177),(130,1139537709519003701),(133,118206560108584),(134,10268876852),(136,227055258755097),(137,119860929085644),(138,15504023604),(139,521333357602486624365884522174080256286769),(140,76171477301772567651794985),(145,589386673867261185762188627655140204290066),(146,9076694401757962453124),(148,132506654990502),(149,4501514517374651056198),(150,1139543212849668321),(151,1108018014988288207),(152,11363757328498583478292),(153,1139543209829449873),(154,1108011415367761972),(155,4058720597063177322528),(156,120409476784302),(158,1044941229173907496),(159,1130524467044843668),(160,9445746381771072995502),(161,69823878667338338674319400),(162,132503634845736),(163,4169401057656674099225),(164,762608847633171727719290216468),(165,436896998315261972),(168,8322211925),(170,8892344050210917417096),(171,29319919505397767626555414),(172,604170356326697856801511579709),(173,32040113279997874037760032),(174,12415565864),(175,8449437544859045003304),(177,1107991623889223720),(179,16710811732),(181,7859159749997756579892),(187,16175145000),(188,14094420458987567431731),(191,7517069376),(193,1153027620096827432),(194,436896998315573313),(196,3579082729298287919126),(197,125906698272808),(198,9335169526510470529124),(199,562997786539630617),(200,950343644082241588),(201,1139528367697166352),(202,1085480223091335304),(209,529902414494705247877689942041),(211,34156213151735781605679149),(213,95118829191208),(215,63472786989191781178536261776373661740),(216,90718635196456),(217,9335174030110769053884),(219,9335083922380335226932),(220,76473745668184818255888548),(221,12986944728738264948768),(222,774709854475821097),(224,1026915284114505769),(226,1026915284114505781),(227,3579091736499086163988),(228,210014908588079),(229,140754468642868),(231,1324083581899038726),(233,11745419304),(234,911231467481404650877782196265),(235,11208286248),(236,15503515688),(237,53332153114649),(239,15238051037559390920744),(240,74357793388417197140197542),(242,68725986828341),(243,519972228317351984283084773371408185507884),(244,4612194981816908365865),(246,69288544858817991858380675735959748652),(249,70126147029240944149037108),(250,277332120254960645426268094510),(251,7140255016105331658526279252738073),(252,136353871487108),(254,7748182557097831983063236356816940),(255,32039855012066195602448388),(256,129661205300309603727384597),(257,16711688304),(259,4612172460519565484064),(261,1360499282686944387093446715847649129130197033),(262,6789194543930004275240),(263,8560118009300832780328),(265,139099831173160),(266,8560118009300832550952),(270,18611342099260499994968268333807779889),(271,1139544861982810300),(274,106114751537192),(275,132504104607784),(276,1720442134777831503),(277,136904835899432),(278,16712015912),(279,132506789388328),(281,115154353777909426801123369),(286,15638241320),(287,132506789404712),(288,15638257704),(289,16711622696),(292,1026875694917255192),(293,12953526312),(295,7121298999747529547816),(296,623994323171112632275012427829),(297,138554371768461),(300,132503030603816),(303,108210667235642776568061984),(305,132503030849576),(306,911213334036886345598858813481),(307,97318524297256),(308,279807698323486957053413761044),(310,1040437629144154287),(312,1261055728781828116),(313,12416393256),(315,391859901187923993),(317,1044962122311188520),(321,117110606078004),(323,562997787881881622),(329,15975317252734615625745),(330,1711436584052023349),(336,16710942744),(338,1927602769834524742),(339,114852565035850290759737397),(340,11954053171846933159940),(342,209463072710681),(343,258645174430465738262677316653466352156704),(346,4612194981816908365884),(347,8892109854234201129096),(348,1387137824704372755),(349,9076757435108436377652),(350,1031425479670136872),(352,15033171992),(353,33249260523574189116170278),(354,16107044928),(358,13209409044479287631951),(359,1466420),(360,9002857887516893413428),(361,4612122919274396745760),(362,8892371076208808493096),(364,1387177408666705940),(366,61146779985817524549330004855967055916),(367,462804790350093481308189430282135533568004),(368,8412152194057900466201),(373,9335174032860353331240),(375,12618036870511105089543),(377,846777896022474804),(379,9002857885867223187508),(380,9002839868169239298100),(384,567608602120696844904411353793161001803796),(386,2535581006945672002919285360599106),(388,37783101291041913840508953),(393,436896997979660308),(395,12953526324),(396,136902151184436),(397,12416393268),(398,16711622708),(404,16712081601),(407,37783101291041914310328400),(411,15385134050510213914643),(412,959382182504931380),(418,16643784788),(420,138555176960124),(424,134153371811892),(426,188022595969049),(437,37480611392548597437677612),(438,1139543211641413805),(441,12685107252),(442,139100906020916),(445,12953559092),(447,4612122914324513988633),(448,16712114228),(450,16443416628),(452,16980090932),(454,36876406926329292692013126),(456,16443547700),(467,16644743264),(476,28413151353713248545480726),(492,218259904036963),(494,1098981675520786484),(498,626470506219255790949660500104),(500,1459212463857246212),(502,139100570034228),(505,990909030103818292),(508,1026937276964839556),(512,262470492332633250670230126598),(514,136900204724276),(520,140754200363060),(521,9445872477611964604468),(532,15385071001762416369684),(534,15348082927576656674823),(535,9002839868169843277876),(536,15053020595190753755202),(539,136902083264576),(545,97926090784100854744162325),(546,74357940782199958098051124),(547,1022420481855488052),(554,15237839329344845758551),(556,923346238124064922),(560,139103590523025),(563,871611341558262914637088686096),(565,1139536064413335652),(573,495443792129032224),(577,136904633532440),(587,436899747228958745),(589,134698496589876),(596,1107991623957135412),(599,1540282755445891091),(604,131951395651636),(611,14227914836),(620,1098984424568160308),(625,136901949448244),(640,9187347846801478811700),(642,1117009262330699801),(648,1031425481684066356),(650,2398261396959851085841),(660,262472305979671137239970709570),(661,1567320846489067604),(665,1720437186975424577),(685,1139543212245655604),(691,136355616866513),(692,16979796020),(696,9076897063739315093556),(700,4612122918174616682528),(707,262474421489161483201370275844),(726,1098981675520647220),(730,136903425523796),(732,549486988798468121),(734,139102516609076),(737,139100570148916),(752,8117553797861739757620),(759,29319919527907518755242016),(762,51177326569086128661915355073256505350),(765,6936846558568276579038940627583052),(767,37783101291024319976538160),(776,136902083084312),(777,13577312605485356417069),(784,1720443783642538031),(786,117108995465268),(792,4612194973018398990361),(802,1720437186975457367),(813,1139537163924963430),(815,8032705744873831707122461506551840),(820,1139528367697231896),(829,104465953792135),(831,563009331411771440),(840,1927607717301207090),(841,7896161295394677637185),(845,563000536795193397),(852,15089733919008555704326),(862,3468379728164182761491),(863,77380144830941916288123055),(880,107598382906348208862437427),(891,106390084249001693230407705),(898,14020088513050473963612),(902,15034130528),(903,2072801),(913,1540284404713701401),(917,881497936505247464562423439365),(926,12618036868861837647879),(936,15237506057473787895815),(939,3209972179399069605907),(940,1751958533056086060),(941,1823994134176776196),(942,1842008532686258180),(943,139104865665236),(944,4501514520122959978537),(948,3547445),(949,141304224686144),(952,31133308234798268361678855),(953,3468379745757778149401),(954,1116971878934913049),(956,136353803935839),(960,1040432680939077695),(963,3547417),(964,14295769140),(968,3547423),(970,3252519),(973,876630),(978,3547433),(979,32038858743756181790359570),(980,56829486886848996955495912120118861906),(981,4612194980714644938793),(985,14499618272979467206722),(988,107605761626495690282967060),(993,8892375605099149762725),(1001,3547457),(1002,563009333357953084),(1004,3252549),(1011,14942340130748496445506),(1012,1878068121400131634),(1013,4612235513113841639501),(1015,3219805),(1016,3318097),(1020,15101247574),(1023,1261030437330010129),(1026,562997786539589657),(1030,1020100375804530819952653279273),(1032,13577312605488041173069),(1051,3449189),(1055,1121524414547886164),(1057,3449191),(1061,963853893275656326),(1062,479138177808791629520348145696749822427168),(1070,34156213174254881468710950),(1071,3481969),(1073,1661881595122647120),(1075,1860053722890649650),(1090,9445854497302611009720),(1091,864775251229179968),(1105,563017030140862529),(1107,136905304703060),(1109,16912449560),(1115,548888),(1123,15089828501747556081668),(1129,9445818460808271995045),(1130,1950081180317696017),(1131,136905372770497),(1135,136354073264332),(1142,1932095923027591238),(1147,563003285574426649),(1148,37783433323410446352719904),(1150,210015110283311),(1154,1724914394565255200),(1158,136349710737540),(1169,9335174030108284944436),(1170,1860048775423770686),(1176,1445708812538994720),(1179,463924643528040470),(1180,307041169708493863709477290050),(1195,1720443784716410974),(1232,1819512527936544812),(1238,11363577191111498047513),(1243,33248928320056223494045713),(1252,1265564827444174880),(1256,12618036870511105556559),(1257,1139548160517644476),(1262,210015110283326),(1263,1540282755446382614),(1264,779213455983067284),(1265,14021056788617746849869),(1268,3416421),(1269,34156213174253781957345348),(1271,28412966809682178847457288),(1274,14227767320),(1276,3383639),(1277,3416445),(1278,37783433305411993916112928),(1280,37783433323428041827393568),(1284,8117549265121833009292),(1286,138552828133500),(1287,1540282755446104086),(1288,1531274456680013844),(1289,3383679),(1295,309514329740872973494287368224),(1300,136902083248192),(1302,1253460),(1308,786456),(1320,3416405),(1321,29319919527918515348176916),(1327,3514721),(1332,210015110414430),(1333,3449173),(1336,9445872508951535780027),(1340,175926222913561),(1342,562997786539589664),(1343,4501500985682430394400),(1344,4169459609949992132625),(1354,1116976830227316788),(1357,16980549716),(1359,262470492037476332793191841836),(1374,3416373),(1379,1253462),(1386,13134568224770857803817),(1388,4058707070319363227680),(1390,4612194981816908349520),(1391,3514709),(1395,34155954870289456265691158),(1397,3383655),(1404,4612194985664729186352),(1411,37783101291024319976439840),(1412,1860038328989499414),(1421,1720442135448969310),(1422,210015110225985),(1428,1711436585461653596),(1431,12987070831177568526401),(1434,3449175),(1446,1711436585461653564),(1450,37783433354950489835978772),(1457,13134545706772720951337),(1458,4501442454832206561312),(1459,10330568516986596392967),(1462,8296352310013454361379438493581316),(1464,4612122915425703395350),(1466,29319919527907518889558048),(1467,3514711),(1470,13134644792563942072388),(1471,4612100396326712680473),(1484,3449113),(1488,1787965337157812228),(1495,3579082729299831734292),(1496,633901471333153050184327233708),(1501,8892402627796626964589),(1508,1783483730447679532),(1512,14610298737421724516418),(1513,15385147558010427047996),(1532,1751936540138848260),(1533,14094852772111974023247),(1539,14020088513049668321325),(1545,33551491928950896100589612),(1552,1657386792527913008),(1559,1040435979876712623),(1566,1080990368634101844),(1567,1720443784515035223),(1575,1108016912322150575),(1576,1612349146651205670),(1585,1116971876787560489),(1591,210015110225982),(1599,1333157302144147492),(1603,123314603042287727034376258),(1606,307041169708493863709275947074),(1609,11806425149670160670752),(1611,60479649620016),(1613,4612122919274463871008),(1615,136348636086288),(1617,436899197338763296),(1629,25636380731),(1630,119996218156275477900427289),(1635,5111781310923520682971924176175264),(1640,3099395315889445421062),(1660,1441220604597854240),(1673,14905446628855839596585),(1680,563000535318749216),(1682,4501428928088392564768),(1687,1116972981131706408),(1688,12987070831177568526368),(1698,29319919527918515347783700),(1708,693271812246240726328182636550),(1710,4612194984565821653040),(1714,29319919527919614859411478),(1719,309514329740872988338164072470),(1734,12544200348022960726041),(1739,4501514520123564343376),(1741,9445818463007429894320),(1744,1603340847884836900),(1745,4612122917624860639254),(1762,1080994217999245484),(1767,12987016787982039588881),(1801,1040435979876712614),(1802,4612172460519766794272),(1806,4612181467719021535264),(1807,1139543212715376833),(1822,14093875484396838723671),(1836,4612194978517433884692),(1837,1657386790648406055),(1844,11806353092076257017881),(1846,1022438075987951764),(1847,1585320401457225760),(1851,9482747966750479745108),(1856,8276094660117651752209828521984032),(1857,12876304794493026664514),(1865,9076667380160198443158),(1866,8892402627796626940069),(1869,32038674249289998237229062),(1883,188022327492633),(1895,210013029638203),(1897,14610330271413866733609),(1900,1860055373164896318),(1911,562997787881906201),(1922,4612122914324849532953),(1933,1878099459092267090),(1960,2535563671855448907461402672087084),(1961,3579082729299831341076),(1974,136905304703000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695527 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f200ac4eb0029 0x82a09dc97f1e0a 0x1ba42a7851b0a46 0x114422689ea832f) (w 0x1620cdcc8d1272 0x222c02cc787166a 0x10ac32281ad9122 0x6d600a89971386)) (q (w 0x5444e189710335 0x15fc31a8015132e 0x1a1c5bb89d0837f 0x153c1fe812b054a) (w 0x70c0da81be8387 0x265c4e7870f134a 0x1d7c01489b1002a 0x4144dd8015139e))) (q (q (w 0x544cb88cb139e 0xcdc395875c836b 0x15bc643878713d2 0x365c448888907fe) (w 0x26ec58d812b0afe 0x153c37489c312e2 0x180c00a89970a36 0x208c6e78c9e837f)) (q (w 0x153c12581df0286 0x265c0a389870052 0x26c40df81c3802a 0x265c0a389870052) (w 0x16c20dfc9cb002a 0x21dc5758751039e 0x73e5e88795012e 0x217442c82611db1)))) (q (q (q (w 0x86c10c828b05ba 0x149431a86e9039e 0x52454f41cf8a3a 0x25c441876905b2) (w 0x542b089968293 0x222c59a8eb683a3 0x129c0e881dd92ae 0x265c37d8001130e)) (q (w 0x157c1c641e3802a 0x11244f541eb87fa 0xe3c05441ef889a 0x92c454848f049e) (w 0x52412b801d039e 0x1ecc29487f7019e 0x544cb89c312e2 0x180c2bf81ef0dd2))) (q (q (w 0x157c09540a98c6a 0x1fa20a4c6e907fa 0xad444489e90dc2 0x2a42ac850b0c8a) (w 0x26c4301857f0292 0x254400a899703c6 0x3c6c40540a98dd2 0x7842fd83a1185e)) (q (w 0x92c0ec86cf0ac2 0x270c4b88bd107b2 0x160c2c282410dd2 0x44c384a71376) (w 0x73e00a89970df6 0x2cd426a83fb04f5 0x18ec2af8a691116 0x261c2538525039e))))) (q (q (q (q (w 0x544cb80010b06 0x26ec12089cb0df6 0x2e44f0820e839f 0xc4404683bd1096) (w 0x34bc16b80751c26 0x194367814300fa 0x90400a824b03b2 0x26940e780658302)) (q (w 0x25440df80a91376 0x50e46589cb036a 0x14744c3802900c9 0x269405489bb0286) (w 0x6d44a888cb037e 0x15840ee40a99396 0x44c38143894e 0x38414280968303))) (q (q (w 0x684284823303de 0x464301857f0292 0x26ec31a81e31362 0x544cb89c312e2) (w 0x25e37489cb0df6 0xb6409888fd1ea1 0x204c5bb8769111e 0x270c4b881d10bf6)) (q (w 0x265c25380cf0b52 0x261c28e8525002a 0x1ea2070c6fb0002 0x29a44458b350d9e) (w 0x384231863b0abe 0x172c2c18987094e 0x1bec00a89970002 0x65c1d340e19396)))) (q (q (q (w 0x180c3d5835d06ca 0x25c44e18015132e 0x3d4414282688233 0x4644c380cf0046) (w 0xd7430189c312e2 0x2b5208cc7ab06ca 0x27a4214880d0886 0x1d644448a130fae)) (q (w 0x18ec2af876114d2 0xd741b28119084e 0x3844d886030f56 0x6d437480a9012e) (w 0x265c4e588cb1386 0x3a0c2934097802a 0x38622881ee8153 0x544284854f0151))) (q (q (w 0x14ac3f787f68153 0x396c7348171091e 0x3a6c1cb828904be 0x210c42f82c918a2) (w 0x22341ff87d30fd2 0x4ac44888891116 0x66c377850b0c8a 0x3840d381510152)) (q (w 0x23b2054c6350afe 0x38609582a50d0e 0x7ea08cc3fd0abe 0x1e944f48337004a) (w 0xb0c4488889039a 0xa640d086ef0c8a 0x15fc08c80a90336 0x26ec31a80291362)))))) (q (q (q (q (q (w 0x273c0a881050ebe 0x544cb89c312e2 0x202c5b640259196 0x17fc4d08301034a) (w 0xb8c17480570596 0x33c1b08051135a 0x14621887e7094e 0x232c00a818f132d)) (q (w 0x964e58097004a 0x153c58d8687092d 0x6b44e7870f134a 0x273c38789a51386) (w 0x204202bc015132e 0x26c402b848b10c6 0x1c3c4d2854f0052 0x18d43af80251196))) (q (q (w 0x265c4e781051376 0x284202bc9cb002a 0x269204bc987019e 0x19646580650386) (w 0x26c43d586fb0002 0x1ea054c6fb0002 0x99406583e90fb2 0x2a403287b915aa)) (q (w 0x1e943b4883710be 0x1c14441887d10fe 0x12f400089b10c06 0x1ba437d88cb1386) (w 0x7c4034875c80f7 0xb6c0f081d916ce 0x98443386cf0596 0x79c12b81c907b2)))) (q (q (q (w 0x1c0c54f8bd10862 0x160c2e58bfb052a 0x1e944fc8a131102 0x1ff456f89b10f0e) (w 0x1314301860b100e 0x261c06784a716aa 0x232c4e1897100f6 0x272c0128015132e)) (q (w 0x1ee4dd80570dd2 0x1bec00080651395 0x272c3d5806580ae 0x15c37d80011362) (w 0x1a2c2168ba08153 0x163c15c8ed30196 0x1940d081d50f72 0x44d880a906ba))) (q (q (w 0x265c46589c312e2 0x27ec4dd86fb002a 0x21f441b88830ed2 0x182437f887f10be) (w 0x1ba44e5895100f6 0x3fa032c02500ae 0x18240328987019e 0x232c00a899700f6)) (q (w 0x15c37489cb004a 0xab44cb406592a2 0x36344c3407b802a 0x26c403d87048153) (w 0x1ee37486fb0002 0x33c26281110ff9 0x194256807b130e 0x9400a89971196))))) (q (q (q (q (w 0x7fa032c9cb00ae 0x2df46d087eb0056 0x26c4301857f15ba 0x1bec4e184bd0002) (w 0x255c2af80970dd2 0x21f45098a6b106e 0xae00a899710ee 0xac59481811361)) (q (w 0x15c03286fb1196 0x272c00a8997004a 0x26c400080a88057 0x222452889fb1652) (w 0x19401584ad0c8a 0x9400a89971196 0x1a6c4e580570df6 0x544cb802500ae))) (q (q (w 0x96047811c8003 0x502015c139002d 0x30202bc7450d7e 0x1dac1c185410306) (w 0x273c0a8875f1536 0x6ba032c951132e 0x25c41738cbb06ca 0x39bc2c381a907fa)) (q (w 0x544cb89c30aa2 0x12bc73785870196 0x20bc3918a0f06aa 0x1e1c55e89f91426) (w 0x3ec4e1877f0efa 0x26ec2a888cb02d2 0x540008065132e 0x93415b407b9362)))) (q (q (q (w 0x13c45481c502fa 0x32c08d806100ce 0x1a1c5008587003e 0x1c8c1aa84af09ae) (w 0x232c0b480fb1386 0x26ec11381770aa2 0x1944a8824b132e 0x2c03d89b1002a)) (q (w 0xd94603401f8002 0x1ba461f8cbb1826 0x208c4478da31cde 0x202c4fc8b7713f6) (w 0x25c400589b1003e 0x1544465816901f6 0x403289971376 0x33c069401f802a))) (q (q (w 0x4032801f130e 0x265c2a888cb01f6 0x9340a6401f802a 0x1c400e808d0172) (w 0x9b4709831101ba 0x34bc0ad82d7130e 0xb54094820f00fa 0x7c12586cf03b2)) (q (w 0x270c4b88177044e 0x544cb89510002 0x22a200ec8cb02d2 0x3684099883d11aa) (w 0x387c1b68601011a 0x18342fa401f8a82 0x2d8c6d0873d141e 0x1df455e89e913f2))))))) (q (q (q (q (q (q (w 0x10c2032c1a10efe 0x368c37489371402 0x7c4e7806500a6 0x26c42bf81a10eae) (w 0x26ec3b989870016 0x254400089c312e2 0x1544465816901f6 0x7e00e8015132e)) (q (w 0x284c013862103e9 0xaa013c77d1392 0x224129867d0c92 0x65423180ab11be) (w 0x10c425082bf02fa 0x1ffc02980611152 0x26c450080270242 0x56c6d189870016))) (q (q (w 0x4142e889cf0dd2 0x154400e801f0b52 0x19544e1897102d2 0x265c07d89510002) (w 0x269200ec8cb002a 0x44a8801d00be 0x1a0c30d808c803f 0x9e3a285c700ae)) (q (w 0x223c09882d903f9 0x14744098b770ed2 0x15841dc8eb70a4a 0x33c25380fb0dd2) (w 0x7c27889870057 0x544cb89711376 0x269438789cf1196 0x94c0aa401f803a)))) (q (q (q (w 0x47c6cd802700c2 0x204c4548787057e 0x33c3b989df02ca 0x17442b084f1130e) (w 0x265c07d849f003e 0x43a288cb002a 0x254400e89a50e1e 0x7e0ba8024803b)) (q (w 0x272449c89f90145 0xe6413881890efa 0x5d40a880fb0626 0x268432089b6804b) (w 0x19c5d0875b1792 0x270c4b88024804f 0x544cb88cb003a 0x544e7875f074e))) (q (q (w 0x9600e81d1008a 0x20bc354804d1d01 0x1e1c4e483ff13f2 0x11609089ef0efa) (w 0x2d8a013c063004d 0x20f41778e6f19a2 0x6840918813105e 0x1360ba80c5019e)) (q (w 0x104409879102c1 0xd64013806f0e7a 0xe64024804506be 0x4144dd804d01f6) (w 0x32c0e889c312e2 0x261c00589b1018a 0x265c0008025019e 0x744658175002a))))) (q (q (q (q (w 0x40c789ce8003 0x232c00a8997003a 0x232c01280cf068a 0x273c27c875e8003) (w 0x1de2005c001002a 0x2dc4516401d802a 0x2c0008015132e 0x9e2908a2c804b)) (q (w 0x56a020c4f90001 0x2774020898702a6 0x9c38188771426 0x25c42a7800b0dd2) (w 0x400a89971386 0x2341e34025804a 0x53a013c2bf0112 0x15d44c3851701ca))) (q (q (w 0x91c4478a5f0376 0x234246816d13ba 0x35c1e588a9071e 0x15ac3a38321198e) (w 0x544cb89cb06ae 0x2c0bd86fb003a 0x2e0008951004a 0x128415f80270155)) (q (w 0x56c0b688a900fe 0x25c419084f9130e 0xd5c00a89971386 0x2544012817b0016) (w 0x56c516400b8002 0x265c4e1897102de 0x2e0058001002a 0x96c14681a103d9)))) (q (q (q (w 0x2dd42f78a1f104a 0x5441b085210376 0xa9c3eb82a8803b 0x4044fd8bd317f2) (w 0x35bc41280c901a2 0x14840b78b2f038e 0x2012c15106c2 0x600589a509fe)) (q (w 0x2312005c19f0085 0x297c05340278a06 0x324c3e687d11732 0x10e56388bc8083) (w 0x201fc03f1331 0x373c0c9404589ee 0xc8c22a80d71046 0x1432d87370a9e))) (q (q (w 0x25ec4a089f50093 0xfc0a880451312 0x14e16280150002 0x208c256884d0ae5) (w 0x2b9c2a78021006e 0x1432d89551302 0x401f81511312 0x14c07d8175002a)) (q (w 0xfc0a8804512f6 0x19a2010c0150002 0xfc0a88989145a 0x1140108001002a) (w 0xfc0a888a68043 0x13f40008021002a 0x13f400040218002 0x1f403a8012806f)))))) (q (q (q (q (q (w 0x15e0d1898a80a7 0x9202fc13b1339 0x148404a40258a9e 0x33c002898f0042) (w 0x400a804512f2 0x25f2030c0151316 0x4f4059808d02be 0x373c44e82250102)) (q (w 0x153c58d888f14be 0x2cd40fb40638dd2 0x1154445877d1046 0x25fc31a854f187e) (w 0x51c00289410646 0x18402280210002 0x140a1899c80cb 0x184032897b00cf))) (q (q (w 0x18602280210002 0x29444fd8b2905bd 0xe34444848b07fe 0x30fc06480d1065e) (w 0x18d472c854f03d6 0xa8429084a70dd2 0x10c02289f5004e 0x401088b7002a)) (q (w 0x15a013c0610582 0x9c02280150a9e 0x27c4be40618042 0x18437d82b50e96) (w 0x90c3658361074a 0x11400286fb00be 0x401080271e0a 0x5d44c089550082)))) (q (q (q (w 0x9c02b83611e0a 0x10600a8021008a 0x129c37481eb00a1 0x25ec5bf851d0a4a) (w 0x17c020895d133e 0x4002801500ae 0x8401380450df6 0x9402289f48083)) (q (w 0x22dc00a82c10086 0xb14012c0270082 0x9442818000804f 0x8437d89a3004e) (w 0x8601b8025008a 0x250a012c4f31315 0x8432a80150406 0x79401f40278002))) (q (q (w 0x9401380150002 0x9600a800112f2 0xfc01384fd00ad 0x9425e80150002) (w 0x19541018a28804b 0x82013c0010042 0x2512020c0010652 0x54401080cd010a)) (q (w 0x40138041004a 0x5e2020c00109fa 0x284c43386cb0486 0x2943fe80f30b56) (w 0x13147a98baf0a9e 0x12c4a289490dd2 0x33c020873f0e82 0x9c0018151094e))))) (q (q (q (q (w 0x840008005002a 0x13f402a4003804a 0xbac37286b71312 0x8406686cb0486) (w 0xa013c0030002 0x9e013802504ee 0x9c39980150691 0x92013c0010042)) (q (w 0xe0138003031e 0x223c1da82290439 0x136c4098b770fa6 0x32c062858702ae) (w 0x148c16986e9003e 0x26c1c983610af2 0x24c401a401f8a9e 0x148c46384310eb6))) (q (q (w 0xb4c00580f701fa 0x5d41b0801f0af2 0x1d643fa401f8a9e 0x112c248835d06ca) (w 0x5cc320863f06fe 0x2943748b5514a6 0x129c067815b0a42 0x252449e894102a2)) (q (w 0x114002801502fe 0x195410180250a9e 0x262013c0010042 0x344c11b85ef0a2e) (w 0x255400f89891342 0x4002897f1302 0x19540ba801d008a 0x94001854f0042)))) (q (q (q (w 0x11a020c0270726 0x2af452f86890dde 0x1f444988d251612 0xd402087c90f96) (w 0x25544c0800b0eb6 0x744bf87710d7a 0x400280210caa 0x153c0138175008a)) (q (w 0x6f2005c0250006 0x6cc0dc83f511a6 0x39dc41f800b06ae 0x255400f89890d66) (w 0x114002897f1302 0x8432a8175003a 0x9401380030a9e 0xaac060400b8002))) (q (q (w 0x128428b86010d06 0x20f444e85731b42 0x1340918515105e 0x1af4005846b0342) (w 0x7c4c48e770d66 0x25fc4c0883f12aa 0x153c0138175003a 0x19540008005002a)) (q (w 0x11401280030042 0x7638780bc8017 0x252449e802b1281 0x8432a80050406) (w 0x7450680010006 0x11400a80250016 0x7e77781508007 0x2c02285b50001)))))))) (q (q (q (q (q (q (q (w 0xe0018025003e 0x542005c04513ea 0x54021800b03ca 0x8432a8203116a) (w 0xdc16080030002 0x600085030006 0x3a4a001c23b0c25 0x2e368810905ae)) (q (w 0x562a682cd0aed 0x2a7a010c1090025 0x41c15d4015802a 0x41c489d2804b) (w 0xae0008568804f 0x1e2201ac3890315 0x40e540378002 0x273c00080348083))) (q (q (w 0x41ba8a70806b 0x11e223859e808b 0x436880e90049 0x2b407a867a804b) (w 0x40eb815d041e 0xa627b80288097 0xa64000810314f9 0x91400d8046809b)) (q (w 0x4035804f0722 0x41b982d08037 0xe5c3d38690808f 0x31c10083630b56) (w 0x15e40c28c9b1c3a 0x5d4374854f0296 0x7ca028c001094e 0x1ac03a841d0972)))) (q (q (q (w 0x9ac00b40558002 0x154027801b015a 0x40358391008e 0x11e0a8803e8037) (w 0xbe2027c00106f5 0x417b40558002 0x17e000831880af 0xbca030c001062d)) (q (w 0x407740658002 0x1c600080de80df 0xe0203ac00101e1 0x41c2407b8002) (w 0x1fe000839080fb 0xdca042c001059d 0x41c440898002 0x23e0008a94811b))) (q (q (w 0xfb204ac00107b9 0x400c40978002 0x26600084048033 0x104204dc00101a9) (w 0x4209409f8002 0x296000842e8147 0x12a2053c0010935 0x426c40a98002)) (q (w 0x2ce00087a68157 0xb8205cc00106d5 0x401840bd8002 0x30600084e28063) (w 0x1442062c0010a01 0x42ad40c78002 0x32e00089228193 0x15c2067c00101cd))))) (q (q (q (q (w 0x41a840d18002 0x35600085ac81a7 0xce206ec0010b85 0x42f040df8002) (w 0x36600080d881cb 0x452073c0010889 0x431240e98002 0x3c6000819081df)) (q (w 0x28207bc00107e5 0x42de40a18002 0x36e00080da81fb 0xc7207fc0010635) (w 0x408641018002 0x3ae00080ea820b 0x242035c00100d5 0x409a40918002))) (q (q (w 0x42600081b0820f 0x572081c0010205 0x40d5410d8002 0x2de00080b68223) (w 0xaf208ac0010315 0x401641198002 0x46e0008282805b 0x5aa08ec0010425)) (q (w 0x4085411f8002 0x48600081628217 0x3b2091c0010491 0x40db40ed8002) (w 0x28c13780168003 0x1ce4022812d007a 0xf606489ce802f 0x312022c0eb0025)))) (q (q (q (w 0x2fc4e740a38186 0x2834023875e817f 0x3260718996818b 0x454014808d1311) (w 0x3c0e9801881c7 0x1b4401a822b001f 0x454086806b010a 0xd601480e3018a)) (q (w 0x1fc06780b70025 0x28205bc10d00d6 0xa44c2822f0096 0x454086811900d6) (w 0x214117800e81c7 0x1b44086811500d6 0x8ac3a5809e81d7 0x1bec1d280eb1396))) (q (q (w 0x3ac4e54129806a 0x2692075c12909ce 0x46406189970296 0x3a094c103021a) (w 0x38c07581290d96 0x8bc042810d00d6 0x8ac00d400f822a 0x3e086800f1396)) (q (w 0x21406380db0025 0x12c00dc10d0232 0x272c071c22f0097 0x3c27e811500d6) (w 0x6e085801a801f 0xb1408a806b01c5 0x99c107400f801e 0x153c540889d047a)))))) (q (q (q (q (q (w 0x25e4086806b12f6 0x25fc31a81d30036 0x6400780e90052 0xa44c340e3822a) (w 0x38e07184fd01d7 0x75c15780f50419 0x43403580b700e6 0x40c007811506ae)) (q (w 0x6c4cb80e91376 0x38c0a1800e80e7 0x265c07489bb006a 0x3e03988cb0036) (w 0x3c00dc22b0095 0x2542007c11500d6 0x6c0078115009e 0x3aa007c06b022a))) (q (q (w 0x192c03b401b89d6 0x409b80110a2e 0x19f4454863308c2 0x3c03f827f052e) (w 0xe642ee86170206 0x2340c685670aae 0x32f432f40018b0a 0x1f4431f8b9914be)) (q (w 0x155c53c8c970f9a 0x401ac3991946 0x134c3cd8103001e 0x3a44dd89710036) (w 0x273c01588cb134a 0xf44e540019396 0x325c4d240018002 0x26ec31a800f0532)))) (q (q (q (w 0x100201ec00101d2 0x73461086650896 0x158c004892510be 0x2b643e487cf0dde) (w 0xa641cc8a7914fe 0xf427488cb0c6a 0x40c07489711376 0x3c00084d30f36)) (q (w 0x2608280e68003 0x400d80b51349 0x278c233400189ca 0x29444fd882f0dee) (w 0x1fc465e877f0f0e 0xa042908d131792 0x14846908297051a 0x627580008037))) (q (q (w 0x4014875f1419 0x297c0dd89f4807b 0x40c0148b1d111e 0x416080430aa2) (w 0x3cc6b7404b807a 0x30c02b80e706ae 0x54425385211a8a 0x12c365810113ea)) (q (w 0xa403f82c10aa2 0x10c08183a5010a 0x3fc00b404b8002 0x28340a88669130a) (w 0x12c00080430052 0xd5c0828056802f 0x40c042807f00b6 0x402188cb01fe))))) (q (q (q (q (w 0x13f40254017802e 0x54461e4017802e 0x3a40148a7d08f6 0x195400080430206) (w 0x5e00780170532 0x261c7778001132d 0xf600b8029007a 0x2244445852300b1)) (q (w 0x1ba4637897b16ca 0x15844428e770e7e 0x26044bf8979130a 0x408180e90052) (w 0xf408086cb002e 0x6c01a40438732 0x263c442873f1316 0x3a43cd899512b2))) (q (q (w 0x1b2c00780170206 0x402180470202 0x10c0238eef007a 0x6e01e80170002) (w 0xa44bf853312f1 0x1f24509800101d2 0x5c00d829914f2 0x20140644035801e)) (q (w 0xa6401a8047160e 0x408183990036 0x601e800f002e 0x172007c52100a1) (w 0x254200bc1510a42 0x232c000801b8122 0x6e00d88ca806b 0x7e2016c0c70059)))) (q (q (q (w 0x18436880a9018e 0x2144a8899701b2 0x23dc4d2403d8002 0xd40148987018a) (w 0x272a021c03d09a6 0x261c4dd8143013a 0x254400e8061141a 0xf426980430ad6)) (q (w 0xd400080e90052 0xd60008437003b 0x22d406788870011 0x221439f894503b6) (w 0x7408086cb00fe 0x40148941006a 0x253c0a186108013 0x3a44a4801d0012))) (q (q (w 0x44a0803502a2 0xb44ca40018052 0x446b8101010a 0x40446b80ed003a) (w 0x7400080d90182 0x24442580d28013 0x364060800909a6 0x1fc00e86cb020e)) (q (w 0x42402a40018002 0x39a004c07d00ea 0x240fc801300e2 0x232c05e810d0216) (w 0x1b444c3807d004a 0x264cb8001010a 0x244bd84e11315 0x37404b80128013))))))) (q (q (q (q (q (q (w 0x9656388ca803b 0xe642ab85211935 0x434081801d139e 0x269401280bd0216) (w 0x265c000800912a2 0x42400580128013 0x2e085824b0222 0x4e06180f301a1)) (q (w 0x19400ec0db0089 0x92c027810b0016 0x232c4cb89a5017a 0x2600080090122) (w 0x26406881090041 0x90c03d810b003a 0x86004800b8d92 0xd5c060801d00ad))) (q (q (w 0x1ec5b289fd071e 0x1a4a012c0850dd2 0x844a1803f09ee 0xc140b340298012) (w 0x24005898a805b 0x2e00482030052 0x3244ac802d007d 0x2c0008991131a)) (q (w 0x2e00480211316 0x27d2004c4eb0011 0x2f445e4021816a 0x244c5800b158e) (w 0xac46540098002 0x5dc041400b9156 0x21401881d304c6 0x2cc3f4402984e6)))) (q (q (q (w 0x2bc41286410c1e 0x387470a8c9b1aca 0x129c290814b0376 0x153c2bf8029130e) (w 0x26c446589c30dd2 0xa600089510206 0x243408480790159 0x764367823f0622)) (q (w 0x9cc04280291376 0x2400589cb1196 0x1d7c08680fc8017 0xa64e7800909a6) (w 0x313c350841d01bd 0x1bec0bb8bb1042a 0x434042807d014a 0x15e4000826303a6))) (q (q (w 0x1bc018805706ae 0x434042800900fa 0x208c0ef89ba8057 0x261c2908d3100a2) (w 0x25440ba810d0056 0x1bec3a489c31396 0x242a7800b0052 0xbaa014c4f70017)) (q (w 0xa450689850d96 0x90c00484d3008e 0x84308402b8016 0x26a4007897c805b) (w 0x2eea01ac0011356 0x643ea8145189e 0xf604283570112 0x96407c818708b1))))) (q (q (q (q (w 0x75c212821507f2 0x28402981250182 0x25402b80d50222 0x15dc242803d0136) (w 0x153c4ee888f14be 0x334121807b0012 0xf600086cb010a 0x740e9801900ad)) (q (w 0xf41c780c1061a 0x1b2c042824300f6 0x52c0098d648033 0x4e2a784a70a42) (w 0x1ec0ba86cb0032 0x24121802d021e 0x640ed89408033 0x3db200cc009005a))) (q (q (w 0x26e44a78985001e 0xac0148019137e 0x2e004800b000a 0x22ac465808d0235) (w 0xf946318ad8801f 0x4fc74a841d0c66 0x87c01380110ace 0x1504046861f0f86)) (q (w 0x204c14988a88033 0xfec23e84d5010e 0x187433984250022 0x39425280270ace) (w 0xec01780f7027e 0x1042a780190382 0x29c1cc80010a82 0x47c0ba85a902a2)))) (q (q (q (w 0x9a00cc085011a 0x64337841b027e 0x6603780410a82 0x39430e812f0225) (w 0xec07b80271cda 0x174436781c10176 0x214046811f0a82 0x22c008401d8002)) (q (w 0x9c35286a7025e 0x150400e861f043e 0x644dd86cf011a 0x240378151014e) (w 0x3c4a889cb139e 0x240a889870016 0x3c40938a08801f 0xcc28b80df01ca))) (q (q (w 0x7042bc800d0076 0x3fc07780a502b2 0x232c04780850206 0x403e84bd0012) (w 0x36007800b12a2 0x1a43458d590b25 0x11940cc8ba109aa 0x2f2403684af0aee)) (q (w 0x2cd452f8a9f023e 0xd6c37e878713d2 0x222c447851b06ae 0x326c69288911112) (w 0x153c50084bd13ba 0xe64374817511f2 0x1bc04289c312e2 0x23f2008c0011362)))))) (q (q (q (q (q (w 0x5d40088019920a 0x344a880090a9e 0x261a006c00f0016 0x344a886e91146) (w 0x3e27b800d801e 0x261473b85e7013d 0x84008c4d3008e 0x76004800d001e)) (q (w 0x210c52f8cf90029 0x222c44787d3166a 0x9428d80391122 0x4c4c08955098e) (w 0x23e400c86cb0202 0x153c0ba80351402 0x1ba403d80050012 0x24008801d0027))) (q (q (w 0x2e007800d0016 0x25044a981db0059 0x3c005894f0196 0xdc005c009001a) (w 0x141404888ca801b 0x80c0058009001a 0x44d8400b8016 0x1d3402089ce801b)) (q (w 0x5444c3800b0caa 0x1e044dd400f8012 0x15c1ab82b50faa 0x434018806f03a6) (w 0x153c0068603010a 0x1f4007800b0012 0x18ec2438af88023 0x81c47c867f153e)))) (q (q (q (w 0x254408182991402 0x180c3b089711386 0x242a78011001a 0x4600786e90016) (w 0x25444c381031c29 0x3c008800d0c06 0x3e00580090a9e 0x99c10a401189ee)) (q (w 0x145c6e2807703a6 0x208c0408573084a 0x115424283fb113a 0x40c04980e11502) (w 0x153c121822d023a 0x26044a08a0d00f6 0x25f432a8005187a 0x2c0078047098e))) (q (q (w 0x4008800909a6 0x324c00180b8802b 0x1f2442c83970726 0x404081845515b2) (w 0x131c61e80150532 0x134c02389411302 0x2c32a80090a9e 0xe008800f000a)) (q (w 0x1ec121822d000d 0xc37d874b001e 0x251a003c00b0caa 0x153c0f480170206) (w 0x144fa84830002 0x251c0f48948802b 0xc00380150026 0x153c00780050022))))) (q (q (q (q (w 0xe000800b0012 0x1244c34007806e 0x134c0a88a0d1176 0xc048800b0012) (w 0x38f4150400f800e 0x2ca443b8a131196 0x2441d281230162 0x1dd2008c0010df6)) (q (w 0x261c70a806101ae 0x153c3a3800d0c06 0x3c00886fb0caa 0x240058003000e) (w 0x25f418489a8801b 0x8b403140138002 0x44006805f0612 0x2c0018007001e))) (q (q (w 0x30c05540158012 0x131c3658e590242 0x3c006807b002a 0x240058003000e) (w 0x21402780a2802b 0x540f484c71cb2 0x4400680050026 0x2c0018007001e)) (q (w 0x1c34001c0090a9e 0x1ba42dc8944800b 0x25ec0a884a70582 0x80c0018009000a) (w 0x2692003c003134a 0x25ec0a8800700ce 0x2400182c1000a 0x272002c4e50007)))) (q (q (q (w 0x143fc400780c2 0x13f400140058006 0x2e27a80028013 0x36001856b1471) (w 0x261a007c4f10005 0x1c4a8800f003e 0x13f400680050006 0x1e00489cb0006)) (q (w 0xc2b5870f017d 0x357408b801a8007 0x15840a182b51636 0x180c37489711386) (w 0x26c400180050292 0x261c006c001000e 0xa1c0024011801e 0x3cc00789870006))) (q (q (w 0x764186838f0622 0x26ec3678085021a 0x18c4003400f8022 0x460078003000a) (w 0x232c008803712a1 0x134003400b8016 0x460078003000a 0x6741488c7f1c25)) (q (w 0x31bc5348023071e 0x223c5a68b291d9e 0x202c5bb87a513f6 0x3ec4ef80611026) (w 0x26ec008801b12a2 0x2140028561001a 0xc4d889711386 0x2c4c38007001e))))))))) (w 0x90002 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h63 h64 h78 h91 h100 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1019,(R Z1787 u36 36),Z2753⟩,⟨⟨(R u100 Z186 100),Z3878,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1187,(R u101 Z2000 101),Z2910⟩,⟨⟨(R u15 Z530 15),(R Z4012 u60 60),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u91 Z1372 91),(R u108 Z2268 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u78 Z819 78),Z4118,(R u78 Z819 78),(R u78 Z819 78)⟩,Z1541,Z2511,Z3434⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u108 (R u100 Z1862 100) 108),Z2796⟩,⟨⟨Z400,Z3909,Z400,Z400⟩,Z1213,(R u100 Z2056 100),(R u121 Z2937 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4032,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u91 Z1426 91),Z2341,Z3209⟩,⟨⟨Z898,Z4136,Z898,Z898⟩,(R u91 Z1584 91),Z2590,Z3512⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3786,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1085 21),(R u101 Z1898 101),(R u63 Z2824 63)⟩,⟨⟨Z455,Z3932,Z455,Z455⟩,Z1229,Z2135,(R u121 Z2980 121)⟩,⟨⟨(R u78 Z710 78),Z4068,(R u78 Z710 78),(R u78 Z710 78)⟩,(R u21 Z1455 21),(R u78 Z2374 78),Z3308⟩,⟨⟨Z932,Z4155,Z932,Z932⟩,Z1644,Z2644,Z3570⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,(R u21 Z1140 21),Z1957,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u78 Z496 78),Z3995,(R u78 Z496 78),(R u78 Z496 78)⟩,(R (R Z1310 u28 28) u58 58),(R u108 (R u100 Z2251 100) 108),Z3096⟩,⟨⟨(R u15 Z749 15),Z4087,(R u15 Z749 15),(R u15 Z749 15)⟩,Z1513,(R u63 (R u15 Z2401 15) 63),Z3331⟩,⟨Z981,(R u101 (R u65 Z1704 65) 101),(R u100 Z2687 100),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1029,(R u100 Z1799 100),Z2767⟩,⟨⟨(R u78 Z287 78),Z3882,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1191,Z2020,(R u57 Z2925 57)⟩,⟨⟨(R u91 Z554 91),Z4019,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1384 91),(R u37 Z2278 37),Z3186⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4122,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u78 Z1545 78),Z2551,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R u37 Z1874 37),Z2800⟩,⟨⟨Z404,(R Z3915 u60 60),Z404,Z404⟩,Z1217,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨(R u108 Z604 108),Z4039,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u91 Z1430 91),(R Z2351 u14 14),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z903,Z4141,Z903,Z903⟩,Z1609,Z2594,Z3519⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3792,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1106 85),(R u37 Z1907 37),Z2839⟩,⟨⟨Z469,Z3936,Z469,Z469⟩,(R u57 Z1242 57),(R (R Z2143 u44 44) u58 58),(R u121 Z3028 121)⟩,⟨⟨(R u78 Z720 78),Z4072,(R u78 Z720 78),(R u78 Z720 78)⟩,(R u85 Z1481 85),(R u63 Z2385 63),(R Z3313 u127 127)⟩,⟨⟨Z942,Z4159,Z942,Z942⟩,Z1654,Z2675,Z3614⟩⟩,⟨⟨⟨Z155,Z3835,Z155,Z155⟩,(R u21 Z1145 21),(R u37 Z1961 37),Z2887⟩,⟨⟨Z501,Z3999,Z501,Z501⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2256 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u15 Z784 15),Z4093,(R u15 Z784 15),(R u15 Z784 15)⟩,(R Z1524 u14 14),(R (R Z2433 u79 79) u127 127),Z3339⟩,⟨Z990,(R Z1734 u36 36),Z2691,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u108 (R u100 Z1846 100) 108),Z2776⟩,⟨⟨(R Z296 u69 69),Z3886,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1195,(R Z2034 u36 36),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z566,Z4024,Z566,Z566⟩,(R u91 Z1391 91),Z2299,Z3198⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4127,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u15 Z1556 15),(R (R Z2565 u52 52) u58 58),Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨(R u1 Z417 1),Z3922,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1221,(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨⟨Z612,Z4043,Z612,Z612⟩,Z1434,(R Z2355 u14 14),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z923,(R Z4145 u60 60),Z923,Z923⟩,(R Z1630 u64 64),(R (R Z2616 u52 52) u59 59),Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),(R u37 Z1913 37),(R Z2856 u127 127)⟩,⟨⟨Z479,Z3982,Z479,Z479⟩,(R u121 Z1268 121),Z2168,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u15 Z725 15),(R Z4076 u60 60),(R u15 Z725 15),(R u15 Z725 15)⟩,(R u85 Z1490 85),(R u15 Z2389 15),Z3318⟩,⟨(R Z962 u27 27),Z1658,(R u100 Z2679 100),Z3618⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3861,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1166 85),(R u37 Z1971 37),Z2899⟩,⟨⟨Z505,Z4003,Z505,Z505⟩,Z1331,(R u108 (R u100 Z2260 100) 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z794,(R Z4097 u60 60),Z794,Z794⟩,Z1530,(R (R Z2456 u44 44) u64 64),Z3384⟩,⟨(R Z1010 u28 28),(R u100 Z1752 100),(R u37 (R u21 Z2710 21) 37),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3743,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),(R u108 (R u100 Z1855 100) 108),Z2791⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3903,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1200,(R u100 Z2049 100),(R u121 Z2933 121)⟩,⟨⟨(R Z586 u28 28),Z4028,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u91 Z1422 91),Z2330,Z3205⟩,⟨⟨Z883,Z4131,Z883,Z883⟩,(R u63 (R u15 Z1563 15) 63),Z2580,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u101 Z1892 101),Z2813⟩,⟨⟨(R u65 Z443 65),Z3927,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,(R u121 Z2109 121),(R u121 Z2976 121)⟩,⟨⟨(R u78 Z654 78),(R Z4047 u60 60),(R u78 Z654 78),(R u78 Z654 78)⟩,Z1439,(R u78 Z2368 78),Z3304⟩,⟨⟨Z928,Z4150,Z928,Z928⟩,Z1637,Z2636,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R u101 Z1938 101),Z2863⟩,⟨⟨Z488,Z3988,Z488,Z488⟩,Z1288,(R (R Z2194 u44 44) u59 59),Z3091⟩,⟨⟨(R u15 Z742 15),Z4083,(R u15 Z742 15),(R u15 Z742 15)⟩,Z1501,(R u63 Z2394 63),Z3323⟩,⟨(R u91 Z971 91),(R u37 (R u1 Z1678 1) 37),(R u100 Z2683 100),Z3635⟩⟩,⟨⟨⟨Z181,Z3874,Z181,Z181⟩,(R u85 Z1170 85),(R u101 Z1987 101),Z2906⟩,⟨⟨(R u15 Z517 15),Z4008,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1338,(R u108 (R u100 Z2264 100) 108),(R Z3155 u127 127)⟩,⟨⟨(R u78 Z814 78),Z4114,(R u78 Z814 78),(R u78 Z814 78)⟩,Z1537,(R (R Z2461 u44 44) u64 64),Z3412⟩,⟨(R (R Z1014 u28 28) u52 52),Z1763,(R u101 (R u85 Z2736 85) 101),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1021,(R Z1788 u36 36),Z2764⟩,⟨⟨(R u100 Z187 100),Z3879,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1188,Z2009,Z2911⟩,⟨⟨(R u91 Z541 91),Z4013,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1375 91),(R u108 (R u100 Z2269 100) 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z820,Z4119,Z820,Z820⟩,(R u78 Z1542 78),(R u121 Z2516 121),Z3436⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),(R u108 (R u100 Z1864 100) 108),Z2797⟩,⟨⟨Z401,Z3912,Z401,Z401⟩,Z1214,Z2057,(R u121 Z2938 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4035,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u91 Z1427 91),Z2343,Z3210⟩,⟨⟨Z899,Z4137,Z899,Z899⟩,(R (R Z1603 u79 79) u127 127),Z2591,Z3514⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3787,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),(R u101 Z1901 101),(R u63 Z2826 63)⟩,⟨⟨Z459,Z3933,Z459,Z459⟩,Z1230,(R (R Z2138 u44 44) u58 58),(R u121 Z2981 121)⟩,⟨⟨(R u78 Z712 78),Z4069,(R u78 Z712 78),(R u78 Z712 78)⟩,(R u21 Z1456 21),(R u78 Z2375 78),Z3309⟩,⟨⟨Z933,(R Z4156 u60 60),Z933,Z933⟩,Z1650,Z2645,Z3598⟩⟩,⟨⟨⟨Z146,Z3831,Z146,Z146⟩,(R u21 Z1141 21),Z1958,(R Z2883 u64 64)⟩,⟨⟨(R u78 Z497 78),Z3996,(R u78 Z497 78),(R u78 Z497 78)⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2252 108),(R u108 Z3097 108)⟩,⟨⟨Z777,Z4088,Z777,Z777⟩,Z1515,(R u63 (R u15 Z2402 15) 63),Z3333⟩,⟨(R u91 Z982 91),Z1712,Z2688,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1030,(R u100 Z1801 100),Z2768⟩,⟨⟨(R u78 Z288 78),Z3883,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1192,Z2025,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z558 91),Z4020,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1388 91),(R u37 Z2281 37),Z3192⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4124,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u78 Z1546 78),Z2560,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1065 85),(R u37 Z1875 37),Z2801⟩,⟨⟨Z405,Z3916,Z405,Z405⟩,Z1218,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨(R u108 Z607 108),Z4040,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1431,(R Z2352 u14 14),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z920,Z4142,Z920,Z920⟩,(R Z1627 u28 28),Z2606,Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u37 Z1908 37),Z2842⟩,⟨⟨Z473,(R Z3937 u60 60),Z473,Z473⟩,(R u57 Z1245 57),(R u108 Z2147 108),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 Z721 78),Z4073,(R u78 Z721 78),(R u78 Z721 78)⟩,(R u85 Z1482 85),(R u15 Z2386 15),(R Z3314 u127 127)⟩,⟨⟨Z943,(R Z4162 u60 60),Z943,Z943⟩,Z1655,(R u100 Z2676 100),Z3615⟩⟩,⟨⟨⟨Z158,Z3837,Z158,Z158⟩,(R u85 Z1156 85),(R u37 Z1962 37),Z2893⟩,⟨⟨(R u78 Z502 78),Z4000,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1316,(R u108 (R u100 Z2257 100) 108),(R u57 Z3111 57)⟩,⟨⟨(R u15 Z785 15),Z4094,(R u15 Z785 15),(R u15 Z785 15)⟩,(R Z1525 u14 14),Z2435,Z3341⟩,⟨Z992,(R Z1735 u36 36),(R u100 Z2692 100),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u108 (R u100 Z1849 100) 108),Z2777⟩,⟨⟨(R u15 Z308 15),Z3895,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1196,(R u100 Z2043 100),(R u121 Z2930 121)⟩,⟨⟨Z567,Z4025,Z567,Z567⟩,(R u91 Z1392 91),(R u101 Z2320 101),Z3201⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4128,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u63 Z1557 63),(R Z2566 u58 58),Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u101 Z1889 101),Z2806⟩,⟨⟨(R u1 Z421 1),Z3923,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1222,(R u121 Z2096 121),(R u121 Z2973 121)⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4044,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,Z1435,Z2358,Z3301⟩,⟨⟨Z924,Z4146,Z924,Z924⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2618 u52 52) u59 59),Z3557⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R Z2858 u127 127)⟩,⟨⟨(R Z480 u14 14),Z3983,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u121 Z1271 121),Z2170,Z3085⟩,⟨⟨(R u15 Z730 15),Z4077,(R u15 Z730 15),(R u15 Z730 15)⟩,(R u85 Z1493 85),(R u63 Z2390 63),Z3319⟩,⟨(R u91 Z967 91),(R u37 (R u1 Z1666 1) 37),Z2680,Z3619⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,(R u85 Z1167 85),(R u37 Z1972 37),Z2900⟩,⟨⟨Z512,Z4004,Z512,Z512⟩,Z1335,(R u108 Z2261 108),(R u121 Z3137 121)⟩,⟨⟨Z795,(R Z4098 u60 60),Z795,Z795⟩,(R u78 Z1532 78),(R (R Z2458 u44 44) u64 64),Z3385⟩,⟨(R (R Z1011 u28 28) u52 52),(R u100 Z1753 100),(R u37 (R u21 Z2716 21) 37),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1050 21),(R u108 (R u100 Z1858 100) 108),Z2792⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3905,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1201,(R u100 Z2050 100),(R u121 Z2934 121)⟩,⟨⟨(R Z587 u44 44),Z4029,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u91 Z1423 91),Z2332,Z3206⟩,⟨⟨Z894,Z4133,Z894,Z894⟩,(R u63 (R u15 Z1569 15) 63),Z2586,Z3508⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u101 Z1894 101),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z446 65),Z3929,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,Z2112,(R u121 Z2977 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4048,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1440,Z2369,Z3305⟩,⟨⟨Z929,(R Z4151 u60 60),Z929,Z929⟩,Z1639,Z2639,Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u101 Z1939 101),Z2869⟩,⟨⟨(R u78 Z491 78),Z3989,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1293,(R (R Z2195 u44 44) u59 59),(R u108 Z3092 108)⟩,⟨⟨(R u15 Z743 15),Z4084,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1504,(R u15 Z2395 15),Z3325⟩,⟨Z972,(R u101 (R u65 Z1692 65) 101),Z2684,Z3639⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3875,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1171 85),(R u101 Z1996 101),Z2907⟩,⟨⟨(R u15 Z519 15),Z4009,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1339,(R u108 Z2265 108),Z3158⟩,⟨⟨(R u78 Z815 78),Z4115,(R u78 Z815 78),(R u78 Z815 78)⟩,(R u78 Z1538 78),(R u108 Z2473 108),Z3417⟩,⟨(R (R Z1015 u28 28) u52 52),Z1765,(R u101 (R u85 Z2742 85) 101),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u100 Z1797 100),Z2765⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,Z1189,Z2011,(R u57 Z2923 57)⟩,⟨⟨(R u91 Z546 91),Z4014,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1378 91),(R u108 Z2272 108),(R Z3182 u64 64)⟩,⟨⟨Z822,Z4120,Z822,Z822⟩,(R u78 Z1543 78),Z2541,Z3437⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1061 85),(R u100 Z1867 100),Z2798⟩,⟨⟨Z402,Z3913,Z402,Z402⟩,Z1215,Z2064,(R u121 Z2939 121)⟩,⟨⟨(R u108 Z595 108),Z4036,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u91 Z1428 91),Z2346,(R u63 Z3231 63)⟩,⟨⟨Z900,(R Z4138 u60 60),Z900,Z900⟩,Z1606,Z2592,Z3515⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3789,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),Z2829⟩,⟨⟨Z462,Z3934,Z462,Z462⟩,Z1232,(R (R Z2140 u44 44) u58 58),(R u121 Z2982 121)⟩,⟨⟨(R u78 Z718 78),Z4070,(R u78 Z718 78),(R u78 Z718 78)⟩,(R u21 Z1458 21),Z2376,Z3310⟩,⟨⟨Z934,(R Z4157 u60 60),Z934,Z934⟩,Z1651,Z2646,Z3604⟩⟩,⟨⟨⟨Z149,Z3832,Z149,Z149⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u78 Z498 78),Z3997,(R u78 Z498 78),(R u78 Z498 78)⟩,(R (R Z1312 u28 28) u58 58),(R u108 (R u100 Z2254 100) 108),Z3100⟩,⟨⟨(R u15 Z782 15),Z4090,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1518,(R (R Z2431 u79 79) u127 127),Z3335⟩,⟨Z985,Z1729,(R u100 Z2689 100),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1036,Z1808,Z2770⟩,⟨⟨(R u78 Z290 78),Z3884,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1193,Z2031,(R u57 Z2927 57)⟩,⟨⟨(R Z560 u79 79),Z4021,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u91 Z1389 91),(R u37 Z2284 37),Z3195⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4125,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1548,(R (R Z2562 u52 52) u58 58),Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R u37 Z1879 37),Z2802⟩,⟨⟨Z406,Z3920,Z406,Z406⟩,Z1219,(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨(R u108 Z609 108),Z4041,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1432,(R Z2353 u14 14),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z921,Z4143,Z921,Z921⟩,(R (R Z1628 u28 28) u64 64),Z2613,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u37 Z1910 37),Z2851⟩,⟨⟨Z474,Z3938,Z474,Z474⟩,(R Z1256 u27 27),(R u108 Z2154 108),(R u121 Z3039 121)⟩,⟨⟨(R u78 Z722 78),Z4074,(R u78 Z722 78),(R u78 Z722 78)⟩,(R u85 Z1487 85),Z2387,(R Z3315 u127 127)⟩,⟨⟨Z946,Z4163,Z946,Z946⟩,Z1656,Z2677,Z3616⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3840,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1157 85),(R u37 Z1969 37),Z2894⟩,⟨⟨(R u78 Z503 78),Z4001,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1325,(R u108 (R u100 Z2258 100) 108),(R u57 Z3112 57)⟩,⟨⟨(R u15 Z786 15),Z4095,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1527,Z2437,Z3351⟩,⟨Z995,(R u100 Z1749 100),(R u100 Z2693 100),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1040,(R u108 (R u100 Z1852 100) 108),Z2778⟩,⟨⟨(R Z323 u5 5),Z3899,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1197,(R u100 Z2044 100),(R u121 Z2931 121)⟩,⟨⟨Z570,Z4026,Z570,Z570⟩,(R u91 Z1393 91),Z2325,Z3202⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4129,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u15 Z1561 15),(R (R Z2567 u52 52) u58 58),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z434 65),Z3925,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1223,(R u121 Z2100 121),(R u121 Z2974 121)⟩,⟨⟨(R u78 Z650 78),Z4045,(R u78 Z650 78),(R u78 Z650 78)⟩,Z1437,(R u78 Z2362 78),Z3302⟩,⟨⟨Z925,Z4148,Z925,Z925⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2619 u52 52) u59 59),Z3559⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1128,(R u101 Z1936 101),Z2859⟩,⟨⟨(R Z484 u14 14),Z3984,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2191 u44 44) u59 59),Z3089⟩,⟨⟨(R u15 Z736 15),Z4081,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1496,(R u15 Z2391 15),Z3321⟩,⟨Z969,(R u37 (R u1 Z1672 1) 37),(R u100 Z2681 100),Z3620⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3868,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1168 85),(R u37 Z1974 37),Z2901⟩,⟨⟨(R u15 Z513 15),Z4005,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1336,(R u108 Z2262 108),(R u121 Z3138 121)⟩,⟨⟨Z796,Z4099,Z796,Z796⟩,Z1533,(R Z2459 u64 64),Z3390⟩,⟨(R Z1012 u52 52),(R u100 Z1754 100),(R u37 (R u21 Z2719 21) 37),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3747,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1052 21),(R u108 (R u100 Z1859 100) 108),Z2793⟩,⟨⟨Z360,Z3907,Z360,Z360⟩,Z1202,Z2053,(R u121 Z2935 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4030,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u91 Z1424 91),Z2335,Z3207⟩,⟨⟨Z896,Z4134,Z896,Z896⟩,(R u63 (R u15 Z1573 15) 63),Z2588,Z3509⟩⟩,⟨⟨⟨Z87,Z3783,Z87,Z87⟩,(R u21 Z1080 21),(R u101 Z1895 101),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z447 65),Z3930,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,Z2117,(R u121 Z2978 121)⟩,⟨⟨(R u78 Z701 78),Z4065,(R u78 Z701 78),(R u78 Z701 78)⟩,Z1446,(R u78 Z2371 78),Z3306⟩,⟨⟨Z930,Z4152,Z930,Z930⟩,Z1641,Z2641,Z3568⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1132 21),(R u101 Z1940 101),Z2875⟩,⟨⟨(R u78 Z492 78),Z3991,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1294,(R u108 Z2205 108),Z3093⟩,⟨⟨(R u15 Z747 15),Z4085,(R u15 Z747 15),(R u15 Z747 15)⟩,Z1507,(R u63 (R u15 Z2398 15) 63),Z3327⟩,⟨(R u91 Z979 91),(R u101 (R u65 Z1698 65) 101),(R u100 Z2685 100),Z3641⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3876,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1180,(R u101 Z1997 101),Z2908⟩,⟨⟨Z521,Z4010,Z521,Z521⟩,Z1340,(R u108 (R u100 Z2266 100) 108),Z3178⟩,⟨⟨(R u78 Z817 78),Z4116,(R u78 Z817 78),(R u78 Z817 78)⟩,Z1539,Z2488,Z3432⟩,⟨Z1016,Z1782,(R u101 (R u85 Z2745 85) 101),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3715,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1026,(R u100 Z1798 100),Z2766⟩,⟨⟨(R u78 Z284 78),Z3881,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1190,Z2019,(R u57 Z2924 57)⟩,⟨⟨(R u91 Z548 91),Z4017,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1381 91),Z2276,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z828 u79 79),(R Z4121 u60 60),(R Z828 u79 79),(R Z828 u79 79)⟩,Z1544,Z2547,Z3439⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u37 Z1873 37),Z2799⟩,⟨⟨Z403,Z3914,Z403,Z403⟩,Z1216,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨(R u108 Z598 108),Z4037,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u91 Z1429 91),Z2350,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z901,Z4139,Z901,Z901⟩,Z1608,Z2593,Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3791,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1105 85),(R u37 Z1906 37),Z2838⟩,⟨⟨Z463,Z3935,Z463,Z463⟩,Z1235,(R (R Z2141 u44 44) u58 58),(R u121 Z3027 121)⟩,⟨⟨(R u78 Z719 78),Z4071,(R u78 Z719 78),(R u78 Z719 78)⟩,(R u85 Z1475 85),Z2383,(R Z3311 u127 127)⟩,⟨⟨Z936,Z4158,Z936,Z936⟩,Z1653,Z2674,Z3613⟩⟩,⟨⟨⟨Z152,Z3833,Z152,Z152⟩,(R u21 Z1144 21),(R u37 Z1960 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z499,Z3998,Z499,Z499⟩,(R Z1313 u58 58),(R u108 Z2255 108),Z3105⟩,⟨⟨(R u15 Z783 15),Z4092,(R u15 Z783 15),(R u15 Z783 15)⟩,(R Z1521 u14 14),(R (R Z2432 u79 79) u127 127),Z3337⟩,⟨Z989,Z1732,(R u100 Z2690 100),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1037,Z1811,Z2771⟩,⟨⟨(R u78 Z293 78),Z3885,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1194,(R Z2033 u36 36),(R u57 Z2928 57)⟩,⟨⟨Z565,Z4023,Z565,Z565⟩,(R u91 Z1390 91),(R u37 Z2285 37),Z3196⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4126,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1553,(R (R Z2563 u52 52) u58 58),Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u37 Z1882 37),Z2803⟩,⟨⟨(R u1 Z408 1),Z3921,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨(R u108 Z610 108),Z4042,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1433,(R Z2354 u14 14),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z922,Z4144,Z922,Z922⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),(R u37 Z1911 37),(R Z2853 u127 127)⟩,⟨⟨Z475,Z3981,Z475,Z475⟩,(R u121 (R u91 Z1265 91) 121),(R u108 Z2156 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z723 78),Z4075,(R u78 Z723 78),(R u78 Z723 78)⟩,(R u85 Z1488 85),(R u63 Z2388 63),Z3317⟩,⟨⟨(R Z957 u27 27),(R Z4165 u60 60),(R Z957 u27 27),(R Z957 u27 27)⟩,Z1657,Z2678,Z3617⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3854,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1159 85),(R u37 Z1970 37),Z2896⟩,⟨⟨(R u78 Z504 78),Z4002,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1328,(R u108 Z2259 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u15 Z787 15),Z4096,(R u15 Z787 15),(R u15 Z787 15)⟩,(R u78 Z1529 78),Z2450,Z3359⟩,⟨Z1001,(R u100 Z1750 100),Z2700,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,(R u108 (R u100 Z1853 100) 108),Z2790⟩,⟨⟨Z336,Z3901,Z336,Z336⟩,Z1199,Z2047,(R u121 Z2932 121)⟩,⟨⟨Z576,Z4027,Z576,Z576⟩,(R u91 Z1421 91),Z2329,Z3204⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4130 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u63 Z1562 63),Z2574,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u101 Z1891 101),Z2812⟩,⟨⟨(R u65 Z441 65),Z3926,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,(R u121 Z2106 121),(R u121 Z2975 121)⟩,⟨⟨(R u78 Z651 78),Z4046,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1438,(R u78 Z2365 78),Z3303⟩,⟨⟨Z927,Z4149,Z927,Z927⟩,Z1634,Z2630,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u101 Z1937 101),Z2862⟩,⟨⟨(R u78 Z486 78),Z3987,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2193 u44 44) u59 59),(R u108 Z3090 108)⟩,⟨⟨(R u15 Z741 15),Z4082,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1500,(R u63 (R u15 Z2392 15) 63),Z3322⟩,⟨(R u91 Z970 91),(R u37 (R u1 Z1677 1) 37),Z2682,Z3632⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3873,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1169 85),Z1983,Z2905⟩,⟨⟨Z516,Z4007,Z516,Z516⟩,Z1337,(R u108 (R u100 Z2263 100) 108),(R u121 Z3150 121)⟩,⟨⟨Z797,Z4100,Z797,Z797⟩,(R u78 Z1536 78),(R (R Z2460 u44 44) u64 64),Z3394⟩,⟨(R (R Z1013 u28 28) u52 52),Z1758,(R u37 (R u21 Z2720 21) 37),Z3690⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,(R u21 Z1057 21),(R u108 (R u100 Z1861 100) 108),Z2794⟩,⟨⟨Z379,Z3908,Z379,Z379⟩,Z1205,(R u100 Z2054 100),(R u121 Z2936 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4031 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u91 Z1425 91),Z2340,Z3208⟩,⟨⟨Z897,Z4135,Z897,Z897⟩,(R u91 Z1580 91),Z2589,Z3510⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,(R u21 Z1081 21),(R u101 Z1896 101),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z450 65),Z3931,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1228,Z2122,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z708 78),Z4066,(R u78 Z708 78),(R u78 Z708 78)⟩,(R u21 Z1449 21),(R u78 Z2373 78),Z3307⟩,⟨⟨Z931,Z4154,Z931,Z931⟩,Z1642,Z2642,Z3569⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,(R u21 Z1133 21),(R u101 Z1941 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z495,Z3992,Z495,Z495⟩,Z1305,Z2222,(R u108 Z3095 108)⟩,⟨⟨(R u15 Z748 15),Z4086,(R u15 Z748 15),(R u15 Z748 15)⟩,Z1511,(R u63 Z2399 63),Z3328⟩,⟨(R u91 Z980 91),(R u101 (R u65 Z1703 65) 101),Z2686,Z3644⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3877,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1182,(R u101 Z1998 101),Z2909⟩,⟨⟨(R u15 Z525 15),(R Z4011 u60 60),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u91 Z1369 91),(R u108 (R u100 Z2267 100) 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u78 Z818 78),Z4117,(R u78 Z818 78),(R u78 Z818 78)⟩,(R u78 Z1540 78),(R u57 Z2490 57),Z3433⟩,⟨Z1017,Z1785,(R u101 (R u85 Z2746 85) 101),Z3708⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
