import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2611241 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532079) (lf 7449731087) (lf 3309861)) (node (lf 13490266249) (lf 7084346957107568115856) (lf 4501428942933745877018) (lf 3187075)) (node (lf 1237015) (lf 139101174472861) (lf 8302034753247350751392) (lf 16912449571)) (node (lf 15100813469) (lf 56630687899719) (lf 1007667) (lf 15772221512))) (node (node (lf 1409359877) (lf 12684992677) (lf 12396576851988690042896) (lf 3277107)) (node (lf 18143082815497) (lf 12617949348) (lf 68725718556749) (lf 9664512016)) (node (lf 3959660571) (lf 8523341871) (lf 495453140528414790) (lf 138549740404776)) (node (lf 29139809902597) (lf 119311039013061) (lf 68727664771132) (lf 983126))) (node (node (lf 1105927) (lf 11879702695) (lf 5839167571) (lf 3293511)) (node (lf 3422724115) (lf 12685107355) (lf 139103053717709) (lf 10469818396)) (node (lf 2213753419977885646860) (lf 141300197744829) (lf 876643) (lf 13087801408)) (node (lf 10847144907794593103878) (lf 1679555) (lf 17248821441) (lf 16913358972))) (node (node (lf 40134925950983) (lf 35737416572945) (lf 47834326425623) (lf 3342685)) (node (lf 10182981059645553156114) (lf 68723570810925) (lf 69825364451415) (lf 13422362659)) (node (lf 6375858199) (lf 1613893) (lf 16040714415) (lf 15033172035)) (node (lf 97318121808009) (lf 7315628109) (lf 3293455) (lf 97318121808009)))) (node (node (node (lf 286739) (lf 1417261) (lf 16040730831) (lf 3227943)) (node (lf 86321394720901) (lf 1482805) (lf 53332555817045) (lf 3342715)) (node (lf 1237127) (lf 139100905906333) (lf 13060772241828601151522) (lf 98967321215016)) (node (lf 15100813457) (lf 56630687883271) (lf 67076786634802) (lf 14227783764))) (node (node (lf 2483200005) (lf 15906218125) (lf 15101206735) (lf 3277117)) (node (lf 2951695233922430500872) (lf 1368215) (lf 105180088500219139439820828) (lf 138548129792016)) (node (lf 102814874558611) (lf 1581121) (lf 1908841) (lf 13087703092)) (node (lf 11611218085) (lf 7969930299079227113608) (lf 140754468831420) (lf 15033262176))) (node (node (lf 2617434119) (lf 11745419407) (lf 1744981) (lf 3244363)) (node (lf 10403111059) (lf 35738222026781) (lf 9298167940976811278492) (lf 138548935098396)) (node (lf 8117288054694580748428) (lf 1153027620231151792) (lf 1941613) (lf 123158187999296)) (node (lf 11745419399) (lf 1794255) (lf 3195139) (lf 1032312))) (node (node (lf 9740205138888510980100) (lf 11879702697) (lf 51682885550102) (lf 3309923)) (node (lf 99516339626131) (lf 95509714830349899919622172) (lf 6376054863) (lf 704547)) (node (lf 4362346525) (lf 11953868503918561476612) (lf 15906513073) (lf 1597547)) (node (lf 1044928033423917192) (lf 14027432077) (lf 3277077) (lf 1044928033423917192)))) (node (node (node (lf 1597573) (lf 4094009381) (lf 16040714383) (lf 3195179)) (node (lf 3154255887) (lf 33538661720085) (lf 51133398294557) (lf 92368640737296)) (node (lf 10805747849) (lf 9298010295745849426076) (lf 15839592612) (lf 109962437656616)) (node (lf 303139) (lf 1646665) (lf 8523833435) (lf 15772319828))) (node (node (lf 9463472261) (lf 4228259887) (lf 114912724066449) (lf 3178821)) (node (lf 6493974569610265067656) (lf 4094124059) (lf 139103322218715) (lf 92369446043676)) (node (lf 33537319477275) (lf 35738221944865) (lf 66527500509225) (lf 123157382692916)) (node (lf 12148121765) (lf 8560262142083443753096) (lf 69827176546398) (lf 15033417824))) (node (node (lf 10134560903) (lf 16040452239) (lf 46734747664404) (lf 3178833)) (node (lf 46731190509587) (lf 68723570860061) (lf 69825498701915) (lf 12080021539)) (node (lf 6375612443) (lf 1153027620096835744) (lf 1941709) (lf 12885884992)) (node (lf 26940786663433) (lf 1053962173398220994) (lf 3293443) (lf 26940786663433))) (node (node (lf 110512261111943) (lf 106114751766697) (lf 15101272265) (lf 3309933)) (node (lf 14295474325) (lf 103916399665309) (lf 1843297) (lf 835619)) (node (lf 6510092321) (lf 14295834821) (lf 1153052362330144976) (lf 16913031292)) (node (lf 368675) (lf 1695823) (lf 3277083) (lf 368675)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 53331750395977) (lf 3178801)) (node (lf 1187857) (lf 270245118056103956) (lf 53332555767837) (lf 109960827043856)) (node (lf 118757323341960) (lf 4362592303) (lf 61029942616135) (lf 11275124776)) (node (lf 1351843) (lf 468418346611163204) (lf 2072701) (lf 15033172054))) (node (node (lf 11074117765) (lf 3154436111) (lf 123709085524113) (lf 3342661)) (node (lf 7674638256168252850312) (lf 3959840795) (lf 139103322218709) (lf 109961632350236)) (node (lf 51129505521685) (lf 292768064666468384) (lf 15638012073) (lf 12080578612)) (node (lf 25841275035655) (lf 745551) (lf 572024230268092478) (lf 16912449638))) (node (node (lf 11208417415) (lf 35737416622097) (lf 118761551593620) (lf 3178845)) (node (lf 46732801187861) (lf 35738221912093) (lf 6510338135) (lf 548899)) (node (lf 6375858209) (lf 680003) (lf 69826438291535) (lf 13423370312)) (node (lf 468400752277372936) (lf 7315529805) (lf 3211529) (lf 468400752277372936))) (node (node (lf 13490004101) (lf 106114751733905) (lf 8255152219) (lf 3285391)) (node (lf 117108525670533) (lf 106115557138589) (lf 53332622934048) (lf 1335403)) (node (lf 53330676293649) (lf 14295801989) (lf 1153052362061512880) (lf 13422477384)) (node (lf 876603) (lf 6375989319) (lf 3178789) (lf 876603))))) (node (node (node (node (lf 155653) (lf 1925295) (lf 4058707078566841466894) (lf 3326245)) (node (lf 7379454313395251101828) (lf 3959857203) (lf 14967087323) (lf 3219847)) (node (lf 5838659603) (lf 103915996946589) (lf 9445746397716005191840) (lf 16912769148)) (node (lf 106113677893777) (lf 47833655336967) (lf 811091) (lf 13422755912))) (node (node (lf 4630585349) (lf 11611185293) (lf 12396644407632502292496) (lf 3309875)) (node (lf 26940249612297) (lf 12617949332) (lf 51132995575837) (lf 9664552976)) (node (lf 6107144219) (lf 11732696719620923932718) (lf 495453140528414758) (lf 11275321384)) (node (lf 10773096719422698307588) (lf 114912455598217) (lf 563017030879117372) (lf 16912449622))) (node (node (lf 1543577607) (lf 12819243183) (lf 6107603027) (lf 3342663)) (node (lf 3422740499) (lf 12819325083) (lf 121510330736797) (lf 10469859356)) (node (lf 3394471143134332092428) (lf 141300197744817) (lf 1007723) (lf 109964048269376)) (node (lf 11745435815) (lf 1794253) (lf 141304157438144) (lf 1032299))) (node (node (lf 40134925950981) (lf 11215841098488869093392) (lf 51682885648454) (lf 3318163)) (node (lf 10537312403) (lf 68723570810909) (lf 6376087639) (lf 13423108168)) (node (lf 279240770828025870) (lf 46734412161093) (lf 131407344681134) (lf 15033983072)) (node (lf 792726454291169416) (lf 6241755149) (lf 3326223) (lf 792726454291169416)))) (node (node (node (lf 9518817198302440767492) (lf 3288703013) (lf 14966972615) (lf 3309863)) (node (lf 95118293082253) (lf 33538661834789) (lf 68725987057755) (lf 85771570872336)) (node (lf 10805764245) (lf 7084401006900703232156) (lf 15637979301) (lf 105564391079976)) (node (lf 15101075617) (lf 98531217785703672605851654) (lf 8523849851) (lf 123159530176596))) (node (node (lf 4630683653) (lf 8707709976289488437388) (lf 123709085573265) (lf 3326269)) (node (lf 2951695242168969052172) (lf 12752044182) (lf 105181121531399715726917660) (lf 9664708624)) (node (lf 119859250954395) (lf 35738356260913) (lf 66527500755017) (lf 109963242962996)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 140754468700348) (lf 15772418144))) (node (node (lf 4764917767) (lf 16040452263) (lf 51132995510293) (lf 3260747)) (node (lf 84672462880915) (lf 68723839311931) (lf 9298154428528259072156) (lf 10470015004)) (node (lf 8117414157133615890572) (lf 1153027620231151776) (lf 1639378441399517260) (lf 12885737536)) (node (lf 1384489) (lf 1925327) (lf 3227907) (lf 16912466044))) (node (node (lf 9731907719) (lf 106114751783057) (lf 123709622493385) (lf 3342691)) (node (lf 117110136283283) (lf 106115557187765) (lf 8523604055) (lf 1335382)) (node (lf 6509830173) (lf 117111747322053) (lf 17248886993) (lf 1925315)) (node (lf 1044931881915957384) (lf 14832738501) (lf 3293461) (lf 1044931881915957384)))) (node (node (node (lf 1204359) (lf 7315234853) (lf 1712209) (lf 3244331)) (node (lf 9961593105863934074886) (lf 32988906012708) (lf 68725718605853) (lf 98965710602256)) (node (lf 87970997764232) (lf 1564735) (lf 129757942939812) (lf 116559507521576)) (node (lf 319523) (lf 44535120453701) (lf 8523833403) (lf 14228062292))) (node (node (lf 10000343173) (lf 3288719375) (lf 15101206733) (lf 3227973)) (node (lf 7674566190327676371080) (lf 8254890043) (lf 139103053766869) (lf 98966515908636)) (node (lf 33537051025429) (lf 292768064666468384) (lf 1908937) (lf 12080431156)) (node (lf 12148056197) (lf 647245) (lf 69827176546366) (lf 876646))) (node (node (lf 11208302727) (lf 1450033) (lf 50583239688212) (lf 3211601)) (node (lf 46732801122323) (lf 35738221977645) (lf 6510338139) (lf 12080930868)) (node (lf 2214780943) (lf 1597507) (lf 1941677) (lf 138551351017536)) (node (lf 26940786647049) (lf 1679437) (lf 3326211) (lf 26940786647049))) (node (node (lf 9731907717) (lf 11879686313) (lf 123159866671304) (lf 3342701)) (node (lf 12147925125) (lf 139100906021045) (lf 53332690051153) (lf 1335398)) (node (lf 35736342732817) (lf 117111478853765) (lf 1153052362330144944) (lf 1032259)) (node (lf 483373) (lf 5436465223) (lf 3326235) (lf 483373)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 53331750395921) (lf 3244337)) (node (lf 9346855575561) (lf 32988905898004) (lf 68725987057741) (lf 116557896908816)) (node (lf 118757994446984) (lf 69823350956079) (lf 61029808365639) (lf 11275165736)) (node (lf 1368227) (lf 468414498119122952) (lf 68727731888189) (lf 835670))) (node (node (lf 13221601413) (lf 7449468967) (lf 14027399313) (lf 3162439)) (node (lf 7674638256168252833928) (lf 8254873627) (lf 123709890928797) (lf 116558702215196)) (node (lf 51131384602653) (lf 35738289045536) (lf 1925227) (lf 138550545711156)) (node (lf 56628003282983) (lf 876635) (lf 17249050849) (lf 1032294))) (node (node (lf 13355901063) (lf 35737416605737) (lf 120960574849172) (lf 3195229)) (node (lf 46732801122309) (lf 68723839311917) (lf 69825498701903) (lf 1597475)) (node (lf 1812127759) (lf 811075) (lf 69826438291503) (lf 14228676692)) (node (lf 468400752277356552) (lf 6241755205) (lf 3326217) (lf 468400752277356552))) (node (node (lf 110512261111941) (lf 12953460905) (lf 6241869851) (lf 3309935)) (node (lf 117110136348821) (lf 139101174472885) (lf 53332622835744) (lf 1925283)) (node (lf 10625756967207516209168) (lf 7822338331541218279556) (lf 1153051262549885104) (lf 123158724870216)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 3195173) (lf 10994736881380318609442))))) (node (node (node (node (lf 286725) (lf 1925307) (lf 14027448519) (lf 3162407)) (node (lf 1155085) (lf 3557187603) (lf 14832853147) (lf 3277179)) (node (lf 5838659591) (lf 139100905971885) (lf 9445746397715736690848) (lf 1032227)) (node (lf 123708011454621) (lf 56629748359175) (lf 811059) (lf 138551887888456))) (node (node (lf 1409392645) (lf 12684992653) (lf 14027448521) (lf 3178813)) (node (lf 44532435656713) (lf 12148048020) (lf 68725718556701) (lf 15771762704)) (node (lf 6107389979) (lf 12953575611) (lf 468430992672604198) (lf 105565196386356)) (node (lf 10773132750418740527108) (lf 119310502109321) (lf 68726725247036) (lf 1032278))) (node (node (lf 4764803079) (lf 16040468655) (lf 6107619411) (lf 3162443)) (node (lf 3025491222364862709779) (lf 1548349) (lf 139103053717661) (lf 15771861020)) (node (lf 103914386186381) (lf 141300197728433) (lf 1941739) (lf 116561118134336)) (node (lf 96218610196615) (lf 1925325) (lf 3162371) (lf 1925246))) (node (node (lf 40134926016521) (lf 11215908654132681342992) (lf 51682885648406) (lf 3162467)) (node (lf 12147925139) (lf 68723570745373) (lf 8523604059) (lf 14227767331)) (node (lf 423372451980984334) (lf 46734143692805) (lf 17248919761) (lf 1597542)) (node (lf 1044931881915957412) (lf 7315496973) (lf 3178773) (lf 1044931881915957412)))) (node (node (node (lf 1106053) (lf 4094042157) (lf 16040714439) (lf 3326247)) (node (lf 918828891648401540) (lf 33538661834773) (lf 53332555816989) (lf 9663963152)) (node (lf 10805764233) (lf 9298023808194401697964) (lf 15906414757) (lf 11274838056)) (node (lf 123708011454609) (lf 113263121064130) (lf 8389615707) (lf 14227914836))) (node (node (lf 4630814725) (lf 1433647) (lf 14027448465) (lf 3244351)) (node (lf 2951695242168969035784) (lf 4228358203) (lf 105181121517887267174711324) (lf 10469269532)) (node (lf 119859250946194) (lf 35738356260897) (lf 66527500754985) (lf 116560312827956)) (node (lf 12148088997) (lf 8560262138234951729288) (lf 139104060407996) (lf 15033368672))) (node (node (lf 4765048839) (lf 12819226767) (lf 50583239802948) (lf 3293515)) (node (lf 1220629) (lf 33539064504349) (lf 1826911) (lf 11274616867)) (node (lf 2214813719) (lf 9445602264933595480224) (lf 1639370194860736556) (lf 12885778496)) (node (lf 26940786663461) (lf 1794243) (lf 3252619) (lf 26940786663461))) (node (node (lf 11342520455) (lf 12953460911) (lf 15101272277) (lf 3178861)) (node (lf 10537312389) (lf 106115557187741) (lf 8523604047) (lf 15033172003)) (node (lf 4362346513) (lf 13758963909) (lf 17248886961) (lf 1597560)) (node (lf 1044931881915941000) (lf 13758931085) (lf 3326229) (lf 1044931881915941000)))) (node (node (node (lf 1335431) (lf 7315365933) (lf 53331750412361) (lf 3309867)) (node (lf 113811198713999) (lf 32988906012692) (lf 53332555767885) (lf 105562780467216)) (node (lf 972865490509791368) (lf 4362592315) (lf 15570862244) (lf 11274993704)) (node (lf 417827) (lf 40136939708425) (lf 8255135803) (lf 138552693194836))) (node (node (lf 11074084997) (lf 7449485359) (lf 123709085556881) (lf 3260741)) (node (lf 7674638247921714299016) (lf 4228341811) (lf 121510733455517) (lf 105563585773596)) (node (lf 51129237069845) (lf 35738289143856) (lf 1908905) (lf 12080472116)) (node (lf 6641602578041397330052) (lf 745549) (lf 69827176415294) (lf 1925222))) (node (node (lf 13355786375) (lf 35737416622121) (lf 120960776315076) (lf 3293521)) (node (lf 29139004465157) (lf 35738221977629) (lf 53332690001999) (lf 12885426211)) (node (lf 4228128791) (lf 565315) (lf 16980484269) (lf 12885934144)) (node (lf 468400752277372964) (lf 5436448837) (lf 3350935) (lf 468400752277372964))) (node (node (lf 92918464454789) (lf 106114751766673) (lf 1794139) (lf 3211631)) (node (lf 14295408773) (lf 139100906021021) (lf 53332622934096) (lf 876579)) (node (lf 53328528777233) (lf 13490495621) (lf 1071986469257216176) (lf 1597566)) (node (lf 483375) (lf 6376005711) (lf 3244321) (lf 483375)))) (node (node (node (lf 873787397950718084) (lf 11879686285) (lf 53331750363153) (lf 3326257)) (node (lf 26939175854089) (lf 103915996881045) (lf 53332555702301) (lf 9664380944)) (node (lf 118757994430600) (lf 8523358271) (lf 56631493189671) (lf 15771959336)) (node (lf 1351717) (lf 468418346611163144) (lf 68727664902236) (lf 876630))) (node (node (lf 11074183301) (lf 7449600047) (lf 15101206673) (lf 3211591)) (node (lf 1204243) (lf 4501284810151336230938) (lf 139103322218701) (lf 10469687324)) (node (lf 51129237020685) (lf 35738154827808) (lf 893035) (lf 12080627764)) (node (lf 56627600613383) (lf 12175328519692063703106) (lf 17249050817) (lf 1925240))) (node (node (lf 7305658333200028598407) (lf 26941055115281) (lf 990910679573102740) (lf 3244381)) (node (lf 10182836931262867980292) (lf 68723839311901) (lf 6510338127) (lf 1335363)) (node (lf 4228079639) (lf 1614019) (lf 13503516619794991923246) (lf 704579)) (node (lf 97318121824421) (lf 7315497029) (lf 3244301) (lf 97318121824421))) (node (node (lf 11342585993) (lf 11879653521) (lf 6376087635) (lf 3342703)) (node (lf 117110136283269) (lf 106115557073053) (lf 53332488618016) (lf 983075)) (node (lf 10805813393) (lf 1630279) (lf 1007715) (lf 13422608456)) (node (lf 1433773) (lf 5302181903) (lf 3227941) (lf 1433773))))) (node (node (node (node (lf 155655) (lf 1053944579064430754) (lf 14966989007) (lf 3211559)) (node (lf 9887797121271134789636) (lf 11289668610479358230546) (lf 1810525) (lf 3309947)) (node (lf 1237139) (lf 139100905971869) (lf 9445746396616225063072) (lf 1335422)) (node (lf 12953329809) (lf 56630687948871) (lf 679987) (lf 13422805064))) (node (node (lf 4630618117) (lf 15906349229) (lf 114912858284177) (lf 3244349)) (node (lf 2951623176328392572936) (lf 103366241058964) (lf 68725718491165) (lf 9664659472)) (node (lf 10404369013426366930962) (lf 12953575599) (lf 495453140528185382) (lf 12080144436)) (node (lf 99517413531813) (lf 8560262142083443769540) (lf 140754468831452) (lf 15033221216))) (node (node (lf 4764852231) (lf 12819226791) (lf 5839151123) (lf 3195211)) (node (lf 10134659219) (lf 35738222026805) (lf 8265136760400524181660) (lf 10469965852)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 1958123) (lf 12885606464)) (node (lf 11342766215) (lf 1695939) (lf 3187075) (lf 16912449656))) (node (node (lf 9740061023700435124228) (lf 106114751783081) (lf 47834259308566) (lf 3228003)) (node (lf 14295408787) (lf 95507501207548606221221916) (lf 69825364418639) (lf 14228414548)) (node (lf 1318945) (lf 11953832472922519257092) (lf 17248919729) (lf 1925187)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 3227925) (lf 8560081976655523119240)))) (node (node (node (lf 1335429) (lf 7315267629) (lf 13893165199) (lf 3162411)) (node (lf 918828892453707908) (lf 29140480991253) (lf 68725718605909) (lf 10939924496)) (node (lf 14563860617) (lf 9298023808194401632412) (lf 15839592644) (lf 13087604776)) (node (lf 1335331) (lf 113263053914246) (lf 8389615675) (lf 14227955796))) (node (node (lf 2508919334607006007301) (lf 3288719399) (lf 123709085556937) (lf 3350935)) (node (lf 114908697043081) (lf 4094124083) (lf 123709890978005) (lf 10940022812)) (node (lf 1286173) (lf 35738356162593) (lf 57731273269289) (lf 12080300084)) (node (lf 11342749829) (lf 8560262142083443769480) (lf 1153060608667254972) (lf 138553498501216))) (node (node (lf 9597689991) (lf 16040583343) (lf 50583239802900) (lf 3342667)) (node (lf 29139004465171) (lf 68723570860085) (lf 53332690034775) (lf 11275624488)) (node (lf 4228128795) (lf 1153027620231053472) (lf 2072813) (lf 15772155968)) (node (lf 22542605918217) (lf 1925339) (lf 3260675) (lf 22542605918217))) (node (node (lf 13490004103) (lf 11879702673) (lf 14564368585) (lf 3195245)) (node (lf 12147990677) (lf 139101174472891) (lf 14967062734) (lf 15033720928)) (node (lf 6509830161) (lf 112713432342661) (lf 15638077617) (lf 16912449603)) (node (lf 385069) (lf 15906480269) (lf 3244315) (lf 385069)))) (node (node (node (lf 1597575) (lf 3984766962290204639244) (lf 53331750412305) (lf 3326251)) (node (lf 113261375774854) (lf 29140413874196) (lf 68725987057749) (lf 13087408144)) (node (lf 118757994446996) (lf 69823350956091) (lf 15839297700) (lf 123156577386536)) (node (lf 811043) (lf 57729796874311) (lf 114248139091603012690067514) (lf 14228111444))) (node (node (lf 13221568645) (lf 4228243495) (lf 15101206729) (lf 3293509)) (node (lf 7674638256168252850316) (lf 8254906427) (lf 123709890928845) (lf 13087506460)) (node (lf 33537319477269) (lf 35738289143840) (lf 15638012073) (lf 15772057652)) (node (lf 1368103) (lf 876621) (lf 69826371108926) (lf 983142))) (node (node (lf 11208351879) (lf 26941189333009) (lf 120960776315028) (lf 3342673)) (node (lf 46731190509573) (lf 68723839311925) (lf 69825498701911) (lf 12886237248)) (node (lf 6375612439) (lf 581699) (lf 1957999) (lf 13422362691)) (node (lf 468396903785332744) (lf 6241787981) (lf 3178761) (lf 468396903785332744))) (node (node (lf 11342520453) (lf 12953460909) (lf 6376104027) (lf 3244399)) (node (lf 14295670933) (lf 106115557138605) (lf 436900847076114464) (lf 1925155)) (node (lf 53330676293661) (lf 14295867589) (lf 1153052362329948336) (lf 116561655005256)) (node (lf 483363) (lf 7449747535) (lf 3326241) (lf 483363)))) (node (node (node (lf 1089541) (lf 15906250925) (lf 12396644407632502292552) (lf 3227955)) (node (lf 44533509398543) (lf 103366241058964) (lf 68725987057693) (lf 123154966773776)) (node (lf 1946378259) (lf 8523341883) (lf 61029808136231) (lf 11275272232)) (node (lf 29140078370853) (lf 468418346611146760) (lf 68727664902204) (lf 1925206))) (node (node (lf 13221798021) (lf 4058562945784431820814) (lf 8265082710607389065360) (lf 3227975)) (node (lf 1543675923) (lf 12819341499) (lf 139103322218653) (lf 123155772080156)) (node (lf 51131384569877) (lf 106115691421857) (lf 909419) (lf 12885450816)) (node (lf 10846892702916925472774) (lf 1695949) (lf 141304224555201) (lf 16912449643))) (node (node (lf 1122313) (lf 35737416605713) (lf 52232641470535) (lf 3277149)) (node (lf 10182981046450943836164) (lf 33538661785629) (lf 8523620447) (lf 1597603)) (node (lf 4228046863) (lf 1630403) (lf 13503584176538449985582) (lf 1597526)) (node (lf 128104447402149) (lf 5167947789) (lf 3244303) (lf 128104447402149))) (node (node (lf 13490069641) (lf 12953460881) (lf 8255135771) (lf 3252619)) (node (lf 7822230220957683957892) (lf 139101174472877) (lf 9445746397716005191888) (lf 1335416)) (node (lf 12953329821) (lf 47834058006599) (lf 1007699) (lf 13422649416)) (node (lf 1925293) (lf 7449862223) (lf 3260709) (lf 1925293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118a2cbc5430b2d 0x135423147cd8702 0x162c2da47cf870e 0x1f4e22084648fa3) (w 0x1f562ce857f0899 0xa8a3ebc57f0b69 0x6b415347d985f2 0x1f762a785a68fb7)) (q (w 0x113a3efc58708c9 0x162c2d047e18882 0x1f962a7873a8fc7 0x1e4a3f3c1ad03d1) (w 0x1cb23f4c78308de 0x115a3f5c72b08de 0x1a0c32347ed81ee 0x13fe21b84fe8fdf))) (q (q (w 0x1fc63bd846f0f15 0x1fc4238846d0eed 0x1c2c29b87428fe3 0x1d0c23787448fe7) (w 0x1fde2bf85b08feb 0xdac22a47f988c6 0x1d0c238874886d7 0x1e1c23887b08ff7)) (q (w 0x1acc07b86ba8ffb 0x9c613882068fff 0x1afa400c4370a0d 0x1caa401c6b908e2) (w 0x1e4a402c77701ee 0x16ba403c73901ee 0x3dc3cb48098a9e 0x198c326480b8e7a)))) (q (q (q (w 0x20360fd83bd0c2a 0x10061fe84010ff1 0x185a3fcc2fb0b55 0xaaa30bc1fb0baa) (w 0x71c02e480f838e 0x3bc078872c9023 0x86410347ff8ffe 0x1bfc3b6801c9027)) (q (w 0x205618382a28edb 0x1c9240bc1c30555 0x7b240cc7310316 0x5fc3a4481b84f6) (w 0x66c0f4481d8302 0x1104228481f8332 0x208e2c885b49043 0x207a412c54f0ae1))) (q (q (w 0x161c22848278a72 0x185630a81fa9053 0xf422b1c40d0ac5 0x141c205848307d6) (w 0x9ec1a743eb8a0a 0x5fc077811c9057 0x424083801c905b 0x14e413d81ea905f)) (q (w 0x20be3ba882e9063 0x20ce0bf830106a1 0x20d624f82e30b41 0x116241bc49f0b41) (w 0x1fc08a483986e2 0x20f603f811a9077 0x47241fc4870b41 0xdc428a484181da))))) (q (q (q (q (w 0x211626b84629087 0x19d2423c17109f1 0x1fbe2ae83bd0fde 0x5c4424c31d0675) (w 0x172a426c2531097 0x213e00586130cfe 0x21461798305040d 0x167a429c31d0fa1)) (q (w 0x11044224855858a 0x216616282a290af 0xbd617a8309040d 0x174a184c1ad0a21) (w 0x18c41b345d38baa 0xef432285d58b8e 0x3a607482a290b7 0x113a42ec58b0b39))) (q (q (w 0xcf242fc49901b2 0xc941a5486184a6 0x219616b833c90c7 0x172e2e685cb0015) (w 0x144a2e6c587089d 0x19f2433c549033a 0xf742ce48698c2e 0x171c336854c90d7)) (q (w 0x7ea436c3bd0c8a 0x6c4150484f909e 0x184e30981fa90df 0x81a324c6490779) (w 0xbc4103487185d6 0x15fc2d042f18606 0xa8a439c44d0607 0x8841514875807a)))) (q (q (q (w 0x21e61b0845090ef 0x2a43dc5810b69 0x17122e3c5c70b8a 0x13e22e2c00b0baa) (w 0x125c27c45d58932 0x157418b886890fb 0x21a62d885b5047a 0x21fe066848708ad)) (q (w 0x1e92440c31d066d 0x136427d488389b2 0xa542c085a0910b 0x22262c58834910f) (w 0x1152445c3710761 0x137c3e8488d86e2 0x36424c87e0911f 0x224e03980b29123))) (q (q (w 0xa5244ac4c508ad 0x5ac27c489781b2 0x226e02f81129133 0x224a44ec4d9108d) (w 0x20408e48938112 0x2286130833c913f 0x21c2451c2e30d69 0x6cc15242f785ee)) (q (w 0x13ac18e85b490e3 0x229e25287e0914b 0x13ac23448a981b2 0x87c2d448ab8702) (w 0x22b6252844e843f 0x48e09081231019 0x22be1a781850621 0xbda43ac8750541)))))) (q (q (q (q (q (w 0x81a458c2fb0f82 0x145a176c2ed05fa 0x156c40642fd86c2 0x160c29248b38ab2) (w 0x22de029811a916b 0xd3c1a8832705d9 0x81c17688629173 0x218e45c827704da)) (q (w 0x116245dc0791081 0xc4c3e8450b8a16 0x1e8c27587ca917b 0x46c0198116917f) (w 0x113424385aa8067 0xc9c13b82069183 0x230e1a58351064a 0x1f8a462c38108d1))) (q (q (w 0xc9410348c7894a 0x14c4296877c9193 0x23362a785a89197 0x1f42467c5a90f81) (w 0x90c40948d189d6 0x234e07b84589027 0x2a1f7c3ef011d 0x93c2bb45d38ba6)) (q (w 0xbda46ac26d069e 0x1f4c3d148d784da 0xbda45fc101117e 0x23661a8834f064e) (w 0xa9246dc5330af5 0xc4c155487790ee 0x231a46fc1b711bb 0x3cc43848e185ba)))) (q (q (q (w 0x23961c0874a91c7 0x2292473c2410555 0x170446148e98b16 0xbfc177820691d7) (w 0x23be06c88ac91db 0x23c619388e7069d 0x47401bc03708b1 0x162c2d948f381ea)) (q (w 0x236446b88c291eb 0x236617d82a291af 0xe321c7c35f071d 0xd741bd438d86be) (w 0x6d60cc81b486f7 0x204a2b1c5470ac5 0x3bc3ec48138332 0x152e29e854a91ef))) (q (q (w 0x6fa2a6c53d0a99 0x64c0e041bf8326 0xa1e0ca82868383 0xd9a1b4c35506d1) (w 0xd5c1c5436786aa 0x157e29f855e8717 0x14222aec53f0ab9 0x6440d145098a82)) (q (w 0x6960c881a48347 0x224a417c707105d 0xc1410f489382fa 0xc161ae83ea843f) (w 0x22621f5c4e70801 0x14fc4594401893e 0x17462e8800a9167 0x2a2e4c5c90015))))) (q (q (q (q (w 0x183c0fd400b8b9e 0x7ee30881fa8b9f 0xa1a307c61f050d 0x188c14346118c42) (w 0x187e32283bc850f 0xef2310c6470779 0x19341de46238c96 0xef632783bc8c8b)) (q (w 0x1422323c6670a11 0x19a4284464b8cd6 0x142633285088c9b 0x165a327c6850b2d) (w 0x1a1c2cb46658d12 0x181634086048b2f 0x173a31dc6810c75 0x1a0430f45cf8d02))) (q (q (w 0x142634085088c3f 0x196a2fdc6830bf5 0x1a0c337465b8d06 0x172634185c88ccf) (w 0x18820fdc68303f5 0x19fc2f346218d06 0x17f633f85fc8bcf 0x18ca304c67f0c11)) (q (w 0x19fc31f46338cfe 0x183e33f860e8c7f 0x17fa323c67f0c8d 0x19e431a45ff8cf2) (w 0x2e33c800a8c6b 0x1782311c6790c45 0x198c2f545e18cc6 0x18de33186368bd7)))) (q (q (q (w 0x1952320c6630c81 0x198c2e846558cc6 0x191633186448ba3 0x180a2f1c62f0bc5) (w 0x18bc2f946038c5e 0x1836317860c8be7 0x17b22edc62f0bb5 0x18bc31545ed8c5e)) (q (w 0x17de31785f68c57 0x7230ec62f0c39 0xf1c00e462f8ed6 0xd761ae801c878f) (w 0x72331c6db0039 0xd4c00e46698ed2 0xd7e1af801c86a7 0x721e0c3c10039))) (q (q (w 0x1c3c00e43cd879a 0x19be3ac801c8cd7 0x7233cc75b0039 0x1dc400e467f8e82) (w 0x1a0e3ba801c8d03 0x72342c75f0039 0x1d8c00e46878eca 0x1b6e394801c8d13)) (q (w 0x7234bc6970039 0x6c1e8401d8d6e 0x1ade36f83d08037 0xf42008c01107a1) (w 0x1bec35b4017802e 0x18be37d862e87a3 0x19a2331c18f0cc5 0x1b741a946698df2))))))) (q (q (q (q (q (q (w 0x192e0cb864a86a7 0x1422326c1970c99 0x65c3234509832e 0x19ae367866a8c8f) (w 0x19e2337c6e30cdd 0x1b5c33f46798dce 0x1a0638186808cff 0x1a12341c7070d05)) (q (w 0x1bcc34346858dd6 0x1a2637786888d0f 0x1a5a35bc6d30db5 0x1abc00e468f8d1e) (w 0xb5416b86c8803b 0xa14141884e8d2f 0x1b6e14d82950342 0x1b7e21b85331115))) (q (q (w 0x4400b801b0ed9 0xdd41d846fb8f7a 0xd72387c533086e 0x1db2394c109020e) (w 0xa923a0c109020e 0xb5419e4759835a 0x1d7e06c84508eb7 0x1d8e21b8539075d)) (q (w 0x1cca3b2c2d51101 0x1dae39587698702 0x11a422383830b95 0x138c322477188ca) (w 0xd7c1d6477589d2 0x222e08381090e52 0x19aa47cc1ab0549 0x232247dc109020e)))) (q (q (q (w 0xd441a5826b04ea 0x2326193834e84eb 0x2c247ec36108b5 0xa5247fc243049a) (w 0x6f442748299052 0xc4c1a341bd8376 0x208e2688822909f 0x752480c4d309f1)) (q (w 0x1132481c1930322 0x134427c49058912 0x24262448900920f 0x23a483c48d120d) (w 0x13041b5490b87da 0x4400b868286d7 0x121c227490d8f8a 0x244618f85b4921f))) (q (q (w 0x14f42a1859f0f7d 0xb9e31282e69227 0x168248ac5430b39 0x246616889178b1e) (w 0x246e11882350b65 0x247611882350b6d 0x247e13285cf0c31 0x1084490c61f0ca1)) (q (w 0x245629e89149247 0x245a492c20d0b49 0x12c29249278596 0xfe41ff85209253) (w 0xbec17c86c89257 0x24a60248928925b 0x1922497c12702c9 0xbec1504931882a))))) (q (q (q (q (w 0x1dbc2de873e9267 0x150c29f85b08e7f 0xc5c2c985b48edf 0x1f2c2de8754926b) (w 0x24e61648140926f 0x136c27d83f70b61 0x24f618b83369277 0x24fe1658315066d)) (q (w 0x2492497c233125d 0x1c0c4584925841e 0xc4c2da48b185f6 0x250e33b855c9283) (w 0xcea4a2c27f0d55 0xf643ea49478632 0x85443647d587aa 0x252e33e855c9293))) (q (q (w 0x185249ec2cb1279 0x1a124a6c25504b6 0x1e7c00d8011002e 0x254649a880c929f) (w 0xa8a4a9c4430899 0x76207dc2f901f6 0x134432249558372 0x110c482495789b6)) (q (w 0x1f1400d890c920b 0x256624384f8921b 0x81a4adc49f09f1 0xa824aec27704da) (w 0x9fc1a8495f8332 0x9be13780b692c3 0x16c24b1c0eb08b1 0x9644a349658b16)))) (q (q (q (w 0x24ae49584fa928f 0x15341b386370ce1 0x113c10a802b12cf 0x25ae105826292d3) (w 0x25b61fb83f30a41 0x19d42af492b9256 0x137626e84fa92df 0x234a4b8c2d70b3d)) (q (w 0x19b42a6497386e2 0x25de2a785ac92eb 0x2dc05c8031011d 0x25e60bb85d48063) (w 0xa8a4bdc08f0175 0x1bc335497d81de 0x25fe08b811b01ca 0x260603c80f30239))) (q (q (w 0x153c4c1c5bb0b4d 0x23b44ae88c8930b 0x1f8a4c3c8c305de 0x127c3904989890e) (w 0x137c200498b8d62 0x261e2de8986931b 0x19aa4c7c0730239 0x14ac38c499180e6)) (q (w 0x14408e49938e22 0x104c1d54995822e 0x266626c84f4932f 0x6dc45ac8b50f99) (w 0x231418981010556 0x266e1c0852b0fa2 0x11441cf80cd1135 0x22160b888849137)))))) (q (q (q (q (q (w 0x117207ec0fd10e1 0xfac201499d86e2 0x100e235888c87d7 0xcf24cfc4370af5) (w 0x14124d0c2db124a 0x11f422749a3886e 0x16f4404447d88ee 0x210603b8840934b)) (q (w 0x22624bcc4d712f1 0x11b43f649a789b2 0x3e41b9845c9353 0x26b61ba83a89357) (w 0x20ca4d7c4d909f1 0xb0c09649b184f6 0xb0e0c58116825b 0xcea4d9c07d0225))) (q (q (w 0x33422c49b584c2 0x3c444a49b7852a 0x26e617d87da912b 0x26ee2df818b0a05) (w 0x26724dec27b0af5 0x1e4387499d81ee 0x1fe62df87f88e1f 0x26b24dfc27906a1)) (q (w 0x62c28249ad80f2 0x270e16b82929383 0x189a4e2c3071011 0x11bc4ce49c78bce) (w 0x27260b88336933b 0x1dca4e5c4370761 0x1d741ab846309d6 0x39c41c49cd86b2)))) (q (q (q (w 0x424037811a939f 0x274e2dd880893a3 0x14924a0c9410555 0x2041d849d5836e) (w 0x276625c845493af 0x23aa4edc0f70549 0x5a43b248eb8316 0x277607b88d88ecb)) (q (w 0xa924efc2610665 0x46a4f0c1ad01ca 0x279623889e38102 0x6d24f3c1810225) (w 0x195430549e98446 0x153c2e149eb8846 0x4400d867893db 0xa824f7c791002e))) (q (q (w 0xe1c42b49f1835a 0x9c6133827090af 0xe3a4f9c44108cd 0xe9c1d8840d00aa) (w 0x27d601f81b480ab 0x6fa4fbc3070d69 0x6fe29085250476 0x16be18085bd0b5d)) (q (w 0x27e606980db0ba5 0x81a4fdc0eb0195 0x16ac2d38227057e 0x27fe17085a093fb) (w 0x204500c46f0239 0x10740b784fa9407 0x45c03f8472940b 0x84c2d24a078226))))) (q (q (q (q (w 0xe2a504c2e10526 0x27c0b24a0b87e6 0x1a34424831d024e 0x188c0be85970be2) (w 0xfcc1eb86ad0c8a 0x221427c85d51212 0x654220858908c6 0x1b640fb81970012)) (q (w 0x1b322eac4d90dea 0x198a2f8c52d0eb2 0x1b66084810711c6 0x65c0c983810a49) (w 0x242622085888deb 0xa8c162898908b5 0x5a419b498981ee 0x1bc437a86e8941b))) (q (q (w 0x283e29485330dc2 0x5dc508c2c51101 0x23e607988f89427 0x285608481070cc5) (w 0x198c0e3806d0fcd 0x1d6450780e501e6 0x39407986628fcf 0x1b6636c82aa942f)) (q (w 0x121c24f89a90dd9 0x1ab446386e50fc6 0x1c1446c82f90e02 0xfba50cc2a3058a) (w 0x5f405a85750072 0x1b8434681130876 0x75c37a826100be 0xaa450c86d51206)))) (q (q (q (w 0x64c12582490482 0x1f9c3668a0f0322 0x17c437482a503fa 0x1ab205ac6fd0de2) (w 0x1f443808815141a 0xc4c19386d509d6 0x1ba416280b50db2 0x15d205ac2a30e0a)) (q (w 0xdf402e4249886e 0x9340eb852500be 0x3cc50a86630556 0x65c0c8819301ca) (w 0x1bf4378852d016a 0x285a154c7e70d9a 0x2d605a82a90392 0x1bc20e4c5bb1049))) (q (q (w 0x1f9c36682a98a5a 0x126444c45f18dfa 0x1b6626f88988cc7 0x23ac37648258932) (w 0x63c17b8705104a 0x1ab437280b50dee 0xbdc15188f701ee 0x2d605a86f7031e)) (q (w 0x15d41d7847113d9 0x984346843b0af2 0xdf42ab80b50daa 0x1bd429285230dc2) (w 0x283c0cb86e90de2 0x75c02f890304a6 0x1b342f881910326 0x1fdc23240b58fce)))))))) (q (q (q (q (q (q (q (w 0x1a3626c87d28be3 0x24223f3c3dd0731 0x16c23fbc197032a 0x1f82475c58b09ae) (w 0x15342cf4903892e 0x27b620e84fc9213 0x13d2507c2eb13e1 0xb8c3564a158726)) (q (w 0x65406680f10532 0x285e05a86d10322 0x1b8450cc46f1071 0x44a50bc6e5142e) (w 0x1bd250dc10900da 0x1bf4378c6f10a56 0x162c38246f5942e 0x1561b88054942f))) (q (q (w 0x1bd637a8a170fed 0x1ab23fbc4711001 0x121c25f844f01b2 0x227a400c0b50da2) (w 0x20044c2489f88e2 0x200622086f50e02 0x1a3608981010d19 0x1b8637886e10102)) (q (w 0x45c089808108e5 0x1bb437086fc8de3 0x17c15481d68dc3 0x1b3434681910326) (w 0x64e37686fd0dc2 0xaa6226848712ed 0x1b520c9c8010325 0x17560b3817f0baa)))) (q (q (q (w 0x1b440c88195052d 0x64c066868d816a 0x1bb442f86ad0baa 0x1b4422086f51002) (w 0x18d43144193816a 0x4522eac2e906ce 0x4fc35646298102 0x230c0b3817f09f2)) (q (w 0x63e16286f7031e 0xb5435684c51011 0x1c1426b818f0daa 0x1b9416280b50da2) (w 0x63e37a87010326 0x1417489c701bd 0x7c60fb81f10012 0x654149818f052d))) (q (q (w 0x63e05a86d10322 0x16aa0fbc4070a0d 0x1bb414984b9058a 0x1c040c88195031e) (w 0x1b440c986e50dea 0x16ec380418f816a 0x13e20c7c18f0dea 0x4dc382840789ae)) (q (w 0x64c37a81f1027e 0x7c62c88588826f 0x65e0cb8195088a 0x211c356c3d70959) (w 0x1c1426b8197110a 0xb5406f85ed0cc2 0x1bb43468293026e 0x240028195031e))))) (q (q (q (q (w 0x1b440c986f50322 0x11ac2834005816a 0x15fc4224009886e 0x47205ac93b07e6) (w 0x14374413780ee 0x63e02f81d6800b 0x26ca0c8c2531065 0xd6c326419382fa)) (q (w 0x65e1ad8646832b 0x14222f6c35b0c95 0x11bc4e7435b86b6 0x191e23586de8a13) (w 0x1f72325c4710e1d 0x5b44a3464d8966 0x1b3625087d48d1b 0xef2368c1a71265))) (q (q (w 0x271236ac489092a 0x232c4c946df897e 0x171600285c48dc3 0x1482075c0eb0eb1) (w 0x23f41cc46e58702 0x4940af82bc8dd3 0x71c0f441258b2a 0x3407f46ed80da)) (q (w 0xe0423340138026 0xef4247844c81ff 0x1284435844c8deb 0x171c2f280dc8def) (w 0x82c0d246fd800a 0x1c1612e84228e03 0x472387c0f3131d 0x1f8a3eac46d0316)))) (q (q (q (w 0x137c4414801893e 0x220e07b875890d7 0x23f60b5816f0d15 0x5c008801b0d1d) (w 0x7dc28149338d4a 0x24ee25f85ac83ef 0x16c24a3c2db0b41 0xe2a4c7c59109c2)) (q (w 0x243c28049938c86 0x13ec1eb84f8921f 0x21a60028868938b 0x22ca091c0050245) (w 0x1436d48b3800a 0x6f600281bc8db7 0x2a2e3c0050b8d 0x142e4400b800a))) (q (q (w 0x174e00285d28b93 0x17422e5c0050b95 0x1430a45d1800a 0x185e00286168c2b) (w 0x173a309c0050c25 0x140fd45cf800a 0x1dc6002877083f7 0x20324a8c00512a1)) (q (w 0x144a6480d800a 0x247e002891e929b 0x2032002c00513f1 0x71c0f549c7882a) (w 0x1db24fcc06d139f 0xa5250bc0e301da 0x188c32f4a1d90f6 0x2722510c6ad143f)))))) (q (q (q (q (q (w 0x174430a4a23863a 0x248c12f880c944b 0x28a627d89c5144f 0x175a515c09302c9) (w 0x17443004a2d8b8e 0x17bc4974a2f8346 0x24be2e885cb0c2a 0x16da518c4e70b6d)) (q (w 0x193e2c4864f09ae 0x6c00880170d11 0x174c1de4a338f56 0x10541bf8398946b) (w 0x28e60bb895a946f 0x28ee21b854f0af5 0x12a630f86590951 0xa4c14a8029145d))) (q (q (w 0x162c14a873c945f 0x118a51ec5a10b02 0x17b251fc4e706fe 0x29061c08383000a) (w 0x8060fe82010615 0x1572185c0bf0df9 0x3644434a43846a 0xb5444b4a45894a)) (q (w 0x291e1b18a34912f 0x3d4524c46f08b9 0x9ec38e4a4b86e6 0x151c21b8570949b) (w 0x15142d44a4f8a8a 0xc4c44787c48b53 0x294e07b82a294a3 0x2956324863f0715)))) (q (q (q (w 0x33407788a70d89 0x29660cb864894af 0x1e4252dc06503b5 0x47252bc0f714ae) (w 0x18ba063c11b018e 0x293252ec1070212 0xdc42874a4d8a5a 0x29863c08a5f8a8a)) (q (w 0x24cc1298a5b0f01 0xf141e783cb04fe 0x296e2a28511033a 0x1b140ba849909f9) (w 0xf3c1e283cb1466 0xe841d1882d0f22 0x104c52d8a4f14be 0x143c288857113ea))) (q (q (w 0x1c742a2854703fe 0xf3c1e5827f1266 0x67417e43a1878a 0x10742a281db073e) (w 0xe044a742fd80ca 0x67428b83610736 0xf3c1e583c503b6 0x14cc3c080650a8a)) (q (w 0x24cc38e82530742 0xf141e783cb04fe 0x1e021d0c7bd149a 0xa8a17ec37105fa) (w 0x125c22983a3819a 0xd844fa82fd0f22 0x28cc3e0850f0a22 0x17042de856d068a))))) (q (q (q (q (w 0x15140ff82530742 0xf2c13f89330e3a 0x1ef452683c5079e 0xd1607a87d485fb) (w 0xbf21d0c0f50239 0x174c4c942fd84f6 0x80c45885a88797 0x27d428744538f82)) (q (w 0x3b4089482d8a22 0xbf617e87b49267 0x264e24385ad0f81 0x114c2df84c70b59) (w 0x15141e783c50f82 0x16602c88b6878b 0xcd21e7c1691091 0x15142d344c7863a))) (q (q (w 0x9f613e86a48b4f 0xbf43a787ab02f2 0x1f0416b87369093 0x5cc362893b12fa) (w 0x94c19d82c50a8a 0x264a45bc2fd0e9e 0x212426b84f90fa2 0x151416288b70f56)) (q (w 0x94c13e83350f3e 0x1d3c18e82fd0e9e 0x298213ec7c505fa 0x1f5c3e648498a56) (w 0x162c452879e916f 0x10f42b885bb0f82 0xa042a285470f56 0x1d3c13e820303fe)))) (q (q (q (w 0x21343a7427d85fa 0x76a13ec27d05fa 0xe0445a42818342 0x9f613e87c4909b) (w 0x167245aca2d00d1 0x1c724bec58d091e 0xb5c46749938a6a 0x1f82467c545058a)) (q (w 0x3dc36287910276 0xb1415180cd01de 0x1d3c129833b066a 0x1d3c18e879f05fa) (w 0x7524fac7c505fa 0x233c2634a2d837a 0x27d439b82530ada 0x1f1417e874f04fa))) (q (q (w 0xbf62c5859e84fb 0xd22467c2d71445 0x9f410281ff115e 0x81624f86c483ff) (w 0x45a1a4c4d709e9 0xc4c44748af81e2 0x266e26b899a93eb 0xb1417c82050fc5)) (q (w 0x29361418292840b 0x293e26d85590b61 0x149252dc5cf0cd9 0x147c0eb4a5f837a) (w 0x2486490842294c3 0x24ea531c5330ae9 0x140249dc545060e 0x11dc2ce44398872))))))) (q (q (q (q (q (q (w 0xb3c2cf4a658b1a 0x12e42d34a678b1e 0x29a618983368b4f 0x29ae18d83170c29) (w 0xb143528173066d 0x16ec2bb85a9087a 0x1b1413e85450a8e 0x16a63a7831d1276)) (q (w 0x114e3e085bf08a5 0x114e22985a90f81 0x114c2d4c8e90e9d 0x110437b493b8f3e) (w 0x9f42e0834e94db 0xc4c4684a6f8316 0x24ec3cf8a6f14e3 0xe043da445388a6))) (q (q (w 0x1e043528065073a 0x15dc2098437087a 0x9f42a285470b76 0x24ec4c985729277) (w 0x9f42a285470b76 0x24ee3cf87ab0f82 0x39c3628a450f21 0x24ea317c62f01c6)) (q (w 0xef22d4c79f0b52 0x16e42e9893b87f6 0x160401683db0922 0xa5414d844f08c6) (w 0x1f4c41481050206 0x1d9c29d84eb0882 0x1b14162879f01b2 0xd3c41983510626)))) (q (q (q (w 0x62c229873704fa 0x169e2df85a70f22 0x1f0453885c103fd 0x18ba0ffc5a708a6) (w 0xaac019811700b2 0x16a40ff879e88a7 0x10f42bb41ff8f56 0x16a60b683368b4f)) (q (w 0x1e020ffc1ff0f89 0x15142a3852b0492 0x14a43d587bd04fa 0xf120ffc7b503fe) (w 0x166417d89dd11ee 0x13ec0bc86a48493 0x298c0ff84130876 0x135c13e85450a8e))) (q (q (w 0x27144e345b983fe 0x2214411825b04aa 0x14ec18e884b02e2 0x7fc26b89350ece) (w 0x1c743e285b90f02 0x295c10282a28b73 0x9260ff82490f82 0x9f43e88205109d)) (q (w 0x9243a7420583fe 0x28a2124c7c50b72 0x15f448e892b0f9a 0x212c0b887d71046) (w 0x1d9c29d831d114a 0x1ed40ff84d7126a 0x59c43e453b8f8a 0x8160ff84d7040a))))) (q (q (q (q (w 0x5fc2dcc0ef0de1 0x40410288b1078a 0x1d3c44187910fa6 0x13c410182490a76) (w 0x80e0ff87c509ae 0x2032102c57d0a45 0x1941ce424987ee 0x292c52e8452878b)) (q (w 0x121c24b879108de 0xb142de87c10fc6 0x7fc13e8347069e 0x15dc2de87c088a7) (w 0x13e43628413093e 0x114c0b3817f09f6 0x1f1413e85450a8e 0x266c3da445383fe))) (q (q (w 0x61c1a785bd0f82 0x114c3c08a050d4a 0x1ef40ff84d704fa 0x1d3c10187370f8a) (w 0x5ac27d42038a76 0x15dc41984130d8a 0x80c52887c10b7a 0x135c13e85450a8e)) (q (w 0x14ec3a781ff0f8a 0x184c2f380de8407 0x14ee03b893288a7 0x210a2f3c4171019) (w 0x5fc457462f8a66 0x1c7624b87e28d8b 0x1e7a101c2030f3d 0x1a940bc84fb09b2)))) (q (q (q (w 0x1e042ba84130876 0x15142a387b50a56 0x1ef4101852904fa 0x125c1a446a583fe) (w 0x104c2de87c10f8a 0x15142a385750ae6 0x7fc101852904fa 0x7fe352874f0f3e)) (q (w 0x7fc3c888490f69 0x7fe10185290f7a 0xe2c022804d03b1 0xcf416c8a6a8407) (w 0xd26025830a84fb 0x273422087d308c6 0x18dc5358a308a8b 0x151e1aa836710b6))) (q (q (w 0x150c0fc86110b11 0x18e41b386f48c23 0x1bd61fd89648d4b 0x12aa39bc4e708c6) (w 0x12aa3a7c6230cbe 0x282c23147678772 0x18462a086108f03 0x1e46247858d0b41)) (q (w 0x13e41f984890c91 0x110427d8463138a 0x1eae17d89f68f3f 0x7023dac2b5050d) (w 0x1ef60eb81db045e 0x12aa3e0c04d03ad 0x7cc14347c58cb2 0x16ec36f4829834a)))))) (q (q (q (q (q (w 0x163c48446df8f62 0x187c406866d1093 0x163c2cf48af891e 0x7640f781c09257) (w 0x24ce3de8701034a 0xef44c9c60d0f79 0x277629f851f07f6 0x1f1630f88af0f89)) (q (w 0x1622424c2cb1091 0x180449945978b2e 0x27de2e485d10c0e 0x1b7e3e586df0d95) (w 0x762505c92d0545 0x1712528c1d70e02 0x1d3252bc023072a 0x297629e854312e2))) (q (q (w 0x24d44a6827d0675 0x298e28f85b684fb 0x1ef21ddc3bb0955 0xfec4064a6f8a3e) (w 0x29ce1ab89650ede 0xa1a53ac3871019 0x14843de4a778ba2 0x20340fd83ff0c0e)) (q (w 0x29e60eb81db045e 0x16d42db84791275 0x29ca49dc5d114d6 0x29ce4b287d1047a) (w 0x162253dc5bb0fed 0x11e44c7838b0a36 0x5cc0344a7d8772 0x12ac1c3827d1266)))) (q (q (q (w 0x176c32e8a7d10b6 0x18cc302863b0c06 0x30c31886390c6e 0xf6c4e685c506ce) (w 0x22922edc4630096 0x1824499463b88f2 0x197630f86490bf2 0xdfc1ca83810c76)) (q (w 0x12c1ed89cd0bb6 0x153c46d45db88c6 0x75428f81c08c77 0x29fe08185c491b7) (w 0x18344994a81939a 0xe541c089329507 0xef4306860310b6 0xb45308a54950b))) (q (q (w 0xfec54283650046 0x2052543c48f12ca 0x2a2e35a8a8981de 0xe0432e87250922) (w 0x1d4c53f837f072a 0x2a0a546c04b07b6 0x17e61ad85ed0bf2 0x1f4c4e685db1519)) (q (w 0x1d2a2edc44108c6 0x6dc155831314c6 0x110423181011507 0x70453e8a74951b) (w 0x7ec30386130c1e 0x24d412d894d0c82 0x76c0eb822f151a 0xc1b28023005a))))) (q (q (q (q (w 0x12c1ed89cd0bb6 0x2a1c3e9844108c6 0x118c02583db139a 0x2a022edc7d30882) (w 0x1972307c04b07b6 0x30c2fc858908f2 0xe541c085f993ee 0x1104307c60f06fe)) (q (w 0x190602583db139a 0x59232ec4910dbd 0x24c0b48123062a 0x203432c85e30956) (w 0x178e4e6861f077a 0x75c28e89930bd9 0xc5409081648bdb 0x196c0fd84ab02d2))) (q (q (w 0xff41c387bd0c0e 0x8bc025865d0bc6 0x76c12d826103ae 0x8c01687550e7a) (w 0x118c1ed87d30c82 0x1f12090c5db0882 0x178e247880d0596 0x181c333884903f5)) (q (w 0x96c2f183870f7a 0xb40ed81d7045e 0x1d5430783db0046 0x183e02583db0882) (w 0x19061b2837f1469 0x176c09088a70c1d 0x118c2278451139a 0x2942090c7d30882)))) (q (q (q (w 0x18e42c486030a3a 0x216c1b380c308f2 0x176e02583db0b8a 0x17041a888f11161) (w 0xbec4d2460f8316 0x29ea307c60f0f5e 0x1cc4395873b1032 0xb40ed82530c1e)) (q (w 0x121c08085db0c1f 0xe1c1c083290fa6 0x263a2edc44108c6 0x30c23c85890a36) (w 0x176c0118a5710b6 0x12c1ed8381070e 0x176e3e9844108c6 0x18e430286031265))) (q (q (w 0xca430783670c62 0xd941bf85f88c0b 0x121c08084410c0a 0x295a302c04b07b6) (w 0xf6c2ed86050206 0x1f4c22084630096 0x1ec43fc87ca8bb7 0x183e24386058e7a)) (q (w 0x197617d85bf06a1 0x176e4e685db0c1d 0xd940168a610715 0xfec3248a850c7e) (w 0x1104231804b12ca 0x23dc365460f8fa6 0x183c333c73d0c7f 0x176c24783db139a))))))))) (q (q (q (q (q (q (q (q (w 0xfec4b286668c1f 0x183c011839510b6 0x4842ed88a7091e 0x113c22883db139a) (w 0x2162090c44108c6 0x1dbc3e145db81de 0x24ea090c1210c1f 0x2a2c3a947c58ba6)) (q (w 0x13ec1978a308ff3 0x95440683f307f6 0x6ec4064849926a 0x96c424493b870e) (w 0x264e54486ca9093 0x17e24d2c2b30b11 0x1f341b2837f072a 0x17e602583db0882))) (q (q (w 0xf6c24488491095 0x21264e6844108c6 0x2124518c7f90e49 0x1082424c499092e) (w 0xb444281db04c2 0x187c42d86510046 0x298624483db139a 0x298453ac3f31109)) (q (w 0x27342fc88490eaa 0x21263e9844108c6 0x2734231804b14fd 0xfec28f8a5494fb) (w 0x6dc15583130b6e 0x29f4011802d03ae 0x118c02589cd0202 0x1cf424c863e94fb)))) (q (q (q (w 0x273442485f914fa 0xf6c22084630fa6 0x2a2436145f98912 0x12642fc87350f7e) (w 0x113c2288121092e 0x128c51a41218882 0x76a2fcc0d70922 0x1d2a31fc0210052)) (q (w 0x27343fc85f9070e 0x48405f85990e9a 0x1f4c22084630096 0x75c3058a6e8ff3) (w 0xfec01080290c8a 0x128424789650a8a 0x1d343fc8753094a 0x118c0258121139a))) (q (q (w 0x298a3fcc7d30882 0x184c30487bd063a 0x18fc0eb825504b6 0x212602580210052) (w 0xc2c09c813f1101 0x1fe43b789351092 0x118c0258121139a 0x178a09fc7d30882)) (q (w 0x12843dd83870f86 0x95412d89930f96 0x118c4e685450c7e 0x2ac03447f98882) (w 0xc540e0894d03b2 0xdfc1c381650632 0x18442fc83f307fa 0x174400585d90c0e))))) (q (q (q (q (w 0x4e409e81350b92 0x2fc4e687f901ae 0x1f4c22084630096 0x150c2a08588826b) (w 0x4fc09a8754827b 0x264c3e5413f8242 0x123c4ee89648a83 0x3344e68a0b0942)) (q (w 0x8401481d70096 0x118c14481210a8a 0xa2409f87d30882 0xbec2de88c08ff3) (w 0x1e12460c4410896 0x17e408b837f08e2 0x23043d787bf0316 0x118c02587f9094a))) (q (q (w 0x1f4c09f8101017e 0x48406689cd0882 0x5a413e413f8512 0x464541818e84fb) (w 0x6743a583810ff6 0xa24308827d054a 0x12c00585d10202 0x12c18589cd08c6)) (q (w 0x113401589cd08c6 0x3343e980bf027e 0x63e22082890242 0x184a3fcc3630779) (w 0x246417288c1847a 0x277646389650fa2 0x1972505c2570c25 0x33446c4a638316)))) (q (q (q (w 0x29be0c782890242 0xe0428f89650f09 0x17c52881cd0f7a 0x62c08b811308e2) (w 0x1104231804b0202 0x24944604a7d8fa6 0x1ebc4b287d11232 0x67415248c194fa)) (q (w 0x62c089805f03b6 0x27743d749258202 0xa2430888c1124a 0x18042e486070016) (w 0x118c02585cb0ba2 0x29bc4e687d30882 0xac025830b031e 0x1f4c05f844d08c6))) (q (q (w 0x48406689cd0882 0xa6a09fc13f0512 0x21ea0c7c19f05a6 0xa5c14d81db0656) (w 0x184a460c023005a 0xa4416981d50476 0x253418e83350b6e 0x36c06985cb0ba2)) (q (w 0x23043e24925939a 0x1f16228818f07b6 0x212418585d104f9 0x24d405f804b139a) (w 0x4fc09087350e4a 0x9f63e9844108c6 0x21260cf820d0535 0x184a460c5931221)))))) (q (q (q (q (q (w 0xef2488c849123a 0x16dc2da83fb0b22 0x67c52b81da93bb 0x24444ee83210c26) (w 0x83c0ed49119182 0x11441ed891094df 0x12c2e985cb089e 0x27343e9844108c6)) (q (w 0x277253ec76f1223 0x29fe12a832b0c2e 0x16dc2c883fb0e9d 0x7040ec4a818b6a) (w 0x18241b383950702 0xc6c53586130c6e 0x24d444b8a7f1502 0x1f4c0818a7c94ff))) (q (q (w 0x2a0e16289d294fb 0x6843e2829b0e92 0x113c2438a7d0006 0x1104231804b139a) (w 0x274a53ec76f0fa6 0x67c309822d05ea 0x274e0ff84bf0dae 0x184c149832110f5)) (q (w 0x15da542c62705d2 0x1a5421e85bb0a9e 0x155c46d825304ba 0x2a0c14948db83de) (w 0x2a1446d85b10b02 0x118c02588c113a6 0x1dbc2cc87d30882 0x236e06c86b5097e)))) (q (q (q (w 0x236c4e9c9351249 0x172430385cb0ede 0x1104231804b01a6 0x273453e80db0fa6) (w 0x190452081f091b7 0x7c6069844106c6 0x29f446d89d30e91 0x118c025827d0ede)) (q (w 0x27da46dc7d30882 0x64431f49d38056 0x11342fc85450d66 0x1cac1bf838113a6) (w 0x45c089847100be 0x118c0258101139a 0x2fc06687350882 0xe9a0c8c5bf0fa6))) (q (q (w 0x29f623884370a66 0x48439888190321 0x64646d8329027e 0xb142d5c5bf0b55) (w 0x244414282951507 0x1dbc220844f090e 0x684541829a950b 0x11042278487150a)) (q (w 0x2a1653e86b89507 0x2a1418084bf0b55 0xdf41b081f10b57 0x16fc3ee4a8581b2) (w 0x2a14543c44d090e 0x118c025876f051e 0x1ef2542c7d30882 0x2a361ca8a8b8702))))) (q (q (q (q (w 0x3641be83610b56 0x34c06d85c90c0e 0x1f4c22084630096 0x2a0c2208a85150e) (w 0x2ac45a4a83939a 0x64454188da950b 0x68408189109507 0x21ea543c7a90fa6)) (q (w 0xa1452b81d711be 0x4044e68a87052e 0xf6c3e984630096 0x237e220844f08a2) (w 0x1afc40e86ef130d 0x7fc19488df01b2 0x64646d81911506 0x75c1c0802913ed))) (q (q (w 0x11c402f81b70e56 0x33408b81130556 0x9f43e883130316 0x484398873b017e) (w 0x12c080813f139a 0x6443e9844108c6 0x12c53f8752827f 0x11441ed87d308c6)) (q (w 0xa543b78441089e 0x123c1678a7284fb 0x2444142829504fa 0x118c4e681a1033e) (w 0x1104227845107b6 0xb84539427d8ede 0xa0c3e28753091e 0x9f414b829b050a)))) (q (q (q (w 0x118c02589cd0ede 0x113c22883db0fa6 0x40c3e9427d8882 0x14fc4b287be91b7) (w 0x259424882e891bf 0x18943de851f1276 0x212430985cf0c12 0x75c0ed8283045e)) (q (w 0x68401182970536 0xf6c3e984630096 0x27de220844f08a2 0xca44fb88db1221) (w 0x9f646f89cd04fa 0xfec324848f0901 0x1f444b286f702ba 0x24943a988db8b16))) (q (q (w 0x34c2e588df1182 0x24964e6804b01b6 0x16241eb85910c91 0x7c4520844d073e) (w 0x11c402f878506fe 0x1ebc0c581170226 0x34c2e580cd0882 0x29ca53fc9cd01b6)) (q (w 0x162c3c888c10dee 0x67c147829114fe 0x249402588df0202 0x11043e9846304fa) (w 0x17c54587848def 0x62c08b811308e2 0x249437b88db0f5e 0x34c2e585c90c0e))))))) (q (q (q (q (q (q (w 0x273413e80cd01b6 0x1104231804b0202 0x64409f88df0fa6 0x1ed41fd8644827f) (w 0x1dbc2c0887b0b62 0x24ec30487bc8323 0x13ea13ec1d70c26 0x248c2db86f782aa)) (q (w 0x1ed63e787cd0a3e 0x1bde4ee83f30ded 0x1ef4303860d0c42 0x230413e825d0f6a) (w 0x1134482891d092a 0xac014863f03ae 0x273433185450042 0x1104231804b0ede))) (q (q (w 0x1ed609f81210fa6 0x21ee3e787cd10b5 0x164e2c982ad0b69 0x764535823b0b6d) (w 0x18ac1ca891d05d2 0x1b5452a8645101a 0x125c24a84890ede 0x151c2ea48db8b26)) (q (w 0x164c46d83fb06fe 0x2444142829510f6 0x12c4e681a1033e 0x114442f87d308c6) (w 0x113c24b84950912 0x24422a3c76f0882 0xa5c14287c513ee 0x1dbc4e6844f0a8e)))) (q (q (q (w 0x1f4c22084630096 0x125437b86d48a8f 0xf544ee45d58ede 0x13e427a86f782aa) (w 0x151c00285d5089a 0x118c025876f139a 0x4fc3da87d30882 0x151e54685c4827f)) (q (w 0x184c4a683190669 0x11e42c482830516 0x17141c08641032a 0x11040d085cb0ba2) (w 0x1ed602583db139a 0x1a3454688b503b5 0x17443098607129a 0x12c4e685cb0b92))) (q (q (w 0xee423d8a2a8f8b 0xcac198827d0bc2 0x76c117894d04c2 0xa0c3e2802303ae) (w 0x63c3da82970536 0xee602583db139a 0x123c49b87dd0f95 0x27340d085c50c82)) (q (w 0x151a2f0c3db090e 0x11441ed85c90c0e 0x1104231804b089e 0x123c17445478fa6) (w 0x173c13e86250922 0x75c0ed8849045e 0xa6c14185470046 0x27341dc85e1052e))))) (q (q (q (q (w 0x12c227845107b6 0x151e3e9844108c6 0x187c31a837f06cd 0xf6c25586590cbe) (w 0xdfc1c08a588bc3 0x18c41c3835a8c4b 0x1624312836710b6 0x19661ed85e10b36)) (q (w 0x764034841f0155 0x189432285968f6b 0x40c2a3459786fe 0x4fc09087c30fa6) (w 0x22d40b683328a8f 0x253430981d90632 0x236e4e685d10b96 0x147446d83150579))) (q (q (w 0x11ec2c48a41032a 0x34c2e8844108f2 0xa3c0cf80db139a 0x6f446d48df8522) (w 0x6043fb48db939a 0xb1c23c8664920b 0xeea488c2930b12 0x1ff416143bb876e)) (q (w 0x1922492c7550f62 0x282a49dc4a1091e 0x14cc289425d84ba 0x85c46d49f78a9e) (w 0x1744141828d129a 0x5ec5154a0b939a 0x8bc45a81d694b3 0x27342e5861304ba)))) (q (q (q (w 0x29361678a4c94e7 0x184a53fc8b50f79 0x762541c3150632 0x5940488239116a) (w 0xccc16481330c26 0x27342e58a8302d2 0x1d2453e87428267 0xe041ca89d28667)) (q (w 0xf5c0e9839e93a7 0x237c54184ab066a 0x198406c819f0522 0x2a1e22589cd000a) (w 0x75419a83190381 0x2a2e141828d129a 0x142208a871222 0xeec5208381139a))) (q (q (w 0x3644e680050cc2 0x157c10282bc9223 0x25340a683cb150f 0xcdc1d981cd04aa) (w 0x237c54184ab066a 0x172c0cf828f0522 0x19f405f80db0ba2 0x273400286610776)) (q (w 0x1d9a46fc0d90096 0xa3419e47678766 0x22d428e816d0b12 0x2a3e4e681db03aa) (w 0x2a0c16382830579 0x11ec547825b129a 0x27342e885cb08f2 0xb1c4a68a2c951f)))))) (q (q (q (q (q (w 0xf84505829305a6 0x174454784ab07c6 0x27343b383cb0776 0x364220891111be) (w 0x1433085d10b96 0x12c06d85c90c0e 0x25321ddc9cd017e 0x2a0c2a683351256)) (q (w 0xa4a46fc5991226 0xe1c46f819f1516 0x1e442508913077a 0x172c1dd859905ae) (w 0x181c00286730ba2 0x2fc02580db0b92 0x253419a43bb939a 0x16243208a830b2a))) (q (q (w 0x67c1478291027a 0x11045208363151a 0x172430385d10b96 0x53454348df81b6) (w 0xcd419b81f5039a 0xa3c1488a8311b6 0x273405f85cb033e 0xb4c16387c491b7)) (q (w 0xf2c46d8a0b0526 0xecc1db83dd07be 0x2fc06d88df0b8a 0x12c4e680050cfa) (w 0xede22083bb089a 0xf5c1cf806514b1 0xaec25581f5056e 0xeee33084790cca)))) (q (q (q (w 0x1f1611b823902c9 0x754119823102c9 0xc8c51548db8f8a 0x11ec09348df91b6) (w 0x1ef4032817b11be 0xeec2c48283051e 0xdfc1c08a411276 0x18b4002844108c6)) (q (w 0x172c2fa85ef0bbe 0x273406d85c90c0e 0xeee22580d90f86 0x2443da8155047d) (w 0x17242ec81d9116a 0x5ec0b24911939a 0x8ce12e82330462 0x21c2fa86131222))) (q (q (w 0x24464e685cb0bba 0x74c20f80a704c9 0x49415e81550f6a 0x147428d891103ea) (w 0x21c23c847b0b12 0x172c30d85dd0956 0x1d9c1e585c90bb2 0x2aa092c9cd0096)) (q (w 0x22d4048823f02aa 0x8cc048c9cd03b2 0x184c09385890a36 0x17d42f78665037a) (w 0x8fe4e6804b0b96 0x56c0a68a8503b1 0x27342c482bd0a3a 0x54c054441f8096))))) (q (q (q (q (w 0x2b404940a982f6 0x148c0e780a902ca 0x177c20f857d0576 0x12c1e585cb0bea) (w 0x762049c1f5139a 0x2ac2c488b50a3a 0x24c0aa815f056e 0x273402583cb0abe)) (q (w 0x157c291409383ea 0x53415e40ad83ea 0x56c15e414d82aa 0x9940a680a702be) (w 0x7340e980ad0afa 0x24e11f81f50126 0x4941da83e307ae 0x195c0cf828f0522))) (q (q (w 0xf2c2e5861b0cfa 0x273402586610ece 0x29cc0ea40a7817e 0x85a056c9cd037a) (w 0x28605081258a96 0x2840b2809b0249 0x26e4e681db116a 0x28612e817b11bd)) (q (w 0x2b40f783230136 0x177c3168283051a 0xf2c3e185cb0bea 0xab40b2409b939a) (w 0x754051809d04ba 0x16242f6851d116a 0x11e423d809b0526 0xf2c3e185cb0956)))) (q (q (q (w 0x85a04dc9cd0ece 0xa3409380ad0142 0x17bc2ef862d0506 0x1f0c4e685cb0bea) (w 0x162428e81d48143 0x4961748665041a 0x754051809d02c9 0x16242f6851d116a)) (q (w 0x27615982ad0562 0xf840508293024a 0x29c04d83b507c6 0x19cc33087670796) (w 0x12c05f85cb0c4e 0x1f1204dc7c3139a 0x2440e780a38152 0x2464e685cb0bea))) (q (q (w 0x974118817b125d 0x163c09386130122 0x67c14780870b12 0x172c2fa85ef0bba) (w 0x44a048c9cd017e 0x7540e087c502ce 0x172c2f7812704ba 0x22d402f81010f86)) (q (w 0x12c2e486070f7a 0x27343e9844108c6 0xe1c0ca8091149a 0x123c49d83f307f6) (w 0x3341dd809b0942 0x36c2e885cb000a 0x1f0c02589cd017e 0x1f4c2208463076e)))))))) (q (q (q (q (q (q (q (w 0x28c0ec409181b2 0x11fc2ca86130466 0x67c14780870b12 0x29041b18a8d0c82) (w 0x36422083950726 0x181c2e585f50bba 0x2fc02580db0b92 0x16940494087939a)) (q (w 0x19f40cf828f0522 0x12c1e585cb0c36 0x492049c0bf139a 0x172c31380ad05c2) (w 0x284149809d139a 0xf741ef83cb0126 0x17141d983b507aa 0x14048844d010e))) (q (q (w 0x273405f804b01b6 0x110423183b70f86 0x151c09f80d90fa6 0x9841eb89ea810f) (w 0xa431f839f0f7a 0x1cd42fc85450042 0xe044e9844d026a 0x2464e6844106fe)) (q (w 0x2a0c4a682c9066d 0x27342e885cb0266 0xb6419e409382d2 0x1844049809b84b6) (w 0x27342a2800b02d2 0x1104231804b017e 0x62441d40938fa6 0x1cc4395869308e2)))) (q (q (q (w 0x18fc2268261026a 0x4fc04880930056 0x151c05f8101019a 0x1f4c22084630096) (w 0x17e42264091810e 0x24e220837f13a6 0x184404981011249 0x3344e685450016)) (q (w 0x1104231804b017e 0x18340e040938fa6 0x2761bf8381077a 0x24c06b86670ea9) (w 0x2440438547027e 0x11441ed85c4810f 0x1fe42264091889e 0x2861ee85a48127))) (q (q (w 0xa52051ca150899 0x19041428597134a 0x1422884410c4a 0x110424484950daa) (w 0x27343e180a306fe 0x11043e984630096 0x29c24b80a2814f 0x193a051c44108c6)) (q (w 0x18d4163832d06b6 0xd9c14a84fb0c62 0xa143e783f307f6 0x118c1dc8a610006) (w 0x125424487d30882 0x29e05187c30896 0x2a62e28a570501 0x4f42c4887b0329))))) (q (q (q (q (w 0x67c31582e90566 0xa5414b86390c6e 0x496001828506ce 0xa0c11787c304f9) (w 0x684424829703ae 0x4942e28a570152 0x217c4e6844b014e 0x1f4c22084630096)) (q (w 0x29e24a84890146 0x36c2e581710f3d 0x118c02589cd017e 0x1f4c3e180a98882) (w 0x49622080a708a2 0x49c0ea88db0381 0x592099c283051e 0x162433282bb056e))) (q (q (w 0x7d432741338266 0x7640ed81c1051e 0x4cc0aa816f116a 0x181c2e585ef0016) (w 0x6544e680bf0b92 0x17443e783fb07fa 0x2734231804b017e 0xa3c12e8a7e8017)) (q (w 0x172430385cb0506 0x5bc1324133939a 0xadc0f981f502ca 0x4cc2c486650576) (w 0x17440ca85cb0c36 0xff400589cd017e 0x4943e186d50f9e 0x29c22880db000a)))) (q (q (q (w 0x12c42f89cd0912 0x28c3e9844108c6 0x17141ea84f48017 0x113c22680bf01b6) (w 0x118c02589cd0016 0x21c05187d30882 0xf54352400b827e 0x13d406d800507e6)) (q (w 0x125c227844d122a 0x118c02580a30016 0x4fc4e684410fa6 0x150439e400b810e) (w 0x21c24c8497027e 0xf5427b40a38016 0x27344e985c502d6 0x1514025802b017e))) (q (q (w 0x1f4c22684630056 0x2c09080870882 0xac1a4400b8146 0x11043e9844d08c6) (w 0x1ec2043c663139a 0x121c3e5898509b2 0x1902051c441089e 0x12053c3630706)) (q (w 0x29c1de8467020a 0x486069844106c6 0x482092c4711345 0x260a090c4e909c6) (w 0x21ac3d84133897e 0x1f2c365854f0266 0x28e00580a301b2 0x1f02099c4bf1209)))))) (q (q (q (q (q (w 0x4d60828467008a 0x13a427183bd000a 0x13ac005413f8882 0x16f43a440a38146) (w 0xe44f4414d8b76 0x56e082846682a7 0x57e3aa85bf0f61 0xa6a0e0c0610739)) (q (w 0x174a0e6c19f05be 0x171c4ba41cf850a 0xa1414d81a1031e 0x25344aa41d3852a) (w 0x216c322880d00c2 0x19b412a85ce83df 0x10c024854d03b2 0x74c0f783f908ce))) (q (q (w 0x6842c082830b3e 0x63c14d82951226 0x1f0a0e9c59905ae 0x13a41de41ef89d6) (w 0xa142e981ef03eb 0x40c2e94233939a 0x196423384e9077a 0x23bc119813d052a)) (q (w 0x11f422784a1092e 0x8ce22089cd08a2 0xe740ec82570845 0xe0c03086530372) (w 0x6e642d8621101a 0x242211fc5991225 0xe741b386370ce2 0xfe41fa84670086)))) (q (q (q (w 0xa0c145823f0372 0x4d40cf89cd0b02 0xd9c31b8194847f 0x10c024839d0a4e) (w 0x162423383f507fe 0xb3c2cd86590372 0x67c11f813d052a 0x125c4778233026a)) (q (w 0x114423e844f0942 0x23d20dcc441139a 0x1d343e1818b109e 0x29e2119c53f0f52) (w 0x94c117823304fa 0x161414182c505c2 0xa5c14d81d703b6 0x6e400081a10046))) (q (q (w 0x11f424b84a103a6 0x11044e6844f08a2 0x14f41ee813e8373 0xa342c0844b0b46) (w 0x4fa0e9c9cd051e 0x244c09fc4a1139a 0xa3c14681d3089a 0x74e0dc84410b32)) (q (w 0x110409e89cd0241 0x8fe14885a48467 0x119c11c81570155 0x1ef41c581d500d2) (w 0xb8430a80ad14e6 0x174411f8293059e 0x172430385c70bae 0xf541ee83df139a))))) (q (q (q (q (w 0x190c11983670766 0x36c4e680050c72 0x11040e9813d01a6 0x216a034c1b90896) (w 0x1692055c0db0242 0xd9c31b86710a9a 0xfd42338043073a 0x36c4e680ab07f2)) (q (w 0xa440cf844b027a 0x1e440508441026a 0x112c03481350522 0x28c0dc844103a6) (w 0x140fa40698016 0x1841cd40a1939a 0x95445740ab8706 0x56419e40ad8942))) (q (q (w 0x2b605681f5866a 0x110409e89cd09d2 0x8c40bd81628467 0x163c406812704ae) (w 0x11c0ec81970b12 0x119c022804d0712 0xef42fb85f3020a 0x273449d813d139a)) (q (w 0x11dc24b8441027a 0x28411984e90942 0x128409f819f0522 0x4f4034844d08ee) (w 0x2c0dc80d303a6 0x11e22080a311de 0x119c07f83951265 0xd9c2e980c3009b)))) (q (q (q (w 0x13ac302875480d3 0x12ac0a081690147 0x2734311865f090e 0xa1c15c82af09b2) (w 0x18c40348003004e 0x187c1de86010c16 0xf6c23e89cd0c8a 0x13a4220844f08a2)) (q (w 0x30e30088288007 0xd9c1fc83f50381 0x4d406186370c8a 0xf6c00180070002) (w 0x1104227845108fa 0xe023800b139a 0xe00181ef0015 0x30e08f81030189))) (q (q (w 0x96c4a681231271 0x1ef40eb81db0376 0x174c0168023004e 0x1d3c30581690186) (w 0x13a41ed8645077a 0x11f4001813d139a 0x110422784510016 0x30e1c1815a804f)) (q (w 0x29441b386370c01 0x119c0218049073a 0x31600083f907ea 0x184528804908cd) (w 0x191442d86010706 0x28a062c001018a 0xf6c0628027090e 0x4f4228847d089e))))))) (q (q (q (q (q (w 0x273400580470006 0xe00584d90882 0x1c0423383890405 0x17e409a80ab020a) (w 0x180431e80d101ae 0x110432286210e9e 0x1b7c25181ef0896 0x1cf42748477139a)) (q (w 0x28e0848680804f 0x31451a40ab820e 0x13fa08fc4e309d2 0x1ec43c387fd0b76) (w 0x1b7c068811f06c6 0x1f0c01589cd0882 0x132091c4cd0f96 0x216c05f86010c16))) (q (q (w 0xac08f8775018a 0x15c2026c4e309d2 0x10dc53e890d081a 0x12c42a785bb0a66) (w 0xf4c1b187b10f0e 0x11043e18123009a 0x1cf41b087cb139a 0x9e2208027089a)) (q (w 0x29dc152819d0269 0x27340fc813d0182 0x3442fc4123819a 0x2c2758026827b) (w 0x2c26c8003008e 0x9e010839e8007 0x81a09fc5550369 0x7fc182414183fe)))) (q (q (q (w 0x58e0ff82f482b7 0xbda0bdc1ff05e1 0x7fc176419783fe 0x7060ff88b88373) (w 0x204a0e9c1ff11ad 0x7fc46141ef83fe 0x80e0ff88ec83f3 0x42103c1ff10a1)) (q (w 0x7fc13a401183fe 0x5e0ff80168467 0x257200dc1ff0035 0x7fc4c3423983fe) (w 0x95e0ff8862847f 0x9c212ec1ff13f9 0xf5c01341ff83fe 0x9962cc8002804f))) (q (q (w 0x1cd2138c4d90015 0x10c52841238246 0x17fc1fc84670092 0x48c2f285e90c3e) (w 0x2734003800101ba 0x1cd442c85a2800f 0x1b0a021c53d0a86 0x20ba06ec4a511ee)) (q (w 0x1ff43c3818b1302 0x1cf43aa87b1124a 0x2734023804d06c6 0x113413880cd0016) (w 0x2c2758441094a 0x9f63ec86ca84eb 0xa060bf818b0d7d 0x9f639e827d0ea9))))) (q (q (q (q (w 0x9f2143c5c103a5 0x2c023827509d6 0x3740214275819a 0x11c13a87350e9a) (w 0x1d52021c003019a 0x199a06ec00b09d6 0x10c06e8047114e 0x37600886b68087)) (q (w 0x2c27580430005 0x16941ee804c8087 0x129416e8123089a 0x11c005844101ae) (w 0xc2a091c043139a 0x1cc213ac9cd020a 0xdf41d1876b14fa 0x1694162827508ce))) (q (q (w 0x11c005804d07ba 0xd840918271139a 0x136220844d0056 0x2b6056825b03e9) (w 0x16240ea851d0329 0xb6c2cd894d034a 0x19142fe80ad0596 0x30423383f91276)) (q (w 0x11c22086fd0616 0x2c23b8043139a 0x13a42f140c18942 0x18fc0d2c25504b6) (w 0x11dc25080070182 0x11c0058441009a 0x48c1388043139a 0x1cd442c8912800f)))) (q (q (w 0x3341328047000e 0x1a432c8466800f 0x180430581030c66 0x1dd408f8649077a) (w 0x1364e680c509d2 0x11c02684e90159 0x2c23e8451139a 0x113c25088a71206)) (q (w 0x1360218441000e 0xb401181a503b5 0x128422888a71206 0x2c0218007089e) (w 0x2e0268441139a 0x1cd448985db0d85 0x229c13280470016 0x1c003000e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,57180443811881),(2,15089819494550180372486),(4,9445746396616023679136),(8,119860593524869),(9,954862087519248519),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,31435502751195376564477957),(24,515044718053547161499015979150),(25,118757994446981),(27,972894627433619589),(42,8818588621108267319497),(44,118758464290951),(67,29319919527919615060901909),(72,210474592314445141816838766596),(73,8275485589386824681509549414883394),(77,292758717542432797),(78,17614096576439003086086871210206224390),(80,2150170653798582344836374688079878),(81,1134990129024237692),(83,2150158273491421285300415744196626),(84,2150175606767665305966056145346581),(85,138548599619708),(90,4685909891720273322016),(97,47834259333127),(99,118757994422408),(110,65894058146388948185825332),(116,103366241001619),(117,117110136447123),(125,117110941851805),(126,14295670917),(127,463918595878494230),(144,2150170652891814139102065022378005),(146,1153045214564786336),(150,119859586490514),(153,1153060607928901789),(154,3837314625581896466439),(155,972870438983204997),(158,262471398990104467994314973190),(159,9335119953376042066052),(160,102266259734690),(166,141304223498304),(169,98967322140813),(173,77379554463061318557016224),(175,1157564200911634496),(177,1139514621251829917),(189,851279847053607069),(199,292763115857453076),(200,2576098779594782961553203148513298),(201,761194658755936401),(202,27112816739),(203,869298644079460514),(209,1315075283132653572),(218,810742502202318980),(220,869298643609600157),(222,2150190453584585897409895756611588),(223,88859885128367218314510342),(224,9445602257235269124253),(228,1139541563179540688),(230,238715522013962260),(231,15089733919010300411908),(233,1153027619626959008),(247,105015844151461),(248,1416241614287347687134003805873288013120970758),(251,9445746396616225054880),(252,1153027620096721056),(253,1769972931565568044),(255,869296994543542434),(256,864795044384989340),(257,1139516821281816738),(258,554003234286264358),(259,1139514621721690274),(271,1153060604975915181),(281,9445602263832338890897),(284,106115355779234),(287,139101174251680),(292,2251609936497483573855380341899308),(299,1153027618351874205),(302,9445872497404113436834),(311,7674633752568625479820),(314,3209967671400791711748),(320,106113677393948),(323,1013416031178473632),(340,1139514065522671684),(353,1013428676367401108),(371,117268165960611931365933084),(382,69827377856572),(385,68725651431484),(388,129757942816937),(389,19949194611138482535448580),(409,7305793464275506364480),(418,1013427027099844741),(425,80273342496835),(430,887298196832829572),(431,896305396087570564),(436,1459212463857246212),(437,1139529467276402889),(445,954875284611965060),(454,13826064583),(455,13826056326),(464,972894628238917765),(478,15053020595190753755202),(480,923326993851793540),(482,3837283095438648746001),(483,932334193106534532),(486,986377388634980484),(487,69823350833181),(488,119860593524899),(501,38387453479846891496267846),(503,1067447680156934276),(512,68725987065885),(513,123709823819977),(515,572010485164728352),(540,68010268698602296885641361),(553,2150143409444798691865274177699844),(596,2150173130585465956269840052797468),(611,69823350931504),(622,53331683303456),(644,14295834771),(645,1049457474728665236),(669,761196308493156485),(672,99514259046428),(677,200119438647372),(678,200118431744044),(686,1648378493358686254),(687,1648386740299874350),(689,16040648878),(713,69825297096763),(723,9445804952208077619345),(724,35738289143825),(725,76472860017278955909873692),(727,1139540462862344349),(732,67707668133150938658742422),(738,22972247214609227875139588),(739,1751936540138848260),(740,1769950938648330244),(741,1787965337157812228),(742,50583239548948),(743,1751958533056086060),(744,1823994134176776196),(745,1842008532686258180),(746,8275537584379779551982417139482647),(752,168797668211071234015058216751266124759044),(755,17614238560735380151424580822902341649),(757,3318037),(760,572017632124526614),(761,3350811),(765,3219749),(766,3252517),(769,3350821),(772,3252519),(774,3350823),(775,876638),(777,1783483730447679532),(778,1819512527466643500),(779,1842030525603495980),(782,3350833),(783,14352044320389790793794),(784,14499618272979467206722),(786,262473212563341868572330221634),(788,7969898756287098962068),(791,14295834788),(793,3252549),(795,3318085),(797,1153060606788051120),(802,14942340130748496445506),(803,123709353959560),(804,14610298737421724516418),(805,15101141125),(806,140754468692181),(810,3318097),(813,3219805),(814,9335065917328211706016),(817,53332622876701),(820,80273342496875),(821,756685010740740136),(823,900800198816596040),(828,954843394345042004),(831,864771401797632064),(832,1134987379439861884),(833,80273342496894),(834,80273342496854),(835,80273342496870),(836,1008886589873487968),(838,4362461201),(839,657604719426961424),(843,1134992872366907445),(854,105181121517887267174752284),(859,810728206269186100),(866,972894630453682326),(870,68725181653069),(872,1139516820744937641),(874,123314344747336099095494722),(876,69825498677277),(877,2150098844208105591415721020260358),(880,109962438058089),(882,4058752127208774099017),(884,66498779058369929702613062),(886,127554691563655),(888,8265096201062352863380),(890,572025878461669447),(891,67793203913522074354191896891502108695),(893,119860593524856),(898,831924723608170158329017245737),(903,972877036052947077),(910,572025878663045180),(916,108312768209028),(923,572025877991931983),(927,141295566217280),(928,10134519928),(935,2515281263158786803703400460992540),(940,12148088980),(941,292763116058705949),(943,382851052867067933),(945,8302007721203017785480),(946,69823350874141),(948,810695766582026292),(949,900818887359651892),(950,80273342496888),(951,8523702366),(952,119989355976491107170304004),(954,14942340133497879494722),(960,807167736690847856388574085126),(968,68725584339004),(981,1139514621720789020),(990,88859885123832280323784710),(998,463922444504809545),(999,463924093772251215),(1000,69827377741886),(1001,51682885672982),(1002,1013427027099943048),(1003,69825297276990),(1005,103366241099924),(1006,17181941980),(1007,51682885394454),(1008,50583374045204),(1009,69827377725500),(1010,130304208502836),(1011,4021858626415561875526),(1012,119305065365576),(1013,977380080823631924),(1014,120960776315061),(1015,274854729019115366590001463342),(1016,119303454752840),(1017,1049444271125954600),(1018,977386677893398592),(1019,1153045214430568608),(1021,977386678698704960),(1022,119305468117064),(1023,81919253839900),(1024,572025878662840349),(1025,977366887489404956),(1026,900801844728102964),(1027,81921670021172),(1028,140754468700348),(1029,81922072674356),(1030,262470492037476332793191841836),(1031,104464947265671),(1032,7305671843998910709895),(1034,139100368904340),(1035,104465350074518),(1036,810736450055700532),(1037,1044941227764777096),(1038,88521222914112),(1039,127554691555464),(1040,47834460618772),(1041,69825498669118),(1042,69825498619933),(1043,110512261324936),(1045,1153027620230996128),(1046,1062977067489263784),(1047,10134519934),(1048,905329639316308104),(1049,1153060605781213341),(1050,563017030140600349),(1051,563017030140657693),(1052,118761551634580),(1053,7969898751338625532049),(1054,972888031169265809),(1055,121504424476732),(1056,972870438983278725),(1057,127557644656804),(1058,572010484829143110),(1059,53332622934081),(1061,69825498456112),(1062,3837386689776091471910),(1063,869298093987987519),(1065,69827377741889),(1066,103912238432364),(1067,4685936918815998386255),(1068,12147916861),(1069,262470492037476336092465086468),(1070,69827377856604),(1071,436895898602479645),(1072,97311141625888),(1074,562985691106377760),(1075,127556503052325),(1076,314473646127153998484904353836),(1077,794719),(1078,32947139699609123953328172),(1079,12617949357),(1080,12147916933),(1081,563000536661000252),(1082,12617949317),(1083,12148121748),(1084,108307600261140),(1086,563003286044188704),(1087,118761550749717),(1088,69823350931488),(1089,14295670953),(1090,53332153073729),(1091,563000534983155732),(1092,572025878662783005),(1093,70125667436400930337128580),(1094,120960776315081),(1095,69827377766462),(1096,436896998315434013),(1097,936835043887792261),(1098,139102718173341),(1099,382841706011574301),(1100,53332622934045),(1101,396186151126862854947030507588),(1102,53332488675393),(1103,1013420428419661972),(1104,292766963879641105),(1105,7084252354570109820981),(1106,69827176357953),(1107,562997787881611284),(1108,562997787881807901),(1109,572013783363952662),(1110,562996688168656916),(1112,869298644079460476),(1113,314470321470415540720478142508),(1114,21763099804354644795244548),(1115,4685936917166730846270),(1117,972888031169323141),(1118,105011884302430),(1119,138548599554133),(1120,8523595835),(1122,463922444504735766),(1123,572025877857533981),(1124,1153027619291521184),(1125,109959283810345),(1126,17181941948),(1127,572025878662881333),(1128,69827377684542),(1129,118761551593653),(1130,9445795929613512597664),(1132,139101174407316),(1134,11141300287),(1136,572025877857574941),(1137,1482885),(1138,864738962110472256),(1139,104465484341398),(1140,69827377684545),(1141,572025879535558743),(1143,562996688168853533),(1144,1153027619224289430),(1145,118761551298693),(1146,69827377872958),(1147,12953493661),(1148,12148088965),(1149,92369111253032),(1150,85771571437601),(1151,7047444454062500708488),(1152,53332488708128),(1153,563003285574426644),(1155,572010485097168925),(1157,887303695062114436),(1158,119860593524862),(1159,557140121031340012155456602132),(1161,16912310332),(1162,8389484636),(1163,68725651243067),(1164,68725651234845),(1165,69827176046639),(1166,69825296998447),(1167,32038895664264827462058000),(1168,262472305868950137102397882384),(1169,262470492148165809933201719312),(1171,68725651284027),(1172,468430992672219143),(1174,869298644079050780),(1176,980480551227314684194674253890),(1178,69825297129531),(1179,141295700901952),(1181,119688268305299409180672066),(1182,572025876515348512),(1183,68723839295520),(1184,747680010039410782),(1185,1783486482179801134),(1186,106114751381520),(1187,563017029805154349),(1188,32947139699609123953328189),(1189,1837529677708247086),(1190,14905446628855839596585),(1191,119860593524822),(1192,21103644601263457654040081686669410348),(1193,50583642480708),(1195,122408425186410819356295234),(1196,121502545199136),(1197,563003286043754525),(1199,12617949347),(1200,1153027620096704657),(1201,972894630655205523),(1202,69827377872990),(1203,4021732521227411881988),(1204,269898736994379865885369737277),(1205,11215841098488600633360),(1206,468430992672694351),(1207,1765480330611507246),(1208,563017030878896181),(1209,118761551634613),(1211,16980345020),(1212,4685909891720541642781),(1213,4219246330294658346999938901147780),(1214,68726725238869),(1215,534850852172197961263704211496),(1216,972888032578633861),(1218,16980386012),(1220,959374484917182589),(1221,9297915703655429546024),(1222,69827377766429),(1223,69826371084375),(1224,6198763614035793461288),(1225,139100368650268),(1226,118757994430599),(1227,8560194582591139020881),(1228,53332488675408),(1229,38388007003775089955758153),(1230,120960574890165),(1231,9445795942809799827632),(1232,563000535318634528),(1235,53332488675357),(1236,123709823819957),(1237,8117540287063193264261),(1238,972891882211819653),(1239,53332488675360),(1240,1153060605781155997),(1241,761196308023378065),(1242,292768063391268881),(1243,7969952814319322701874),(1244,1139516820744904852),(1245,9335065933273747882177),(1246,9445795942808658911401),(1247,9445602263832808652945),(1248,9445746397715736690881),(1249,562985691106394148),(1250,53332622811168),(1251,17614238560735380151456110419145769004),(1252,53330676531260),(1253,8560302678878136598664),(1254,67),(1255,1044931881915711623),(1256,118760745992327),(1258,752158319288533062),(1259,8560262142083443753129),(1260,1139534415280120004),(1261,14295670948),(1262,1010197459362776192571587182654),(1263,2398355985747239239697),(1264,12148088979),(1265,972888031773327510),(1266,1013420428419661974),(1267,1013396237888684168),(1270,436899746289025041),(1271,981901280825409620),(1272,12617949353),(1273,47834460635158),(1274,105011884302433),(1275,139101711401124),(1276,127555161366663),(1277,959366236768223379),(1279,563017029805056045),(1280,959377232287137928),(1281,959377232891216020),(1282,53332622778385),(1283,8265096196113879433361),(1284,563000534513369133),(1286,35738289143837),(1287,106115422920873),(1288,103912372183072),(1289,851250155071479837),(1291,86321663099000),(1292,14295834772),(1293,92919471177863),(1294,4685896367176086364180),(1295,12876304794493026664514),(1296,20605184100368234344513846969725632540),(1297,69825498456124),(1298,262463237744553761983627837444),(1299,144294679032498808326202026140991415001134),(1300,1182071540700742911102716243291304700766699552),(1303,163426221028544491710826299398),(1304,864759302471450652),(1305,1008926177124515936),(1306,262470492037476332790507159556),(1307,3837359664329499680836),(1308,563003286044024861),(1309,9445872504003465126064),(1310,810716658577932308),(1311,572004986935435337),(1313,1648378493358686257),(1314,562996686692458525),(1315,17614096571487847391846150224063021060),(1316,990909029500354708),(1317,120960574890117),(1318,68723436593188),(1319,572024229798355023),(1321,14295728309),(1322,2150187984958800258232302042628102),(1325,1643872141999194156),(1326,105561505751093),(1327,144297005627753958997277645950011090026500),(1329,1139534413736353968),(1330,68726725271643),(1331,68726724976693),(1332,105007723020320),(1333,14905541226988472623148),(1334,563017029469773901),(1335,4021858607171692167176),(1336,105011884302423),(1338,436896997912928321),(1341,1139534415548457120),(1342,123708548628676),(1344,172884047579944536523232365190066219761692),(1345,1783483730917580844),(1348,16980025501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611241,get4 s2611241 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611241 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1142003c5cf05cd 0x5c343400b827a 0x272a021c0110036 0x65a023c0810a72) (w 0x5c06e404d8386 0xc39140698036 0x30606687e0815b 0x31632e8a0f03fd)) (q (w 0xd441a5832503fd 0x80c0ff88c881bb 0xeb208fc0dd05de 0x24a40df41238fe6) (w 0x6fe21d80ba834b 0xa4a0fac2d70b49 0x1f434c42658b02 0x9f6238862884e3))) (q (q (w 0xa3616382d30c29 0x2b606687590159 0x9942d0428f8fc2 0x11c404087628523) (w 0x3060608758855f 0xac629a854f0a25 0x1e1a023c471008d 0x1ec40c0889f0242)) (q (w 0x33406c86cb10d6 0x1dcc39e844f089a 0xc220828f0e46 0x6b429b81e88243) (w 0x260447d81168567 0x11c408c42b788e2 0x42440742b98102 0x38c07686888577)))) (q (q (q (w 0x9a41398140858f 0x82c18c880c84e7 0xa6c19e83370506 0x5a416a80d9112e) (w 0x62c0c086b48593 0x1fec4f1874285cf 0xbb6238843885d3 0x114414a8365039d)) (q (w 0xef422080c30142 0x1d620e7c9cd09d2 0xc391873d01de 0xbc609084a50d96) (w 0x2104040882f0235 0x1eea17ac7fd0f0e 0x172c08182f781fe 0x1104061877306ca))) (q (q (w 0x30c0508450860b 0x13a449d82f5060a 0x1c8c23b8441030a 0x1ec425087730006) (w 0x48425286cb092e 0x73c17a40a185e2 0x2843aa82d70302 0xc391847705e2)) (q (w 0x1b2c24b87b10942 0x372050c121094a 0x47a0e7c1850602 0x1ec40af811f8316) (w 0x57e383875509b2 0x4f415c80c30f0d 0x30e3b98441019a 0x39434181c70565))))) (q (q (q (q (w 0xc143c380810572 0x20bc3d8844108a2 0x30c159c0030e46 0x1ec43b984770c92) (w 0x4844c984a310d6 0x2843e588f9105e 0x30e27480030e46 0x13a4164c4a30591)) (q (w 0x1dcc23b81810d96 0x30c39e886b0f62 0x1c8c05087cb02be 0xbd2178c1210006) (w 0xbc443586cb05ee 0x110400187230202 0x1cf43b984770592 0x2843e5815f0186))) (q (q (w 0xbde09080030e46 0xbd41eb83db1135 0xb243b986cb0e9e 0x1dcc23b844105ee) (w 0x57c061873d10d6 0xc39180a10f96 0x28627482f10242 0x13e2061c1010fa5)) (q (w 0x21c481412182ce 0x21e04387e082bf 0x204164c5390755 0xd841be83930e86) (w 0x59c37842f18826 0x1f8406684f905eb 0x1f4c08084f10892 0xf541c985c485ef)))) (q (q (q (w 0x13d422680bf0056 0x118c02589cd0fc2 0x1c22182c7d30882 0x72191c6b11512) (w 0xd26008801b002e 0x12021adc8e508c5 0x278434743678b1a 0xe2e036807d00ee)) (q (w 0xe5621b85390af1 0x11041bf80a70015 0xb1c378400b8922 0x242163c2810d7e) (w 0x1144142802d014e 0x1e4422082950536 0x29c49d844c8123 0x2a0a1d1c44106fe))) (q (q (w 0x5b419e833704be 0x604238883a876f 0xee635887110d22 0xeee0c081890d15) (w 0xeec13e89b30d31 0x33408083b70772 0x34c06d85cb0746 0x23bc16b87910122)) (q (w 0x12c4e680030882 0x1a3414683b68123 0xe8e4f2878484fb 0xbda192c3250281) (w 0x126404343b7892e 0xedc3e5873d1326 0xc39180a10f62 0x1ff44f18786810f)))))) (q (q (q (q (q (w 0x62c38382868797 0x21e3aa873d010e 0x11040bf885f0d95 0x14dc4fc43d58eaa) (w 0x46c1a1847307bf 0x374341806d0576 0x1b2c18080ed01c6 0x1f2c38387e10932)) (q (w 0xf5437880cd076e 0x21c3d887d30202 0x1d5400187230142 0xe043dd40878892) (w 0xf2c220846301db 0x62c05087d30202 0x1c8c3aa808709e2 0x23c410140878006))) (q (q (w 0x12642a0434381ba 0xf560018723076e 0x118c1c382b30c91 0x1eec05687730882) (w 0x12443c382b901e6 0xf2c0c086cb0946 0x1ec400187230186 0x1f3414780a107aa)) (q (w 0x2b605084410f76 0x1ec415c80ed0f0d 0xc39180cd0152 0x1cf423187d30202) (w 0x2842208087015a 0x14dc4cb88848153 0x11441b0837d015b 0x20405484410f0e)))) (q (q (q (w 0x21c22084630f0e 0x21e00187230142 0x1c8c04382af0f61 0x1104231837d0006) (w 0x118c07687870142 0x57a043c4410142 0xada050c4d7092e 0x1c8405087170316)) (q (w 0x334001870911b2 0x126447b86b08143 0x2a60018441089e 0xa7c0a581b10119) (w 0x229c35880ef05f2 0x243c1768721085e 0x110422784871376 0x62c23889810006))) (q (q (w 0x1f4c080897e81db 0x11c44c080ed099a 0x28405487170316 0x21a050c0030e12) (w 0x18942c440a989d6 0xe0438c40ed891e 0x28438884eb08c6 0x21c00184410e16)) (q (w 0x57e46c86c88143 0xad42c4851b0329 0x29520cac58b0b62 0x64405385890a36) (w 0xfec1aa804b0206 0x114422084630b62 0x1f843e984a1091e 0x64604384410b16))))) (q (q (q (q (w 0x24a0e7c5bf039d 0x7b2049c13d0ba6 0x6b4507853703fe 0x24a147c473027b) (w 0x57a049c0d701a2 0x5fc17b83b70932 0x35e42c88c681a3 0xa0406b89b90f5d)) (q (w 0x20c2068c18b01a2 0x7450286b9038e 0x61c17b84990d16 0xc9c192415f82fe) (w 0x1ebc36882bb0567 0x6440af86ef0d12 0x33407280f30222 0x284043818b01a2))) (q (q (w 0xa3c08d40d18152 0x3cc00e806d02bf 0x16e437886af01ca 0xbdc3e984990202) (w 0xd1a147c44909e2 0x1fba0f0c29f03c2 0x1f8c401848f0702 0x78416282f9118e)) (q (w 0x118c4b283fb047a 0x4045368113022e 0x162c3e887d30626 0xa3c4e680870882) (w 0x78605080a901a2 0x22c419388bf102d 0x2840f082a305f6 0x1f4c080815e83c3)))) (q (q (q (w 0x1bbc344806d0892 0xe043dc415f851e 0x1b408d84710f0a 0x312147c1010d02) (w 0xa3c23140c592be 0x57c06284410fa6 0x71403681e2818b 0xa74381868103fe)) (q (w 0x31417d82eb1162 0x33407280f30322 0x2a405080d103c2 0x33406b86b4818b) (w 0x21c1db8191103a 0x34606280a90142 0x30206bc49905ed 0xae423187430016))) (q (q (w 0x1f4c0808103020a 0x35c3a489cd0882 0x205a060c7db0f56 0x81c0e281e30486) (w 0x42c33f89f1053a 0x30407280f30222 0x2a405080d10ea6 0x28c2060c0c50dae)) (q (w 0x3463a483b701ae 0x1f4c080835b05d1 0x30406884f10882 0x30605480a1018a) (w 0x20640bf80d70d65 0x30c37840c58e4a 0x1dac23140c38892 0x314061889f0882))))))) (q (q (q (q (q (q (w 0x30e06080a10152 0x8fa068c53503d5 0x28406287250da6 0x30c06681910e76) (w 0x2742050c0c10152 0xd9452340c188e2 0x125c19187208187 0x2840018979060a)) (q (w 0x59c44040c5810e 0xe0438882b701af 0x44615182c50e32 0xfec52a82d91165) (w 0x5a42db80a7066e 0x12441ed831d0206 0x3bc3f084510d62 0x31438b8111019a))) (q (q (w 0x24d43e984630096 0xc220870d0152 0x1b02062c0870142 0x216a088c7b9102a) (w 0x23a4043415f86aa 0x7161eb839e8323 0x113418580271501 0xc742c880c30126)) (q (w 0x118c0258357114a 0x28fc3e980bf0322 0x28405480870882 0x13ec20e838a804f) (w 0x11cc378811902ce 0x404224802709e2 0xe4406280a90fa6 0x11042c580ec804f)))) (q (q (q (w 0x2c540409386ae 0xd5c474831d0206 0xbd427d40ed8096 0xf6c1c980ed09e2) (w 0x112401387e108a2 0x1f4c080844108c6 0x31404380a10152 0x1f4c0768462804f)) (q (w 0x1f84220845107b6 0xe4c4428087019a 0x118c01380cd08a2 0x9e05084410152) (w 0xe8a076c7590189 0xf7c34441e1930a 0xabc34c428f8ef6 0xa3c1be81e10312))) (q (q (w 0xb6419c825304be 0xfec0b48a551166 0xc742c885b71502 0x40449a88e9114a) (w 0x1104231804b06ae 0xf6c24380870fa6 0x16b42b282c883c3 0x2044126820704ba)) (q (w 0x1b2400e80810576 0x25e41db86b90d5e 0x1144243836103c2 0x3bc07280f30fc2) (w 0x31401380ed019a 0x118c1be87d30202 0x21c05084410152 0x11042318769004f))))) (q (q (q (q (w 0xb144bb40c58152 0x152c459809f042e 0x1a4c18e85b702ca 0xa40128671024e) (w 0xc2c32285f302fa 0x122436a84fb0d66 0x59c42b8979092a 0xae408987330e62)) (q (w 0x1c9c062872b0102 0x40449a80030e12 0x2fc06684630096 0x113424387d308a2) (w 0x64439d8441010e 0x9601380a10152 0x20415780ad0e61 0x118c3b5836106fa))) (q (q (w 0xc38480a10882 0x960548025004e 0x95a013c2130525 0x16ec3a9409f8b82) (w 0x246c19a40a18b82 0x29c1428092815b 0xb40d1409386aa 0xb5c2cf829b0426)) (q (w 0x36c2e5893a805b 0x2fe228844d01a6 0x1ae407181290195 0x66c0a089e50cde) (w 0xaec1558817058e 0x7c19980c58502 0x185410481030ba6 0x24c2fe8195005a)))) (q (q (q (w 0x24ec24b8645077a 0xc4c224844b091e 0x23bc2c58a6d0202 0x2fc1b0823d06fa) (w 0x118c025896507f6 0x2892016c441139a 0x27fc2c980d301b6 0x8f401687e3089e)) (q (w 0x1f4c23189650096 0x11042c587d1139a 0x2a401280870006 0x44c1cf8270805b) (w 0x277403383bb07ae 0xae44e6831d04fa 0x1d2c0e787b881db 0x1d0a093c19b0d82))) (q (q (w 0x8240938381018a 0xc4c19082ab0c26 0x16ac3a140c589e2 0xf5c1bd839f0746) (w 0x1dc06289dd07a6 0x3b4173811300be 0x172c2e988c10bb2 0x12c15c85c90ba2)) (q (w 0x34c06c80db06fa 0x4042288463019a 0xc22084490fa6 0xb40548025010e) (w 0x1b8c1a140c5939a 0x13c44f283a305d2 0x4a6157874281db 0x20740be827d0d3d)))))) (q (q (q (q (q (w 0x172c2e985d50d7e 0x36c02586f10ba2 0x118c06680d301b2 0x11243e9810108a2) (w 0x2a401280870882 0x712062c0c5139a 0x1752033c9dd00ce 0x34c06d804b0ba6)) (q (w 0x27343e9845108c6 0x2a401280870882 0x1d9418e8a8082cb 0x6561ed83550323) (w 0x716220846309e2 0x178409385911281 0x2a093c4f106aa 0xd941c081270206))) (q (q (w 0x2e025810106aa 0xe8c07685bf05d1 0x20409140ed89e2 0x3b40c587430ff6) (w 0x118c1be81c50016 0xc22087d30202 0xb40548025010e 0x2e27880c506c2)) (q (w 0x11042318195010d 0xe4c44280250152 0x48e054844108c6 0x29a093c4fb0f4d) (w 0xe043d384890206 0x118c00580c506aa 0x65605487d30882 0x71653588b30b6d)))) (q (q (q (w 0x19140e282d31445 0x7161ed83550e9e 0x7120e7c5911149 0xcb409341c5870e) (w 0x16c42db8581052a 0x71452a83f307f6 0xd5449a8765039e 0x49e02583db0896)) (q (w 0x1b040e7c17f047d 0x786379874b0f72 0x1e1435c85bd1361 0x5bc34a42178e86) (w 0x14e427d83ab0876 0xdf41b0874905e2 0x38c340425d8102 0x1bc411f803d0d92))) (q (q (w 0xeac20984fb02ce 0x9ec29c81ed13f2 0x204413874f0102 0x1ebc140823e851f) (w 0x209c12e828f0912 0x7841c382170102 0xf6c1aa83610892 0x80c40441e186fa)) (q (w 0x14e404081eb0386 0x1d240a6877b04f6 0x78442f86ef0f5e 0x49c08084870882) (w 0x11043e98463032a 0xb40548025010e 0x2952005c00b018a 0x1922062c1c514ea))))) (q (q (q (q (w 0x24d406241278c12 0x126424483db06aa 0x57424040c58096 0x7c406189dd0b02) (w 0x34c2268363147e 0x113c231804b000a 0x9f413840c38882 0x1ae40c080ed0226)) (q (w 0x12c2e585d10186 0x1f4c08082b908c6 0x273401680a9010e 0x36c06c80d3019a) (w 0x940058441089e 0x172c2e8827c805b 0x2074025869f01db 0x1bc435f846302fa))) (q (q (w 0x33406980d901b6 0x1f4c3f082f70202 0x110401289cd0892 0x2e00580a9005a) (w 0xc7413e85d900cd 0x142e585d10b92 0x48c22880d301b6 0x1c3401280870122)) (q (w 0x1f4c22084630096 0xb605480030016 0x29b405f848f0125 0x19e2208a3f0b16) (w 0x62c033823f0e41 0x94043802d0e16 0x118c02586cf0e1a 0xc00587d30882)))) (q (q (q (w 0x3b41dc402d8152 0x1d7c06680d301b6 0x19e080870d08a2 0x24403383db0321) (w 0x12c3868025010e 0x2a43e9844108c6 0x2c001802d09e2 0x23bc53d872080cf)) (q (w 0xcc33580e30d62 0x1c2c0c580c1022e 0xb4388847100ce 0x11040808025090e) (w 0x2a4001800b0fa6 0x1c442388116805b 0x36435880c30302 0x21c016844f019a))) (q (q (w 0x1104080870d004a 0x2a4001800b0fa6 0xa5410881a2805b 0x1b541428603052e) (w 0x110451f8365014e 0x1c2a033c44b0912 0x1c8403380c5039e 0x1c34043849702ca)) (q (w 0x2a43e984630d9e 0xb438b885f0d62 0xc00580250882 0x13d400286f680cf) (w 0x19c226844f09f2 0x94043802d0e2e 0x1104231804b0e1a 0x2a4001800b0fa6)))))))) (q (q (q (q (q (q (q (w 0x2e1eb83988007 0x14fc2a184eb0b61 0xe00187c30006 0x6e2012c185013d) (w 0x5fc06e81c104ce 0x10bc1b783a8805b 0x8f410a800680cf 0x21e24c89a6800f)) (q (w 0x1442048c497080d 0x27c2049c54f0a6a 0x7a40f68241040e 0x27e0d680810a6e) (w 0x1a02053c06d0d05 0x24a054c07700da 0x12f403440bf835a 0xc6c05640698962))) (q (q (w 0x30e1be8462815b 0xeb41d88405071d 0x37647487c6818b 0x14dc0d783750a25) (w 0x48e47487c881db 0x213a0aec40f0751 0x296c2a64165858a 0xabc0ad8046830b)) (q (w 0x1e0427a4191886e 0x71647786c6832b 0x19ba0e7c4330a0d 0x28d20f0c1070212) (w 0x1eda0f8c389070e 0x9063c182118f9a 0x16b212ec5bd0ea1 0x5c451182c512b2)))) (q (q (q (w 0x99e3d6854f09ae 0x1b2a138c4870fc1 0x664049427d81b2 0xa0626c87cc8127) (w 0x1452147c1cd0db5 0x44a09fc50f027e 0x8fa14ec117074a 0xa7e3d6818b0dfe)) (q (w 0x190a15ac06f0ed9 0x11042278195000a 0x207c0ff81ea832b 0x267c42f87a6856f) (w 0xbbc18082390d82 0x1bcc294854f119a 0xb1e00184410efa 0xb263718081103d))) (q (q (w 0xb1c39982fb1199 0xf9c204843e858f 0x15ec2b9818b030e 0x9ec2a7880906a2) (w 0xba61c886e10a52 0xadc1a7810d0555 0x153c2b9824b049e 0xbbc379827b0406)) (q (w 0xb1c1c886e105d2 0x16f43db80030a52 0x93e0668878821b 0xa7a163c5bd1199) (w 0xc04363844110be 0xa7e16382fb0e72 0x92e15b824b0ae5 0x20410182b78a9e))))) (q (q (q (q (w 0x1ac4357821703fe 0x85e18082ef0b32 0xba63888a3b0e2d 0x1dea15bc081056d) (w 0x224417482b7023e 0x80c00185290472 0xb24367411f85de 0xb1c10b811f056f)) (q (w 0xa7c001852d0a52 0x7fc125411f821a 0x1c243f280810406 0x166408f872b0da6) (w 0x14a416382fb05de 0x43414f80030a5a 0x14ac001411f8b7a 0x43408f829f042f))) (q (q (w 0x47e21b863a821b 0x1d2a125c52d0e95 0x70c068429f8a56 0x15c2068c16304d2) (w 0x1d0c09484370ac6 0x4a442f87488253 0x153c06886b50402 0x1c9429486d70882)) (q (w 0x92c3858081119a 0x4343a187510006 0x4343a88003053e 0x92c184870a8253) (w 0x1d4400185290a9e 0x27a094c129021a 0xa04fc70b0dae 0x58e08687510496)))) (q (q (q (w 0x13d2100c4410899 0x16b4243844d05e2 0x135c0868441108a 0x16640948937029a) (w 0x4340b1870b0a9e 0x34444886b48497 0x1b5c3a180810496 0x1c2c094814d0e4a)) (q (w 0xc14f810d02c6 0x1d0a094c10d0ea2 0x4340b18129013e 0x4343a88003053e) (w 0x43603c82b4813f 0x2334094c2c51445 0x14420b1c09f0f92 0x47c10cc82d0432))) (q (q (w 0x1e0c299854f0f5a 0x121c423416382c6 0x153c2d685bb0f5a 0x27c3e484d70252) (w 0x58e0b185bb0f5a 0x92e142828314bd 0xc5c45942698b0a 0xa0214fc5b50b62)) (q (w 0x58c3db87ad0882 0x1f2426b821082c7 0x16ec25f87dc8423 0x1f7215ac1630503) (w 0x1b1c06c85bb04e2 0x58e0b182b50e72 0xa4a138c31d0b6d 0xec48542b5833e)))))) (q (q (q (q (q (w 0x4ce2dd81328593 0x22d208fc5bb023d 0x11c40c842e9939a 0xbae1ab8a548323) (w 0x2720f8c35703e1 0x1dbc434409d8706 0xbc61718a4485db 0x213204ec3570139)) (q (w 0x30c15742f5836e 0x99c3e440c38882 0x30c1204267813e 0x1f240b184eb0882) (w 0x121c2d640c384ce 0x91410388cc82c7 0x47c2a785330ae2 0x16ec06186ff086e))) (q (q (w 0x7bc473424184ce 0x145c21485610aee 0x12f4258837b0df6 0x233410382f30fba) (w 0x9042a788e30e82 0x30c37f84490b76 0xd8453e40c384ce 0x1ae406c872a83df)) (q (w 0x1ccc06c86c08483 0x11040b1844e84cf 0x1c5c29687a682c7 0x1c8c29687ba85ef) (w 0x125424482ea860b 0x1104232804b032a 0x211428c8270832b 0xa184c44109ae)))) (q (q (q (w 0x1cca185c0c3060a 0xc1fd8519032a 0x884154419586ae 0x143c288882d06c2) (w 0x110400185290a9e 0x153c294850e8647 0x14b435843258006 0xaa406683070222)) (q (w 0x166419283611042 0xc2c00182f712f2 0xc8c0618441013e 0x47c12984c68223) (w 0xc2c46682c50dc2 0xc04f81110b76 0x3442d641118186 0x1e1c27c8081090e))) (q (q (w 0x21ac365852b02e2 0x30c001809f0f76 0x34608880930a9e 0x342154c4871139) (w 0x34639e87b11122 0x22142db83970329 0x135c422876f063a 0x65604f80030882)) (q (w 0xd8414d819d0561 0x11040b18451058a 0x118a0b1c54f0222 0x13ac2db82b18a32) (w 0x11040ca87a7063a 0x27e068809f0006 0xae2068c28104cd 0x200c07680811116))))) (q (q (q (q (w 0x34429582810482 0x13c4049854f0a52 0xc0b180d9019a 0x34604f81110186) (w 0x2614034840d055d 0x14ac39584370ae2 0x27c2dd80d10e66 0x30c00185290a9e)) (q (w 0x2fc08840698222 0x604009406980d2 0x27e1c782b913ca 0x2112061c03d08b9) (w 0x2d427d40d1888a 0x3b62dd87b081b3 0x52a088c1a10f79 0x50207cc08901f2))) (q (q (w 0x164424041638486 0x18520cac4e1088a 0xa52120c2cd05be 0x6c1ae42438506) (w 0xde41bb83d1002e 0xd5c1ac846284cf 0x1dc41fd89428503 0x2532166c4690be2)) (q (w 0xb7e19e8337062e 0x37a183c86b09f5 0x37e4e685c70bca 0x4162e581050ee1) (w 0x24c2185c0290525 0xc5e4e284fb120e 0xc8e07380f50d11 0x6c1e8835d13b1)))) (q (q (q (w 0x193421980170022 0x11b425c850703ee 0x185c4a541f78b76 0xd441238202864b) (w 0x12cc22a4247869e 0xcce0408830865b 0x7da19cc58308c5 0xe041e243438316)) (q (w 0x1094216877b0d3e 0x28cc2b085770826 0xbdc3ee84b30982 0xbbc10182390f4e) (w 0x23342a787170dde 0x12e43ee42398f5a 0xd56237836a85df 0x80a1abc18b047d))) (q (q (w 0x62c0c8435984da 0xd8e0c3823e8323 0x1c443e6857f1149 0x106424e84fc86cb) (w 0xdbe12a833a86d7 0x11142c887cd05d9 0xdbe18d836e86ef 0xde63ee8487135d)) (q (w 0x1f74262816b0d95 0x2354101437986f2 0x5ac357438b82ce 0x153c46684c50716) (w 0xe2c0b586b48717 0x13e427a8413098a 0xde426b87dd090e 0xde415487dc86f3))))))) (q (q (q (q (q (q (w 0x284211cc2390553 0x131435f874902d2 0xaa43d882390fba 0x2540184239919a) (w 0x9ac0c3834e8063 0xbfc18088fd0566 0x11bc22a40958406 0xddc21042a986e2)) (q (w 0x29ac05a86550c8a 0x98419b84fb138a 0xdde26b833d04b6 0x271448380b50c89) (w 0xcdc12d8a6b09f6 0x116a05ac4d7067a 0x5a43ad437981ee 0x1dc408181048717))) (q (q (w 0x41650f84ac8207 0xe4e09d81390535 0xb641b7890712a1 0x5dc26b80b501b2) (w 0xb6626b80d8816b 0x13c411c85bd0e15 0x13c42de8238874b 0x172c185828e8753)) (q (w 0x1242c384470482 0x21343e688c50376 0x1d0c3fa888c8093 0x1a4392874b0092) (w 0x135c2de874d0e7e 0x13c411c8599126e 0xc4c08082aa8093 0xe040db87d708d2)))) (q (q (q (w 0x135c120c84d0f9a 0x1d2c1d5c9370617 0x1914024899d0e86 0x1cfc1d289070c92) (w 0x121c06c85bd0e9a 0x166449b84d709f2 0x20e2024c4f10472 0x11141ad87430fea)) (q (w 0x12435a8a2101e2 0x16f43a6873f00d2 0x135c27d84f901b2 0x13c411c8599126e) (w 0x16c411e855c8093 0xbaa1dbc57f0fae 0x12e23184650096 0x2712175c0f108b9))) (q (q (w 0x1d2a024c04909b2 0x1241dcc52d0b7a 0x1262788239074a 0xdfc322867b076d) (w 0x1c9407b83ab0dd2 0x4ec09c849d052a 0x1d344e684f5090e 0x4ee2228587126e)) (q (w 0x191433d83ab076d 0x111409d8419082a 0xd6c49b874d139a 0xe0423082cc8277) (w 0x8f41cf86e900c6 0xd843eb857f0b62 0x55446242cd88b6 0x1064322867b076e))))) (q (q (q (q (w 0x116c1b08a37059a 0xd6c4e684450fae 0x4ec35a84c501e2 0x13c411c8599126e) (w 0xea43a683a50092 0xe4c44c413b89b2 0x3dc07887250d6a 0xdc44fb8839033a)) (q (w 0x135c2de87430fea 0x8e40348599126e 0x12609d804909e2 0xdc423784c505d5) (w 0x1c2a09dc7870d96 0x8e402483a90772 0x6ec2af404989e2 0xe0442685830a42))) (q (q (w 0x290c2db42cd8f9a 0x1c8c1b2831d079e 0x2d416687ba86b7 0x183c322867b06b6) (w 0x2274442848d082a 0xb361b589cd09b2 0xe042c181a508d1 0xb3402441a58f9a)) (q (w 0x133c24684f8859b 0x271405a878686b7 0xb3438884d90efe 0xaa205ac049139a) (w 0xd9627c82cd890e 0x2d605a839389b2 0x11e43e688a50f75 0x166420a8a21088a)))) (q (q (q (w 0x271405a89cd00d2 0x13ec02484f90c1e 0x7541458588874b 0x1df4195851f0a36) (w 0x2a24231872b06ee 0x111423c8823131e 0x4ec35c82d91442 0x271430783a50e22)) (q (w 0x1a42cc84f909f6 0x136402480b5139a 0xdc452440b58726 0x1240b880b48517) (w 0x2d41c886e0816b 0xcac1b287108657 0xcae02486b102ee 0xd9605a83650dc1))) (q (q (w 0x14b41b281770d81 0x12605a80490656 0x1314078828b0dc1 0x12626c80b50092) (w 0x59c04a89bf11f9 0x181c32d86ac812b 0x2d63e681a5088a 0x289a120c2410e95)) (q (w 0xc744258823123a 0x19fa195c76f1182 0x280c4e880c701ea 0xd963a187f50102) (w 0x64e34c81930d71 0x25aa1bbc5bd1379 0x35419b829b0462 0x1ccc08182d50eb6)))))) (q (q (q (q (q (w 0x183430e81a50e96 0xddc30783bd0c92 0x104c20a841d091a 0x72c27d84f9138a) (w 0x2fc2a78535139a 0x2562de80948727 0xe4e024816b0725 0x15d2120c2410ea9)) (q (w 0xbb42ab82d310c2 0x11e412087bb131e 0xddc399860f020a 0x27142098415016a) (w 0x1a42cc84fb09f2 0x153c29a89cd0396 0x20cc04a40b5817e 0x24c12085bd04f6))) (q (q (w 0x5c40248393016a 0x2561c98049016a 0x1d0c3fa837113ad 0x2d629a854f06ee) (w 0x2fe04085370761 0x104c082c37108de 0x121c26284f50d72 0xcb421383488483)) (q (w 0xdc423781050862 0x2d2176c6b90d16 0xaea05ac41300d2 0x201433782d514d2) (w 0x1e1a1a4c0f501ce 0x13ec20981050eca 0x1a41a487590e56 0x13ec2098105016a)))) (q (q (q (w 0xcaa1a4c049012a 0x13ec4e6813b01b2 0x2d41a480d9938a 0x2d604a804909f6) (w 0x52c34c808903c1 0x3c4180828b0326 0x5ac120816f05da 0x5c40b3806906ca)) (q (w 0x2560248095016a 0x2d639588050eb1 0x4ee310823b12dd 0xe741cc802306d1) (w 0x25626c80948047 0x68a0c9c0f10515 0x117c29040298052 0xd5400b41a38b06))) (q (q (w 0xcb41d68405071e 0xdc42378081020a 0x1f74260843e820b 0xddc1b185730812) (w 0x24c2a7827b0b7a 0x1d2c29587428483 0x13c408282410517 0xbb604a85290092)) (q (w 0xc0622282b1131d 0xcae3dd852b0f0d 0x28a2196c7650e65 0xcf448e89350602) (w 0x14ac05a877f05aa 0x27340bb82d9065a 0x288205ac32b09ae 0x13ec4e2839701a2))))) (q (q (q (q (w 0x5c426b82d909f2 0x1a42cc852b0f66 0x3464e682ed012a 0x2d4068817101b1) (w 0xbb419584d700d2 0x1caa05ac0950092 0x2d2068c7330a56 0x12404a8529020a)) (q (w 0x9cc0e181e4816b 0x6b44f882f3040e 0x14a40248093016a 0x11bc1754049812a) (w 0x13ac2bf87cc8127 0x2d63bd8095914a 0x12411c814d01da 0x81e299850e81b3))) (q (q (w 0x1e9c2a780d906e2 0x12e44c240d98092 0x231206cc0d90473 0xcf419a815502b2) (w 0x9ce16a8a0c82b3 0xcc08d80e7014d 0x3b417787b0814f 0x14dc08240ed8092)) (q (w 0x90629a8240820b 0x902175c57d0dc9 0x3640248749020a 0x9040a682ee8483) (w 0x41405a414d8092 0x53407680d90092 0x8e43d340b58472 0xcd2024c0b50092)))) (q (q (q (w 0x1ffc08e40b58636 0x3b60bc88a081b3 0x1ebc3ca86470f09 0x25b41fa8338820b) (w 0x1d140248746829b 0x1cb4034872e82f3 0x12403486788473 0x1bac03486e68483)) (q (w 0x253c03489ee85db 0xd0c176835685df 0xdc429b851285db 0x238c376866e8603) (w 0xc6e29489e1035a 0xcb612d82db0679 0xce6349807f0e55 0x256a15ac2e10569))) (q (q (w 0xb04187434382ea 0xd5600187468693 0xaaa1abc2d51445 0x13843e642f585ea) (w 0x1243c54365888a 0xb342d0437780d2 0x1cbc0248238859b 0x1b4c3ff82a68473)) (q (w 0x66416282d705ba 0x111423b8462854f 0x2e1ed800a8727 0x1adc14a85810599) (w 0x3c00c80cd01ee 0xa9c2378839002a 0x1c0c29480030cf2 0x3c00c867f0482))))))))) (q (q (q (q (q (q (q (q (w 0x66442142cd802a 0x14b415b4397859a 0xe5c3738003056f 0xb3616683910de6) (w 0x15241cbc1990a21 0xc153858b0b3e 0x5412087030a56 0x14921d2c00f0032)) (q (w 0x2c4b686e50276 0x16941cc857d0b1a 0x14542a483610b3e 0x1b740cc83a5072e) (w 0xc15383810df2 0x5412087030a56 0x157a09dc00f0032 0x8ec1ff86450cf6))) (q (q (w 0x2c372852508c6 0x15f42bf858b0b1a 0x1be436e859f0b4a 0x904381852b0702) (w 0x8ee0078019002a 0x14d433581d102b1 0x145c1b0839b0276 0x664153823b0a92)) (q (w 0x1bcc29583810006 0x19bc33f82410e06 0x5400786ff059a 0x13cc49041598032) (w 0x168423180650726 0x14d42be85830cd6 0xf640a681590a4a 0x145c1b083990736)))) (q (q (q (w 0x1b740cc823b0a92 0xc15383810df2 0x4ec12087030a56 0x1bfc37982cd0cde) (w 0x5400780190cfe 0x5400c800f0d0a 0x6642a785168277 0x74616b871c82b3)) (q (w 0x18ba11dc52b0739 0x14ac15b42a78332 0x19e215bc0030a52 0x1db437582b7054e) (w 0xade00a8019001e 0x29c415581011155 0x90438182b70cde 0x6438386eb0eda))) (q (q (w 0x3e0cd8015001e 0x276a00ac4bb08b9 0x299423142418332 0x11b400a42b7888a) (w 0xb3607a8458802b 0xe5e07280f30d09 0xe9608381090d09 0x1a121d4c0ef13cd)) (q (w 0x1a121d5c07300d6 0xa621dbc06d00ee 0x5b419e42998b9a 0x10d448643b984c2) (w 0xe0417443bb8856 0x6f429281d90712 0x1dcc3e18723060a 0x24a407f42e98f76))))) (q (q (q (q (w 0xc0451787870656 0x72e3dd81cb0ee6 0x14941c08a190f0d 0x1c8c3dd8305037a) (w 0x16842be87730f86 0x72a0dec5a50426 0x16842bf857d0b02 0x16942a48213033a)) (q (w 0x33406a80cf037a 0x1e5c1488289147a 0x127c171891905e2 0x35624b87ca819f) (w 0x6f620c849b09f9 0x6e2061c03f0185 0x14243c341cb84d6 0x30c24382908603))) (q (q (w 0xa6a1c4c46d033a 0xf1616b829110fe 0xf2e26184b50021 0xcf20e7c4b7039d) (w 0x45a1e7c215041e 0x21ac27c40a7814e 0xd244fd43d18f62 0x1dd41c384628693)) (q (w 0xf842498615101a 0x167c2d087bb041e 0x1dcc3e185810b0e 0x20bc1a4868287ab) (w 0x1cf40d381ab14a6 0xaec49f83d51386 0xc4c0978329033a 0xb7419e83370462)))) (q (q (q (w 0x1e943cb80490f96 0x127c4f641a78f92 0x33414d880a8577 0x1bc3414349833a) (w 0x1424325864707ab 0x13541ec892287af 0x16342d28a3909fa 0x127c19e85a104c2)) (q (w 0x1f0c1c883d70f62 0x1f2c16e87230ee6 0xfd440643d78092 0xdac1ad8a39124e) (w 0x118a1adc49f09fa 0xf6421183f307ea 0x6c402f897a87b7 0xf4c1ee839f0366))) (q (q (w 0x253432a83db030a 0xc0c49385a50e7a 0x14c40ce87c30522 0x1aac12d825504a6) (w 0xb220d8c72304c2 0x2741cd42238446 0x88c05d805f03ae 0x129c249845d06c2)) (q (w 0x62421e81b1090e 0xd241ad87b108da 0x98412a825b0d56 0x1e1c298833d04a6) (w 0xb740d3872307ae 0x6743b987c3025e 0x1e5c3d280490f96 0x12ec1e841a78f92)))))) (q (q (q (q (q (w 0x237419b41b1890e 0x52c0a482c50192 0x1a0c0be80f10362 0x75c0db803500d6) (w 0x67403f87870a62 0x32603e872300be 0x43c07481450195 0x170c057857a81d3)) (q (w 0x258c28584bb0a1a 0x3240a980e908ae 0x1a0c29881db04a6 0x1fc03587230f0e) (w 0x124194819d00fa 0xd402f80f10f4a 0x1e1c28483d4815f 0x1c8c13081db0a62))) (q (q (w 0xf1439e40c980be 0x107418340e981d6 0x3a423687b101d7 0x20403687870d06) (w 0xd405786ab0192 0x1e9402487cb033a 0x3a64178114815f 0x3ac3d8846d0302)) (q (w 0x3ae057830101e2 0x88e07881811435 0x88c3d8886b1409 0x1a0c0d881930f0e) (w 0x114c14d40eb81d6 0xa0c142825f04b2 0x1cf416b89c3067a 0x1f0c075801f0356)))) (q (q (q (w 0x1e9402487cb033a 0x69c36587c90f2e 0x64e417811281d7 0x1aac0be81ab835e) (w 0x1b2c05780f101d6 0x3ae3cb87c9034e 0x3a6078846d01d1 0x179a0c9c0f10325)) (q (w 0x271434682db0916 0xee449f889d110a 0x5f43d8886b0d56 0x1e943b987c30302) (w 0x2274243845a8363 0x12ec061403f807e 0x64c01f87b108da 0x2bc07587230362))) (q (q (w 0x1f2c0d386cb01e2 0x1f243cb87a50092 0x884438830c807f 0xca40a4814b0582) (w 0xe601c80f102ce 0x12ec057c1710f61 0x2ba01cc0490072 0x1e9401c816701d2)) (q (w 0xf741f2802e81d3 0x17ac32285d101c2 0x25342c6813507e2 0x16942d08303121a) (w 0x130c25a89270522 0x4bc3b987c3090e 0x1243e581db0662 0x6743e487970f4a))))) (q (q (q (q (w 0x11b4057402f807e 0x14c405e802f08ae 0x1fc03587870d06 0x3a402f80c90d56) (w 0x1e940ce80f10072 0x1c8c01f87c90f2e 0xe60b486ca805f 0x6aa017c03f005e)) (q (w 0xe601c80f102ce 0xe403e816d0d55 0xbe3cb803f005e 0x29a01cc03d026d) (w 0x11b40c58039105e 0xe601787550f2e 0x1f44358a050d55 0x280c3c3811d007f))) (q (q (w 0x6aa053c17f01e2 0x29c0bf80f1021e 0x220c39e80cf0d96 0x1ec43d280490f96) (w 0xfc08940a78eaa 0x5fc5018787014e 0x1cf406786cb01e2 0x1f2c01c87b11106)) (q (w 0x1f243cb87a50092 0x247a01cc02f0eaa 0xa4427c82cf02de 0x76c0eb8487045e) (w 0x82411083050296 0x33c0a981b50d96 0x1c8c0ce87c30512 0x1b2a01fc0490f96)))) (q (q (q (w 0xfc39e88f70802 0x17c02487cb0eaa 0x29e03180de807f 0xbc435803f0225) (w 0x1e943e487970072 0x2be0ba82ba807f 0x44a01fc03f0f61 0x1b2a01fc03f006a)) (q (w 0x1f2c40580f1019e 0x1f243cb87a50092 0xe0c22380de817b 0x11a42328787052e) (w 0x474435846f0fbe 0x33c417801f006a 0x1f2c08080bd033a 0x1f243cb87a50092))) (q (q (w 0x1cf4438882e8193 0x1ec405e803f0192 0x1b2c435895a807f 0x1ec401f816702fe) (w 0x1e5c3d280490f96 0xfe01787550f92 0x24341dd826b0061 0x142425b84af0106)) (q (w 0xbe401a86830fda 0x1f544ca8221032e 0x1c1c39e880b14a6 0x62c3cb846d0072) (w 0xc60178755007e 0x11b401ac82f022d 0xb8c1c440398316 0xe406184bb0d96))))))) (q (q (q (q (q (q (w 0x11b43d280490f96 0x1b2c17183488073 0xfc018803901e2 0x1243e5802f0eaa) (w 0xbe3cb87c90f4a 0x1eec18283810495 0x6842c280c10f0e 0x1f0c14d8295039a)) (q (w 0xb8c0c587230ee6 0x39c07886830d96 0x1243e580cd1016 0x11b40c580350f2e) (w 0x5cc19e40318f2e 0x11b408b403585ba 0xee201cc82f0f2e 0x1b2c355803f85ba))) (q (q (w 0x1f2c39181810312 0xd43e540bd8092 0x30e39182610092 0xc43aa80bd0071) (w 0x95417440398f2e 0x6842c28283050a 0xa5402080c3051e 0xb5c34186cb0536)) (q (w 0x202c07380f1031e 0xc43aa8039019a 0x1dcc3e180490f96 0xc63d287230f2e) (w 0x5201cc3730599 0x12ec22b401581e2 0x2f60b689b48083 0x224a04bc251012d)))) (q (q (q (w 0x30e03c842702ba 0x1dac34980650475 0x104c21b843d0e56 0x8642bd40c98e66) (w 0x121c2368506819f 0x324067854910ba 0x14b4001872d0316 0x8e439d87330e12)) (q (w 0x21541a640c98e72 0x15242ab88f50626 0x1cec2c5857b0af2 0x32413d87390472) (w 0x3d402c86b6819f 0x1f5423680c703d6 0x8ec001805f0e5a 0x10dc39580d10ed6))) (q (q (w 0x1ce439980cf0826 0x17040c580c904f6 0x3260ab87d080b3 0x33e0e081cb0465) (w 0x37e13682031199 0x8a04bc411012d 0x137c13840e18c66 0x37e2de80de81d3)) (q (w 0xe62075c02b02bd 0x136c20a85b107f6 0x16740038964826b 0x162c3e887e3055a) (w 0x1cb43ff8a02800f 0xaac45e873c826f 0x9fc2e085a68293 0xde07a803682a7))))) (q (q (q (q (w 0xd1a0aec4d31019 0x105426e415f8372 0xec1f6837a831f 0x5361f9814c8077) (w 0x64e08481070cf1 0x58e15f821b02c5 0x4e02d80130571 0x16e18c83150b9d)) (q (w 0x69e275816b10f9 0x65e159819710dd 0x143a0d5c16d0d3d 0xc39741b184ce) (w 0x1a43d041b58e5a 0x123c1b341c18f26 0x11dc3f741cb8886 0x16d42d9823507fe))) (q (q (w 0xf842cc8913066a 0xb5c3f1858b12e2 0x39c07a83c68413 0x8c41ec880c8433) (w 0x249c19e83370b4a 0x14cc288421b9342 0x271a110c1990a9e 0x271427c84fb0916)) (q (w 0xcd4107859e8447 0xf643f3423385b6 0x259211dc00b10ba 0x205a125c7d1047a) (w 0x17040c84251864e 0x65e19381968323 0xc920cdc19b048d 0xa0408142478a7e)))) (q (q (q (w 0x86e48a821a8207 0x1ee212cc31b0e55 0xd7a12fc7850a56 0x238c4f081ad0dda) (w 0x20409e4267855e 0x7d44338290827b 0x7d616b83610896 0x4962e0818b0249)) (q (w 0x1134227891501d5 0x13ac307804a81d7 0x25f44b4895284db 0x11041da848f0f22) (w 0x49424187f684e3 0xa3e2e082818316 0xa46536873701d5 0xa5e3a5852d0e15))) (q (q (w 0x99c1578729013d 0x11c43258721017e 0x14a438187b90a5a 0x4c1c7409f886e) (w 0x14a42248267055e 0x2792009c0030792 0x4c0c083750e52 0xa5a009c047001e)) (q (w 0x1294358802511d2 0x162c536873701d6 0x14b40078013060a 0x27c22084750722) (w 0x112400180690792 0x29b439b826c8027 0x27c00987bb0b16 0x110403480030892)))))) (q (q (q (q (q (w 0x4e23a83c90722 0x6b43ac824f0a25 0xb142a482fc813f 0x27e4f8809f017f) (w 0x13ac127c2b112c9 0xe8c0c086c884db 0x1cec3a9888b0eca 0x192c13381910102)) (q (w 0x1f2c381839108e2 0x1ee429687210a52 0x7ba133c0690006 0x121c231844d06fa) (w 0x62c09287f7099a 0xc120f7c4410b82 0x118c127837d055e 0xab600182670882))) (q (q (w 0x14040c084eb0d95 0x99c21b8487094a 0x9d2158c4cd08e2 0x3ac1ee85a505ba) (w 0x7d44f9838f07e2 0x272c14b837d00de 0xd84015804714fa 0xab4158844f089a)) (q (w 0x14a4220827103de 0xc23882670722 0x40406682b88057 0xdf41b089f31042) (w 0xa42023c2af008e 0xc15883050b16 0xe4413880470882 0xfc4025404784ce)))) (q (q (q (w 0xdb422680430942 0x118c1be8a7d06c2 0xe442208271008e 0xac3d982670026) (w 0x1ae429586c08027 0x1e1429887208057 0x94474874a8087 0x34417886c10de6)) (q (w 0x110429486e1013e 0x4c195806904be 0x1df2023c0030a56 0xcac12f804704da) (w 0xc03484410026 0x1e1c38e877a808f 0x3ae24b85a0813f 0x7be2c684770b41))) (q (q (w 0x1d443a280470e8d 0x8f41fb824684cf 0x1f444b284f51166 0x9be21e826e84eb) (w 0xa4603480490f19 0x259214bc3f90de9 0x16a2156c3f707ea 0x3dc50042af85ae)) (q (w 0x12438942b180fe 0x8f429342b98e42 0x11c3d14237846e 0x272a15dc46d0f2a) (w 0x12bc201415b82b6 0x283c0ff81e48593 0x11c3e341ff835a 0xb3418487ae859b))))) (q (q (q (q (w 0xba63e587b90006 0x1c0c01686630d91 0x1c8429687b8805b 0xba43a9802d0603) (w 0x1f1c3e584d70006 0xa016c2cd0f5e 0x198a174c7c70602 0x1ebc3e5830189ae)) (q (w 0x1a02183c6c9059a 0x1bc407180a9139e 0x5fc3e981010a76 0x170c174827b060e) (w 0x11243e584d7005a 0xc29482cd0f5e 0x2a615d82c2805b 0x20a071c0530555))) (q (q (w 0xcfc07186810a12 0xb43ca82a301fa 0x20e08b81870232 0x65c26b82f50f71) (w 0x10c3c287030f96 0xb43ca808308de 0x1f1c3ac80a90f5e 0xb407e87948087)) (q (w 0x2aa021c0430156 0x3dc08b811d006e 0x2f2041c7af08da 0x6243a986a9063a) (w 0x1c843e580830316 0x20e07b87590f5e 0x20c3a9812914a5 0x3dc3d180430f96)))) (q (q (q (w 0x1e5401687a28087 0x2482021c0430107 0x472054c48f0942 0x4c400340bd81e2) (w 0x122c0ca84f90fc6 0x135c125400789ae 0x8e40a4873a81c7 0x61c41e40fd8202)) (q (w 0x125c049872c8253 0x126c3224131890e 0x65624b82008293 0x1cba0cbc41509f5) (w 0x1ce411c873b11d2 0xaee0a683bc8403 0x149a10dc21b09f9 0x8dc19d822f046a))) (q (q (w 0x806100873c846f 0x1ccc29683710369 0xf642ce41b58e72 0x362161c49b09ea) (w 0x5bc0b587eb0672 0x36626c84f902ce 0x36424f81310d65 0x8e439d8391036a)) (q (w 0x1ce4399852d0006 0x1cac4cd873c8263 0x1cec3998131036b 0x1cca098c7390472) (w 0x1ce411c873b036a 0x9c43668922836b 0x21f427a87cf02de 0x1cd439684970882)))))))) (q (q (q (q (q (q (w 0x8e439d84d90e4e 0x5fc09b42718e72 0x112406c849f0d66 0x1c240da839104e2) (w 0x80439287330262 0x1cbc39c82390e76 0x1c940c880d081b3 0x1ccc29687090402)) (q (w 0x275407e40d18e72 0x13ac3e688c50b06 0x164299872b0ed6 0x80439287330e7a) (w 0x36439880d10e72 0x137c50240598e5e 0x36624d899881a3 0x198a07ec22907dd))) (q (q (w 0x198c35e413190d6 0xfa404741378f32 0x7f413588ff0172 0x6d606f8a628323) (w 0x1e641a8886b0241 0x16f417d80df036a 0x16f440484870dd6 0x834124412185f6)) (q (w 0x208c46089c509f6 0xcec44080e9123a 0x162074c31d02e2 0x10a44a741b585f6) (w 0x73c2818505095e 0x1aec24b892c83fb 0x127c24c87948403 0x1243bc42018402)))) (q (q (q (w 0x43c01b420d8f06 0x135c39b804a8453 0xbec06f83508097 0xbe4100840681bf) (w 0x8e616789168403 0x7fa124c3dd12cd 0xb8c17e404d809a 0x1e41c7806683ff)) (q (w 0x19e1df800d08e2 0x62c282840b1359 0x10dc2e0828f0022 0x1e94023879684d7) (w 0x19c238826a84e3 0x1b9c00986ea80cf 0xa0426587f68027 0x1704176818b004a))) (q (q (w 0x1af402386ba84d7 0x4e009826a8503 0xaaa092c4ef0249 0xe52028c05300a2) (w 0x14e13d853900aa 0xc4c2d082c50695 0x45a02ac58b0fa2 0x1c0c05580c10432)) (q (w 0x141424384cd00aa 0xbb4018818b0012 0x11ac22484370b82 0x10dc2e0812500a6) (w 0x4c164801308d6 0x11c3c6400980ce 0xefc09240138f36 0x1e1a004c0090786))))) (q (q (q (q (w 0xbb43c2831311a2 0x15bc2b4882c8063 0x13c422487f10a0e 0x9dc41586e303a6) (w 0x162c41f85c1069e 0x7e416280310f0e 0x1b8c2e087790316 0xc617680090f0a)) (q (w 0xc43bb80470ef1 0x217c12c40318012 0x1de400184410dc2 0x53c0e540538d72) (w 0x164c27c82c304ea 0x8542c584df0fa2 0x27c02ac49710ba 0x1e1c11f87850eae))) (q (q (w 0x1b8c3bd805302fe 0x26343c240538062 0x1e1c0bf86b9041a 0x2002033c7770ef6) (w 0x294c3c386b9058a 0x1ddc3bd805901f6 0x27e371823f0f0a 0x2ae3c288890f0d)) (q (w 0x11a4232844703e1 0x78400f877910d6 0x21b200fc77f0202 0x6dc0ec81d70416) (w 0x7c08982ab00be 0x1d5c3f1849b0916 0x293c17e87110efe 0x1e1c3be86e10b16)))) (q (q (q (w 0x14c033823f0f0a 0x3c4018877b0dc6 0x2ac35c82570682 0x8fc04f8777058a) (w 0x1dec371805300ce 0x159c41640ab8062 0xa241a382770ada 0x19c04f80ab03f2)) (q (w 0x27d402980310dc6 0x8fc3c2877b0f0e 0xc402980670dc6 0x7c12881b8813f) (w 0x126c24f848b0d72 0xb143c386e30fc6 0x1e1413d877d068e 0x16d200fc6e3047e))) (q (q (w 0x162c00f831309be 0x8fc3c2809f0f0e 0x1dec371805300ce 0x3ec02c401f8062) (w 0x19e109829a80a7 0x27c204fc2e105fa 0xb0c13a404d809a 0x1f8c17282d1000e)) (q (w 0x45a003c49f0b16 0x2ae0b388fd01de 0x45c0bf899d0d75 0x121c24b849f0ffe) (w 0x21ac09480ab09f2 0x23dc35d40ab80b2 0x30602c8497093e 0x59c50388f711f9)))))) (q (q (q (q (w 0x1f440b287e281f7 0x3bc47e827f024b 0x30427c816701f6 0x16443580ab08de) (w 0x269a055c031003e 0xe940c9801d092e 0x1aea060c1070212 0x267207dc497093e)) (q (w 0x4a62038201090e 0xa8c09488e30d09 0x41c08481670216 0xbe420086bc8217) (w 0xac447180c082cb 0xbe40b2812911fa 0x21d4060412990d6 0x42c09488f714a6))) (q (q (w 0x16400f80430156 0x1e2c3f889728157 0x1bbc09e82f70006 0x7c01880ab0f32) (w 0x269c3d240ab80b2 0xbe43e586cb093e 0xbc15040c18f62 0x1c1c02683048217)) (q (w 0xc3d241298a52 0xc4060810b0252 0xb1a055c0590156 0x2ae02c80ab05f6) (w 0x1e62060c2910f35 0x153c416410b86ee 0x2ac144801f0a66 0xcca094c2c705fe)))) (q (q (q (w 0xb1c10181290386 0x7e00f8221003e 0x4a61b7828d05bd 0x25c209ec1f510e5) (w 0xb5c14981658b02 0x7c616d861683a7 0x1af20b2c1650529 0x88a0fac6bb00d2)) (q (w 0x24fc19e825b04aa 0x56a100c4d902e2 0x240c016415b886e 0x4f4443420d80d2) (w 0x1af209ec49705ae 0x23a109c74705ba 0x86605c80b3043a 0x8763a280690e8d))) (q (w 0x9e17080270b3d 0x88603488a70059 0x162062c3730189 0x136438b425185f2) (w 0x96e0788a1884b3 0x3c404988fb0539 0x49c17f1496 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,15089819494550180372486),(3,21104029996758604189156938837618229277),(4,123708548587641),(5,468425493705203782),(7,1335399),(8,119860593524869),(9,123709286195302),(10,123709353918621),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,139101173915720),(17,97926828689898649003040838),(18,123708011462813),(19,563017027187785773),(20,1315075283132653589),(21,900805695502098460),(22,138546787311701),(23,11073994836),(24,123708011126856),(25,118757994446981),(26,562985690770677777),(27,118761551110277),(28,118761551634565),(29,116561655931021),(31,562985690300915729),(32,1013428677709635732),(33,16912916604),(35,123703179010133),(36,139102516093015),(37,21104029996760115457125443911306281032),(38,1044941228570124450),(40,12751806599),(41,117110941655092),(42,4686035998007666163773),(44,1474612),(45,1751958533525987372),(51,490925348289355796),(52,16979255381),(65,16913170556),(67,53332153114653),(72,4686035998007800537120),(73,66498779297109644126953512),(74,572013783363952705),(75,16040190086),(77,292758717542432797),(78,262470492369517729969126883367),(79,572025875709927444),(80,141302344679488),(81,1134990129024237692),(83,207995991008910979545320988678),(84,2535563672762438451610998977085456),(85,106110992842804),(86,572024227247915055),(87,563003284634443793),(90,571992890830880815),(94,972894628239089800),(95,130304812507261),(96,16979533926),(97,65289632116567778966773893),(98,70125667490465565335666821),(99,118757994422408),(100,572025876313808919),(103,9445602249538553487505),(104,69825498521617),(106,1134976381840236629),(107,88519209394236),(108,563003285574385741),(110,1134976933139505217),(111,9445872482560035274912),(112,119989724897865631441428550),(113,572025878663061551),(116,4685950429615350104129),(117,563017030140862524),(118,436884902009708561),(124,66498779238544706290983045),(125,954848891298914397),(126,130302598029444),(127,463918595878494230),(129,1787980734951661572),(130,9297771570875100463176),(133,139103254290528),(134,110510717608056),(136,727940178934488086356751859717),(143,139103322054832),(144,139101174407254),(145,68727530512449),(146,58337164770965571198763100),(147,10884056434532395089986),(148,122106193731489567057715232),(150,119859586490514),(152,6510256157),(153,139103322054813),(154,38387896246746154290192452),(155,1008892084746895445),(157,1573027),(158,8559852253486671994933),(159,9335097444174803566724),(160,102266259734690),(164,1002769214664167623753611198530),(166,468430991934496847),(169,1071986468787331217),(172,16980148387),(173,633895426113660070443569381512),(174,2150175607069564678944540112306220),(175,58337681351883070110957725),(177,105016045478050),(178,4612172442925298786324),(188,1139516266961862720),(189,851279847053607069),(194,4021867631414518071340),(199,53331616145440),(200,3914977999496187675971710406951044),(201,116558367064148),(202,563003285574426692),(203,436900846203641888),(205,9445872482559699771552),(209,4058752127208572772435),(210,88859885128365020432375848),(211,4686035998007800537117),(213,1008885487811174433),(216,1062977070039736526),(218,139101174472756),(220,869298643609600157),(222,563003284903239712),(223,7416383839136319111304),(224,16980279416),(226,5755947166927204007989),(228,1139541563179540688),(229,563001636575420442),(230,238715522013962260),(231,9445746394417000456352),(232,4686035998007666155573),(233,563009331411722276),(240,109961297297480),(247,68725852823612),(248,123617277219031559224901678),(250,139102449270812),(251,139103322153120),(252,1153027620096721056),(253,1769972931565568044),(254,77379554490087315306971222),(255,572025879400980509),(256,2535563673064448491534329018023977),(257,1139516821281816738),(258,554003234286264358),(259,15839338692),(260,38388006918186353922916405),(262,53332153114644),(264,540485287437549641),(265,864776898751414333),(267,544992185599828041),(268,515044717463179285298995593348),(269,2535541388632694783153534759567392),(270,139102449565760),(271,1153060604975915181),(272,47834460299284),(273,20771337609746077662833545067477958688),(276,117108122919045),(281,563017027993190445),(283,3837386676580475330592),(284,68725651234869),(285,4686036001855420047430),(287,139101174251680),(288,14295670947),(289,32989308690452),(291,4095636594410358423596),(292,490931946432856068),(293,69827377741871),(295,38388006931717495716503634),(296,106115556941876),(299,1153027618351874205),(300,1008898681883779112),(301,14295834781),(302,141304223694912),(303,1135017065582633065),(306,67623992074276),(307,123709286776896),(308,17614380569785721819540063253036343300),(310,4686036002406920806482),(311,8301823051074750234764),(312,123709286236281),(313,35738289086493),(318,702630816807034901),(320,1013426474860879900),(323,1013416031178473632),(325,900825486711398464),(331,69827377619015),(332,3394583748519789887508),(335,2576168108166656024956687278940204),(339,14295834787),(340,14765695177),(342,69827377635407),(343,562985691710398481),(345,106115691282594),(346,562979093835259945),(347,563009333156831302),(348,6198664521646495924264),(349,8275485593014081778220100504617026),(353,563017030140936269),(364,572010484829118496),(371,123705863176220),(373,4538394495273078022217),(374,16980385985),(375,1139530566720929996),(376,68725181423645),(378,57429510923347991068336201),(379,1008898683628757088),(382,69827377856572),(384,572010484829167645),(385,68725651431484),(389,4685941425714831745097),(395,8032148671856153285989410246230045),(401,1008923424519667808),(405,109959619485801),(406,562985690569449504),(417,563003286043729937),(418,1013427027099844741),(425,80273342496835),(426,105560096284736),(427,572010483352510493),(428,1139516821281841314),(430,887298196832829572),(431,896305396087570564),(433,139101174251665),(434,572013783632502857),(436,1459212463857246212),(437,436891499951816733),(444,120960574849205),(453,35737685065757),(454,13826064583),(457,51133398310982),(459,99515802632278),(464,972894628238917765),(466,10134519894),(468,1013409432497995912),(469,80274080735318),(475,92918531563606),(476,35738154770449),(478,15053020595190753755202),(480,923326993851793540),(483,932334193106534532),(485,995412629462950021),(486,986377388634980484),(487,59927746158624),(501,38387453479846891496267846),(596,2150173130585465956269840052797468),(644,14295834771),(678,200118431744044),(686,1648378493358686254),(687,1648386740299874350),(727,1139540462862344349),(745,1842008532686258180),(765,3219749),(766,3252517),(772,3252519),(774,3350823),(775,876638),(777,1783483730447679532),(778,1819512527466643500),(779,1842030525603495980),(783,14352044320389790793794),(795,3318085),(802,14942340130748496445506),(804,14610298737421724516418),(820,80273342496875),(823,900800198816596040),(828,954843394345042004),(831,864771401797632064),(832,1134987379439861884),(833,80273342496894),(834,80273342496854),(835,80273342496870),(836,1008886589873487968),(839,657604719426961424),(843,1134992872366907445),(866,972894630453682326),(876,69825498677277),(880,109962438058089),(884,66498779058369929702613062),(893,119860593524856),(898,831924723608170158329017245737),(903,972877036052947077),(916,108312768209028),(928,10134519928),(940,12148088980),(946,69823350874141),(950,80273342496888),(998,463922444504809545),(1000,69827377741886),(1009,69827377725500),(1012,119305065365576),(1015,274854729019115366590001463342),(1016,119303454752840),(1023,81919253839900),(1026,900801844728102964),(1027,81921670021172),(1030,262470492037476332793191841836),(1037,1044941227764777096),(1042,69825498619933),(1045,1153027620230996128),(1046,1062977067489263784),(1049,1153060605781213341),(1050,563017030140600349),(1051,563017030140657693),(1052,118761551634580),(1056,972870438983278725),(1058,572010484829143110),(1065,69827377741889),(1070,69827377856604),(1074,562985691106377760),(1077,794719),(1078,32947139699609123953328172),(1083,12148121748),(1086,563003286044188704),(1088,69823350931488),(1089,14295670953),(1090,53332153073729),(1091,563000534983155732),(1092,572025878662783005),(1093,70125667436400930337128580),(1095,69827377766462),(1098,139102718173341),(1102,53332488675393),(1105,7084252354570109820981),(1106,69827176357953),(1108,562997787881807901),(1110,562996688168656916),(1115,4685936917166730846270),(1117,972888031169323141),(1118,105011884302430),(1120,8523595835),(1122,463922444504735766),(1125,109959283810345),(1126,17181941948),(1127,572025878662881333),(1128,69827377684542),(1129,118761551593653),(1136,572025877857574941),(1137,1482885),(1140,69827377684545),(1141,572025879535558743),(1145,118761551298693),(1146,69827377872958),(1147,12953493661),(1150,85771571437601),(1152,53332488708128),(1155,572010485097168925),(1161,16912310332),(1165,69827176046639),(1168,262472305868950137102397882384),(1171,68725651284027),(1179,141295700901952),(1182,572025876515348512),(1183,68723839295520),(1186,106114751381520),(1187,563017029805154349),(1188,32947139699609123953328189),(1190,14905446628855839596585),(1195,122408425186410819356295234),(1197,563003286043754525),(1200,1153027620096704657),(1202,69827377872990),(1208,563017030878896181),(1218,16980386012),(1220,959374484917182589),(1221,9297915703655429546024),(1222,69827377766429),(1224,6198763614035793461288),(1226,118757994430599),(1229,38388007003775089955758153),(1236,123709823819957),(1237,8117540287063193264261),(1243,7969952814319322701874),(1248,9445746397715736690881),(1249,562985691106394148),(1250,53332622811168),(1252,53330676531260),(1254,67),(1256,118760745992327),(1261,14295670948),(1263,2398355985747239239697),(1264,12148088979),(1272,12617949353),(1279,563017029805056045),(1282,53332622778385),(1283,8265096196113879433361),(1284,563000534513369133),(1289,851250155071479837),(1291,86321663099000),(1294,4685896367176086364180),(1311,572004986935435337),(1318,68723436593188),(1321,14295728309),(1326,105561505751093),(1331,68726724976693),(1332,105007723020320),(1333,14905541226988472623148),(1335,4021858607171692167176),(1345,1783483730917580844),(1348,16980025501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611241 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c82004c0090e3d 0x1543f1426b803e 0x1c341358055892e 0x1c7c00487170722) (w 0x7c4c5426b8e46 0xe4438f84870126 0x24e00487170e26 0x1a44078807f0239)) (q (w 0x59c0b5816f0d62 0x1c4c237809309f2 0x1c8c004871709be 0x72c406400984d6) (w 0x854190814f055a 0x168427c84f50586 0x125c2c5885d0fa2 0xd2a049c4df1182))) (q (q (w 0x1c520a7c34f06b2 0x3a20e5c7130006 0x3bc02c40e989be 0x856066820c81df) (w 0x9a135c48b09f1 0x1243c740278b0e 0x82c13242758f7e 0xb4c1e7833d12e2)) (q (w 0x99615280588417 0x162146c2a300b1 0x39402c40f781ee 0x3ce079805881cb) (w 0x162147c2890621 0x6b402c429185e6 0x6ce0d98058835b 0x1620bdc17b00b1)))) (q (q (q (w 0x87c02c429391a6 0xa7643b8058843f 0x162150c9a900b1 0x1d6402c42a39312) (w 0xac64f08058854b 0x162163c88300b1 0x238c02c42c98e1e 0xb465448058859b)) (q (w 0x162169c8f700b1 0xa1c02c42db93e2 0x4fe144813e850f 0x162120c24100b1) (w 0x294c02c42df8752 0xba61bc805885cb 0x162021c04300b1 0x13402c42f393b6))) (q (q (w 0x37e06f8058809b 0x162090c12100b1 0xa244164059872e 0x10dc29983ae8513) (w 0x3260aa80c885f3 0xa1c17880250501 0x1e2417680830316 0x1bac01241558dd6)) (q (w 0xa262b7828885f7 0xc4c1a7882b04ee 0x11b40fe84cd0fa2 0xbf42a481550316) (w 0x1e8c2e087a505c6 0x1f8c3d241fd85da 0x11b4283848705ff 0x7f42e081550316))))) (q (q (q (q (w 0xbb43d186bd05c6 0x62c14341fd85f6 0x1e843cc86eb03fa 0x1e4c034879a83fb) (w 0x4ae242812a85f7 0x7c2020c46d0081 0xb8c44341f18596 0x75410782fc8597)) (q (w 0xb2182c19f05c2 0xa04363402d80d2 0x41c03e8990860f 0xc26503811d132a) (w 0x5bc34788410d21 0x2654184810709f2 0xac26c817f022e 0x834066808708e6))) (q (q (w 0x1124023802d092e 0x1e9c00185310722 0x21e001852b008e 0xb4c3e486d90d8d) (w 0x84622082108613 0x8443d686ff0049 0xa1c0168441038a 0x8443d6818b0dfe)) (q (w 0x285c0894087810e 0x84650286a6838b 0x29ba043c0870f41 0x1544103419f833e) (w 0x16f40a7420786da 0xc361f0854c829f 0xc4616b85a112e2 0x121c24f82a10f31)))) (q (q (q (w 0x94435e82c505fe 0x1d1c17281b50f46 0xc6e16683a485ff 0x1a72192c19d04c9) (w 0x2c612982610162 0xc9e4e4831d0f49 0x1e6423683a5022d 0xcc617f80f7064e)) (q (w 0x6ce19881b305e5 0x3dc0d982c50519 0x6241dc869c8367 0x6cc17f83270f32) (w 0xa3416282c70e2a 0x16ec46641b381ee 0x84c3d181310f32 0x1e2414680ef0d7a))) (q (q (w 0x84e16283290366 0x5a408980ef0d79 0x22043d242ff82ce 0xac41db821305fe) (w 0x42402c82648563 0x75a158c1ad0562 0xc96089805f064a 0x762193c1690d79)) (q (w 0x1af40db82df00be 0x1e6418981730556 0x9840768335067a 0xaac126826e84c3) (w 0x32c0bd8145036e 0x281c14683250756 0x1bac077817d0226 0x1e6c29682610d3a)))))) (q (q (q (q (q (w 0x84c15887150636 0x26120a2c7a10366 0x32c160830f0256 0x164503828d053a) (w 0x1a74194806b0756 0xc6c3cd852d04c2 0x6cc10982b10e2a 0x29a2065c1450f42)) (q (w 0x15e02b82ab05fe 0x4ae1df842b0431 0x3f40ea819d0a2d 0x2e405982530076) (w 0xe3402e81b7087a 0x1e6c29684710256 0x2c201dc11b0f42 0x126419e8143010a))) (q (q (w 0x15c01d879902ee 0x32c08980cd00b2 0x98434e8789059a 0x1c5418d879b0a5a) (w 0x1e840d982130562 0x1e6201dc1450d7a 0x1af401d81890262 0x14b4130869d028a)) (q (w 0xac438a831b0f36 0x1e840d987890426 0xec05587468077 0x46c23983910f42) (w 0x554503805900d6 0x1d1c0c387a10366 0x168202bc31b0076 0x1e8c2c5885d1292)))) (q (q (q (w 0x134427e841b0242 0x4dc24c817509b6 0x1e643ae879d0d7a 0x5543c482d30f4a) (w 0x1e840d9803b0e8e 0x299a01dc0570d3a 0x167a02bc1f3061a 0x1bc1af40598b02)) (q (w 0x13f202ec3b1074e 0xb2c35f406b91fa 0x5c259806b020a 0x96c224839100de) (w 0x104c2438839019a 0x10ec21b82a907ce 0xe4299805d084a 0x11bc14982a70a12))) (q (q (w 0x20409f406b86e2 0xd7c1e683ad0992 0x1741f3843700d6 0x96c15480390a66) (w 0xa9c284846f0526 0xb5c0b2403986e2 0x1ae01682b880bb 0x141a037c0390dc1)) (q (w 0x16842a484870512 0xd3c171827705fa 0x11b40c585c1050e 0xc4c2c586b10d9e) (w 0x1ac38587230fa2 0x1c5c4448006810b 0x1c3438d8723010a 0x1aa042c06b0d62))))) (q (q (q (q (w 0x94042872311d2 0x1c54367872309d6 0x214452870a810b 0x1c8c38a806b0b16) (w 0x11602285d2810b 0x1c3438d80e90e45 0x1ac2058c0850e2e 0x1c8c029858b106e)) (q (w 0xb9416280b10e16 0x14e042871700d6 0x1864406841704c5 0x9ac49f805b0462) (w 0x82c4328337138a 0xb5c0b880b1910a 0x266c38c40b389b2 0x1c2c00487230e22))) (q (q (w 0x1ac386871b0166 0x14e02980850e2e 0x1c52035c4df1181 0x1c52029c71f00a6) (w 0x14c3898853005a 0x2437081ca810b 0x214385871f00a6 0x13b41de40098e46)) (q (w 0x8bc102408589ca 0x11c12c40b39236 0x14c38987150012 0x238401640098e3e) (w 0x2e6454802c80a7 0x29ac30a855b11e9 0x3f62c08a088197 0x4163c188c50f41)))) (q (q (q (w 0x386324892101c1 0xab42ac84e707d5 0x4ae0b784f88243 0x22098c9cd0125) (w 0x63c0ae413785b6 0x84022413f8446 0x1e92010c39f0732 0x1a72022c79700d2)) (q (w 0x22034c69b00d2 0x12fc1934143835a 0xbb44408746828b 0x26120aec2c50f4a) (w 0xbb43a3815d028a 0x220a2c5bb119a 0x2bc365415d83da 0x1bca057c7870d56))) (q (q (w 0x3941324165801e 0x5ee29880aa82eb 0x37a02ac9cd00a9 0xb2435340df8b7a) (w 0x6560ca802c8367 0x1b9a0dbc4d70fa1 0xe435c41cb8482 0x7b601c879283ab)) (q (w 0xbda102c2ad0dd1 0x1bbc0018529009a 0x13601d878b0f5a 0x10c02680fb0611) (w 0x84e1468251036a 0x3ec16287e30f2d 0xa3412881b50086 0x3ec0bd800281f7))))))) (q (q (q (q (q (q (w 0x13410982a50012 0x1f8c017404d8076 0xb1c03786e881f7 0xa8c3d8417b809a) (w 0xa3402681b50086 0x2484032839b06c2 0x121c249820502f6 0xe043d887e30476)) (q (w 0x27343d486bf0f4e 0x10c0048251058a 0x134163806f036a 0x5ee01d80ab051a) (w 0x127c360830b005d 0x1bc055817b01f6 0x10c12882c50076 0xbcc1638449036a))) (q (q (w 0x1b1a026c28d009a 0x162c3e4406f893e 0x168414681b50086 0x10c026806f058a) (w 0x1eb41468251036a 0x1bfc143404d809a 0xa1a037c04d0316 0x62c03780470396)) (q (w 0xa1a026c03b009a 0x1f22037c18b001e 0x1b1c4038043034e 0xec05587ad0382) (w 0xe4402680f701de 0x281434d40ab80de 0x1c02180df030e 0x2734194879709ae)))) (q (q (q (w 0x20143c787ff001e 0x13407b878b0156 0xa003c03b00de 0x206a007c7c90656) (w 0x14a4370806d035a 0xec3c1866f0006 0x2ac02680e501e6 0x85402640ab800e)) (q (w 0x1eb206fc03b000e 0x1c05580df042e 0x1afa003c03b00de 0x3bc066820d115a) (w 0x11c220802d009a 0x1b4004406f8076 0x1bc11086c680db 0xec02680ef019a))) (q (q (w 0x1bc003878c80df 0x1e12003c04d01ee 0x3c4020404d8072 0xb8c24f85a48083) (w 0x2ae502868a80df 0x8aa06fc1e90011 0x6cc3b640e584ee 0x1ca400a819281e7)) (q (w 0x5ee0838109003a 0x11b40c9c169060d 0x74039868a834f 0x474083816902da) (w 0x4760b38117132a 0x69c08e80f70325 0x1a9c023869a823b 0x234413841938d3a))))) (q (q (q (q (w 0x69e236803b0246 0x6b608e80ef0549 0xcbc09186e103b5 0x6b400481a70076) (w 0x45c2388265033a 0xb4402180ef02ce 0x1bea0d3c05f023a 0xf041e383cd008e)) (q (w 0x4ec166831b02f6 0x6b608381090652 0x3ce0b3816d01e5 0x5ee1d2804702f5) (w 0x1cc114816d0325 0x41c08780f302f6 0xca409d81a70212 0x44a039c11d025e))) (q (q (w 0x59c039812f035a 0x1a22039c11d01de 0x5c40d540f382e2 0x41c16680f2823b) (w 0x1e62079c0730212 0x1fc3bd87a7012a 0x1afc3d880ef0226 0x3cc0b48171023a)) (q (w 0x812039c16700e6 0x14cc0e440ef86fe 0x5941ae40f3886e 0x4be0f7826a823b) (w 0x4ee340811d02b1 0xf1c34280490df5 0x1a0409d83c1079a 0x5ee29c800882b3)))) (q (q (q (w 0x4ea0c9c02d04e9 0x30417d40198032 0x246048802c8277 0x33a0d3c87d0059) (w 0x14f40c240cf8306 0x6ae29f87ee830b 0x6420d6c53d10d9 0x8d40594191849a)) (q (w 0x2a624b80a88167 0x482056c58b0159 0x9e40044121870e 0x6d613d80088367) (w 0x220e4c5350011 0x1f400441cb83ba 0x206040800880fb 0x2203bc0770011))) (q (q (w 0x1c4004407580ea 0x70e0e1800880e3 0x220d4c1a90011 0x1ec00441af835e) (w 0x7760ef800880f7 0x220e3c1c70011 0x78c00441df83ca 0x7960f5800883c7)) (q (w 0xbba004c1e70011 0xf040ac83c7079a 0xbf200cc6810032 0x24020acc2e1033e) (w 0x50c28a419f8916 0x7a60da81e483cf 0x7ae3a180390e89 0x57a0f7c1c90a29)))))) (q (q (q (q (q (w 0xba0afc17f0566 0x57c00e82e305fa 0x79c2a481d30cfe 0x640d481c30362) (w 0x11241e383cd033a 0x4740cc81dd0396 0x19bc18586848363 0x72e341852d0072)) (q (w 0xd441a782bf051d 0x77600a818b0b82 0x51a0f3c5a50031 0x79c1628347025a) (w 0x3c40bf845b090e 0x774344806f003a 0x6d40f2807d011a 0x15441e681d30cfe))) (q (q (w 0x6740d881a90a92 0x7240f7850f0332 0x1be00c8599023a 0x23629880390cdd) (w 0x4b603781cb0d0d 0xa540e681a104d1 0x116417180cd0536 0x1a2400a846d003a)) (q (w 0x19bc3438381025a 0x47433483530072 0x1a14037808d0032 0x1a1444e867e802b) (w 0x11b41748689090e 0x5407b800708b2 0x24c3414015823a 0x5433c866906a6)))) (q (q (q (w 0x11c34240198032 0x5433c80190d12 0x11bc06240158eda 0x13c05b400d801a) (w 0xbf43d240198176 0x39c08b401d8f46 0x1be03b8344809f 0x31c08d81090029)) (q (w 0x13e083804e811b 0x31604680510029 0x31e046806d0029 0x40c00080630221) (w 0x1243bb40018c12 0xa601482948223 0x7ec1678283149a 0xc74104411d8bf6))) (q (q (w 0x51e1e589aa825b 0x1dea004c1af0011 0xc8c08c41998072 0x340f4888b038e) (w 0xe8404641b182f6 0x249c02b80728397 0xd425441cd927a 0x32c4a6894701c2)) (q (w 0x8ec3228671039a 0xc2c5838106ca 0x1ebc3d487610242 0xc3c581990216) (w 0x6643c540358f5a 0x6660a182f28197 0x1d840d6820f10ca 0xb7417e80e102e6))))) (q (q (q (q (w 0x8ec09083650f16 0x1d8401a80cb0702 0x42c3d780030f52 0x251c0d640358f5a) (w 0x8ec01a84a910ba 0x162c065838106ca 0x1ea43b081210006 0xd63d6810b0f5e)) (q (w 0x692065c0030195 0x8ec1de860d09d6 0x1d841c0817386ca 0x42c3d781210f52) (w 0x2040d841cd8f5a 0x1bbc0e6877b0fe2 0xd43a480030f16 0x192427581028363))) (q (q (w 0x32c1c0823b06ca 0x1eb408587af0242 0x2032081c7a90ec2 0xe740ed81bb0e0a) (w 0x6840318a4d03ae 0x1d843d4861f0ca2 0xe041b2823b0206 0x42c3d781210196)) (q (w 0x1d2400387ad0362 0x9b43d74035806a 0xe43c584410216 0x1eb401a852b0ef6) (w 0x18e0d78014806b 0x44a01ac0350f4d 0xd43d840cb80fa 0x40e1678242806b)))) (q (q (q (w 0x1f340b08157066d 0x6d441940ff81fe 0x5ec0e381e882af 0xe412f407180e2) (w 0x5c00d801482c3 0xbb43a240118022 0x6e23689c0802f 0x140c21484af0021)) (q (w 0x11b40c5801b039e 0x13c47980c48023 0x13c03780c68037 0x52037c46d0316) (w 0x1d12036c06d00ee 0xd43cc407786aa 0x34c2258020818f 0x34e52e87be8043))) (q (q (w 0x176081818500b9 0x60404088bb0119 0x56c17c408d88e2 0x5ec04084710316) (w 0x4fe0de813e8207 0x4fa019c0330189 0xc5419e820b0462 0x8a062c1711392)) (q (w 0x6bc0ae413f8c6e 0x299a03dc07b02f6 0x7c20adc1f3035a 0x253419e833b0632) (w 0x24fc0c783bd0c8a 0x520c7c1bd033e 0xb5c45140f581ea 0x55e2de8156835f)))))))) (q (q (q (q (q (q (q (w 0x5720d8c0e90e85 0x5fc1a341a98352 0x7364e680e8837b 0x4d20e7c2b50309) (w 0x6840d6863706d2 0x299c02b8a4d0ce2 0x122c24d858b03e6 0x68607886c0826b)) (q (w 0x7a206ac0d50f2d 0x6e405d81c30ad6 0x33c07c808900ea 0x1d60b281b50306) (w 0x6e2044c1650281 0x5940fc40cf82ca 0x5060b2820281f3 0x8fa0c1c1651115))) (q (q (w 0x59412b41b982ca 0x75e0b282b283a7 0x920edc16506c5 0x5940b1402582ca) (w 0x53e0b2814e82c7 0x54a0afc16502bd 0x89c00c80b7012e 0x25841a781d7044a)) (q (w 0x662e0843d031a 0x1b204bc55301c9 0x5ec0d440b781ce 0x21c037879281cb) (w 0x50401e819082a7 0x53c1a8811303c6 0x6d40c3807d0336 0x5063f187c8807b)))) (q (q (q (w 0x2ce0dd80b303b1 0x1f1c0a7c0390381 0x6360ed821082cb 0x53c3d084d70f06) (w 0x53e3a887c70f92 0x7b2082c1050f6d 0x1e843e486c70602 0x2f623780bc8323)) (q (w 0x1b1a0a0c4970281 0x66e3c987e90d8a 0x4163d084d90209 0x5fc45d87410d89) (w 0x26343c987e90d8e 0x4141c887c90282 0x842082c751029e 0x136412e8157007a))) (q (q (w 0x41408087510f8e 0x84201ec7a10f06 0x5fc078811300fa 0x1364080898d0d8e) (w 0x1f243d080870f26 0x4143a88783007a 0x6440bf81c4807b 0x1d4401e808100e2)) (q (w 0x1f1a01ec1050202 0x1f2426b8751031a 0x22f429782f48283 0x22f41a3415789ae) (w 0x1f240ab87b6831b 0x40401e87830282 0x66a01ec7a1020a 0x162c2d08497093e))))) (q (q (q (q (w 0x4043a887c902ca 0xf601e8391020a 0xd1a082c1410f05 0x22e13f808b03ae) (w 0x1e4c078814b0422 0x135c3c18487092e 0x135c095414182fe 0x1a9c13f818c8257)) (q (w 0x1b1c0bf81410256 0x1f2426b810505c6 0x1e8401e82c50ea2 0x13c08681ca820b) (w 0x22c05d410d88de 0x1a9c03f843b04fe 0x4343c9809102de 0x41416287a10f92))) (q (q (w 0x53c17186c702fe 0x3d201ec751007a 0x2543db40bb81ce 0x1f2401e878301cf) (w 0x1fa444a40f58f42 0x2443e386c70f26 0x1e840b888cf06ae 0x3d41c887c9007a)) (q (w 0x260e48008807b 0x1eb2036c10700d9 0x1f22048c03d02a6 0x2443a887a101ce) (w 0x48c3d040918f06 0x3d6474875081cf 0x7b2081c5c10205 0x1b1c3d087c900a6)))) (q (q (q (w 0x1eb40818751011a 0x3d2029c091007a 0x1f240168783010e 0x2e43c940878f42) (w 0xf43d687a108da 0xb5418e89de8123 0x62c0c487510d4e 0xf43d6805302ce)) (q (w 0x133445e801a81eb 0x1f1c04885c10022 0x1e8405c879303ee 0xf43d686c701ea) (w 0xfc3a8401b8f92 0x1e4c0fb87c70036 0x1e8401e87ad0172 0x14c36387c901ea))) (q (q (w 0x9fc00c401b8d4e 0xfe0fb80dc8033 0x3d43d080b90f26 0x643a886c70f92) (w 0x6601e87ad0036 0x1e8200dc0870f25 0x943a88181007e 0x6c01e87ad0032)) (q (w 0x943a8401b8f92 0x6409987c711d2 0x1f2400d803d0f5a 0x1f40e540198f42) (w 0x3043dc401b8312 0x1b2402486bc804b 0xfe1768746807b 0x230418f81510579)))))) (q (q (q (q (q (w 0x14e2c582cf0506 0x1e8a00bc0170f29 0x1243e5403f807e 0x16414a408784e2) (w 0x2460a287a280b3 0x16205cc1790ea5 0x191202cc2e100ce 0xdac4838957032e)) (q (w 0x3064e6812c80cf 0x211206ec12102e5 0x8e2013c58b004e 0x3d600c8531026a) (w 0x91c14b80c908d1 0x135c47580f50446 0x14c400189cd01c6 0x3d430a40c98032))) (q (q (w 0x64298800301c6 0x194059880c8207 0x14c411d80e102b6 0x8ec32281030032) (w 0x14c400183650242 0xaea059c3810032 0xc0c28023056e 0x8e30b86390702)) (q (w 0x2734011841901b1 0x4fa06cc0190a62 0x15c0d68671029a 0x8e4533800b0726) (w 0xe0400c85310006 0x9c03280e080af 0x48411d80b302b2 0x64298800306ca)))) (q (q (q (w 0x157c17540658702 0xecc005867d0b42 0x14c402b80230c2e 0x2e03283810032) (w 0x1e2a01fc03f0f31 0x7c3a34017802e 0x2ce00f874480af 0x1de2070c1930f39)) (q (w 0x53427d41038222 0x3f44ff410589aa 0x4360aa874681fb 0x93a02cc05900b9) (w 0x446001805d8882 0x46a091c091018d 0x270a05bc117016e 0x19b418885810052))) (q (q (w 0x82c541805b0bfa 0x6c350816d055e 0x9416b846d0f66 0x643cd80350026) (w 0x6c037874a8037 0x643cd80350026 0x5c426c80b08037 0x1f40d9815c8053)) (q (w 0x61c26c80aa806b 0x5fc05e405b82fe 0x72c03680b68157 0x6c062877c80db) (w 0x2c616b89cd0f66 0x1244e680d30051 0xa63aa82d70032 0xc0c10584a70045))))) (q (q (q (q (w 0x3fc0b4893f0462 0xb5c4e6838b04e6 0x13a42af81a28047 0x19d40d282d701fe) (w 0x82c11b811d0c0e 0x11b41c0806d02ce 0x1e1c00c804901a6 0x2c401480c70656)) (q (w 0x1243e580190eaa 0x462014c0390032 0x32c35540b78176 0x21ac4628a050202) (w 0xa403780c701e2 0x72401a40bb8f76 0x5fc05d4035815e 0x11240178787006a))) (q (q (w 0x1f2c014806f018e 0x1e9401c80190092 0xd6058874a8053 0x644cd877f0361) (w 0x49c0d240af939a 0x8ec3f184930242 0x1d0c173838109d6 0x6040d789cd0e9a)) (q (w 0x2c6474846d00da 0x31c05888e90515 0xa400c8035015e 0x3bc0d540358072) (w 0x494057c4870916 0xb0c02d81a1036a 0x6dc4b2823d1112 0x1df426b858b139a)))) (q (q (q (w 0xaac0e180ce8163 0x281435040bb837a 0x18a03ec4d700fa 0x44c0ae81070212) (w 0xac0d0817f00fa 0x2c429481b5131a 0x782015c0190efa 0x70c155810f0012)) (q (w 0x5fc0de806d019e 0x6dc18988890d72 0x64015899b036a 0x340c180b68013) (w 0x11bc040817b00e2 0x1bc0638009001b 0xa2004c029006a 0x640048025012a))) (q (q (w 0x1240048753009a 0x343c2402b8032 0xac03780c70616 0x124004802502c2) (w 0x732004c0290032 0x24014800d8f3a 0x11b406b806c8057 0xa416b802b0f32)) (q (w 0x121c03a40358012 0x6cc05d8125074a 0x2814447869d0626 0x222435e817f10d6) (w 0x1d1c0fe80290ef2 0x1af2031c009006a 0x18c04080ab1112 0xa401a874703fa))))))) (q (q (q (q (q (q (w 0xac09140298012 0x1a72015c0090052 0xd64358a0503b6 0x1de40158747007e) (w 0xe401480090f46 0x3e00787968013 0x9f436582e30531 0x3940ae815f033a)) (q (w 0x1d540f481b50386 0x20429480d5027a 0x3c001802d018e 0x243cb804504e2) (w 0x4c43c6400f8032 0x1da015c7b30053 0x233c26b874500ba 0xae00780090056))) (q (q (w 0xac06388e904cd 0xc2a015c00f0012 0x734007405d8a56 0xac041821d01c2) (w 0x1dda031c0190012 0xb4012800f012a 0x240158083043a 0x1d94140406d8032)) (q (w 0x18c085806d011a 0x640158083043a 0x6a015c00f0012 0x3c00487b30052) (w 0x59c0df869a8037 0x81c4ad8343011e 0x1ec072815f0d76 0x2040bd81e90386)))) (q (q (q (w 0x135c0da80090eee 0x6c00780191336 0x3c26b81110056 0xe0406e40298036) (w 0x6c00789cd0a56 0xa406380470f1e 0xac01880090032 0x6e00c8029018e)) (q (w 0xb400b805d003d 0xca400d8083004a 0x64004800f0056 0x14c1198616801f) (w 0x273418e8881010a 0x1e7400dc2d70b16 0xb5c05685a10942 0x243d2858b0f12))) (q (q (w 0x2941cd401f801e 0x112c01083850152 0x82c04f83bd000a 0x7c4b2829f0ab2) (w 0x1af404687790a56 0x168417884a1091e 0x1e643cd879d139a 0x162c3c482d701d6)) (q (w 0x3c00c80090f4a 0x31c02a87a4800b 0x64002810d003f 0x1600780090f12) (w 0x48c007800d0f49 0x1a2010c00f000a 0x87402b81db140a 0xfc041886b0032))))) (q (q (q (q (w 0x14004800f0042 0x2601c8786800b 0xf8418e801b0fa1 0x162c16b89710fc6) (w 0x1e2c09986ba801f 0x5dc03381288037 0x2d2010c005139a 0x1b22014c00504aa)) (q (w 0x1a5c0148765001e 0xae05c80188053 0xc144ff848b0139 0x273403280c9004e) (w 0xfe071858b000a 0x157415a8587147d 0x19400086770c26 0xc7c4b2824b139a))) (q (q (w 0xaa029c0050fa2 0x273426285af01d2 0x1e243d1854f0f3a 0xd43a3402b818e) (w 0x1de401586bd0042 0x1e243d1879d0072 0x5fc0dc4021818e 0x24401087a48057)) (q (w 0x31c00680448043 0x7d401580770892 0x20943d180210892 0x11243d18045018e) (w 0x12006c0910042 0x8600682d701da 0x144e6818f0ef1 0x51a01ac1710f3a)))) (q (q (q (w 0x4541d283730186 0x5f4078846f00fe 0x1af4010869d006a 0x7443d24021801a) (w 0x8600680210f12 0x29a01ac0d10f49 0x27c0ac828500c2 0xb1400e8185039e)) (q (w 0xb0c1898321068e 0x5fc2cc84df111e 0x1e9407a858b0d7a 0x9fc4e68005001a) (w 0x843a380350d3a 0x7622480390ef2 0x3400e801f0f11 0x10435e401d818e))) (q (q (w 0x2b4007401f803a 0x1d1c16b801f04e2 0x6400e84f103fa 0x1d94007c00d0f3a) (w 0x22243d2401d8f4a 0x1d1c0fe800f001a 0x7343e5400d803a 0x124063832901a6)) (q (w 0xf40208019001a 0x7343c3400f8032 0x34024832901a6 0x273410080390032) (w 0x34c063800f05ae 0x1400680490652 0x1b2a007c0410032 0xca4069800f0052)))))) (q (q (q (q (q (w 0x3e00c800d0092 0x74c49b805d0049 0x1243a9804d00b6 0x7600c800d001e) (w 0x6ac013851f0609 0x1ac0cf82d9101a 0x23ac07189cd02de 0x162c00284d70586)) (q (w 0x1a643c3801f801a 0x1aaa010c0390efe 0x136450286a300a6 0xb0c01f4029801a) (w 0xd6006858b09ae 0x31c00e80290041 0x161c28f804a8043 0x6140e78027060a))) (q (q (w 0x162c16188eb01c6 0x1417e800d09ae 0x122c1a382c5063e 0x6dc26b81250626) (w 0x1d0c3bf827f0f0e 0x5f401c800d018e 0x22c04b81d6804f 0x161c15a4029868e)) (q (w 0x344e6800b0f9a 0x33c11687bb000a 0xbc4a28029058a 0x26400680030eaa) (w 0x1364307803502fa 0x3400e8021004e 0x52005c0c7001e 0x13c0e589d100f2)))) (q (q (q (w 0x2c0ea401d88de 0x1b0c01a86ca8043 0x31c00c803d0042 0x86020800b8016) (w 0x4426680530d95 0x6401e800d0b82 0x1ad400e86b90d86 0x84007800b05ce)) (q (w 0x34024804c8017 0x2224004400f8032 0x76063800b001e 0xe0406c81bb0a49) (w 0x31c26c800c8043 0x5ac0008316804f 0x60068005139a 0x7401380e100ba))) (q (q (w 0x6400680c70016 0x6400680490f96 0x14010800c804f 0x8444487ba8043) (w 0x3f411c88350afa 0x2c1718913093e 0x9c00c800d0092 0x61200ec0c7003a)) (q (w 0x16409c809b127a 0x7fc3f180ad094e 0x24010c2e3000a 0x74001803103d6) (w 0x64006800b001e 0x2c3b28086801f 0x9e00e8019001a 0xcc06683131439))))) (q (q (q (q (w 0xdc0514029822e 0x12401487ca8067 0x62c0278019001a 0xb14019801d08da) (w 0x72c02780f9099a 0x1d4c050818b0022 0x742368049004e 0x1eea013c00d0032)) (q (w 0xb8c489800f0046 0x6400680490016 0x8600580270042 0x8e00684eb00a5) (w 0x9c1718913001e 0x6400680490016 0x161c1b089b68053 0x11b41c087cd0736))) (q (q (w 0xb8c006800f003a 0x17c26687bb0016 0x17040c581cb0022 0x7423680290eaa) (w 0x31a005c021004e 0x27343c7879701d2 0x3e00680030016 0x1e5c08187650035)) (q (w 0x34001800b09e2 0x25400940118032 0x2c3ca87970022 0x3c00c800d0006) (w 0xc005879711d2 0x40fa400f801a 0x1e3c059802b0616 0x5c26b879500ee)))) (q (q (q (w 0xc0058797001e 0x15d2000c00d0032 0x9fc21d8347017e 0x1dc00680030f2e) (w 0x46000800b001e 0x5fc008801f0d35 0x23ac35d83130aae 0x14cc0638889036e)) (q (w 0x1e3c3cb87770062 0x2c000800f00ee 0x3e00c800d0006 0x43c780230f2d) (w 0x3c00680030016 0x401c88ca8003 0x1e92001c0050032 0x27343ce87890126))) (q (q (w 0x1429680248017 0x2c006c0010032 0x14b43c6400b8006 0x6400180050002) (w 0x92442e87ba801f 0x8340ca80fd01b6 0x14c4005800f092e 0x6400280010a5a)) (q (w 0x304138400b801a 0x34298803104ce 0x14b4001800b018e 0x600080050032) (w 0x402180490075 0x1600081988007 0xb441728a130d8d 0xa82005c7c90002))))))))) (q (q (q (q (w 0x400580c70972 0x1c02180030ea2 0xa4446640038002 0x401d400b8002) (w 0x29ac0a4821a801b 0x41409783370012 0x232c03982c5065a 0x7ac172877f0efa)) (q (w 0xc22480070072 0x2600289cd0002 0x1743f182c3015d 0x162c47580e309ae) (w 0xb9416280f70a62 0x1124179802f0002 0x31c00480010006 0x160068005139a))) (q (q (w 0xb14150848701f5 0x422482f305ca 0x142002c003000a 0x71c0ef80df02c6) (w 0x23a400140098392 0x1e8400387510f92 0x87a001c001000a 0x416640058002)) (q (w 0x460008142801f 0x1ca003c001000d 0x40ba40138002 0x60008136802f) (w 0x47c00282450111 0x162dd800b01e6 0x4400780170029 0x600080110012)))) (q (q (q (w 0xb43c780e90f2d 0x31c00689cd0006 0x2e474800c8013 0x2400581a70f2d) (w 0x31c26c80130006 0x22dc3bb4009801a 0x1e5c18e84eb000a 0xc041802d0276)) (q (w 0x1e5a002c009001a 0x2e006800311d2 0x14005804701cd 0x1da002c009001a) (w 0x1c3a587510a5a 0x280010006 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h76 h91 h92 h114 h120 h123 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2611241 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1066 85),(R u37 Z1974 37),Z3495⟩,⟨(R u76 Z187 76),Z1229,(R Z2299 u173 173),Z3866⟩,⟨Z512,Z1542,Z2483,Z4013⟩,⟨(R u76 Z816 76),Z1773,(R u57 Z2925 57),Z4109⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1107 85),(R Z2034 u56 56),Z3559⟩,⟨Z364,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2346,(R Z3911 u115 115)⟩,⟨(R u15 Z621 15),(R u15 Z1573 15),(R (R Z2615 u59 59) u179 179),Z4032⟩,⟨Z897,Z1855,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z4130 u107 107) u124 124)⟩⟩,⟨⟨Z88,(R u85 Z1156 85),(R u57 Z2067 57),Z3649⟩,⟨(R u1 Z414 1),(R u85 Z1481 85),Z2372,(R Z3954 u115 115)⟩,⟨(R Z692 u142 142),Z1636,(R u37 (R u21 Z2719 21) 37),Z4066⟩,⟨(R Z962 u27 27),(R u101 Z1890 101),(R u120 Z3310 120),Z4159⟩⟩,⟨⟨Z151,Z1199,Z2185,Z3749⟩,⟨(R Z482 u12 12),Z1518,Z2394,Z3993⟩,⟨(R u15 Z743 15),Z1712,(R u120 Z2842 120),Z4085⟩,⟨Z1027,(R u37 Z1913 37),Z3388,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1076,(R u101 Z1987 101),Z3501⟩,⟨Z284,Z1288,Z2330,Z3872⟩,⟨(R u91 (R u76 Z546 76) 91),Z1546,(R Z2511 u50 50),Z4017⟩,⟨(R u76 Z821 76),Z1785,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4114 u107 107)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1112 85),(R u120 Z2045 120),Z3602⟩,⟨(R Z376 u136 136),(R u123 (R u91 Z1387 91) 123),Z2351,Z3916⟩,⟨Z650,Z1606,Z2647,Z4037⟩,⟨(R u114 Z922 114),Z1866,(R (R Z3206 u122 122) u125 125),Z4135⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),Z2117,Z3665⟩,⟨(R u65 Z443 65),Z1503,Z2379,Z3959⟩,⟨Z719,(R Z1654 u92 92),Z2753,Z4070⟩,⟨(R u91 Z979 91),(R u101 Z1895 101),Z3319,(R (R Z4166 u124 124) u127 127)⟩⟩,⟨⟨(R Z163 u12 12),(R u120 Z1215 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3773⟩,⟨Z491,Z1524,(R u15 Z2400 15),(R Z3997 u107 107)⟩,⟨(R u15 Z780 15),(R Z1737 u50 50),(R u120 Z2901 120),Z4093⟩,⟨(R Z1039 u92 92),(R u101 Z1935 101),Z3417,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1081 21),(R u101 Z2000 101),Z3519⟩,⟨(R u15 Z308 15),Z1305,Z2336,Z3900⟩,⟨(R u76 Z602 76),Z1551,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z4022⟩,⟨(R u21 (R u1 Z836 1) 21),Z1818,(R u57 Z3117 57),Z4119⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1131 21),Z2050,Z3632⟩,⟨Z400,(R u21 Z1455 21),Z2358,Z3943⟩,⟨Z674,Z1620,Z2667,Z4041⟩,⟨(R u114 Z927 114),Z1870,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4140 u127 127)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3689⟩,⟨Z466,Z1510,Z2385,Z3983⟩,⟨(R u15 Z728 15),(R Z1658 u92 92),(R u120 (R u114 Z2791 114) 120),(R Z4076 u124 124)⟩,⟨Z995,(R u101 (R Z1904 u69 69) 101),Z3325,Z995⟩⟩,⟨⟨Z177,Z1219,(R u76 Z2267 76),Z3816⟩,⟨(R u76 Z498 76),Z1532,Z2435,(R Z4003 u115 115)⟩,⟨(R u15 Z787 15),(R u114 Z1752 114),(R u120 Z2906 120),Z4100⟩,⟨(R u21 Z1045 21),Z1958,Z3446,(R u21 Z1045 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1103 85),Z2022,Z3545⟩,⟨Z353,(R (R Z1313 u58 58) u154 154),Z2342,Z3906⟩,⟨(R (R u76 Z615 76) u92 92),(R u15 Z1561 15),Z2600,(R Z4027 u115 115)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1839 u44 44) u164 164),Z3158,(R Z4124 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1141 21),Z2055,Z3641⟩,⟨Z404,(R u21 Z1464 21),Z2367,Z3949⟩,⟨Z684,(R (R Z1630 u64 64) u160 160),(R u120 Z2692 120),(R Z4047 u124 124)⟩,⟨Z942,(R u37 Z1879 37),(R (R Z3237 u59 59) u191 191),(R Z4152 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),Z1190,(R (R Z2167 u105 105) u122 122),Z3742⟩,⟨Z478,Z1514,(R u15 Z2389 15),Z3989⟩,⟨(R u15 Z734 15),(R u37 (R u1 Z1677 1) 37),Z2823,Z4080⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1908 37),Z3352,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z182 76),Z1225,(R u37 Z2284 37),Z3823⟩,⟨Z503,Z1538,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4007⟩,⟨Z797,(R u114 Z1758 114),(R u120 Z2910 120),(R Z4104 u107 107)⟩,⟨(R u21 Z1057 21),(R u37 Z1969 37),Z3488,(R u21 Z1057 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1068 85),(R Z1983 u167 167),Z3496⟩,⟨Z190,(R u57 Z1242 57),(R u101 Z2304 101),Z3868⟩,⟨(R u15 Z525 15),Z1543,Z2484,Z4014⟩,⟨Z817,Z1774,(R u57 Z2926 57),(R Z4111 u124 124)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1108 85),(R Z2035 u56 56),Z3560⟩,⟨Z370,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2347,Z3912⟩,⟨(R u15 Z622 15),(R Z1575 u27 27),(R (R Z2616 u59 59) u179 179),(R Z4033 u127 127)⟩,⟨(R Z906 u50 50),Z1857,(R (R Z3183 u58 58) u190 190),(R Z4131 u107 107)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1157 85),(R u57 Z2070 57),Z3651⟩,⟨(R u1 Z420 1),(R u85 Z1487 85),Z2373,Z3955⟩,⟨(R Z697 u142 142),Z1641,(R u37 (R u21 Z2720 21) 37),Z4067⟩,⟨(R u91 Z967 91),(R u101 Z1891 101),(R (R Z3313 u124 124) u127 127),(R Z4160 u127 127)⟩⟩,⟨⟨Z157,(R Z1205 u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3756⟩,⟨(R u76 Z486 76),Z1519,(R u15 Z2395 15),Z3994⟩,⟨(R (R u15 Z745 15) u143 143),Z1723,(R (R Z2858 u115 115) u127 127),Z4086⟩,⟨(R Z1036 u92 92),(R u37 Z1914 37),Z3390,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1077 21),(R u101 Z1995 101),Z3505⟩,⟨Z287,Z1293,Z2332,Z3896⟩,⟨(R u76 Z592 76),Z1547,(R u114 Z2583 114),Z4019⟩,⟨(R u76 Z822 76),Z1788,(R u57 Z3106 57),Z4115⟩⟩,⟨⟨(R u1 Z44 1),Z1128,Z2046,Z3604⟩,⟨(R Z377 u136 136),(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2353,(R Z3917 u127 127)⟩,⟨(R (R Z668 u69 69) u79 79),Z1608,Z2655,Z4038⟩,⟨Z923,Z1867,(R (R Z3207 u122 122) u125 125),Z4136⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1168 85),Z2135,Z3666⟩,⟨(R (R Z455 u89 89) u105 105),Z1504,Z2380,(R Z3960 u127 127)⟩,⟨Z723,(R Z1655 u92 92),(R (R Z2774 u50 50) u56 56),(R Z4072 u115 115)⟩,⟨Z989,(R u101 Z1896 101),Z3321,(R Z4167 u127 127)⟩⟩,⟨⟨(R u76 Z172 76),Z1216,Z2260,Z3774⟩,⟨Z495,Z1527,(R u15 Z2401 15),(R Z3998 u107 107)⟩,⟨(R u15 Z781 15),Z1749,(R u120 Z2902 120),Z4094⟩,⟨(R Z1040 u92 92),(R u101 Z1936 101),Z3418,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1083 21),Z2011,Z3521⟩,⟨(R Z323 u5 5),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2339,Z3901⟩,⟨(R (R u76 Z612 76) u92 92),Z1553,(R u114 (R Z2590 u113 113) 114),Z4023⟩,⟨(R u21 (R u1 Z842 1) 21),Z1819,(R u57 Z3118 57),(R Z4121 u124 124)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1132 21),(R u120 Z2051 120),Z3635⟩,⟨Z401,(R u21 Z1456 21),Z2361,Z3944⟩,⟨Z677,(R (R Z1627 u28 28) u160 160),(R u120 (R u114 Z2685 114) 120),(R Z4043 u115 115)⟩,⟨(R u114 Z929 114),(R u37 Z1873 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4148 u115 115)⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3690⟩,⟨Z469,Z1511,(R u15 Z2386 15),Z3984⟩,⟨(R u15 Z729 15),Z1659,(R u120 (R u114 Z2792 114) 120),Z4077⟩,⟨Z1001,Z1905,Z3327,Z1001⟩⟩,⟨⟨(R u76 Z178 76),(R u120 Z1221 120),(R (R Z2270 u107 107) u124 124),Z3817⟩,⟨(R u76 Z499 76),Z1533,Z2437,(R Z4004 u115 115)⟩,⟨Z791,Z1753,(R u120 Z2907 120),(R Z4101 u127 127)⟩,⟨(R u21 Z1046 21),(R u37 Z1959 37),Z3449,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1104 85),Z2026,Z3547⟩,⟨Z354,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2343,Z3907⟩,⟨(R (R u76 Z616 76) u92 92),Z1562,Z2606,Z4028⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1842 u44 44) u164 164),Z3168,(R (R Z4126 u107 107) u115 115)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1142 21),(R u120 Z2056 120),Z3642⟩,⟨Z405,(R u21 Z1467 21),Z2368,Z3950⟩,⟨Z687,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2700,Z4048⟩,⟨Z943,(R u37 Z1885 37),(R u120 Z3304 120),(R (R Z4153 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z129 65),Z1193,(R (R Z2168 u105 105) u122 122),Z3743⟩,⟨Z479,Z1515,Z2390,Z3990⟩,⟨(R u15 Z735 15),(R u37 (R u1 Z1678 1) 37),Z2824,Z4082⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1910 37),Z3359,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z183,(R u120 Z1226 120),(R u37 Z2285 37),Z3824⟩,⟨Z504,Z1539,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4008⟩,⟨(R Z803 u12 12),Z1760,(R u120 Z2911 120),Z4105⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z3489,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1073 85),(R u101 Z1985 101),Z3498⟩,⟨Z247,(R u57 Z1245 57),(R u101 Z2311 101),Z3870⟩,⟨(R u15 Z530 15),Z1544,Z2486,(R Z4015 u127 127)⟩,⟨Z819,Z1775,(R u57 Z2927 57),Z4112⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1110 85),(R u120 Z2043 120),Z3598⟩,⟨Z371,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2348,Z3913⟩,⟨(R u15 Z634 15),(R u91 Z1580 91),(R (R Z2618 u59 59) u179 179),Z4035⟩,⟨(R Z908 u50 50),Z1859,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z4132 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1159 85),(R u57 Z2076 57),Z3661⟩,⟨(R Z429 u137 137),Z1500,Z2374,Z3956⟩,⟨Z705,Z1647,(R u101 (R u85 Z2736 85) 101),Z4068⟩,⟨Z968,(R u101 Z1892 101),Z3317,(R Z4161 u127 127)⟩⟩,⟨⟨Z160,(R Z1206 u56 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3765⟩,⟨(R u76 Z488 76),Z1520,(R u15 Z2398 15),Z3995⟩,⟨(R (R u15 Z748 15) u143 143),Z1727,(R u120 Z2899 120),(R Z4090 u115 115)⟩,⟨(R Z1037 u92 92),(R u37 Z1915 37),Z3412,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1078 21),(R u101 Z1996 101),Z3506⟩,⟨(R Z296 u69 69),Z1294,Z2333,Z3898⟩,⟨(R u76 Z596 76),Z1548,(R u114 Z2586 114),Z4020⟩,⟨Z823,(R (R Z1812 u107 107) u115 115),(R u57 Z3111 57),(R Z4117 u115 115)⟩⟩,⟨⟨(R u1 Z45 1),Z1129,(R u120 Z2047 120),Z3609⟩,⟨(R Z379 u136 136),(R u21 Z1449 21),Z2354,Z3941⟩,⟨(R (R Z670 u69 69) u79 79),Z1609,Z2656,Z4039⟩,⟨(R u114 Z924 114),Z1868,(R (R Z3209 u122 122) u125 125),(R Z4138 u124 124)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1169 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3668⟩,⟨Z459,Z1506,Z2382,Z3981⟩,⟨(R u15 Z725 15),Z1656,(R (R Z2776 u50 50) u56 56),Z4073⟩,⟨Z990,(R u101 Z1898 101),Z3322,Z990⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1217 120),(R u76 Z2262 76),Z3810⟩,⟨(R u76 Z496 76),Z1529,(R u15 Z2402 15),Z3999⟩,⟨(R u15 Z785 15),(R u114 Z1750 114),(R u120 Z2903 120),(R Z4098 u124 124)⟩,⟨(R Z1041 u92 92),(R u101 Z1938 101),Z3420,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1085 21),Z2016,Z3524⟩,⟨Z336,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2340,Z3903⟩,⟨(R u76 Z613 76),(R u15 Z1556 15),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R Z4024 u107 107)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1822,(R u57 Z3124 57),Z4122⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1133 21),Z2052,Z3637⟩,⟨Z402,(R u21 Z1458 21),Z2362,Z3946⟩,⟨Z678,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 (R u114 Z2686 114) 120),Z4044⟩,⟨Z930,(R u37 Z1875 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4149 u115 115)⟩⟩,⟨⟨(R u65 Z118 65),Z1187,(R (R Z2164 u105 105) u122 122),Z3694⟩,⟨Z476,Z1512,Z2387,Z3987⟩,⟨(R u15 Z730 15),(R u37 (R u1 Z1666 1) 37),(R u114 Z2797 114),(R Z4078 u127 127)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1906 37),Z3328,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z179,Z1222,Z2276,Z3820⟩,⟨(R u76 Z500 76),Z1536,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4005⟩,⟨Z792,(R u114 Z1754 114),(R u120 Z2908 120),(R Z4102 u127 127)⟩,⟨(R u21 Z1050 21),(R u37 Z1960 37),Z3471,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1105 85),Z2029,Z3551⟩,⟨Z359,Z1331,Z2344,(R Z3908 u107 107)⟩,⟨(R (R u76 Z617 76) u92 92),(R u15 Z1563 15),Z2610,Z4029⟩,⟨Z883,(R (R Z1843 u44 44) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4127 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),(R u120 Z2057 120),Z3644⟩,⟨Z406,(R Z1470 u157 157),Z2369,(R Z3951 u107 107)⟩,⟨Z689,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),(R Z4049 u127 127)⟩,⟨Z946,(R u37 (R Z1888 u5 5) 37),(R u120 Z3305 120),(R Z4157 u124 124)⟩⟩,⟨⟨Z139,Z1194,(R Z2169 u122 122),Z3745⟩,⟨(R Z480 u12 12),Z1516,(R u15 Z2391 15),Z3991⟩,⟨(R u15 Z736 15),(R u101 (R u65 Z1692 65) 101),(R Z2829 u56 56),(R Z4083 u107 107)⟩,⟨Z1016,(R u37 Z1911 37),Z3375,Z1016⟩⟩,⟨⟨(R u76 Z184 76),(R u120 Z1227 120),(R u37 Z2287 37),Z3825⟩,⟨Z505,Z1540,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4011 u124 124)⟩,⟨(R u76 Z814 76),Z1765,(R u57 Z2923 57),(R Z4107 u115 115)⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),Z3491,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),Z3500⟩,⟨(R Z272 u5 5),(R Z1256 u27 27),Z2329,Z3871⟩,⟨(R u91 (R u76 Z541 76) 91),Z1545,Z2487,(R Z4016 u127 127)⟩,⟨(R u76 Z820 76),Z1782,(R u57 Z2928 57),(R Z4113 u127 127)⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1111 85),Z2044,Z3601⟩,⟨(R Z375 u136 136),(R (R Z1339 u89 89) u122 122),Z2349,(R Z3915 u124 124)⟩,⟨(R Z643 u5 5),(R u91 Z1584 91),(R (R Z2619 u59 59) u179 179),Z4036⟩,⟨Z920,Z1865,(R (R Z3205 u122 122) u125 125),(R Z4134 u115 115)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1166 85),(R u57 Z2080 57),Z3663⟩,⟨(R u65 Z434 65),Z1501,Z2377,(R Z3958 u124 124)⟩,⟨Z718,(R Z1653 u92 92),(R u101 (R u85 Z2742 85) 101),(R Z4069 u107 107)⟩,⟨(R u91 Z970 91),(R u101 Z1894 101),Z3318,(R Z4165 u124 124)⟩⟩,⟨⟨(R Z162 u12 12),Z1213,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3769⟩,⟨(R u76 Z489 76),Z1521,Z2399,Z3996⟩,⟨Z777,(R Z1735 u50 50),(R u120 Z2900 120),Z4092⟩,⟨Z1038,(R u101 Z1933 101),Z3415,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1080 21),(R u101 Z1997 101),Z3517⟩,⟨(R Z298 u69 69),Z1296,Z2335,Z3899⟩,⟨(R u76 Z600 76),Z1550,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z4021⟩,⟨Z830,(R (R Z1817 u107 107) u115 115),(R u57 Z3112 57),Z4118⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1130 21),Z2048,Z3613⟩,⟨Z392,(R u21 Z1452 21),Z2356,Z3942⟩,⟨Z671,Z1614,Z2657,(R Z4040 u107 107)⟩,⟨(R u114 Z925 114),Z1869,(R Z3210 u122 122),Z4139⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1170 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3670⟩,⟨Z465,Z1507,Z2383,Z3982⟩,⟨(R u15 Z727 15),(R Z1657 u92 92),(R u120 (R u114 Z2790 114) 120),Z4074⟩,⟨Z992,(R u101 Z1901 101),Z3323,Z992⟩⟩,⟨⟨(R u76 Z176 76),(R u120 Z1218 120),(R u76 Z2264 76),Z3811⟩,⟨(R u76 Z497 76),Z1530,(R (R (R Z2434 u79 79) u107 107) u127 127),Z4000⟩,⟨(R u15 Z786 15),Z1751,(R u120 Z2904 120),Z4099⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),Z3445,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1102 u150 150),Z2020,Z3525⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2341,Z3905⟩,⟨(R (R u76 Z614 76) u92 92),Z1557,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4025⟩,⟨(R u21 (R u1 Z849 1) 21),Z1824,Z3129,(R Z4123 u127 127)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1140 21),(R u120 Z2054 120),Z3639⟩,⟨Z403,(R u21 Z1462 21),Z2366,Z3948⟩,⟨Z683,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u114 Z2689 114),Z4045⟩,⟨Z936,(R u37 Z1876 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z4151 u115 115) u124 124)⟩⟩,⟨⟨(R u65 Z126 65),Z1188,(R (R Z2166 u105 105) u122 122),Z3696⟩,⟨Z477,Z1513,Z2388,Z3988⟩,⟨(R u15 Z731 15),(R u37 (R u1 Z1672 1) 37),Z2806,Z4079⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1907 37),Z3351,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z181 76),(R u120 Z1223 120),(R u37 Z2278 37),Z3821⟩,⟨(R u76 Z501 76),Z1537,(R (R Z2457 u44 44) u176 176),Z4006⟩,⟨Z793,(R u114 Z1755 114),(R u120 Z2909 120),Z4103⟩,⟨(R u21 Z1053 21),(R u37 Z1961 37),Z3475,(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1106 85),(R Z2032 u56 56),Z3557⟩,⟨Z363,(R (R Z1335 u89 89) u92 92),Z2345,Z3909⟩,⟨(R u15 Z619 15),(R u15 Z1569 15),Z2613,(R Z4031 u124 124)⟩,⟨Z894,(R (R Z1844 u44 44) u164 164),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4128 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1154 u151 151),Z2059,Z3645⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2371,Z3952⟩,⟨Z690,Z1635,(R u37 (R u21 Z2716 21) 37),Z4065⟩,⟨(R Z957 u27 27),(R u101 Z1889 101),Z3306,Z4158⟩⟩,⟨⟨Z141,Z1196,Z2181,Z3746⟩,⟨(R Z481 u12 12),Z1517,(R u15 Z2392 15),Z3992⟩,⟨(R u15 Z741 15),(R u101 (R u65 Z1698 65) 101),(R Z2830 u56 56),(R Z4084 u107 107)⟩,⟨Z1019,(R u37 Z1912 37),Z3385,Z1019⟩⟩,⟨⟨(R u76 Z185 76),(R u120 Z1228 120),(R u37 Z2296 37),Z3854⟩,⟨Z510,Z1541,Z2482,(R Z4012 u124 124)⟩,⟨(R u76 Z815 76),Z1770,(R u57 Z2924 57),Z4108⟩,⟨(R u85 Z1064 85),(R u37 Z1972 37),Z3493,(R u85 Z1064 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
