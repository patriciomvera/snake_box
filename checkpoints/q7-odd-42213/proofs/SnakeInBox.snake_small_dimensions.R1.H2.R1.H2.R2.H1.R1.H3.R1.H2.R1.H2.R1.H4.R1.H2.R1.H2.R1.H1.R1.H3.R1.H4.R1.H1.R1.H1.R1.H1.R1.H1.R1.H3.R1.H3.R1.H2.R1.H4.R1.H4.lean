import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13422362691) (lf 286725) (lf 286725)) (lf 12685025453) (lf 15101206735) (lf 3244315)) (node (lf 1171471) (lf 1396149973036613654) (lf 53332555702301) (lf 3490121)) (node (lf 270359) (lf 34638307647519) (lf 1941739) (lf 3506553)) (node (lf 811043) (lf 56630151012359) (lf 2023607) (lf 12214255651))) (node (node (node (lf 4630814725) (lf 16644595832) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 6107619411) (lf 3162411)) (node (lf 7674566190327676371080) (lf 136352328237224) (lf 1761487) (lf 3539285)) (node (lf 1286173) (lf 105015642808479) (lf 1648378493627121710) (lf 9664225296)) (node (lf 56628003282983) (lf 630851) (lf 8389615677) (lf 109962437656616))) (node (node (node (lf 10134560903) (lf 14227955796) (lf 10134560903) (lf 10134560903)) (lf 11879702673) (lf 134154915848388) (lf 3506485)) (node (lf 434205) (lf 68723839311931) (lf 1876069) (lf 3514795)) (node (lf 10671579279) (lf 565315) (lf 811059) (lf 105563585773596)) (node (lf 1384489) (lf 1679437) (lf 8120967233) (lf 117659824472116))) (node (node (node (lf 92918464454791) (lf 138553498501216) (lf 92918464454791) (lf 92918464454791)) (lf 12550840499) (lf 136903762026697) (lf 3375425)) (node (lf 5838659591) (lf 106115557138589) (lf 1892521) (lf 3211631)) (node (lf 88521357631633) (lf 97926681115943859833552900) (lf 1728691) (lf 100066161770526)) (node (lf 876591) (lf 7449747535) (lf 3514795) (lf 126456051843126)))) (node (node (node (node (lf 1106053) (lf 14362001475) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 15101206733) (lf 3522847)) (node (lf 87420906365063) (lf 12282405033) (lf 15101288663) (lf 3244363)) (node (lf 153933775552520) (lf 106115691405495) (lf 1941613) (lf 3391869)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 3080313) (lf 14362001443))) (node (node (node (lf 13221601413) (lf 117661166649416) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 14698586323) (lf 3309867)) (node (lf 7674638256168252833928) (lf 4228341787) (lf 1008926177661403294) (lf 3490135)) (node (lf 103364831715482) (lf 7084410014100092207262) (lf 16040714415) (lf 117657408552976)) (node (lf 56628540203047) (lf 745539) (lf 14020088513050138345532) (lf 125355600674856))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 1540278906820018198) (lf 3473719)) (node (lf 696373) (lf 68723839311917) (lf 1603340847750348836) (lf 3457381)) (node (lf 35736342749213) (lf 1614019) (lf 2056437) (lf 116558702215196)) (node (lf 26940786647049) (lf 7315497029) (lf 1729450434685042752) (lf 12080472116))) (node (node (node (lf 900812293645844612) (lf 138553766936676) (lf 900812293645844612) (lf 900812293645844612)) (lf 1482805) (lf 8255152219) (lf 3178821)) (node (lf 47830836371463) (lf 139101174472861) (lf 1876137) (lf 3342703)) (node (lf 123705863954577) (lf 117111478853765) (lf 16712114357) (lf 109961766567966)) (node (lf 1532077) (lf 1712335) (lf 3178765) (lf 12885450816)))) (node (node (node (node (lf 1597575) (lf 15301640259) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 123709085524113) (lf 3227943)) (node (lf 113811198828687) (lf 16711606441) (lf 1843415) (lf 3178833)) (node (lf 50031738740763) (lf 106115691372703) (lf 16980484325) (lf 3211649)) (node (lf 88253503491431971867082756) (lf 1646665) (lf 8389615675) (lf 1925155))) (node (node (node (lf 2617319431) (lf 13422649416) (lf 2617319431) (lf 2617319431)) (lf 35737416605737) (lf 1744981) (lf 3244337)) (node (lf 1812127763) (lf 12819341499) (lf 6510223393) (lf 3490139)) (node (lf 1302559) (lf 4362477601) (lf 1958125) (lf 15771762704)) (node (lf 88859811120685952352403462) (lf 1679555) (lf 139105000063164) (lf 136350717116456))) (node (node (node (lf 4899020807) (lf 15772336214) (lf 4899020807) (lf 4899020807)) (lf 1466419) (lf 14430036119) (lf 3522875)) (node (lf 1237015) (lf 95509714830349899516968988) (lf 1612349146651181126) (lf 3457383)) (node (lf 6509830175) (lf 1613893) (lf 2056439) (lf 126454307012636)) (node (lf 1333091880732491784) (lf 15906513101) (lf 3227907) (lf 105565330604086))) (node (node (node (lf 95118293082253) (lf 138553901154406) (lf 95118293082253) (lf 95118293082253)) (lf 16443154597) (lf 53332555817045) (lf 3342661)) (node (lf 100615985488019) (lf 139100905906333) (lf 2039977) (lf 3506547)) (node (lf 123708011454621) (lf 8412634141899923931268) (lf 16443547861) (lf 125354929586206)) (node (lf 128655344124076) (lf 1712209) (lf 3277077) (lf 117660629778496)))) (node (node (node (node (lf 73733) (lf 876611) (lf 73733) (lf 73733)) (lf 4228243495) (lf 1728595) (lf 3424553)) (node (lf 44533509529617) (lf 16711688361) (lf 1843359) (lf 3342673)) (node (lf 102815008792731) (lf 12953575583) (lf 15906480301) (lf 92368640737296)) (node (lf 1026915284316102788) (lf 1477224663142154248) (lf 16980598971) (lf 100066832859176))) (node (node (node (lf 4764917767) (lf 117661971955796) (lf 4764917767) (lf 4764917767)) (lf 11215908654132681342992) (lf 118761551708356) (lf 3309875)) (node (lf 434195) (lf 16845856923) (lf 123709555343520) (lf 3375457)) (node (lf 10551816850933027127310) (lf 12953559217) (lf 130857723101360) (lf 10469269532)) (node (lf 127005338427527) (lf 1925327) (lf 137455464202430) (lf 12080144436))) (node (node (node (lf 40134925950981) (lf 126458870415456) (lf 40134925950981) (lf 40134925950981)) (lf 3959873587) (lf 136903762043093) (lf 3211583)) (node (lf 2080563207) (lf 103916399665309) (lf 9076870067985174806694) (lf 3195245)) (node (lf 6509830173) (lf 55531042086981) (lf 2056403) (lf 138548935098396)) (node (lf 368675) (lf 15906480269) (lf 3326211) (lf 116560447045686))) (node (node (node (lf 112711552835717) (lf 16913358972) (lf 112711552835717) (lf 112711552835717)) (lf 34638307581975) (lf 53332555767885) (lf 3342663)) (node (lf 118209782210711) (lf 35738356244535) (lf 893035) (lf 3408249)) (node (lf 1008911880453079196) (lf 56630687899719) (lf 16712130775) (lf 136350046027806)) (node (lf 7315267629) (lf 53331750395921) (lf 3424537) (lf 12885778496))))) (node (node (node (node (node (lf 548869) (lf 13423370312) (lf 548869) (lf 548869)) (lf 15906250925) (lf 14027448465) (lf 3277083)) (node (lf 43432789794823) (lf 12282290327) (lf 68725987057693) (lf 3539273)) (node (lf 188425) (lf 11732417495893935570990) (lf 1958123) (lf 3539321)) (node (lf 1351717) (lf 56630687883271) (lf 16577781943) (lf 12885426211))) (node (node (node (lf 9463472261) (lf 16912449603) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 5839151123) (lf 3195179)) (node (lf 7674638247921714299016) (lf 136352328220840) (lf 14430101663) (lf 3359063)) (node (lf 4093878299) (lf 12819292335) (lf 1958119) (lf 13087408144)) (node (lf 30239321546759) (lf 745549) (lf 8389501021) (lf 116559507521576))) (node (node (node (lf 11208302727) (lf 15772319828) (lf 11208302727) (lf 11208302727)) (lf 11879686313) (lf 1761367) (lf 3522869)) (node (lf 696349) (lf 68723570860085) (lf 1603340847750594628) (lf 3539297)) (node (lf 7010483411371519295630) (lf 581699) (lf 679987) (lf 10469531676)) (node (lf 26940786663461) (lf 5436448837) (lf 211114555015264) (lf 123157382692916))) (node (node (node (lf 110510650499207) (lf 126459138850916) (lf 110510650499207) (lf 110510650499207)) (lf 12148170899) (lf 136904298930377) (lf 3440961)) (node (lf 5838921751) (lf 139101174472885) (lf 16711999657) (lf 3260783)) (node (lf 106113677910173) (lf 117111747322053) (lf 9224480056518695862450) (lf 105563719991326)) (node (lf 876603) (lf 5436465167) (lf 3547567) (lf 15772074038)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 123709085556881) (lf 3178789)) (node (lf 96216999387271) (lf 16711606453) (lf 1843419) (lf 3260747)) (node (lf 32437673631771) (lf 106115691405471) (lf 68726792429645) (lf 3416479)) (node (lf 55528088969221) (lf 127007486173319) (lf 2040025) (lf 15033172003))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 14295916691) (lf 3326251)) (node (lf 188435) (lf 8254906427) (lf 1843297) (lf 3539287)) (node (lf 846764701413228684) (lf 1581121) (lf 16040911055) (lf 123154966773776)) (node (lf 56628540137479) (lf 876635) (lf 139105000128748) (lf 126455112319016))) (node (node (node (lf 13355901063) (lf 125358687682646) (lf 13355901063) (lf 13355901063)) (lf 12953460905) (lf 188022327394326) (lf 3506487)) (node (lf 5704687645) (lf 68723839311901) (lf 130307497435301) (lf 3539301)) (node (lf 53328528793629) (lf 1630403) (lf 2007267) (lf 117658213859356)) (node (lf 1333091880732508196) (lf 5167947789) (lf 3162371) (lf 15772057652))) (node (node (node (lf 9887797121271134789636) (lf 15435915366) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4094074917) (lf 12765696388745191374874) (lf 3195205)) (node (lf 47832447049751) (lf 103915996946589) (lf 16711983305) (lf 3482023)) (node (lf 123708011454623) (lf 125908377247941) (lf 16980549861) (lf 116558836432926)) (node (lf 1532079) (lf 1695943) (lf 3211535) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 15302418532) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 14027399313) (lf 3309863)) (node (lf 927837190414786694) (lf 12953493673) (lf 15101255839) (lf 3211601)) (node (lf 10404368998033204142098) (lf 12953575607) (lf 15906676941) (lf 3244417)) (node (lf 88255274414894044026257412) (lf 40136939708425) (lf 8255135803) (lf 16643981347))) (node (node (node (lf 4764803079) (lf 15772221512) (lf 4764803079) (lf 4764803079)) (lf 26941055115281) (lf 6241820741) (lf 3309873)) (node (lf 10403111059) (lf 12685107379) (lf 1585320401323032608) (lf 3244381)) (node (lf 86440483642843358226989070) (lf 11806208975238779502624) (lf 1958065) (lf 136349106503696)) (node (lf 100617059377319) (lf 1794253) (lf 1139548161054703804) (lf 138549740404776))) (node (node (node (lf 40134925950983) (lf 136353804124246) (lf 40134925950983) (lf 40134925950983)) (lf 3691421747) (lf 9076770979996205891734) (lf 3244349)) (node (lf 2080563219) (lf 106115557187765) (lf 1612349146651181094) (lf 3506535)) (node (lf 53330676293663) (lf 55530505183301) (lf 2023635) (lf 10469859356)) (node (lf 1384613) (lf 14027432077) (lf 3252619) (lf 12214362166))) (node (node (node (lf 112710479126669) (lf 16643981419) (lf 112710479126669) (lf 112710479126669)) (lf 1098981675319574692) (lf 68725987057755) (lf 3211591)) (node (lf 118208171532435) (lf 7084401006900703232156) (lf 1646761) (lf 3539315)) (node (lf 123708011454609) (lf 1630279) (lf 16443547829) (lf 126454441230366)) (node (lf 1417261) (lf 53331750412361) (lf 3277079) (lf 123158187999296)))) (node (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 5839167571) (lf 3457321)) (node (lf 82209907356971112272592904) (lf 105565331554472) (lf 1794263) (lf 3375445)) (node (lf 981871590655615122) (lf 105015911309471) (lf 139104127590605) (lf 98965710602256)) (node (lf 1026919682362613892) (lf 1477224663142137864) (lf 2056411) (lf 105564391079976))) (node (node (node (lf 4765048839) (lf 123159530176596) (lf 4765048839) (lf 4765048839)) (lf 11879702697) (lf 134154915848402) (lf 3375413)) (node (lf 696339) (lf 9224227824150620029082) (lf 1859683) (lf 3440993)) (node (lf 10551816850933027094542) (lf 12953559201) (lf 1007715) (lf 92369446043676)) (node (lf 127005875298439) (lf 1794243) (lf 8389599329) (lf 13087703092))) (node (node (node (lf 2751602697) (lf 15033262176) (lf 2751602697) (lf 2751602697)) (lf 3691405331) (lf 136904298930391) (lf 3244351)) (node (lf 3691241495) (lf 139100906021045) (lf 1892581) (lf 3244397)) (node (lf 4362346513) (lf 55531042021381) (lf 2056371) (lf 10603487262)) (node (lf 483373) (lf 1062963875027648652) (lf 3350935) (lf 117659958689846))) (node (node (node (lf 112711552966797) (lf 138555109113976) (lf 112711552966797) (lf 112711552966797)) (lf 1396149973036711974) (lf 68725987057749) (lf 3375433)) (node (lf 118209782145159) (lf 35738356211759) (lf 909419) (lf 3424633)) (node (lf 303139) (lf 47833655336967) (lf 16712130743) (lf 138549069316126)) (node (lf 4094009381) (lf 53331750363153) (lf 3473689) (lf 15772155968))))) (node (node (node (node (node (lf 286727) (lf 14227767363) (lf 286727) (lf 286727)) (lf 11611185293) (lf 123709085556937) (lf 3359007)) (node (lf 9961593105863934074886) (lf 9076653868811560468630) (lf 68725718556749) (lf 3162443)) (node (lf 2214780937) (lf 11732417495893935505438) (lf 1925347) (lf 3187075)) (node (lf 29140078370853) (lf 98530627489893313900199942) (lf 16577650871) (lf 13422362659))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 6107586579) (lf 3244331)) (node (lf 7674638256168252850316) (lf 1531963) (lf 1761439) (lf 3408215)) (node (lf 846764701413228684) (lf 12819292319) (lf 16040911023) (lf 109960827043856)) (node (lf 56628540153895) (lf 647235) (lf 8389500989) (lf 117659019165736))) (node (node (node (lf 10134610055) (lf 136353669906516) (lf 10134610055) (lf 10134610055)) (lf 106114751766673) (lf 188022327492678) (lf 3359031)) (node (lf 434181) (lf 35738221977645) (lf 1603340847750594596) (lf 3375461)) (node (lf 1318945) (lf 680003) (lf 1666398938913718322) (lf 13087506460)) (node (lf 22542605918217) (lf 7315529805) (lf 211114555015232) (lf 125356405981236))) (node (node (node (lf 92918464454789) (lf 15772450916) (lf 92918464454789) (lf 92918464454789)) (lf 12550856883) (lf 1117012018962530504) (lf 3522881)) (node (lf 30238650327059) (lf 106115557073053) (lf 2040037) (lf 3285391)) (node (lf 123705863954589) (lf 112713432342661) (lf 16980582645) (lf 10603749406)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 3383707) (lf 136351656640566)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 14027432081) (lf 3309861)) (node (lf 96217938927759) (lf 12953510057) (lf 15101288607) (lf 3293515)) (node (lf 50029859676187) (lf 12953575611) (lf 68726792429613) (lf 3383707)) (node (lf 55528894341157) (lf 127008023044231) (lf 2056315) (lf 15301640227))) (node (node (node (lf 1105927) (lf 125357748158536) (lf 1105927) (lf 1105927)) (lf 35737416622121) (lf 14430134419) (lf 3178801)) (node (lf 221203) (lf 3959840795) (lf 6510321745) (lf 3359067)) (node (lf 103364630364300) (lf 35738356162593) (lf 16040911023) (lf 126453501706256)) (node (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 1139548161054703804) (lf 11275165736))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 11879653521) (lf 14564384967) (lf 3522871)) (node (lf 5704687621) (lf 68723570810925) (lf 9003074083391570215076) (lf 3359079)) (node (lf 2214846481) (lf 1728707) (lf 2007251) (lf 123155772080156)) (node (lf 1333088032240467976) (lf 7315628109) (lf 3187075) (lf 136351522422836))) (node (node (node (lf 86321394720901) (lf 15772467302) (lf 86321394720901) (lf 86321394720901)) (lf 1387141674136125476) (lf 1794203) (lf 3227973)) (node (lf 47832446984199) (lf 139100905971885) (lf 16711983273) (lf 3359091)) (node (lf 106113677893777) (lf 117111747289221) (lf 16980549845) (lf 117658348077086)) (node (lf 1925295) (lf 1958095) (lf 3293455) (lf 109964048269376)))) (node (node (node (node (lf 106662426886276) (lf 15435874371) (lf 106662426886276) (lf 106662426886276)) (lf 3288719375) (lf 15101206673) (lf 3375401)) (node (lf 927837191354310790) (lf 16711688373) (lf 1843407) (lf 3244369)) (node (lf 10404369013426366930962) (lf 106115691307167) (lf 16980484301) (lf 3309953)) (node (lf 99517413499013) (lf 1477224663142154308) (lf 2072827) (lf 16912449571))) (node (node (node (lf 4764852231) (lf 136352864600136) (lf 4764852231) (lf 4764852231)) (lf 35737416572945) (lf 1531274456545771588) (lf 3326257)) (node (lf 945853788618670227) (lf 12685107355) (lf 15101272225) (lf 3277149)) (node (lf 10551681742394114621454) (lf 12953575613) (lf 1941713) (lf 138548129792016)) (node (lf 100617059360903) (lf 1925325) (lf 139104597409980) (lf 100067638165556))) (node (node (node (lf 2751537157) (lf 138552827412566) (lf 2751537157) (lf 2751537157)) (lf 3959857203) (lf 123709622509781) (lf 3277117)) (node (lf 3691175955) (lf 106115557187741) (lf 13208364209366475784230) (lf 3539303)) (node (lf 2214830097) (lf 55531042054213) (lf 2023603) (lf 15771861020)) (node (lf 1384585) (lf 15906480325) (lf 3260675) (lf 13087719478))) (node (node (node (lf 112711552868493) (lf 16644923512) (lf 112711552868493) (lf 112711552868493)) (lf 1499191) (lf 53332555816989) (lf 3260743)) (node (lf 118209782145171) (lf 9298023808194401697964) (lf 16711753897) (lf 3252619)) (node (lf 864779649745649808) (lf 47834058006599) (lf 16443416757) (lf 10604077086)) (node (lf 3288703013) (lf 53331750412305) (lf 3375385) (lf 125357211287616)))) (node (node (node (node (lf 303109) (lf 1597547) (lf 303109) (lf 303109)) (lf 7449600047) (lf 6107603027) (lf 3506473)) (node (lf 82209907429036952849055752) (lf 136352328237236) (lf 14698602655) (lf 3391829)) (node (lf 981886983818403986) (lf 12819325111) (lf 9298226494919463764140) (lf 100065222246416)) (node (lf 1368103) (lf 14564270217) (lf 2056379) (lf 11274838056))) (node (node (node (lf 79187223900077411688054791) (lf 125358553464916) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106114751783057) (lf 1098997070630109380) (lf 3391797)) (node (lf 5704687635) (lf 1548349) (lf 6913040483) (lf 3473761)) (node (lf 10805829783) (lf 869299194305052832) (lf 1007667) (lf 98966515908636)) (node (lf 1035923583082487942) (lf 1925339) (lf 8389599297) (lf 109963242962996))) (node (node (node (lf 4899086345) (lf 15772418144) (lf 4899086345) (lf 4899086345)) (lf 92484965266054652776169490) (lf 123709622493385) (lf 3277119)) (node (lf 5838725143) (lf 139100906021021) (lf 2040039) (lf 3342701)) (node (lf 6509830161) (lf 97926090784102505085681668) (lf 1859795) (lf 92369580261406)) (node (lf 385059) (lf 1695823) (lf 3416479) (lf 123157516910646))) (node (node (lf 918828891648401540) (lf 1396149973036711958) (lf 53332555767837) (lf 3408201)) (node (lf 819742003734659206) (lf 35738356211743) (lf 876643) (lf 3449251)) (node (lf 319523) (lf 56629748359175) (lf 2023655) (lf 11274616867)) (node (lf 7315234853) (lf 12396576851988690042896) (lf 3490073) (lf 136352327729216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228676692) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 14027432137) (lf 3490079)) (node (lf 9961593105864873598982) (lf 12953510069) (lf 105181121517887267174711324) (lf 3195211)) (node (lf 270345) (lf 11732412989545260630046) (lf 2056427) (lf 3219847)) (node (lf 55528357437477) (lf 98531217785703672605851654) (lf 2039929) (lf 14227767331))) (node (node (node (lf 11074117765) (lf 116561655005256) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 14430150867) (lf 3260715)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 1695903) (lf 3473751)) (node (lf 87971467575436) (lf 12819226783) (lf 1958063) (lf 116557896908816)) (node (lf 56627600613383) (lf 745551) (lf 8389369917) (lf 123156577386536))) (node (node (node (lf 11208351879) (lf 138552693194836) (lf 11208351879) (lf 11208351879)) (lf 12953460909) (lf 188022327492630) (lf 3408183)) (node (lf 696325) (lf 68723839311925) (lf 1603336999258325028) (lf 3391845)) (node (lf 2214846493) (lf 811075) (lf 2023669) (lf 109961632350236)) (node (lf 26940786663433) (lf 6241755205) (lf 211114554818624) (lf 126455917625396))) (node (node (node (lf 110510650499205) (lf 136354743648356) (lf 110510650499205) (lf 110510650499205)) (lf 12282388627) (lf 1117015867454570696) (lf 3547567)) (node (lf 47832446984211) (lf 139101174472877) (lf 1876169) (lf 3309935)) (node (lf 106113677910161) (lf 125908377215173) (lf 16712114389) (lf 13087522846)) (node (lf 1433773) (lf 5302181903) (lf 3490055) (lf 138550679928886)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 15101206729) (lf 3211559)) (node (lf 96217938911367) (lf 16711688375) (lf 15101255887) (lf 3342667)) (node (lf 50029859659795) (lf 106115691372719) (lf 13429788191944845393964) (lf 3178881)) (node (lf 55528894275589) (lf 7896134315035445444742) (lf 8389615707) (lf 15435874339))) (node (node (node (lf 1543577607) (lf 126457259802696) (lf 1543577607) (lf 1543577607)) (lf 26941189333009) (lf 8043744303020015894674) (lf 3211569)) (node (lf 679955) (lf 94905178124558541550665754) (lf 6510321697) (lf 3391835)) (node (lf 103364831715468) (lf 4362592305) (lf 16040714415) (lf 9664552976)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 139105000128700) (lf 15771959336))) (node (node (node (lf 2751537159) (lf 14362173526) (lf 2751537159) (lf 2751537159)) (lf 12953460881) (lf 14564384919) (lf 3359035)) (node (lf 10182981059645553131524) (lf 95509714816837451367415836) (lf 1892455) (lf 3408231)) (node (lf 4362346527) (lf 1859779) (lf 2007219) (lf 125354795368476)) (node (lf 1333091880732508168) (lf 14027432133) (lf 3195139) (lf 138550545711156))) (node (node (node (lf 112709673787525) (lf 136354877866086) (lf 112709673787525) (lf 112709673787525)) (lf 12685058213) (lf 16846119067) (lf 3293509)) (node (lf 84023517546408279781031942) (lf 139100905971869) (lf 2040009) (lf 3391859)) (node (lf 123705863938193) (lf 125908377182341) (lf 16980549813) (lf 123155906297886)) (node (lf 1925307) (lf 1695887) (lf 3522833) (lf 116561118134336)))) (node (node (node (node (lf 1089541) (lf 15436636262) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 8265082710607389065360) (lf 3408169)) (node (lf 26939175854089) (lf 16711590057) (lf 15101190303) (lf 3293521)) (node (lf 87421711769747) (lf 12953575599) (lf 16980484269) (lf 86871082516496)) (node (lf 810742502202318980) (lf 1477220814650114056) (lf 16980599003) (lf 98967321215016))) (node (node (node (lf 2617434119) (lf 138551887888456) (lf 2617434119) (lf 2617434119)) (lf 11215841098488869093392) (lf 1098997070630109380) (lf 3277107)) (node (lf 237587) (lf 12819325083) (lf 15101206689) (lf 3318163)) (node (lf 10551816850933027127318) (lf 12953575601) (lf 1941681) (lf 86871887822876)) (node (lf 127005875364007) (lf 1695939) (lf 1958079) (lf 105565196386356))) (node (node (node (lf 4899020805) (lf 125359358771296) (lf 4899020805) (lf 4899020805)) (lf 3557187603) (lf 119311441764553) (lf 3162431)) (node (lf 5838659603) (lf 139101174472891) (lf 1612345298024710182) (lf 3178861)) (node (lf 4362346525) (lf 55530236715013) (lf 2056419) (lf 136349911810076)) (node (lf 385069) (lf 13758931085) (lf 3293443) (lf 109963377180726))) (node (node (node (lf 112710479093893) (lf 16912449643) (lf 112710479093893) (lf 112710479093893)) (lf 30239992635415) (lf 68725718605909) (lf 3293511)) (node (lf 100615985488007) (lf 1564735) (lf 1117019166727536808) (lf 3375481)) (node (lf 1008894837821505680) (lf 56630151028807) (lf 2040055) (lf 15771877406)) (node (lf 4094042157) (lf 53331750395977) (lf 3408153) (lf 126456722931776)))) (node (node (node (node (lf 565253) (lf 16643981379) (lf 565253) (lf 565253)) (lf 11879702695) (lf 5704933395) (lf 3522857)) (node (lf 6493974569610265067656) (lf 136351657132200) (lf 1794207) (lf 3473749)) (node (lf 981886983952621714) (lf 12819325087) (lf 1957999) (lf 105562780467216)) (node (lf 30239724216359) (lf 647245) (lf 2072701) (lf 13087604776))) (node (node (node (lf 9597689991) (lf 126458065109076) (lf 9597689991) (lf 9597689991)) (lf 12953460911) (lf 134154714497220) (lf 3473717)) (node (lf 237573) (lf 35738222026805) (lf 1053968771944571074) (lf 3490145)) (node (lf 10671579287) (lf 1597507) (lf 811091) (lf 100066027552796)) (node (lf 1035927981128999046) (lf 1053962173398220994) (lf 8389402689) (lf 116560312827956))) (node (node (node (lf 4899282953) (lf 136354475212896) (lf 4899282953) (lf 4899282953)) (lf 12282405043) (lf 136904298930389) (lf 3350935)) (node (lf 3691175943) (lf 106115557138605) (lf 1892553) (lf 3162479)) (node (lf 6510092321) (lf 97926681079912863791333380) (lf 1859763) (lf 98966650126366)) (node (lf 483375) (lf 5436465223) (lf 3482023) (lf 125356540198966))) (node (node (lf 918828892453707908) (lf 1396146124410372118) (lf 68725987057741) (lf 3457353)) (node (lf 963857191810515078) (lf 34638576148511) (lf 1007723) (lf 3473785)) (node (lf 417827) (lf 56630687948871) (lf 2023639) (lf 12080021539)) (node (lf 11879686309) (lf 12396644407632502292496) (lf 3522841) (lf 138551351017536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111a43ec3790889 0xc5c0f8487f8836 0x1c2c3634881861a 0x1794351844a9107) (w 0x221e08485f5110b 0x16c203ec3d700f9 0x1a8a2d8c5b50a92 0x222633d85b58e1a)) (q (w 0x150413f488b8896 0x1b44325888d89ae 0x1a9c35485df0bc2 0xde40d285df8896) (w 0x223e38686448bc3 0x1c2c38448918bea 0x224e1eb812c8e13 0x10a444ac56d0875))) (q (q (w 0x4bc15a811e912f 0x16d42fa4899824e 0x17408484471137 0x227e2a18446913b) (w 0x10e6220854d0871 0x16ac220c5590875 0x94c13e454d8ada 0x16aa451c0eb1143)) (q (w 0x229e2b688a58b2a 0x1122454c1170249 0x472455c41b01d6 0x112a456c26704ca) (w 0x159445248af81ba 0x22c63e687cf114b 0x22ce2b4856f10f5 0xc2e185831503e1)))) (q (q (q (w 0x16ba18ac4bd09a1 0x1c3434d48b58b2a 0x149c11446a38d46 0x22e617188b4916f) (w 0xb8c45dc56f1169 0x17943768544917b 0x165417685ae8ddb 0x1b4437586a6917f)) (q (w 0xc4c29185b89183 0x1dcc3bd85830b2a 0x1c2c34e48c38ec2 0x1afe36086be918b) (w 0x2202463c5950b59 0x145445348c99086 0x23361b184389197 0x4aa467c64504f5))) (q (q (w 0x14442d848d180f6 0x15942b6884491a7 0x15bc2b687be91ab 0x18a435b868c91af) (w 0x16ba46cc1e5075a 0xb8c2d748db8ada 0xaf42d748dd8ade 0x7942ed862a91bf)) (q (w 0x18f438586f88c57 0x238e213843a91c3 0x16ba472c541098d 0x7c2473c2ef0ade) (w 0x23a618e83230a2e 0x7c2475c59903e1 0x1c2c31e41ff83fe 0x208641080148c7b))))) (q (q (q (q (w 0x239a476c5150b61 0xc740f848ef8b2a 0x23ce28485b091e3 0x1b3237dc6fd0df5) (w 0x23de36288f58e1a 0x22d2314c62903c9 0x1d9c00a48f98ada 0x186437e86628ecf)) (q (w 0x23f637a85d091f7 0x7c247fc0070c4a 0x1bf430c490185da 0x240616d89008c33) (w 0xeb400388fd0d11 0x240e129826c91fb 0x241634e870b0cf9 0x7c2483c25304f5))) (q (q (w 0x131a16ec2dd05e2 0x176c2ec49098312 0x10d429f84c28bb3 0x176e2ee869d0d8e) (w 0x9942b145dd8cfa 0x1aa636086a88d3b 0x242e22286c78c96 0x1fb2486c1890395)) (q (w 0x1112487c7f506aa 0x1b1c22549118836 0x24562ce81f09227 0x112c48bc6c704fd) (w 0x221a48cc0e304a6 0x1b04340491b81ba 0x17fa48ec61d0d03 0xd5421a45ff8bc6)))) (q (q (q (w 0x2486061873c923f 0x17462e985d1000d 0x4222e9c5e5119d 0x17c1cb48cf80b6) (w 0x1ef41aa87c49247 0x249e31586e8924b 0x24a639d805f0e8d 0x73c30fc5e30c3d)) (q (w 0x178c326492b8d06 0x24b608c812a8c9b 0x7922f1c5e30c85 0x18940f2464391fe) (w 0x1a2634483ac8c4b 0x7c2169c2d303e1 0x19f216cc2eb05b2 0x220c30b48ff9106))) (q (q (w 0x19fe375867e925f 0x32449049318bf6 0x24ce036812e9243 0x1c6249ac25104e5) (w 0xa0249bc05f00ba 0x5643a0493981b6 0x2244084493b82be 0x17342e58006927b)) (q (w 0x173606487ce8b97 0x17ec30dc6eb0c35 0x250644d8448927f 0x112a4a1c3130b71) (w 0x141c48a494581a2 0x251e02d8728922b 0x246a4a4c0df0211 0x1bf42fc494b82a2)))))) (q (q (q (q (q (w 0x1bf617e82808bf3 0x1f6a4a6c5950b71 0x1d024a7c7f1051e 0x3743b049518196) (w 0x2556060874a92a7 0x9fa4abc25304fd 0x4224acc4490a86 0x6240e6495b80be)) (q (w 0x1794322827e92bb 0x257e08b81288bcb 0x1da2498c9310211 0x17c4ae496181ba) (w 0x259608b80b492c7 0x19144b3c70d0c29 0xbd615a82f48c8b 0xb4a049c2230125))) (q (q (w 0x32441d42d385be 0x73c48e839685bf 0x10e248ec05f06aa 0x187c0e5496986a2) (w 0x25b6213843c92d7 0x24e24b7c5410989 0x2524b8c0db127a 0x17c0e740958446)) (q (w 0x25d6061873e92e7 0x3fa4bbc08d014d 0x4ba004c00b0012 0x14b40f8497980e2) (w 0x2416482839a8a5b 0x1e408f82e50259 0x16c392407983d2 0x21e4169497b80be)))) (q (q (q (w 0x3743b5497d85c6 0xb5417281f092ff 0x19ae383866a9303 0xe5a4c1c8c10891) (w 0x14fc26b498591fe 0x22264448396930f 0x20ca202c4050971 0x14242d6498989de)) (q (w 0x263635384449317 0x1b424c7c4e50fbd 0x102425c46d18dd6 0x1b364b386cc9323) (w 0x1b224b3c4ef104d 0x23411446c98dd6 0x264e4c384488dd7 0x265622585b50ded))) (q (q (w 0x16b215dc1190575 0x8840ff49978a22 0x13642ab85b883ff 0x176400349998afa) (w 0x15242a389428bb3 0x267604480a69337 0x134a478c32311e1 0x199c332499f897a)) (q (w 0x268625e84d68ccb 0x24542dc49a386f2 0xb9c16b81f0934b 0x18263338608934f) (w 0x26a641b82cb0e8d 0x26ae3bd80eb0fcd 0x26b641b835510d1 0x26be01382050331))))) (q (q (q (q (w 0x25203ec02900f9 0x11c0494095808e 0x12fe1a784be8127 0x10ba1c7c34b071d) (w 0xd241b8442f869a 0x1476280851c86e3 0x6b2287c4f90a1d 0x5f40d841ad82fa)) (q (w 0x6be0be81ae8363 0xd8212ec17f04b9 0xd041af43618682 0xe161a1838486bf) (w 0xe1a1c4c3430711 0x5ec0c843878686 0x148627d85208323 0x64a1aec34106b9))) (q (q (w 0x15bc45f419382f6 0x26c607586fc917f 0x1a03cc3b300f1 0x173c00343b38bae) (w 0x1e2ea80068b9f 0x79201ec5e70079 0x188c0f245d58c42 0x79631381e48baf)) (q (w 0x9722f3c63704b9 0x193c157425d8c72 0xabe32882ae8c43 0xeb2311c6850759) (w 0x1a2c1d646278d0e 0x18e634683ac8c6f 0x11aa1d6c68f0759 0x1abc235464f8d5a)))) (q (q (q (w 0x11ae358846a8ca3 0x1512342c6ef0a89 0x1bc42a246878de6 0x181638686048a8b) (w 0x193a310c70d0c41 0x1c2c328464f8e1a 0x1a1638586848ca3 0x181a2fec6c10bf9)) (q (w 0x1b0401e46078d82 0x11ae360846a807b 0xaba2f7c6670bdd 0x1c1432b42af8cce) (w 0x199e38286de8caf 0x188a2eac7050ba9 0x1c1c36c46238e0a 0x173e38385ce8d17))) (q (q (w 0x189a2ebc7070bad 0x1bd430846278e0e 0x19b637a866c8c23 0x19d2346c6e50dc5) (w 0x1b9400346758dca 0x79637281e4800f 0x17b231bc6e50c6d 0x1adc33745ed8d6e)) (q (w 0x19de35b86768cdf 0xeca347c6b70d2d 0x1adc31c43b38d6e 0x18d632f86348c73) (w 0x521dbc3b70029 0xd2400a434d869a 0x197e40e80148693 0x5219fc33f0029))))))) (q (q (q (q (q (q (w 0xd3c00a434b8696 0xec61d88014869f 0x521ddc3bb0029 0x204c00a46978f3e) (w 0x1abe40180148d5b 0x52358c8070029 0x209400a46b78fd6 0x1b6640580148d83)) (q (w 0x5236fc7d50029 0x203c00a46e3902e 0x1bbe3dd80148dcb 0x52378c7230029) (w 0x4c1df40158e8a 0x3600683be8027 0x1e2008c011077d 0x341a640798016))) (q (q (w 0x62426443bf8022 0x624472826c8de7 0x145424a83be8deb 0x153421584290a02) (w 0x1bd21dfc56d0876 0x208237ac63d1106 0x21d400680110026 0xbf4075827c8e0b)) (q (w 0x1c2e326827c8e0f 0x1c3624584950021 0x2362391c2090b5d 0x131c27c81f90792) (w 0xde43e34745898a 0xdec2e8479f8f7a 0x1eee223844b0846 0x1f563b482fd0fad)))) (q (q (q (w 0x114a3f5c351087d 0x19a41ae480381a2 0x202e4d7812e900f 0x203e20f841d11f9) (w 0x23aa409c96f04f9 0x80e2d885af0406 0x205e0d081a70c85 0x916122823d03e1)) (q (w 0x26bc0e8804d0151 0x174240ec1c10306 0x2c4089482581aa 0x23660d2899e8163) (w 0x73a472c2610575 0x190a475c10904f2 0x73413d818b04b2 0x5f40bd81ca9367))) (q (q (w 0x10b407980b4936b 0x23aa05ac11704c6 0x17ca079c61f0bfe 0x1762216c0ef000e) (w 0x42406380bb01be 0x15402785d891d7 0x9f24dbc0bb11d6 0x1f924dcc0d504b6)) (q (w 0x11c421a49bb850e 0xc4c18c8760937b 0x270624d8704937f 0x16ba4e1c54304f9) (w 0x1c2f849c58b32 0x271e1eb807e8be3 0xd724e4c0db0211 0x272e26184c50316))))) (q (q (q (q (w 0x273638f81610e81 0xf54139802b06e1 0x10ec21f855b08ae 0x109c2b785af0b62) (w 0x27460d284d6939f 0x15bc21d49d3897a 0x128c24e870493ab 0x128e05b83b2893b)) (q (w 0x1ada4ebc56f11c5 0x276600680110026 0x5ec13f81050399 0x187c326817d02fe) (w 0x17c1aa839a820b 0x1b403380a893b7 0x2676031899c93bb 0x1cfa4efc3190679))) (q (q (w 0x27860ac893b050e 0x278e02780d90211 0x5ec0c084c50f19 0x209606f882493cb) (w 0x279e0b681630e2d 0x17424f4c0db04f9 0x1b024f5c0c70176 0x79432e49ed8112)) (q (w 0xcf20f2c2a7060a 0xa41b8465d85ee 0x15d4097843f07ae 0x27be22b843a87af) (w 0x27c621385750fda 0x27ce1a283410869 0x104c4ee899d0d81 0x1d643bd8735016a)))) (q (q (q (w 0x9cc12f82a093eb 0x42401b81cc93ef 0x27e630f85ff009e 0x27d24fdc5171101) (w 0x5140ac815102ba 0x27f60b189de93eb 0x8e4287868b0c5d 0x28060fc83c513ff)) (q (w 0x280e31186d70a1d 0x280a502c0550399 0x273c3b54a0389f2 0xc2c19e4a0785c6) (w 0xb8c503830b8a2e 0x17543164a098a02 0x7c2644a0b8472 0x189c1a389ca941b))) (q (q (w 0x283e1fe86930cd6 0x13242a081c304f5 0x220c381864d0986 0x7e42874a118df2) (w 0xd742ec86709427 0x231a50ac341003e 0x285e171856f0a12 0x284c50784fd1395)) (q (w 0xff4349866b0d16 0x1bae19086ea9433 0x193408481c704fd 0x62c5064a1b8bfe) (w 0x35406f85cf141b 0x27944e585411436 0xea4335868b1426 0x1c0c1fe8a190d26)))))) (q (q (q (q (q (w 0x248a345c6f91106 0x24d24e5c3430682 0x13f42624a198306 0xa1c4ef8760943b) (w 0x8441404a1f85c2 0x5ec0e64a218426 0x247c1fe4a2382fa 0xd642ed4a25883a)) (q (w 0x59c4ef4a278a16 0x3640c585d09453 0x17c08481cd01a6 0x188c344869107fa) (w 0x142429185388c47 0xd1c26a84c3102a 0x1be444183430682 0x33a26ac6f711ea))) (q (q (w 0x12943b140cf8be2 0x1a4601c84d68be3 0x28ae10b8211133d 0x9642e780df1435) (w 0x28b611c8a0b0c5e 0x1314517c6c90dfd 0x1fa2518c4bd0b12 0x2ac2ec4a33850e)) (q (w 0x28d60e4818b0212 0x28de17182e10eb1 0x130a348c0370d21 0xd041a38823142e) (w 0x28ee37c85889473 0x28f62fe87010b11 0x162408485ff0e05 0x51450f89e0947f)))) (q (q (q (w 0x230e25288c293c3 0x42434880ab0859 0x13141a0801f0392 0x12cc50089e50986) (w 0x220c47a86bf1456 0x1be437b87010bfe 0x230c25e85890e06 0x10b611585f113c2)) (q (w 0x19d4290838509a1 0xfd407785f30d1a 0x12cc34880ab07f6 0x17fc47a86bf0212) (w 0x162438186f70e02 0x16c11788c3097a 0x8ac2f889e1085a 0xc64503877a81df))) (q (q (w 0x204a216ca37067a 0x76c0fc81f5060a 0x288432d86310472 0x1ffc477893a8be7) (w 0x10b60ac8145085a 0x8e418286570c59 0x73413f81f504b2 0x27ac08381a30502)) (q (w 0x4044f98a210be6 0x8ac0ae8105085a 0x1312082c61f0c9a 0x28840e485411402) (w 0x17fc32681091436 0x2204291894c820f 0x1dec216c7770ee6 0x7d4518857f094a))))) (q (q (q (q (w 0x17c4500823903e6 0x18b6252877a8be7 0x9440c182730ade 0x84c108827b039a) (w 0x30c2f88a370be6 0x27cc2e7862f0206 0x231430f864d018e 0x220c08380d501be)) (q (w 0x17ce2c487030df2 0x284a32bc3c306b9 0x195c2648675878a 0x17442ec86db0ce2) (w 0xe941d0868a8d1b 0x17c02a81c90d1a 0x204e2c486f91106 0x8e4109893504f5))) (q (q (w 0x70c0c585d10c62 0x10b2461c18303ea 0x28b40f9857f094a 0x1324262801f09fa) (w 0x73410881a51402 0x18b42b782e31186 0x37c30f864d0be2 0x1be4441810701aa)) (q (w 0x162438185c10b76 0xe844e5868a885b 0x17cc409842d074a 0x35406f87010d02) (w 0x220c4628105020e 0x16ec2c487030df2 0x28044f2442d8b82 0x170421685f383ba)))) (q (q (q (w 0x162437c88830b76 0x1a2e28089fa885b 0x12943b484df0ee5 0x26dc374852111b2) (w 0x204e51188c513e6 0x1942461c4bd0985 0x17441d686250552 0x28d429d853f09fa)) (q (w 0x132450884c30316 0x17c43168a39142e 0x37c06a8813142a 0xfd41fc81091446) (w 0x16c119822f07f6 0x1afc08284b3085a 0x187c462888311ea 0x1be437b87010bfe))) (q (q (w 0x170407785890e06 0x45409c40ef8b76 0x76c1d383e30606 0xf0c1aa823907fa) (w 0x2892082ca010bb6 0x4e408a83a70746 0x4140ef8213042a 0x196c30086310d2a)) (q (w 0x278c05d80c30ba2 0x41646289f3018e 0x6c4181c05f0399 0x8e40fa8a310d1a) (w 0x17442e786310c1e 0x193c31143f59402 0x132429d84fd0786 0x7240e383e3098a)))))))) (q (q (q (q (q (q (q (w 0x2b40698109026a 0x28344f183f5015e 0x272c50741c79402 0xe9440c83a10752) (w 0x28120e3ca01038e 0x1b5c36e85cb146a 0x1f8426f87d68753 0x15bc480827287c7)) (q (w 0x97c14387ff0ff6 0xfdc1f9868887eb 0x4340c183f507c6 0x40c06785d1039a) (w 0x34c1d48675141a 0x28ac26a813b0272 0x84c10b8211042a 0x4140e3820f03c2))) (q (q (w 0x278c25983f10be6 0x220c47a86810d7e 0x1c042ff861f0c12 0x162438186f90dee) (w 0x4160a8822b04d2 0x148c46389fb1299 0x1f8c3f0856f05c6 0x8e2086c7e70fa2)) (q (w 0xc8c4a641398c5e 0xfd414387ff0a4e 0x78637d8588838f 0x85e3f388bd0fa1) (w 0x1ffc3fd88e9118d 0xa14143826f04e2 0x1bfc2c4426f84be 0xea60e682718c36)))) (q (q (q (w 0x71c0c1826f033a 0x85c2c2810901a2 0x41402d8151147a 0xf8e1438782820b) (w 0x424259805b020d 0x1c042ff88830d7e 0x36c2c487030df2 0x16ec0778151020a)) (q (w 0xf3426440ef8b82 0x2dc2434105878e 0x18dc2e886b50176 0x7e44ff41078d12) (w 0xfd621389ee878f 0x16ba185c30b0b61 0xb8c1fcc2730ab6 0x22f43fc442d8ade))) (q (q (w 0x10cc50a44d590ee 0x188e25780ee8be7 0xa1c318c9f10fdd 0x17c2328c4710c6f) (w 0x16140e3465b850e 0x85409d41c7842e 0xf3426142158426 0xfe62b783f8879b)) (q (w 0x17c4346c42d0c59 0x1c0c2ff810901b6 0x60c0e481c70b12 0x1ad62ba88468393) (w 0x41c31bc4790c6d 0x17c02a804f0ca2 0x1acc24341078212 0x17cc1ae80b70cda))))) (q (q (q (q (w 0xf1c26444878866 0x1be43048883042a 0x15d41fa43c78e06 0x1bee41b88470d67) (w 0x196c24383c70b11 0x13c02d839f074e 0x424083805f00aa 0x41e10b84d5147a)) (q (w 0x176432886370759 0x13541d4805f00aa 0xea632d89e301a6 0x1c7c3f684130145) (w 0x13402f805b050e 0xf7404a8271039a 0x9bc0ce822b0752 0x196c0988585038e))) (q (q (w 0x26bc51e821701a2 0x7240e08107038e 0x17c2f984c6812b 0x286c084854104b6) (w 0x41608289f90bfe 0x41406d88bd0c59 0x220c08280db0be2 0x2542c487030df2)) (q (w 0x25607786230392 0x3be3ca88bd0f05 0x25441188bd0fd1 0x109c21f409581de) (w 0x41650984c881df 0xe6204ac5c10129 0x13e450e410780be 0x20143598800838f)))) (q (q (q (w 0xfcc1cc41c99396 0xea605580ce84df 0xf1e3b486b30ed5 0x121e3ec86b30fad) (w 0x252264c3fb0735 0x6dc14240958b76 0x12fc48088f109ab 0x16ac2b185af0412)) (q (w 0x188e12f856f0b2a 0x73231bc04f1291 0x443564651803a 0xfb424d800d0026) (w 0x145428b8881129a 0x15bc171857f118e 0x196e43285bb10d2 0x25604a85c10fea))) (q (q (w 0x742359c35101dd 0xea2409c18b00aa 0x26d40e78109006e 0xea62b786b4806f) (w 0x10ea311c7fb0c45 0x1fbc2138623089e 0xa1c2c283a90ffe 0x1d0417789ce8c47)) (q (w 0x1c0235ac7ff0fde 0x16ec31148198d02 0x188e2e085bb042e 0x115c392816d07ad) (w 0x23a617084270876 0x209c49ac4df107d 0x9fc0d288e91293 0x18dc13480cf04b6)))))) (q (q (q (q (q (w 0x2d404486b0939f 0x93c50485b093c3 0x58c4748727108e 0xea44e780db078e) (w 0xfd43a449cf946e 0x18c44e789ef8e8e 0x72401b805f00b6 0xea440989b504d2)) (q (w 0xfcc359839a806f 0x1a241fa87ed00be 0x1fa43fc87ef0ba2 0x1bea0e4c3a90c6e) (w 0x1ace1d483f59172 0x211a37dc8b5106d 0x1aca4e7c3a91172 0x17fc34081c900be))) (q (q (w 0x27c62c487010e06 0xe5c4fcc3f30711 0x3bc35983510736 0x273c4f881cf034a) (w 0x72451c85cf0ce6 0xdc23a8481016e 0x26d440985bb0752 0x187c44186810c6e)) (q (w 0x1be4380864d0bfe 0x25431185890e06 0x23bc3ff40378b82 0x11ec23ac7410393) (w 0xfe43f3448188fa 0x742311ca37050e 0xa1c10b46b384e2 0x11ec2e08481139f)))) (q (q (q (w 0x22c3604481806e 0x21e4130826303e2 0x29c054807104e6 0x104c12789dd103a) (w 0x28dc3ac873502da 0x47a045c05b009a 0x8fc0f8426382c6 0x1bec45a808a903b)) (q (w 0x1c0c30f808b946e 0x27b237dc05f0b12 0xaa408a49ed816a 0x1dec06d81350276) (w 0x2774053808113da 0x1cd40b68413049e 0x1bec2b78759106e 0x1824026805f00b6))) (q (q (w 0x26d405d80070c06 0x17fc31b80c70c3e 0x189209ac5890e06 0x130c29d84fd0c42) (w 0x9dc08982d10a1e 0x36c2198187033e 0x3cc08481d1039e 0x180c32a86db026a)) (q (w 0x11d451c80070ba2 0x18dc06380bb136a 0x1bdc2ff861f1106 0x12042c487030df2) (w 0x11ec23c847d08e2 0x25413485c1006e 0x27744f080a6806f 0x44e4138413049e))))) (q (q (q (q (w 0x4d64f788e90e4e 0x15d439381130e91 0x17c1e38113826a 0x19c3584135809a) (w 0x2d4393882700c6 0x252205ac9ef11d2 0x121c0d280b50aea 0x2d61e382870226)) (q (w 0x15bc177880b13ed 0x57c0a2893b0ffe 0x1da4127830a8227 0x9de41b88330e4a) (w 0x57439a824f13e9 0xde25780368553 0x2762168c5bb0d69 0x232c3f7430b8ff6))) (q (q (w 0x1ffc250849b0616 0xea21e3c5c10b76 0x16ec1fa44758b76 0x60c1fc862c87eb) (w 0xa1c10b86b301b6 0x432240c32b0212 0x28f4240410d850e 0xcac06d810c8903)) (q (w 0x18b427b84cf147e 0x16ec24082e30afe 0xfd402f83910382 0x43623a8095078e) (w 0xf161e183c50bb5 0x7241e3c0c30e81 0x72608685c10b76 0xfd62e085bb0ffd)))) (q (q (q (w 0x1c0c30f80c30115 0x60c346408b8b12 0x1624381861f03a2 0x424143821701b6) (w 0x22e51e832b0116 0x2a419e80711101 0x21e451b875902da 0xcac06d89ce842f)) (q (w 0x104c127821688eb 0x13402d80c30e6a 0x18b423a8a3d0212 0x16ec045856f106e) (w 0x22e0e4810d012a 0xe5c33c81a513f1 0x18dc4db81cf13b6 0x1c042ff861f0d02))) (q (q (w 0x188c41185890e06 0x60c0bd85bb085a 0x17c1aa80c30d66 0x25408681c90116) (w 0x43613881ce8117 0x2d63188135016a 0x4d60ac815f05a1 0x211c3ac842707ad)) (q (w 0x16ec1d48a37116a 0x25405a8391026a 0x5440af8159028a 0x44a05ac08b02ba) (w 0x23f2089c1c10b76 0x107c1e283f30076 0x10d44ed8397083a 0x187c4628681039e))))))) (q (q (q (q (q (q (w 0x17c38186f90e02 0x22ec154413586aa 0x5142dd8a3704ee 0x44c0ae815102b2) (w 0x27cc27c81348227 0xd5437c88c50bb6 0x1acc0bd818b0b12 0x22c05a811300be)) (q (w 0x130a01bc037012a 0x9fa045c4f909fa 0x1b4437f409581b6 0x17043fa40b58b12) (w 0xde01b865b006e 0x18a2089c5271201 0x1fc209ac22d0462 0x1b620e4c0370b82))) (q (q (w 0x2144009800d0022 0x16ec45e8854842f 0x1ff201bc0370392 0x22d20e4c0370b7e) (w 0x22fc478894d0226 0x1614459887b10ea 0x9de20e84348227 0xa82154c3551089)) (q (w 0x70442981c90226 0x1b340e74113806e 0x148c43781a511b2 0x19fc1cd41c98a3e) (w 0x1ccc08483fb0bf6 0xd443bc816d01b6 0xb8407789fd07ae 0x21143ab8575084e)))) (q (q (q (w 0xb4641a847b0906 0x7dc262853b0b51 0x1c2444181f903ea 0x4dc08886268753) (w 0x282c11c82ff0c5e 0xfec1f983f70752 0x181435d82150966 0x4242fb85f50bf2)) (q (w 0x12943bc411181b6 0x8ac1688111042b 0xcac40f88730f26 0x1f9441a805f10ce) (w 0x22044d24111850e 0xe5a1e2c247047e 0x15641b984370552 0x16e44cc844d0a92))) (q (q (w 0x1c1428c83d51102 0x21bc29c849b0942 0x12cc0ce81a507e2 0x186c33f86bb039e) (w 0x7241e285fb0bf2 0x852154c8750afe 0xb44154810901b6 0x21d408881c9078a)) (q (w 0x15fc41a805f10ce 0x22e2088c2870fca 0x214c088887b1166 0xe5a088c113006e) (w 0x24bc0e641c986ae 0x85625e81a5098e 0x732154c5170b61 0x24f414042d1834a))))) (q (q (q (q (w 0x23641f284d6889b 0x190a23ac1a5097a 0xa0412c825b0602 0x1312240c0db012a) (w 0x12040c381cb03f2 0x1b3c326861f1106 0x11ac2a244818daa 0x10942c78473021e)) (q (w 0x173c313887b04b6 0xe1429c86730a2a 0x236426b84750a3e 0x207c43987930902) (w 0x43e0d284bd0782 0x1ccc12784df10de 0xe4402a804f00b6 0xe0401e4055880e))) (q (q (w 0x8ac0c5810f0106 0x1b4c30f81cf039a 0x69406d84750daa 0x14840c38926807b) (w 0x23640e682590602 0x23d430d80950502 0x36c2fa85fb111e 0x42401e8083834a)) (q (w 0x101c02a84df10de 0x12843bc870501b6 0xa1c3f2849b094a 0x214c43388730f26) (w 0x4441c88113006e 0x1562ba843a807b 0x103405281410249 0x93c170849d00e6)))) (q (q (q (w 0x1d5c3fe87790e66 0x5640af815102ba 0xdc429803d028a 0xf644889b8806f) (w 0x11642df89d5106d 0x24a2087c05f084e 0x20dc2ca80c311ce 0x70408788270b7e)) (q (w 0x17c3f6803700be 0x4462df8836821f 0x16b2089c5bf108d 0x5060f889010a2e) (w 0xe0621384590875 0x278c4f5446b8ad2 0x121e14587d08903 0x1f9a24ec00d06e1))) (q (q (w 0x30c39f85bf11de 0xa2c3e8846b0fb2 0xf4084446b806e 0x26f201ec8250ba2) (w 0xfcc1fb8639083a 0x19fc0e789db026a 0x17dc2fd88c50c36 0xfcc4ed44af86aa)) (q (w 0x3cc10a86830712 0x18941978187123a 0x31c47588250cf2 0x12be25781090c6e) (w 0x19fc261867513b5 0x9ec32386491106 0xf436d862504b2 0xd5425e82150316)))))) (q (q (q (q (q (w 0x185227cc44d01be 0x73c12c853b8ba6 0xf40c384f90c4a 0x37c1aa82150316) (w 0x23ec19944f9889a 0x77c11682cf039e 0x61c01e865309f2 0x37c1aa82150316)) (q (w 0xbbc1fc403d889a 0x288c49784c689f3 0x7422a2c17b0302 0x19dc2eb8135030e) (w 0xe5c1f983890ce6 0x17ec30d867f13b6 0x151417c82790212 0x68c0cf81a506aa))) (q (q (w 0x174e252876a84f3 0x174c21384590879 0x176a301c2fd0bb7 0x15a4301844d01b6) (w 0x12943ea45db86a2 0x4241b988028c07 0x187434185fd1246 0x109c22c81cf01e6)) (q (w 0xbf419786030ba6 0x1da2079c2750af2 0xe042e9432f894a 0x176c079844d01b6) (w 0x1dc2079c0370ad2 0x20fa2edc2fd094a 0x6941c0860389ba 0x3ce01b856901e6)))) (q (q (q (w 0x15a407983810fdd 0x3ce235810f006e 0x284c23885dd1245 0x19e436e83ad0712) (w 0x12943ba45dd86aa 0x188617e89708c0b 0x12ba311c4a50ec9 0xd542a282f905f6)) (q (w 0x73c11889b2895f 0x276c341864d0c3e 0x18c61aa854507e6 0x11e41fb86bd0965) (w 0x247449185dd0cfe 0x177633c83550712 0x18c44ed822d1255 0x37c06a85dd07e6))) (q (q (w 0x186c0e645dd889a 0x23ac2ec85fb0316 0x113406a80df0bba 0x30c2df84af007a) (w 0x41201ec3550a8a 0xaf41fc40d58386 0x3540e883330306 0x19f4332861f1106)) (q (w 0xe7c1f989db0d06 0x12ca06ac3550b7e 0x26f2082c47907ee 0x1af408283ad101e) (w 0x248c33e867f118a 0x19e436e80d50712 0xd542a280c711d6 0xf413c81a3034a))))) (q (q (q (q (w 0x31c40740d584d2 0x9e625683f3086a 0x19fc35d839b020a 0x17dc2fd85f9118a) (w 0x151401e81a301aa 0x1814311862d06aa 0xf62df8269065e 0xe6a06ac4dd105d)) (q (w 0x272c082808b04f2 0x19fc35d80d506aa 0x6940d188c51106 0x17dc2fd85f902fa) (w 0xbf406d8109089a 0x1374431403d807a 0x1dc406d844d034a 0xdc01e85db094a))) (q (q (w 0x20c26e87f6807b 0x19fc1cb839b07be 0x17c406d81090bf6 0x23b2041c7f90f06) (w 0x243c041408b85de 0x3cc01e87f50fda 0xf6087803708d6 0x73c041c93f0211)) (q (w 0x416123881c81e7 0xf601b82950079 0x17c2087c47b0fcd 0x130a13cc15102be) (w 0xa5413c439f9106 0x12fa01ec037007a 0x239c39f42798a0a 0x262a235c47d07ef)))) (q (q (q (w 0x13bc01e44ad857a 0x149c2dc403d806e 0x12fe2df8854895f 0x176e120808d0149) (w 0x177629383270b71 0x12fe01e84bf0fe1 0xc7c46385310b71 0x17c62ee81411202)) (q (w 0x1f6c0d286210eda 0x213425f85950516 0x57c428856909ba 0x1fc4414857700be) (w 0x9ca01ec037007a 0x1d2a25fc9af0ac2 0x13bc01e45618186 0x36c3b6403d806e))) (q (q (w 0x181632281cc8bf3 0xde01b82950079 0x130a264c05d0991 0x18e61a986318a16) (w 0x191606d82fd04f9 0x134232ac3d506e1 0xbf409d465b8a42 0x6ac13f467381b6)) (q (w 0x18941d988250ceb 0xf7c26846778c52 0x1b8429043e187c2 0xd041ca88008d1b) (w 0x7f40c846b38686 0x1aee06d86fc8d6b 0x12c1f58451071d 0x1bee059811e8d7b))))))))) (q (q (q (q (q (q (q (q (w 0x294053802300fd 0x1fe2b3843c8047 0x16aa21ec5811299 0x1bfe2b586fd8a22) (w 0x1dd62be85230789 0x200e1bc8355072d 0xd7a405c0eb10fd 0x2a21afc5cb0cd2)) (q (w 0x261c43e466980e2 0x22ce17488b4903b 0x1eec06b80e10bb1 0x134245cc689075a) (w 0x10da474c44b1182 0xd9c21b48eb86a2 0x238e22a88e291f7 0x49a48ec21f0379))) (q (q (w 0x112209ec13d027e 0x5344e4413f81c6 0x464390876500b6 0x249e40d8105049e) (w 0x10ea494c88f0ded 0x3043a1492b8ace 0x24f60648804925f 0x1ee249fc0c31009)) (q (w 0x24bc3dc49498192 0x1e724b8c2e305d2 0x261e14b810900be 0x25224c5c45f0875) (w 0x27443ce49a591ce 0xd0c26e84f1102a 0x4fa4d9c6d1068e 0x1ee24dbc3450686)))) (q (q (q (w 0x1e724dec253052a 0x1bdc2c449cf8526 0x10e24ecc5b513ab 0x130c408436986d2) (w 0xd04284851113bb 0x17043f449e1868e 0x27ae2e0880c93c7 0x22624f6c5bd1045)) (q (w 0xcfc08d800d00ee 0x208a44cc0131036 0x102444c49ef877e 0x206c25c84950932) (w 0x4c006833e9133 0x265a4f9c40113e3 0x16ec41149978ad6 0x206640c858893eb))) (q (q (w 0x20524fcc8831475 0x27ee28f852309a2 0x13624ffc2e90b61 0xd0c4e8452b8a56) (w 0xba42d74a01868e 0x27ce20489f2940b 0x281e2dd88bd1045 0x4fa265c4cb087d)) (q (w 0x273a504c80913b2 0x162437b88f51402 0x1a044e589ce941b 0x20524e7c5890e02) (w 0x273c4008a0d09be 0x15b42d949cf8fa6 0x282622a8a088b67 0x16ec40681711132))))) (q (q (q (q (w 0x22ca44cc3450686 0x22644118a0d8ada 0xd141a18a089133 0x11b444c892e9413) (w 0x24f44e787b90fa6 0x16b244cc9cf0f72 0x1244406493d85ce 0x283e4598742939f)) (q (w 0x27b43f44a118182 0x1c2c3554a179132 0x286e22a88948e17 0x153250eca090875) (w 0x1a944418a0913c2 0x28742138809027e 0x27861a283430ada 0x1d0a50ec5150b55))) (q (q (w 0x32406187b911ce 0x1f4c4f088050b2a 0x22643f489eb142e 0x25ae4b586ca9133) (w 0x17724f0c5651169 0x3043dc4a178b2a 0x27a612989e8943f 0x13424c5c5651315)) (q (w 0x206c4f94a258a3e 0xbf448588a293e7 0x126424887651012 0x16e2485c3450686) (w 0x9f42c682f713f6 0x1a9c32686850da2 0xd141a186ab0d4a 0x38c09f8577068e)))) (q (q (q (w 0xe024fdc3450686 0x32440283818ace 0x1ee412989fb1012 0x27ee44c881f0fa6) (w 0x1a0427789231001 0x137440a8a010da6 0xd041a182970f3a 0x1f4c44c881f13f6)) (q (w 0x280426e88149133 0x26f43f449fb91ea 0x69431186bb012a 0x1e7450086d50c9a) (w 0x1f4c26e881509e2 0x4dc303864a8c47 0x26f606d864505fa 0xd141a189b31319))) (q (q (w 0x188e31188090fa6 0x11b41f484090021 0x174084498d8972 0x23ee2b888fa9367) (w 0x28b62cc846f0239 0x1ee42dd8a111045 0x15b44fa4a07940e 0x30c50749f5940e)) (q (w 0x2014503c5bb1046 0x283c2b78948941f 0x27d440285bb1046 0x2526311881f13c6) (w 0x16bc15a846d0239 0x2264007856d145a 0x1ee208ec743127e 0x278e2ca88e71216)))))) (q (q (q (q (q (w 0xd1c1a088d313b9 0x1fa417485b10a12 0x4fc352888313c6 0x1f4c1a28343023a) (w 0x269208ec949101a 0x25244e749a58b2a 0x207c4f6811d1012 0x206c4c6411d8c46)) (q (w 0x11b408d816b131b 0x203408e87e9001e 0x1e724e7c8991292 0x1aac12585ff124e) (w 0xd141a1813f067a 0x263215ac2b7056a 0x4743f489cf02e2 0xade44c8949101a))) (q (q (w 0x47c15a84911011 0x126423684b50236 0x4743f482b7001e 0x1f4c44c8949101a) (w 0x5c417081288237 0x16f44f18822823b 0x16f44d28822856b 0xad615a87d2856f)) (q (w 0xad43a18a09127d 0x4743a142b58fa6 0x201406480c30f72 0x1f4c08d8a09023b) (w 0x1bf215ac2b50fd2 0x444f944b58b2a 0x12e420484010916 0xadc3a146fd9036)))) (q (q (q (w 0x46c08e87e90186 0x272c400411b8862 0x28043698681023b 0x139c27488150f3a) (w 0x280215bc7d309b6 0x13cc3ce4899816a 0x1f4c26f88151132 0x46e08d88049133)) (q (w 0x1834347805d07fd 0xe8625583a1074a 0x7f41d0811d0321 0x131c26186b3072e) (w 0x1be438088830d02 0x204444c88010b12 0xd040018343056e 0x27c2001c269068e))) (q (q (w 0x14e208ec81b0022 0x16f44f742b78442 0xad437e81710fd2 0xc50f411b8236) (w 0x1f4a001c11b0e86 0x5c4497411b9216 0x46e25c811b0fd2 0x1c8414b805b0f39)) (q (w 0x30c443874302de 0xad60a280e30686 0xd8c1d0c9871001 0x51415a88050872) (w 0x38c35585ff0972 0x13bc1d042b5936e 0x53c3ce89fb0bea 0x124c3b2829701b6))))) (q (q (q (q (w 0xa543f482b51012 0x207c3e9811b0f72 0x125408e411b8006 0x47208dc11b0916) (w 0x102408d83e90916 0xc40f858b0236 0x46e163826c8007 0x103408ec0730151)) (q (w 0xe8617788d2856b 0x3243dc856f140d 0xc40685bb1046 0x27aa1d2c623103e) (w 0x1a3e311881f0006 0xe9634783a50fd1 0x25c41d288f91009 0x20342dd87e91046))) (q (q (w 0x1704311881f0006 0x188c40f8003101a 0xe960e084f68007 0x188e1a383410985) (w 0xd141a189d90891 0x16162c282848d1f 0x148225ac56b0969 0x15b421b46b38436)) (q (w 0x184630881b08dfb 0xa123e9c205032d 0x9fa44cc581064a 0x4c358490b913e) (w 0x249e4218011001a 0xb6418fc31f11c9 0x92412081f1122a 0x24be039812691cb)))) (q (q (q (w 0x268c1bc81c5072d 0x1a762c1869c927f 0x6b24a4c2ef0e81 0x6b626884d70436) (w 0x9f221ec8f10879 0x223c0718971913e 0xac40f849878b6a 0x26362d785ab0412)) (q (w 0x269632586a910fd 0x46e0bd817f0235 0xde44d188c10895 0x273e2df878a936f) (w 0x252a4c1c98309ad 0x1e124eec05f06f2 0x5f418149e389de 0x16f43c1430382f6))) (q (q (w 0x27b62dd878a93d7 0xd5426349ef88ba 0x27ce2de879293e3 0xc0a4f5c9eb0f29) (w 0x1424262427184e2 0x1e54293843c93eb 0x1e0c0f387910b7a 0x27ee1458793050e)) (q (w 0x27aa500c4c70f19 0x1e4c3c882d31202 0x1e523c8c9fb0516 0xa2c3c985bd1176) (w 0x231a1f1c3e30f22 0x223c4ea47918a2a 0x1624494827e93ab 0x27ae0bf817d1253))))))) (q (q (q (q (q (q (w 0x1e224fdc4150971 0x5f4248827f01c6 0x30c39c4a0782fe 0x275a39cc59511ce) (w 0x106421d49d788ba 0x275c3c480e3088e 0x192c354856f08ba 0x1e1c1f18781140e)) (q (w 0x275450347398e72 0x1df24ebc3e30f02 0x1c0c30f83030526 0x12643ad4a078b12) (w 0x73430a888f0d76 0x5f439c878500be 0x1ce61f1878102f6 0x1e0a3adc0e304fd))) (q (q (w 0x275c3c98739052a 0x1ce414b877c8e73 0x111a39cc9d70f26 0x17c4f14917922e) (w 0x192430d81cd13af 0x5fc0be80e304fe 0x1e0414b877d02f6 0x139401e49e387c6)) (q (w 0xa5c3be89e3052a 0x27aa01ec7390f16 0xdc3be49eb81c6 0x1e0c1718293132e) (w 0x1e4c39c878b0b82 0x24a239cc595007a 0xf43c9873901c6 0x5fc0be83e30f02)))) (q (q (q (w 0x148c2be894c807b 0x1e0c24889ce8e73 0x1e2e01e8795052a 0x1e224ebc9d71445) (w 0x27cc3c5c78b13c6 0x1e0a01ec03d0f2a 0x1e0a4f1c03d0526 0x1e2c3c9803d140e)) (q (w 0x27cc26f878493e7 0xf8c4f5878093e7 0x1e4a1f1c78b0f26 0x28263c58a078b12) (w 0xe1433c86350471 0x134c26b805b07ca 0x187c47a89b51446 0x5f450487030dee))) (q (q (w 0x7740ec8181000a 0x278c3be803d07c6 0x1df413889f30f1e 0x163c5879313c6) (w 0x131c262850b06b9 0x60c0817b0002 0xf6002811b0efd 0x43c689ef11f5)) (q (w 0x106444187870cd6 0x1e140bf81810d0a 0x15c41b3843e8003 0x76400081388237) (w 0x16c4da830303ba 0x1624381861f039a 0x5ec0be828f0f26 0xf43c1828d0efa))))) (q (q (q (q (w 0xd4450040018c7a 0x5ec230807f11f6 0xa643be41398302 0x1e4c09c87850606) (w 0x9fc324861b13d6 0x4e60bf817d01c6 0x11740ecc1710971 0x4e43c041dd881e)) (q (w 0x106401e87830002 0x1e1c0c0817f0d0a 0x9b2000c8830c7a 0x1dfc0bd817f0b42) (w 0x631e8001000a 0x1df201ec28f140d 0x16f43c9829113ae 0x1be430b803d0f06))) (q (q (w 0x1d6c3c0403d8002 0x191c0bf817d007a 0x3243bf40018002 0x324000403d800a) (w 0x9b2000c0050efe 0x156421f413991be 0x268a1b3c5b304e3 0x1e143c783030d9a)) (q (w 0x13943c684ef09ba 0xd441b3430382fa 0x279426382bd0a12 0x1b3c2f1888304da) (w 0x1e343c789a30daa 0x13d427684e30f0a 0x6040bd817f02fa 0x1e1c2b680050efe)))) (q (q (q (w 0x5f60008795007a 0x5f60be83030ef9 0x269a0c0c63d1475 0xfa425c43038a4e) (w 0xe1622e84b886cf 0x6043c943e3881e 0x5fc2ca813902fa 0xf43c3856d02f6)) (q (w 0x143bf80010f2a 0x424887888003 0x15943ca89cf0273 0x1e1c22c84270876) (w 0x5f60008789007a 0x5f60be82990f05 0x17c2a2835100fd 0x1394277878d0f0a))) (q (q (w 0xf43c3842708b2 0x43c4817d0efa 0xaf446d87868003 0x5ec0bf826d0192) (w 0x162ca80050efe 0x1201ec4271435 0x1600087930302 0x1e520bdc2e911d9)) (q (w 0x4e44f64005800a 0x60008793000a 0x28a2002c565118d 0x5bc4974139849e) (w 0x5fe0a7867282fb 0x5020c0c14f1379 0x121451341418ade 0x11c423c83ac88c3)))))) (q (q (q (q (q (w 0x11e625e890888e3 0x128e00080bf0945 0x16c41fc85590995 0x662265c2ef0b5e) (w 0x81c21f802b03a6 0x239c1fc85b10ab2 0x11e2015c56d05de 0x1a4432141d393f2)) (q (w 0x9b410982a70156 0x178c483827f0396 0x694129864d0c3e 0x7dc13642138002) (w 0x187c2f182130396 0x72a0fbc1a504a6 0x694515821d0a76 0x2ac1d9421391b2))) (q (q (w 0x131c13f801f0d22 0x185c30a8883111e 0x12f413a800304a6 0x2ae00081a50312) (w 0x9d4001801903ed 0x163c20f868683ef 0xf2450983b306ba 0x13143a2801b0726)) (q (w 0xcc0fb86cb098e 0x1b5c05581cd0396 0xc31485d50cde 0x69426b847504ea) (w 0x6241298213097a 0x2ae00088d909f6 0x84e2c984250d0d 0x16441ae880f0d0d)))) (q (q (q (w 0xf243448a030cda 0x107440342a78002 0x164c10986870b96 0xf240fc80ab054e) (w 0x1b2c26384c50726 0x11d413a800303ee 0xcc0e588d909f6 0x12f40d284d7039a)) (q (w 0x241421a42138002 0xe4e20d8355054f 0x107e0d3804f0399 0x47a1afc00106bd) (w 0x4b4097800b02ca 0x239a212c9af0332 0x60c1fc44e38b2e 0x17c3fa890f042a))) (q (q (w 0x137427787f70fda 0xa5c145879b0fa2 0x234c01587ef11a6 0x24fc263421585de) (w 0x1a7c47a867f0d92 0x12f420d891f0d36 0x1d0406187ee89db 0x262c3f94215842a)) (q (w 0x13d63f88427006e 0x121c29dc0e30bc1 0x1fdc272821509ea 0x1e6c27787ed09ba) (w 0x16d4485421589e2 0x104425c4487911e 0x108c06b84488823 0x21fa2a2c37909eb))))) (q (q (q (q (w 0xde426845a19136 0x158a2d9c4bd09a3 0x111a321c5950b02 0xdfc47e466b81ae) (w 0x443f844501ae 0x19be1bc84488cdb 0xd7c1d684770869 0x64a1afc0010bb2)) (q (w 0x121c37b467383ea 0x1a7e07186878b12 0x14b2364c9d910fd 0x14b62be84d90a06) (w 0x111a367c4550df9 0x157421f474581ba 0x53c084454b8a96 0x440b455d81ba))) (q (q (w 0x172e00085ca8eb7 0x173a003c001000d 0x440745cf8002 0x176600085d88efb) (w 0xeca2e8c0010ba1 0x431443b38002 0x18ae000862a8c53 0x1752312c0010c49)) (q (w 0x42eb45d58002 0x1dfe00087ba8baf 0x282a09ac0010269 0x424047818002) (w 0x17ce00085f28903 0x2852067c001019d 0x40f247838002 0x1e16000882483cb)))) (q (q (q (w 0x22e233bc0010ced 0xecc31440018002 0x212c0c487a48f0f 0x9c08f812c8f13) (w 0x44372478b8016 0x1e3642e8013001a 0xcf23c7c5d90759 0x1504269479382da)) (q (w 0x1bdc32688f504fe 0xc0c4a647958e06 0x1eee06087488607 0x82409748078192) (w 0x2614261480f8416 0x79c0f582f2902f 0x94c071827c83d7 0x226e0ce84d8904b))) (q (q (w 0xee41da85bb0f19 0x228a1dec875077a 0x6240e848b993aa 0x141c2b785ac91f7) (w 0x202c3bb48fd8a02 0x241e0d28906920b 0x24e2485c5010b61 0x534084492f834a)) (q (w 0x214448287e29273 0x16e42bf85810932 0x16e2482c5030a0e 0x69434f493f8aee) (w 0x160442887e30d3f 0x21d43d785b90afe 0x141c2818337127e 0x26be0d281ce930b)))))))) (q (q (q (q (q (q (q (w 0x1d524b5c96b0989 0x25f447e47558182 0x261247ec1ed10f2 0x5cc25c497d8496) (w 0x26d62be85b8930b 0x140c19b897d10da 0xdc3e543378a0e 0xa141b9894492fb)) (q (w 0x16aa4a2c58309b2 0x26f628085070aca 0x111a4e7c4230d09 0x170442e40e781ce) (w 0xcdc2e087fa93af 0x278c248885c93c7 0x22624f2c4dd10ea 0x1f2c1c7825f0096))) (q (q (w 0x1ddc0ce818909b2 0x17c2ae81cf03a2 0x8ac28283b90a06 0x160c26f88330f5e) (w 0x1624381861f0bfe 0x136c43289e510a2 0xcdc26e88750ff6 0x27962de88788a0b)) (q (w 0x1704194849910b9 0x7bc2818507136a 0x137443a85050ff6 0x141627081ed066e) (w 0x4fa4f5c5c110e9 0x109c36749c39386 0x95412b875a8d9f 0x20761bc881c93db)))) (q (q (q (w 0x264e1c180ed1325 0x694252881d10a1 0x7bc0f687e30652 0x16d4282886d066e) (w 0xa2c3e541ed91ea 0x7b430c81d10312 0x219411586610cc6 0x1443c41ed80be)) (q (w 0x7b419982bd0b7e 0x1fec115850102be 0x13942dc82f7066e 0x1628185070aee) (w 0x21443f181a51039 0x141c2dc857f0b02 0x144f541ed8a06 0x27aa002c3370ff6))) (q (q (w 0xcdc3fd80051312 0x278c2788874800b 0x1dda002c0050f5e 0x160424c87e305fa) (w 0x140c28382f70b72 0x140445389e483df 0x21fa194c3370ff6 0x1f8c192877701ba)) (q (w 0xca442189050d3e 0x1244428850510da 0x1ebc2c486f70b6a 0x20cc1bc89108c33) (w 0x16d4194884309e6 0x214430c85890dee 0x21b4002885d0922 0x53c48d43298a0a))))) (q (q (q (q (w 0x26241bc805f0c33 0x12643bb84f10f5e 0x1244428832910ea 0xcdc3fd800510ba) (w 0x742002c50510da 0x23d440e432980be 0x18ac37443378b6a 0x1b344cf45058a42)) (q (w 0x16d4337462b921a 0x6b41d98612903b 0x17c0d28604835b 0x1f2c3f189070312) (w 0x262417b8295051e 0x137443684f10f5e 0x9b2302c4e510ca 0x181449f46138312))) (q (q (w 0x1862302c5030a0e 0x1264428877706f2 0x21e42df885d0922 0x1fec26e886d137a) (w 0x1ebc4c4805f0c0a 0x7c067460589e2 0x276c1cd81a3028e 0x26e44f482810212)) (q (w 0x1c0432685ff0d02 0x1ddc2c480db0e06 0xc4c18c805f0fc6 0x1ebc432883305ee) (w 0x138426d84df136a 0x181443a881b0a0e 0x1404281853907e2 0xba43aa401f800a)))) (q (q (q (w 0x21e447e87cb0b62 0x18141de47558a02 0x17440c8398877b 0x1054428873106f2) (w 0x20cc1f883bd0922 0x7c43684f30eaa 0x140c29c860510ea 0x250a1dec0050a02)) (q (w 0x141e28185070b02 0x12441cc837910a1 0xed4398841700ba 0xed641983f10772) (w 0x4240c480e312f9 0x1cc402d815d039a 0xee6273841310ca 0xbdc18c892f0eed))) (q (q (w 0x23d41dc883303da 0x19342ff861f0b6a 0x14e42c487030dee 0x21d42808503000a) (w 0xef43d781a50c0a 0x7c43685070fc6 0x105440c83b483db 0x21b40f6885d081e)) (q (w 0x14042818539003e 0x7e3028875000a 0x25b20f6c0b90ced 0x7c3fd43b588aa) (w 0x131c35a84c2803f 0xef605c878e8773 0xd8220bc25504d9 0x11dc13b45078ce2)))))) (q (q (q (q (q (w 0xecc09a427786aa 0x61c11881d08d6b 0x99c07889648463 0xd6c26347558856) (w 0xe0c4d0435b8316 0x10543984777834e 0x1f2e0af815b10ba 0x181443a85bd003d)) (q (w 0xaf433283328fc7 0x7bc2c4890b0e06 0x21d420a8731046a 0x1ebc3f188790c0a) (w 0x140c29c801f0f96 0x7c4eb80050a02 0x21420f7c60510ea 0xd541bc88430d9e))) (q (q (w 0x1741cd839906a2 0x275c1f884150e62 0x21942c487010d02 0x1384274883310da) (w 0x21e40f7853909e6 0x1404281801f0fc6 0x163028875000a 0x7e31281a30ba1)) (q (w 0x7be06b80e10bb1 0xc6019803112b1 0x1c1a019c4150a71 0x264a1cdc0eb113e) (w 0x87426945018356 0x114426c45038432 0x12f40fb81cc8c0b 0x3342e841f78312)))) (q (q (q (w 0x17641c18448819b 0xab432741ef83de 0x130c37685f3055b 0x12f4336850f0b26) (w 0x2ec06381ef0dba 0x10d2224c41b0b6a 0x1d6a1acc359079a 0x40c11881cf0892)) (q (w 0x2ec06385b510fe 0x1cfc44c8736879b 0x78c2f386ec8893 0xf9429041e389fe) (w 0x28c40e1899f1342 0x28ac36e86e91426 0x142417785b08387 0x13fe31187431046))) (q (q (w 0x16d427f81ef0385 0x31c06186f711ea 0x220c25e83590176 0x106c2c486f9118a) (w 0x1c0f1866c8387 0x1eca2c9c5b50836 0x187c1e645e78b7a 0x13fc2c983ab0e06)) (q (w 0x1ddc05d80c30b7a 0x220c1ac80c711ea 0x9a425e86f9118a 0xeae20d85890dee) (w 0x70a1e6c05f1005 0x1a041e683ab0b7a 0xcca0e1c5890e02 0x6c40ef8219059e))))) (q (q (q (q (w 0x4040818231039e 0x173c329860f10fe 0x31c05d80c30ba2 0x199443f80e10b7a) (w 0x1bdc2da87030c3e 0x67444c41df8b12 0x40c06e81cf0eca 0xc347825f01a2)) (q (w 0x77c2c487030c3e 0x13e443841df84d2 0x12643bd42cf8ea2 0xf3619287388757) (w 0xeac27c873f0e6e 0xf3442c42cf859e 0xb3c3ee876f10c2 0x40c06e81cd0306))) (q (q (w 0x1624381861f0d92 0x13f40f142cf8186 0x183c0d882ce83c7 0x8b405d80c70b9e) (w 0x13c1988108859f 0x1c0c2ff82cf01c2 0x77e2de81df0b12 0x272c40a84df1001)) (q (w 0x1624380868103be 0xe1a0e1c5c10386 0x176433c83ad04ee 0x1cec47785e683bf) (w 0x21fa0e1c1c30186 0x1bdc2da82cf81c6 0x70e0e183318b12 0xe1e3f382870ffd)))) (q (q (q (w 0xeae39f82870e81 0x1bb21e6c2e31291 0x10cc23484c71432 0x10ce37c88830dee) (w 0x97629e82ad04b9 0x1bb42c688e70755 0x15bc1e6843304ba 0x162437b841b04d2)) (q (w 0x163c12e86ec855b 0x30c156838708ee 0xd6c1ac83b30b26 0x70c134841b097a) (w 0x1be444188c50dee 0x1b2407080d70b12 0x74410881b084bb 0x156c1fb42ad839a))) (q (q (w 0xf3413989f7050e 0x30c0e185870ade 0x173c30782ad0306 0x97408180d7018e) (w 0x1c0c30f86c901c2 0x1cc18543f78b12 0x6dc16c812f093e 0x1c7c12f89cd1132)) (q (w 0xeac3e887630fee 0x4e438e4433800a 0xb84234c2870ec2 0xf9c04d83ab0866) (w 0x77c03583dd07be 0x61c1fb838708c2 0x183c2f481e3055a 0x40c2e785cb000e))))))) (q (q (q (q (q (q (w 0x97406180c70202 0x34406b80e101ba 0x9a420d86c9088a 0x1c0c2f7861f0386) (w 0x1bdc2da86f9118a 0x23bc39f406b8b12 0x97602d81d083bf 0xa1fbc2870fcd)) (q (w 0x196418244339466 0xb3c03543058bae 0x162437b85b50866 0xa1c3cc406b8386) (w 0x1ac0e1879b0867 0x162437b85b5059e 0x1f7c1d0873e80d7 0x1dec12f88988387))) (q (q (w 0xf3446942cf8fce 0x12643f943cd8fea 0x121421a83c30966 0x23141bc837f06be) (w 0xd0c38086bf0df2 0x1bdc2da841b088a 0x73c0eb81b089f3 0x6c615686730326)) (q (w 0x1d8c1e684f90ffd 0x18340d8800703c6 0xd0c2e7860f0766 0x1bdc2da841b088a) (w 0x9a42c487030c3e 0x7ec1838332879b 0x19cc0c981db03ae 0x97c47784488327)))) (q (q (q (w 0x16f416741c38386 0x64c0e6819d0386 0xecc32c860d079a 0x31c08081030b9e) (w 0x199403582690186 0x38c06887030c3e 0x1b2406e80e101ae 0x16d420d84450686)) (q (w 0x1f7a0c9c5890dee 0x1cfc4ff82870a22 0x27423441c3850e 0xcf204ec2690ce6) (w 0x8ac043809b13ce 0x2740e681d10422 0xf2c1d589bf05c2 0xd7c24284350786))) (q (q (w 0xde41bf81c3070e 0x183c30681e30362 0x173c1d980070bd6 0x30c06381010206) (w 0x3741a181930656 0x111407180d701c2 0x1ac134841b0d92 0x231438185ef0c3e)) (q (w 0x162437b85b50df2 0x58c0b8876e800f 0x21e071843280d7 0x17043ae84990f4d) (w 0x1c06e80870f36 0x162437b85b510fe 0x21e2dd87b2800f 0x1d7c04dc4990f85))))) (q (q (q (q (w 0x1b2406e80c9013b 0x14cc4ef40d7800e 0x1f3c1748581129a 0x1ed418881630b76) (w 0x248406e875f01c6 0x32436485c10f6e 0x64e2dd87ce8207 0x1e06b80070205)) (q (w 0x142b785950be1 0x40e12c862881af 0x1eda0d8c6110c49 0x6432841c38b82) (w 0x76e30782ac83af 0xa120f1c22f0c49 0x1421e41fb8b02 0xab600288f0845f))) (q (q (w 0xb3e24284770d11 0x78a183c2ad03f5 0xb0c20b41e38466 0x48e09183328467) (w 0x1f4a1afc52111b1 0x26d21c3c4cd004e 0x136c3e343ab8a46 0x136c43843cb8f8a)) (q (w 0x1444043cd834a 0x7c600281f0882f 0xb6216ec00505b9 0x1416942d9800a) (w 0x10ce002898085a7 0x269a0ffc00503fd 0x14480443d800a 0x36002800c8893)))) (q (q (q (w 0x912101c0050405 0x140084245800a 0x4e00280128023 0xf12234c0050e19) (w 0x140a043c5800a 0x1276002849c8283 0x1dd2082c0050209 0x144c644f9800a)) (q (w 0x13fe00288e489fb 0x1bb2002c0050605 0x1bba181c59104b2 0xbec3144533801a) (w 0x3400986de85f7 0x164e00986c08b1f 0x3400980110dc5 0x17a614487d08bcf))) (q (q (w 0x17a62f48293000d 0x1cda2f5c6a30cdd 0x17be035874d02d6 0x17c600980110a65) (w 0x17ce00680130d2d 0x1a308c4bd0989 0x442c946238512 0xb143144593801a)) (q (w 0xb2c39d464f857e 0x194e06487c28ca3 0x268232cc5270891 0x131a336c3150d66) (w 0x9a43294673897a 0x8ec12181f08ca7 0x1a3e0b587608477 0x1a5e190831b03e1)))))) (q (q (q (q (w 0x1ed4351c28d0f6d 0x1704003c0070bd2 0x1f3a2f4c3310192 0xfb425443f787ee) (w 0x129c18546b3929a 0x165450e46ed893e 0x4c00880148ddf 0xcc4003470d801a)) (q (w 0x1cc622485ae800f 0x77e3f380c303bd 0x77a04ec0dd0139 0x1b2404e86230b7a) (w 0x1e19880070bd2 0x27624f84a70f19 0x77e3d3828d0fe5 0xcc6162818d04d9))) (q (q (w 0x17ca003c0c9000d 0x442c745e98022 0xc2618481f08b1f 0x1f720d7c219035d) (w 0xc3c18445f38d1e 0x3c407b86e48613 0x2ec06385d88c47 0x231425e83588d1f)) (q (w 0x125c2f846c99106 0x22242224743891a 0x23044d1476586f2 0x30c3ab47758cde) (w 0x1f2e061874c8f5f 0xc7a3e9c0c30e6d 0x227218fc1f1122a 0x1f8e0a780e30836)))) (q (w 0x14e23fdc16f13f5 0x127c38245298a52 0x11f447387569007 0x106c2f5891e88fb) (w 0x20560ae87328bd7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6936846554941240811728777723265028),(1,1491011),(2,1139545958608519357),(3,8120885333),(4,117658348609669),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(15,17613609726801645310645872814238875652),(17,515044718053547161499015979150),(21,1139536064345972893),(24,103374594950219899986845703),(25,1071986468787191953),(27,1026920227353051177),(30,139103322169557),(42,118761551708341),(53,869283249305419806),(60,7564034360067358957701),(62,108313439240333),(63,1121515068766961860),(65,163279624388616),(67,1134999473195065384),(69,139101979713693),(73,113260906021007),(74,1396146124410372127),(77,98966717595700),(78,123158993821792),(85,886396201694690895436865437737),(88,10404368998033204142103),(90,2941049),(102,14647097636781151109126),(103,25389877416327517323706372),(106,136902620266568),(107,139104731177119),(115,1540278906819895315),(119,134154848739524),(121,1771072099553707737096),(129,14905446623357811671084),(130,12953534641),(131,1477224663142154281),(134,544961945942671368),(135,9297978721614351212598),(136,1135017063770292289),(137,1135023660840157249),(141,125908377288905),(142,62871706577752443885592712),(145,96716463925149483541962779),(154,14905446628855839596585),(156,106115489849489),(158,87421711736972),(159,1540278906820018231),(160,1139548157161939118),(189,139101979811997),(190,1013422626637562001),(191,1288065231247106062),(192,292764215704543258),(200,10773132750418941878276),(201,1135006070264832052),(214,59485042142221567771490256506192969732),(215,10847144917140509089798),(216,262474118076966323544475885574),(225,864790092622602292),(227,195720251220004),(228,12101519016052702380037),(233,4464575992129231691817),(235,162730472685573),(236,1013428677374386333),(237,970634455073768626038872539142),(238,1013427027637182621),(239,1008906928287907880),(240,3448953),(241,14610298719827592028177),(242,32038895686789422668677150),(245,864795044384989340),(246,421967749342159459622661977500297076244484),(247,1012738319093439253098075930628),(248,12483674284),(251,71951727107389222510579413653704220710),(253,855784546461073558),(255,105015844151461),(257,1139544858761240750),(265,59488956659663841706005026728650768388),(266,1139547607808778304),(267,981902380337037398),(279,139104194322604),(280,10920927390935567114248),(281,1387177408666705956),(285,12483698857),(290,106115355779217),(302,1333091880732491793),(305,65893578449967793822720146),(311,12101501004952929615880),(312,138005085593796),(315,12544348975607361216585),(316,15436906723),(339,27808430166968156451012616),(340,16980082861),(342,12819292332),(343,130870721258093759498174490),(346,7563957791726800871560),(347,1071986467646464175),(349,75564874335441879278280861),(359,119688268305299409180672066),(360,10920936392636995239944),(361,106115557138606),(364,103915996954781),(366,139100905914525),(367,123159530176565),(378,9298023808193998979227),(381,122105418783589787358388268),(385,15237573608719084118071),(386,32038895686787773401235486),(387,824256599887757462),(388,106115691372716),(389,981897982156210240),(394,1612349146651205702),(399,6936791018916401111197),(404,1333105625097642020),(407,118210922348574),(408,11363649248705133297709),(411,1860043276791914534),(415,80273342496835),(420,108311694327940),(421,109411205955716),(422,116008275722372),(423,124804368744580),(428,107606942186589563183054925),(429,13134536697925339521029),(430,11953868503918762827780),(431,906280311418238056168472035369),(432,11953940565911115702276),(435,123709555335328),(436,118761551634565),(440,1026932878649892996),(448,16711868629),(450,1013427028107010208),(451,604186074244249544311061151885),(452,12027736550504854511622),(455,963883583378350214),(457,30528771538038851413549064),(461,12618969110134936494111),(463,1878060425020194884),(464,139103590326429),(466,1117019166727536681),(468,15385147562958698979373),(469,16779108542),(470,15053020595190753755202),(472,112709740839044),(473,1823994134176776196),(474,1099002018566676676),(475,113809252466820),(476,881501563282706316697627066372),(477,120406322233476),(478,262470492037476332792855969796),(479,139103322177749),(482,135255903707313),(483,105563585945664),(485,98962892423220),(486,9298190405637694103591),(491,564565040962561218607280554141),(496,1612345298024800335),(497,123709353959584),(506,138551350992993),(507,1135013217291386932),(508,139100838863012),(514,1013428677173125280),(520,1013428676904353937),(523,12953575596),(527,1333122117302255623),(530,4624946528543653260316782678548637),(534,139101174407332),(535,981902380739747986),(537,106115557081245),(540,14497259716),(542,139101174472878),(544,138005085618389),(548,139100905971886),(550,2287643984012358369288),(560,1878069770868924493),(564,15101165703),(565,626473224457558381117762609206),(568,123314344747336099095494722),(570,13208332683068297371689),(572,13134545706772720951337),(574,626473226892528611492075642965),(576,119996218156275477900427295),(579,1860034478551121942),(590,8412697195593711812805),(593,222655534047238),(598,1139548161053663293),(599,137455463809199),(602,2072805),(607,73752887662152878828880013),(612,1477234008990973969),(613,9335151505514488570013),(616,13208364209366475923529),(618,74357461157846294518423702),(625,139102919237789),(630,255046176864326375480163336233),(634,188022327394323),(636,15503728817),(638,1139548161054335150),(639,815248850004713617),(640,13209409044479287418887),(641,1612345298024652847),(642,4095654608808867905580),(643,15052993570294320373764),(647,1639378441399271468),(654,1135037413527748780),(656,201218077605934),(660,1062963875161702575),(661,9076838540037729075366),(662,8523413684433733386406),(665,65894058146388948185825332),(669,463918595274367017),(674,1540287703248609299),(677,15235457220),(678,139104060375253),(686,1261055728781877256),(688,117658213859413),(706,7932955736241568268438),(711,981897982156128310),(713,1135026966690889852),(720,154487222870038),(728,16980476092),(729,13208364209366677250121),(730,3383639),(741,1751936540138848260),(742,138550545711189),(743,1769950938648330244),(744,1787965337157812228),(745,118211727753246),(746,1751958533056086060),(747,1769972931565568044),(748,1842008532686258180),(749,7674633752569565028492),(750,137455463686303),(751,3800421130838347137046),(752,3800421132487614603286),(753,3547445),(754,1860016886029533206),(755,1035947774888738918),(756,981897982156013608),(757,31133566511758590756855830),(758,3318031),(759,869283245211238428),(760,981897982156111924),(761,7121262956101197283358),(764,963857187447693335),(766,3514649),(767,3547417),(769,136903425572948),(770,74357719596934553157288087),(771,3514655),(772,3547423),(776,1603340847884836900),(777,11363649245956354228265),(780,391851654850535432),(781,3481897),(783,3547433),(784,2398324448454615752712),(785,8264965591174996852832),(786,1783483730447679532),(787,14499618272979467206722),(788,1819512527466643500),(789,33249260523574189116170278),(790,138552894521374),(792,13134644785966536564804),(794,3350833),(795,1261038134985228295),(796,13134644785966536564809),(798,3416373),(801,9335151503865019818162),(802,1396151622304153631),(806,3547447),(807,14905446628856040955950),(808,6198808639032118452264),(809,123151745458229),(810,1067478469435760772),(811,11953868506667541897220),(812,139104261480629),(813,110629920827419988448559150),(814,869298093987987519),(815,80273342496875),(818,3547457),(819,3187055),(820,62870636653085369849487496),(821,188022327492627),(822,13504629007253617885254),(823,12618036865013211799574),(825,1603338098971279396),(826,11437445226701466550279),(827,421967749342159459622661963987299036446724),(831,3481929),(832,3514697),(834,1878068121400131634),(835,544983387358937110),(836,14610298737421724516418),(837,139104127295679),(838,215511728767022),(839,224855832674310),(840,1612345298024325127),(843,105015642783903),(846,75566866777478066511241399),(847,544992185599582249),(849,824257699197222964),(852,3514711),(854,1026900988382969956),(855,900800198816596040),(856,954843394345042004),(857,76473634897635738060832926),(858,2150098845719447346883892655210500),(859,864771401797632064),(861,1396151622304055327),(862,13423403159),(863,3514721),(864,1134987379439861884),(867,2810167),(868,15385048483766427336781),(870,2941225),(871,1139534415213011140),(872,3481959),(876,963850593599782998),(879,819735405523927094),(881,1035908187637710950),(882,1008886589873487968),(885,71937838568131166416920721),(886,112163072237632),(887,16980541645),(888,657604719426961424),(889,13134568224770857803817),(890,15385039458423552778281),(893,981886983952621719),(894,1139529467276443844),(895,16980590821),(898,1117012568181407864),(899,11437373174605322534943),(900,3416445),(901,1544768760739938326),(902,981897982155915292),(913,1139548161054711981),(920,1139548161054253230),(924,16980435134),(929,1013422078425292852),(930,188022327492639),(938,959367336615452819),(941,2150190453584585897409895756611588),(946,3800421137436625109000),(947,711649014467035166),(954,31133566489237843035340822),(955,13208332683068834127879),(958,262468981064678267941168398340),(959,119998505561551667107905540),(960,32038895664264827462058000),(961,3099395317541934088198),(962,1787965339640979460),(963,262463237744553761983627837444),(964,8412679160296561352741),(965,65893393982529255817584773),(966,1008926177124515936),(967,262470492037476332790507159556),(968,139104597156028),(969,7121298999746992775313),(970,13909340484164552802326),(975,8486403092793753395252),(983,136349911810133),(989,116558702215221),(997,123155772080213),(1001,86871888273438),(1002,7379517371482253041727),(1009,26297272851909225790824465),(1013,134154714497093),(1021,123709554925713),(1025,1117005970977054840),(1027,14228357173),(1029,1540278907021221919),(1031,130303739035805),(1033,1333121018260430853),(1034,1116971880478941217),(1035,32644723813290777401393160),(1038,15237474523479968129046),(1040,1116972980930379896),(1042,1396163717401862197),(1086,1540287703248683081),(1087,188022327517206),(1089,3416421),(1090,227054990180374),(1091,391851652635869192),(1092,1544774809060671496),(1093,180875501813782),(1094,108210298300744259275636758),(1095,3383607),(1096,2547993),(1097,923346238124040346),(1098,139102718173394),(1099,139102919524565),(1100,824256599485046934),(1101,9076870067985174806567),(1103,188022327238678),(1104,1396149973036736534),(1105,11437373172956055117855),(1106,16980582636),(1107,16980476117),(1108,6936696435076882391180),(1109,12617964806318856790047),(1110,981885336094474395),(1111,188022327394335),(1112,1062948476428419124),(1113,139104597057693),(1114,16980541628),(1115,855780697969049742),(1116,4464503913093844607007),(1117,16980082869),(1118,16980123829),(1119,16980025517),(1121,1603340847884836932),(1122,3416405),(1123,139104597409980),(1124,954869236693827668),(1125,16980287693),(1126,118761551667401),(1127,1261030437799772177),(1128,7564011842069356322970),(1129,16980418748),(1130,139104663568468),(1131,139104663273524),(1132,13208364209366676987945),(1133,139104999874748),(1134,139104999710901),(1135,139105000128573),(1136,3088693),(1137,134155519844565),(1139,139104999612573),(1140,4058747620859629322262),(1141,1098997070630109253),(1142,16980222140),(1143,16980025501),(1145,16980082797),(1146,3383655),(1147,2941285),(1148,16980287676),(1149,10920927384338698674184),(1151,2924873),(1153,1387141674270367780),(1156,13134536697924198768681),(1159,8412616123095850721344),(1161,170979897163798),(1162,16845750444),(1163,3210102794234831880214),(1164,391851654179627046),(1166,1035925232349929606),(1167,12544240884268099321929),(1168,12080873557),(1169,1477220814650114089),(1170,8412616116498780954676),(1171,981901280825409620),(1172,544965794837348374),(1173,136903694917842),(1174,6936818032816711508108),(1175,11437445230550092947487),(1176,180871810433032),(1177,846764701413154949),(1178,116561722261588),(1179,92368641007625),(1180,1261024939570503688),(1181,105563586043937),(1182,9335178535360133603501),(1183,137455665529022),(1184,1265559329550417942),(1186,6937173413731375992851509940633687),(1187,963849490866184201),(1189,436896997308620808),(1190,139104731644094),(1191,1121513960731312182),(1192,864776896066879541),(1193,819741999438938135),(1194,117658213859381),(1195,1396146124611698710),(1197,1261048030589878294),(1198,10920927384338228887560),(1199,846764701547470995),(1200,900806792731754519),(1201,10920927395334150496294),(1203,136903425425480),(1204,14497259589),(1205,32644723813277031559643172),(1207,1603340847750209572),(1208,12618969110134735167510),(1209,1333105625097642022),(1210,100066027806774),(1211,62870636662092569238446216),(1212,846771848440160401),(1213,109960826789897),(1215,954849988260298775),(1217,31133455808773400576704534),(1218,1013428677374386321),(1219,227054990114871),(1221,1139547610023633106),(1223,136901412290614),(1224,123709555318944),(1226,207263780880406),(1227,139105000005820),(1228,1071983718196297894),(1229,134706147893431),(1230,62871559003799854343397511),(1233,13208332683068834390054),(1234,170979897286678),(1236,9298059818841827450941),(1237,9297978755151536250903),(1238,9298185943824139460677),(1239,10920936392637465042952),(1240,11437373174605322436639),(1241,1261048029985816593),(1242,137454927274174),(1243,3800484190580187119638),(1244,170428463505427),(1245,1116998822607650870),(1248,1117010918913966200),(1249,103374594950228149008785430),(1250,139104597016763),(1251,887303695062114436),(1252,1261038134381240328),(1255,15385134050510213890067),(1256,13208332681418425950249),(1257,13208332683067693391913),(1258,2547833),(1260,2809977),(1261,12101519022650443767849),(1262,3800466176181677662239),(1263,869298093987987615),(1264,16980582588),(1268,1396149973036736543),(1270,2150190453584401461496005454520324),(1272,13134536697925339783204),(1274,1603411766250586148),(1276,2924665),(1277,123709554950289),(1278,869298093987979421),(1279,139104060186781),(1282,1139548161054351517),(1286,139102516682909),(1289,1639378441399271473),(1291,139104731127967),(1296,1396146124343336982),(1298,1612420065151172678),(1303,3088741),(1304,544994935452770340),(1307,869298644079050780),(1310,2302073),(1311,66522601144328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de240cc68f0759 0x1fec39987e30932 0x110c218883508ca 0x1f8e00387af10be) (w 0x1f9240dc889027d 0x20ce14b80070512 0xe7a40ec81d0be9 0x1254382439f8b46)) (q (w 0x13cc3f148438916 0x20cc00382930ffa 0x16fc14987fc8fc7 0x16d443f4851800e) (w 0x1a6e20d891f0d36 0x1eba401c4a71005 0x13cc41a485d8742 0x38c42e88670d36))) (q (q (w 0x214443d859508fa 0x11f600388330fc6 0x11f21cfc39f0d49 0xe7c337447d852e) (w 0xe7e20d84bd0bd6 0x1c23e84f10f99 0x9fc10c81e488fb 0x17ae2df887a83cb)) (q (w 0x1c1a190c3210509 0x216234dc8ab0d8e 0x16fc42b46c78b7e 0xe0c1bf878e8fc7) (w 0x1e1e0d587868f1f 0x20ce07589a50e0d 0x1362385c70b10fd 0x145c0f8438f871e)))) (q (q (q (w 0xbe617c82fa90a3 0xbee24f84a70b1d 0x13f22c7c2dd0b5d 0x23d41094327864e) (w 0x2196013812490bb 0x21b626e84e510c5 0x1b2c362861f10b9 0x94c25e8189098a)) (q (w 0xcd619a800490bb 0xfb42dc4875916a 0x8543db43ed8b2a 0x22060ae88ce90f3) (w 0x1e623a1c4050e85 0xb8c4904889851e 0x1ed244ec9e105d2 0x1cea455c295051e))) (q (q (w 0x149c11748c18186 0x16aa178c2dd05e2 0x32443c451b8a36 0x1a2c39c4879913a) (w 0x1d72345c5950b56 0xaec082489d82d6 0x3743bc48e5867a 0x50c24688ac91e3)) (q (w 0x21e406487cc915b 0x240609c873291fb 0x1aba47ec8bd11f9 0x2416009800d0022) (w 0x17ce07180dd0be5 0x1ff247ec00711f9 0x21e643c88fd000e 0x23f626e84df1069))))) (q (q (q (q (w 0x12ca483c24112ed 0xbc4490490b87fa 0x21e419589e10536 0x21e419582a2921b) (w 0x14c6298822e9223 0x1d32486c90d1221 0x145c298491182ae 0x241248dc5ab0a63)) (q (w 0x4224a1c49f094e 0x127c2f34949809e 0xc860db83208bcf 0xc820c2c18504d9) (w 0x11b408f43218b06 0x23c113838e88db 0xa44e3438f8122 0x1e462b2879092b3))) (q (q (w 0x146a265c5730995 0xd143be451b8ad6 0x1d1621087448ad7 0x27218fc2d9063d) (w 0xd0c3c7409d8932 0xe3e111838e8efb 0xaa109c1890425 0xd54276402b8996)) (q (w 0x16c42cc88508997 0x84a276c2dd0b5e 0xa123c7c8f50c36 0x8ba428c5510ab6) (w 0x19662b788b50cb2 0x17942fa4965917e 0x1dd60d287748bcb 0x1f5c23584cb0fc1)))) (q (q (q (w 0x165414584dd131e 0x285c18f446b89de 0x10ba4b6c8bf0aee 0x9cc2b181990016) (w 0x1acc17b870b04a2 0x110c17784e312da 0x15dc2b785950862 0xd64485442f917e)) (q (w 0x12f423a869908e2 0x1d4c3a787510d1e 0x57c06186371102 0x35a1acc2750006) (w 0x1ae41ac40d78aee 0x17fc46288830da2 0x1aac35286a70b6a 0x35c3e98833113e))) (q (q (w 0x137413c80e3085e 0x21e4235841b0722 0x1d3c3ba875081af 0x23bc06180e30e8e) (w 0x106c23580d709ba 0x250a06bc90d09ca 0x1da450b84490f22 0x137413c43598aee)) (q (w 0x1cec2728799085e 0xa2c3cc80c301c6 0xa8206bc0d7121a 0x21e4195842f92ca) (w 0x216206bc0d7121a 0x1aac326892f09ba 0x1acc3b782f710fe 0x1f2c07184e312da)))))) (q (q (q (q (q (w 0x1e9c3ee85770886 0x243406b885f0516 0x1664103842481af 0xbbc27185b107f2) (w 0x1aa4223420791ce 0x12643e943f98c96 0x1d440d283f91362 0x21e420d80c301c6)) (q (w 0x2304145897509ba 0x35c486859511ce 0x243410380d687f3 0x4da06bc3f90f5e) (w 0x223c30386610246 0x1f32091c1490c96 0xfe43d780c90742 0x4c29940d781ae))) (q (q (w 0x52624a848b08d2 0x1c06b80c908f9 0x11244e281f081af 0x4c3b343a18ade) (w 0x109634b828487f3 0x80a235c31307d9 0x229a238c33d047a 0x11f62b685950e46)) (q (w 0xba4276823f0679 0x104622e841089c7 0x80c299c1b710a1 0x1d0a101c33d0b5e) (w 0x157c456838f08ba 0x80c174843d0642 0x34406e875f0622 0x80e2b685830886)))) (q (q (q (w 0x237a34bc22103e1 0x15b42c746b98ada 0x4400983488b1f 0x10fa1b7c36f06d6) (w 0x1274009870b869a 0x1bd224ec011001a 0xdec443472386a2 0x173c0ed474380a2)) (q (w 0x1f4184847083b7 0x1f6174812f101e 0x9c2238c0e11291 0x5c44ff85af00fa) (w 0x56c4d9407d85d2 0x1e4617888ec8eeb 0x254a3e9c363087d 0x3a43bf480f81c6))) (q (q (w 0x108c07340e98ba2 0x1ec4309886681cf 0x6244b786128eff 0x1bfc2d588570a12) (w 0x15b43f586f48dff 0x1bd64b486f49067 0x11aa43cc2530c25 0x23d4055446b8b02)) (q (w 0x22b60d284868157 0x283446fc0c10ead 0x111c20c889491cf 0x191432586a911df) (w 0x200a322c25301c6 0x1de4485c8a70a2a 0xbc446f46458c8a 0x15b432287e5116a))))) (q (q (q (q (w 0x165427e46458ffa 0x239c322490d8ada 0x2436191890c8c8b 0x9ac51849438fca) (w 0x265c463874f0a12 0x19da135c595057a 0x9b428182ff031a 0x19342f188f5130e)) (q (w 0x12f42c487030dee 0x31405c84b50e9e 0x3043a9873704d6 0x283400182530ada) (w 0x3043a8426b84ea 0x9ae506826b0ea7 0x1c342d983dd0a41 0x1b9c27988970e8e))) (q (q (w 0x232c06280b90766 0x16d428082750006 0x209437b88f50a06 0x1624381864d097a) (w 0x231e50684b50e9e 0x24a245bc08d116d 0x1cea494c253034a 0x3043a88929118e)) (q (w 0x23ba463ca0d01c6 0x23be2c486f70b6a 0x232c376494981d6 0x2524376876292a7) (w 0x1cfa463c8cb118e 0x105c00285810182 0x28342b688b505ce 0x23ba463c8c71293)))) (q (q (q (w 0x13f435948ef81ba 0x1d8a4b4c5810b2a 0x231c4a988c711de 0x1ce417b88b8918f) (w 0x1a2c46586ed0ec6 0x1f4245cc8c70ada 0x1ce434588b9121a 0x15b432285c1118e)) (q (w 0x22e617488de8c8b 0x16ba463c269053d 0x24362b688ef8882 0x11124b6c0eb1159) (w 0x9ac4a4496f8a7e 0xcda135c56d0d16 0x3043864337834a 0x232c50684a7093e))) (q (q (w 0x1622135c8e704d6 0x252607588e7932a 0x1064309811b0fe9 0x119c06e8447113e) (w 0x1c0c37b85e30b6a 0x12ac221879b0b12 0x190a08dc2bd0ec6 0x11f413c82f30566)) (q (w 0x25a44bac429096a 0x25243e882f103d6 0x15b422187f706f2 0x25a6270876304d2) (w 0x25a44bbc4f30fd9 0x15b42d784ab0236 0x170446586ed0b2a 0x1c1a08dc26b0c8a))))))) (q (q (q (q (q (q (w 0x191612980eb1226 0x136c270863d0efd 0x1de412988a30c8e 0x1ce44a1873905ee) (w 0x8da3bfc5950d72 0xcc4317817f012e 0x173c30383330aba 0x192c33085f50c76)) (q (w 0x228c42e89870706 0x142412982fd0c8a 0x229c3f2820f10ce 0x1d5c17884ed096a) (w 0x21bc06080b9018a 0x1ae440f856d0efe 0x16bc3bc85950ffa 0x1ff42b6877902a6))) (q (q (w 0x9ac08d890b0b2a 0x3ac1bc88e6812f 0x1a7c27987968237 0x16043da811b0f7a) (w 0x1d7c3e38417000a 0x15b434582e305ce 0x1bda0a9c56d116a 0x54a0bfc58912da)) (q (w 0x46c4bb4153812e 0x46e3b1817f0f36 0x1bdc32685b512e1 0x173a135c5890e06) (w 0xbdc135462f86ae 0x3ac08d87f70e72 0x19643e8411b8ec6 0x54c3db88bf0236)))) (q (q (q (w 0x17c208dc5c1012e 0x22d425382e3093e 0x16220a9c56d1196 0x38c44046458f2a) (w 0x46c04b81528cb3 0x46e2e0811b12a6 0x25b42fa86370945 0x17143d8886f0e2a)) (q (w 0x167c19582930d16 0xac3ab881f0ada 0x4d20a9c9650fca 0xf9c01a80850bda) (w 0x4dc09d844b0216 0xccc30386a9046a 0x25b44d886610c96 0xd617e80eb034a))) (q (q (w 0x21644785b50735 0x8c02f84131069 0x8d439981790212 0x1ce411082250666) (w 0x1124107803510de 0x52c43984ab057a 0x22fc465802b0eae 0x17d433082fd01d6)) (q (w 0x1f943fe87b1010a 0x1f3447c877912ca 0x10ec2798466806b 0x110c4a685530277) (w 0x1f3422485270ada 0x1ccc02e88348443 0xfa401184f30737 0x42409d84290e0a))))) (q (q (q (q (w 0x110c0bc89870bea 0xac3ab814b0ada 0xbf407588bf1196 0xb6c11d89650fca) (w 0x1ff401a8221044a 0x1f3422484ab0ef2 0x1de40a5815311f2 0x25c3e6802b0eae)) (q (w 0x46c48540238236 0x10a42b140238046 0x15dc2b68874806b 0x1aca08dc023012f) (w 0x13f42b6873912ea 0x110c14d82f103d6 0x15b42ca85770956 0x54e15985628297))) (q (q (w 0x12d423e827905e6 0x15b439c86b30852 0x2c32a41798b2a 0x16bc278814a83d7) (w 0x14e20a5c5950ada 0xa6a110c5170402 0x52c011422589e2 0x163c0bc411b8236)) (q (w 0x15b44a685270b5e 0x2b40c0414b8b2a 0xd340a940ad84b6 0x4c006801103e2) (w 0x1ce4253849f04f2 0x13f42bb8a170b2a 0x15b425a847d0b5e 0x15dc50b88cb0b2a)))) (q (q (q (w 0x46e08d802302a7 0x75a0bcc595064d 0x217430886cb0c3e 0x1f5a0c0c1a50312) (w 0x1d3a0ebc76113ba 0x178c309423b8182 0x60425686128567 0x1b344ae42db84a6)) (q (w 0x15b450242f39346 0xf9e4988398864f 0xf7412880350bd1 0x1b9c17b852104fa) (w 0x86c251864d129a 0x23a44db86ab0a3e 0x16542b687430896 0xde413a800301c6))) (q (q (w 0x1ea425e84cf04f2 0x15dc2f0873b096a 0x38c015893b1196 0x42c09a4035852a) (w 0x181c2518123026e 0x1aec226864b009e 0x1d1c0d2835905fa 0x13bc01a87a11062)) (q (w 0x38c10a802b1276 0xd613a82950006 0x1dca085c4dd0f55 0x15dc39c83ed0bce) (w 0x48c17b89868247 0x17c08485f5010a 0xac49d88cb0216 0x35414a80e3042a)))))) (q (q (q (q (q (w 0x75a01ac03509de 0x216145879905f6 0x21414584dd0fc1 0x46c46584ef006a) (w 0xa5410a40358046 0xd414b811a810b 0x156437f40238046 0x1c0c2f1856d1066)) (q (w 0x1bca01ac6f91106 0x1564284843f06a2 0x35615e85af0b62 0x15b437c8883006a) (w 0x1e9c42b80230b12 0xd601187c310be 0x5c4276830f09c5 0x15b414f80c10e76))) (q (q (w 0x15044fa85aa8217 0x15b441986130ab2 0x15b406a81891106 0xba411d40d59106) (w 0xcf40b8823a8237 0x145c2cc8309020a 0x35408d85b10b5e 0x162438186f90bc6)) (q (w 0x5c446f411b8ada 0x16641848105067a 0x22e42d885af0a2e 0x42c14f856d0236) (w 0x102424e410b806a 0xf8c25c8367112e 0x46e477856d0676 0x5543af86eb0e35)))) (q (q (q (w 0x6dc1018109028e 0x10f439e84f70a4a 0xa7c174833b0672 0x48e3cb87bd00be) (w 0x42409bc0d110a1 0xcf427b8145036e 0x166418481f1020a 0x48c2d885af0a2e)) (q (w 0xa7c2b687bd00be 0x37446741238f2e 0x5ac0b9875f0e36 0x17fc09183e3028a) (w 0x1f343cb85890e06 0x1d3201ac0350216 0x14444ff810b8182 0x41429441238f86))) (q (q (w 0xdbc20082d7087a 0x16ac2ac8597087e 0xd428881230b62 0x52a01ac0230ada) (w 0x232c2c0809d055a 0x5e4383876e8247 0x216431d8739111e 0x1f74129818104da)) (q (w 0x11f445385090246 0x6243f9856d0886 0xa8a0a5c2bd0f86 0x18f406a4035806a) (w 0x5e602f855c81ab 0x3ac13541d7906a 0x8560d289a28407 0xd211dc4670875))))) (q (q (q (q (w 0x10bc01a4279917a 0xd5c263403584f2 0xc9c08542798316 0x15b4221813b0ab2) (w 0x8c01a82930f86 0x11f4091829c8547 0x4ec20c84468247 0x110c2c486f70b6a)) (q (w 0x149c11787dd01c6 0x110c23e81230742 0xd4151885f0ada 0x145424e41238046) (w 0x4ee44b856d0a9a 0x15b4465848b0939 0xa7422e83be853b 0xd42748123092a))) (q (q (w 0x21f429f84d0806b 0x177a14ec51f0247 0xb5e0d282a381c6 0x4b217dc57710e9) (w 0x25c01a426384c6 0x16540a585ae812f 0x17d42ae414b8ada 0xc3e17e805f130e)) (q (w 0x1fcc3d381530ede 0xd660d2885886af 0xd5e01183570069 0x2e406286a901d1) (w 0x1f0c17e88a30c96 0x54c14b87130ede 0x20342c3859f0b86 0xd5c01a80230fe6)))) (q (q (q (w 0x3a6011882b012e 0xa443d3828b0295 0x215c04b80e90fba 0xd42728023006a) (w 0x46a04bc03509de 0x18bc49140e98ada 0x1c441bc8545083e 0x1fdc30b867d0d4a)) (q (w 0x167c26e80d50b92 0x1fa401a85870046 0x1e6c3db87ed0312 0xd404b845f01d2) (w 0x229a011c035010a 0x28c38c40858a62 0x9401483ef00ba 0x14dc1a88655102e))) (q (q (w 0x153421c84010a12 0x1e841bc87a10276 0x1cbc3ad411b897a 0x95412b82350e42) (w 0x9b411881d1039a 0x1b2c05185e312f6 0x9401482bd07de 0x19542d78611002e)) (q (w 0x156420085090a6e 0x262c09d854d0872 0x185c0c4845f0ada 0x5e22f811b01aa) (w 0x8d40b289fb0e59 0x1d442ae81d10ee6 0x35406085f70c2e 0x20bc3d5805f0312)))))))) (q (q (q (q (q (q (q (w 0x5e22f84dd002e 0x10e420c83510ec9 0x35602f845f1316 0x5c3cb87bd0f8e) (w 0xd404b802309ba 0x941f780a2802f 0x14dc32a895902ea 0x10e42008367092e)) (q (w 0xac45f813b0a9a 0x117c011832b002e 0x21b200bc035012e 0x5c3d4882d01aa) (w 0xd42788035012e 0x5d200bc03509ca 0x5a011c3ef0146 0x1f6200bc03509de))) (q (q (w 0x16b416d83350b02 0x28c438185090bc6 0x1e8c2ca81890b12 0x1f6405a8214806b) (w 0x20fc01a87bf050e 0x5c06b87a30d16 0x232439c883e806b 0x25e28485171462)) (q (w 0x16cc3ec851f1335 0x228c3b540b5842a 0x266c17b83190fb2 0x2d441f85230e72) (w 0x1c0c37b864d11ea 0x1e8c01a88d70b12 0x112a01ac01701ae 0x1bdc05ac5b501c6)))) (q (q (q (w 0x20fc1bc858901ab 0x35c2e087ef0d16 0xa343ec411b802e 0x17043f780350236) (w 0x1daa08dc01701ae 0x147c4a683191292 0x162437b88f50b66 0x4ee1bc801701ae)) (q (w 0x4ec0a5c4e1107d 0x46c2a3828d0fb2 0x5c2e087ef006a 0x235417d403581ae) (w 0xb5c3d1411b908a 0x4ee1bc80d7002e 0x20fc09d891b0fb1 0x209c41e803511aa))) (q (q (w 0x5c06b883b0b2a 0x20ec01a884509ba 0x35c00b8827107a 0xd427888448277) (w 0x5c413883d1076 0x1daa01ac13b01ae 0x1ce424c82f70406 0x1e8c10a813b907e)) (q (w 0x1bdc47a801701ae 0x122c49341538b12 0x16542d585150407 0x10241104215892a) (w 0x122c28b89270b62 0x125427b8523045e 0x20f441381530fb2 0x5c06b8845006a))))) (q (q (q (q (w 0x39c317839482a7 0x140410d852107c2 0xde425e85b31346 0x16d447a86810296) (w 0x162433386f70e02 0xcac2e387110e1e 0x35c00b88050b3e 0x1c1c2a1866e8297)) (q (w 0x35c24c876b01d6 0x19342da813b002e 0x1fbc2c487030dee 0x12ac00b80d70296) (w 0x14e420489268277 0x8bc28b82430916 0x1bdc47a85b30a3e 0x138424a883f0b12))) (q (q (w 0x5c06b813b0fb2 0x20f4413884502a6 0x4ee01a80d7002e 0xa6a0a5c4990ed5) (w 0x22fc1d0415384d2 0x90e14587be8443 0x5c14dc5650429 0x12d401a813b01ae)) (q (w 0x187c0d281f6806b 0x20fc34f87a28277 0x5c06b803509be 0x62404b85b083ef) (w 0x160414383350f7e 0x20f43d181f70fb2 0x5c08d80d7002e 0x139c01a409781ae)))) (q (q (q (w 0xbc43dd4097812e 0x211208dc0d7002e 0xd416dc39112ce 0x1fbc41d85c105f7) (w 0x25e00b80d7012e 0x25c1abc4f30069 0x16c428a8926812f 0x160423583350916)) (q (w 0xace15987028743 0x35c00b81f705f5 0x28c408d88f283ef 0x1f6410a88d70312) (w 0x20f43d1809703ee 0xd449a80d7002e 0xd416d801701ae 0xd5c25a801701ae))) (q (q (w 0x6240e3813a802f 0x16c42848a30806b 0xd0c1a28444812f 0x7de115865c8237) (w 0x4ba10ac51f0b65 0x21aa16dc3d7097e 0x1a3217dc4fb0b66 0x16cc4d186270436)) (q (w 0xde406a421b85f6 0x31405c85d885f7 0xd161bc89228687 0xa121abc89d0f35) (w 0x1e7c06a43bf81ee 0x72602b81c887af 0xf7607083830895 0x6b21f4c4230cd5)))))) (q (q (q (q (q (w 0x4220d6c3790a8a 0xefa1f6c0dd028e 0x23d40d643bf8376 0xa3c3fc41ad8b6a) (w 0xcee19d85b08833 0x62418a88f7038d 0x67c00f41c789f6 0xc564b783e0803f)) (q (w 0x9b60e589ed04d9 0x31400f878504fd 0xaea217c2530172 0x20e2224c5510aaa) (w 0x3043e0446b802e 0x1c5a24ec74b08fb 0x1c7a256c15b029e 0x12fe2568763029a))) (q (q (w 0x1f02173c2e70551 0x11f2268c7bf01ae 0x1d2c244859711ba 0x134223ec0170912) (w 0x165c19388dd0192 0xc9c235848908fa 0x11f62cb848908fa 0x15b4060807d0e95)) (q (w 0x8440e8407d8f82 0x8460c4805f12ba 0xa1c1d0803d00f9 0xd54461407d802e) (w 0x32414387c08743 0x1f2271c07d01ae 0x17c2276c2871242 0x4bc1ec848f0192)))) (q (q (q (w 0x13b417489ff02e2 0x138c03e847d050e 0x11f602d893880fb 0x138e10b80d7124d) (w 0x3f6229849301f9 0xa8a229c0190211 0x2a2276c1ab0706 0x29a124c4130492)) (q (w 0xdbc21b44f782e6 0xb340c244378ae2 0x13ee2ba88e2830b 0x1f6227ec5c10d6d) (w 0x27b2280c7db01ae 0x1b14118861304f2 0x14a625e86150c76 0x14a2298c2910f45))) (q (q (w 0x1e8c02f82f3110a 0x210440282c70522 0x20f414d884706f2 0x154614787ee8537) (w 0xde4443429b8536 0x90e14d82428aab 0x180c12180dd0295 0x23d410a85b88297)) (q (w 0xb1c068852910a2 0x57c00b88470aaa 0x674192828f0fde 0x17c4a582f30ed6) (w 0xde414587bf0a62 0x20140a5883b0c06 0x52e41e857b1082 0x856250849b0be1))))) (q (q (q (q (w 0xe52121c0170f81 0x33214dc3e106ee 0x19c41ae40bd817a 0x18ec3c7863e819b) (w 0x15bc321439584a6 0x31c1d9452984be 0x116403f45318176 0x159600b887a80ff)) (q (w 0x173a2c7c4151309 0x38c22345998172 0x15c02881ac8b5f 0x74604181d0835b) (w 0x170e0d284bd12d5 0x4222e4c1a512ad 0x177e02881ab0bca 0xb4203fc42700fd))) (q (q (w 0x15c407742d180be 0x17c041895c8bc3 0xb0e161801e8107 0xbd609382f5025d) (w 0xd820f2c1e504f9 0x115421d43618786 0x17961b584388787 0x24aa2f3c0170f9d)) (q (w 0x179c3e045ed884e 0x145445845e78702 0x179c2688587042a 0x8d40e744d18f9e) (w 0x181e0b784b88bcf 0x12ba317c1471391 0x3743af463b862e 0x1976219833c8c87)))) (q (q (q (w 0x1ef2333c259003d 0x1f1c29d866b89de 0xa64455879709ba 0xeca337c7cd0f82) (w 0x18a4264837d0042 0x96c0fa878109ae 0x9fc16881cf0a82 0x223c47a861b0cfe)) (q (w 0x17d42fd82ff0602 0x1ef402f895b089a 0x1ee406d81a509de 0x13743e3832b0f92) (w 0x1f0c252875f02a2 0x22ac3e6866f0922 0xa643cb44c98f9a 0x131a264c7cd0992))) (q (q (w 0x10cc09441c5838a 0x16ec3e141298232 0x135e00384c8898f 0x16ec3e7800511d9) (w 0x15fc24882150f86 0xc4c26484d70f82 0x135e2dd84c8800b 0x161c0e08005053d)) (q (w 0x1442e840058992 0x16f43e7405780ae 0x19d634886748cdf 0x17c2348c5c10f99) (w 0x1dc1ed4405880a 0x93c3c9436586ca 0x110c12181928d67 0x31c2b584348327))))))) (q (q (q (q (q (q (w 0xce1278032886b 0x29235cc15d1365 0x22405246cd881a 0x914219892c8113) (w 0x3142cc423d847a 0xc561ef8314848b 0x80615882010d2d 0x46414280930285)) (q (w 0xe1c1ed409384ca 0x86a158c5130ae2 0x6c1ae421b899e 0xdb403783da8037) (w 0x34c06c85d080df 0xd760b7841081a7 0xefa1c3c59d0a59 0x53c39b43bf8b06))) (q (q (w 0x1e8c06b87a48823 0x1a5e42885b88b33 0x1efc3e680070f81 0x211406b88528de7) (w 0x160c1c5852a8dff 0x16fc42f438b8376 0x1c0c32680308a57 0x1742018c6f70b6a)) (q (w 0x19e2387c0bf08e2 0x155c1c346798d1e 0x84e1298212870f 0x177a11ec16d0479) (w 0x17c0d645df81be 0x1c4e0618758835b 0x1c8608480df0d1d 0x14639080510d1d)))) (q (q (q (w 0x1c8603d851907b5 0x1a2397c1f50989 0x1fc239ec00b001e 0x1d0e3fe87ef000e) (w 0x1a223b2c53b1055 0x17f435484810e8a 0x1206323864b08c2 0x17f624880171099)) (q (w 0x7122c2c0fb0b09 0x14fc057827f0f06 0x13c07185af0a86 0xd841cb41c580be) (w 0x116c2f643618732 0x150e27887b2872f 0x61c30b888313e1 0x150412c801f0462))) (q (q (w 0x20da2d7c27d0502 0x137427788710a76 0x17b62a1849110aa 0x1dfe02d815b01e5) (w 0x84a1c4c6790711 0x1924368861b018a 0x21c233cc27f0427 0xa2c268478f89ba)) (q (w 0x3242f687938fce 0x20ce22f88470f2b 0xd4448488ff0689 0x12f41c0843910aa) (w 0x137414588710f9e 0x20dc2f687e70a86 0x1e5442388691066 0x22322a1c4ef09ca))))) (q (q (q (q (w 0x1c0c37b864d11ea 0x1a122f6c1a50b12 0x96405789b90556 0xee430585d50b96) (w 0x19cc461801d03fa 0x92200ec883097a 0x1c43d40af80e2 0x7f2124c4e503fb)) (q (w 0x61c2e142ab8f1e 0x131450981ca8773 0x140c36e8629030e 0x31c14085d90766) (w 0x1b1432686c90da2 0x1a9c12d82590c2a 0x245c24386ab0d4a 0x92443484bd10fe))) (q (q (w 0x208c43b80e309da 0x1ecc15581a50836 0xe0c07689828493 0x7f4124879281db) (w 0xaae13485cc8493 0xa5c26842498492 0x7f60fe82490192 0x15aa017c02f0061)) (q (w 0x26411c403186b6 0x73c0e681f51442 0x1e1431a80510346 0xf7c34483ad0ba2) (w 0x1a0413b89db1246 0x17fc30f88c508c2 0x1c0c37c87010c9a 0x214c14387db0b12)))) (q (q (q (w 0x21241038855052a 0x7044278809006e 0x31c02f83550982 0x1d2c06487c10176) (w 0x25ca028c7f10186 0xa9a00fc135003e 0x4042d7409987fe 0x40606380bb00be)) (q (w 0xe8c23b841d0131 0x42406d80b1074e 0x19341aa82350202 0x1a3c34c80c30bfe) (w 0x31c05d85d10c02 0x17c30f823105f2 0x137442940998a62 0x6942de80b1909a))) (q (q (w 0x964157809912e6 0x213c17c801f0b22 0x130406487c1006e 0x2ec02f861f0462) (w 0x2664048531018e 0x1f6c14585bd10a5 0x3243e080990203 0xb0400f81008133)) (q (w 0x213c40485310132 0x187c11880c90f82 0x7e06380bb00be 0x68c140832d12e5) (w 0xa2c3ed80df0c6e 0x1f0400f85bd10a6 0x187c2ff864d0192 0x30c103874a803f)))))) (q (q (q (q (q (w 0x21240e0801f10aa 0x130406487c1006e 0xdc1038848803f 0x32406187c10e96) (w 0x26642a84c10382 0xc629f86390061 0xc42e882cf123d 0x276c49183df0072)) (q (w 0x7c34186a10d96 0x202405d80c700a2 0xc604c8355109e 0x12f41be86391031) (w 0x121429f891e8073 0x8d407940df8c72 0x189c34983ff02b6 0xe41c4803b01be))) (q (q (w 0x276c491827707be 0xdc34186a10d96 0x2640288031003e 0x202402f80c90f82) (w 0x7e1aa84c1109e 0xc610583d90a39 0x135c3e788d710e9 0x52201cc4310afe)) (q (w 0x90c33740519322 0x37e2de87cc8133 0x406000853f04f1 0x73209ac37504dd) (w 0x9e40c584bb1136 0x1d7c1f9809a8293 0x112c21080dd0d12 0x16d43dc87c9088a)))) (q (q (q (w 0xd4c02f83990dee 0x162438086811246 0x1744070844a8137 0x1a0427a81c90136) (w 0x162437b87010b6a 0x1324112409b8f72 0x16d44e140e18b0e 0xdb421c418b911e)) (q (w 0x126432188868347 0x82e1a88344839f 0x1572070c29101c1 0x21f2112c0dd1282) (w 0x24941a2867b0b6a 0xe4407087970836 0x8e627284dd0f8e 0x17c0288145039d))) (q (q (w 0x13743cf80e10f2e 0x8e43df845f0722 0x12443e040518cd6 0x18a2028c05101c3) (w 0x16fc26841cf8a62 0x13243db80510f86 0x17fc23e40518b0e 0x9260b583e28473)) (q (w 0x90c3e7805101bd 0x9be3dc80ce81bf 0xfb43af84990475 0x16d40a483e904de) (w 0x1bdc2ff861f1106 0xdcc1bd87030df2 0x1ef402f809b0b12 0x266c2dc84df0ab2))))) (q (q (q (q (w 0x1c29180df0f6e 0x13843cb85830de6 0x26e02887cd0f82 0x37e0f889150d39) (w 0x26e04d84db0f89 0x1443e68491098d 0x26e04d87390f9e 0x1f0a0a4c0510d21)) (q (w 0x1f3404c81490922 0x1c070409980a2 0xc4c04c87b681c3 0x104c4ce409b8136) (w 0x1cc0524149849e 0x9de04c86a284df 0x1f043af879f115d 0x1012157c4910932))) (q (q (w 0x28fa160c45d092a 0x16c24887c101ba 0x1d7c38d82770f2e 0x1edc0a2816b02e6) (w 0x9de02887cd0132 0x1bdc16085b5055d 0x9dc24885890de6 0x1443e6809b0916)) (q (w 0xe400287be8137 0x1f3c14682430f2e 0x1edc04d87c30b76 0x1602887cd0132) (w 0x1f0c02881930f99 0x8540bd89208133 0x1443e685bb0f9e 0x1f043e180390f7e)))) (q (q (q (w 0x1f343e181c30132 0x261c3e0403980a2 0xe400287b50922 0x26e24880388133) (w 0x64e00283d70f69 0xf2a0e1c4950071 0x183c3be81af038a 0x17c42e784210782)) (q (w 0x39c243844b088e 0x114c017848b0132 0xe43dc87c9147e 0x1f0407181c30862) (w 0x1c0c2ff864d0136 0x1bdc2da86f91106 0x1f3400287b50b12 0x138414f402f80a2))) (q (q (w 0xbc0a283e30326 0x1443e680390b12 0x16002809b0f82 0xe400280e10f7d) (w 0x28fa002c0510f9a 0x85a017c05d029a 0xd9c1e880398916 0x146453845d0972)) (q (w 0x212a04cc0cb0e95 0x324002409b896a 0x3820c9c29301c3 0x138c28a85ab0ade) (w 0x14441c84950916 0x119425c40518b2a 0x122c10b84091196 0x1460288587092a))))))))) (q (q (q (q (q (q (q (q (w 0x14542d882010a71 0x70e2188464835f 0x161c0e1843f1071 0x105c4da85490ab2) (w 0x137c29c851907aa 0x102425c852309f2 0x71617f81ec8387 0x6344f482530a06)) (q (w 0xa4c14680050fb6 0x7b625e8809109e 0x11d410e82ff0a09 0xa1c3ed88d9125e) (w 0x1e943c48187000a 0x23d4261802103da 0x1be437b864d1106 0x14242c48a310e06))) (q (q (w 0x7b642584bd109e 0x11f428f80330e51 0x1f6c10ac0db11b2 0x28c43c48005050e) (w 0x23d438185ff1096 0x90e3d285890dee 0x1ca210ac5ff0429 0x1cc13685d103c6)) (q (w 0xf6c24e80c5083e 0x1e241a8825704aa 0xa1c00281d30c26 0x169428682150fb6) (w 0x187c2f188f50486 0x1e942c487030dee 0x7b44258809109e 0x12643b681c3109a)))) (q (q (q (w 0x21542de87f10812 0x10cc4aa421580a2 0x14e429385b7067a 0x854149824b000a) (w 0x1db40e1884d03da 0x16f43f884090932 0xe20e1c05110aa 0x70e0e18039892a)) (q (w 0xbdc18c892f0ed9 0xa7c170856083db 0x26bc11581ed067a 0x193430f84db109a) (w 0x1e9402f85890e06 0x161c27388290326 0xa1c070419384ea 0x64e0c987db03db))) (q (q (w 0x85c2a584090561 0xa1c245849506de 0x90e2c388c6842b 0x8ac1278947135d) (w 0x9b6169800484ab 0x187c12a8243067a 0x8542c487db0e06 0x21340c988390f4a)) (q (w 0x10cc24e419389b6 0x64c149824b067a 0x8fc0c942158a4e 0x102428984e90a72) (w 0x8542458495042e 0x21344ea892e8327 0x13a43ed87a509b6 0xbdc18983190eda))))) (q (q (q (q (w 0x16f43f881c30326 0xaa2028c05110aa 0x64e18b8417087a 0x70e1718997006d) (w 0x220c47a80350135 0x162438186f90dee 0x21342ca81c3000a 0x187c12e40358e72)) (q (w 0x8ac12787030e52 0x265c19e85890f12 0x16041438335000a 0x16543d280350fb6) (w 0xba424e40358326 0xd4149824b067a 0x16ec3f888550326 0xd602888490b82))) (q (q (w 0x1e92028c0c10009 0x28fc414805b09e6 0x5cc3948145005e 0x26e0b5876d01b6) (w 0x154c4fc87eb1185 0x22d4284884d066a 0x212c2b688a70d16 0x22cc04c4193896a)) (q (w 0x20a204cc8bd000a 0x4ec3d283a109e6 0x213209dc839109e 0x145c20b813b0e72) (w 0x151c19a85b10a12 0x1bdc44188f50132 0x142c487030df2 0x20e445e84b51096)))) (q (q (q (w 0xcd404b884c8133 0xa342c087390f12 0x212c45e80050626 0x2643ed4097896a) (w 0x212204bc193012e 0x25c42a85bb0136 0xa4c0024099806a 0x5c4143849c8137)) (q (w 0x212404c87db006a 0x26604b88550b76 0x125410b84b7035d 0x4ee39c848b0a46) (w 0xaf419981e10cc5 0xbf401a81451176 0x170442484990eda 0x2643f885bd10aa))) (q (q (w 0x162451783a08327 0x16ac28484f31052 0x213425a884b0b2a 0x170442480350276) (w 0x1fc42de88550ade 0x3941d941af8132 0x175412c827d0cea 0x840c8860b0c1a)) (q (w 0x23d426284c303ea 0x1be437b864d1106 0x83c2c484bd0e06 0x20e445382210a12) (w 0x202442781c1035e 0x4ec42684b51096 0x12643b682fd006a 0x16f442a85c11092)))))) (q (q (q (q (q (w 0x140c980990fe2 0x6944ea86ba8043 0x4ec42680210f4a 0x212424c876d006a) (w 0x1fc42de88550b82 0x149c39840218132 0x22fc01087db045e 0x21542ca80050ade)) (q (w 0x32404c87f10b7a 0x20e446580388043 0x21542e088490042 0x8604c87f10b7a) (w 0x20e201ac2e30009 0x16c51f413b803e 0x64e0d286448323 0x27020d7c1310c59))) (q (q (w 0x96c33341c38942 0x21540fe884683c3 0x88614a8004842b 0x1d6a117c1a50cf1) (w 0x152447242438172 0x3243ec42558a9e 0x9de064892684bb 0xcba149c0c90f45)) (q (w 0x94c0d28213012a 0x1f5c41787a1105a 0xa3c26e84f109ca 0x8ba109c2211052) (w 0x20bc41687a101c6 0x137427284f10426 0x84e14787d704a6 0x84a154c4a50edd)))) (q (q (q (w 0x8ba109c22109de 0x8643c3422f84a6 0x86612988a104fe 0x50a157c64d0039) (w 0xa1c002414387de 0x95e12b89ce8563 0xb0600289210f75 0x24d2169c00712fd)) (q (w 0x1e8c41e81891462 0x139c171c5090192 0x103c146880706ca 0x1dac23e8726862f) (w 0xcb600382d30f46 0xda218bc3170561 0x3218bc31708ba 0xc5e18b848b092a))) (q (q (w 0xcbe3a580070e91 0x125410b8007124d 0xa1c02843538916 0x122c24a870d00a3) (w 0xd4e248835303ba 0x20fa1adc45d1199 0x1ca21b2c84d000e 0xcb43b687a508fa)) (q (w 0xda612784f6865b 0xa34196ca3d0659 0x3dc022804106d2 0xb0207bc0d1081e) (w 0xa34196817d050e 0x3dc1d880f10166 0x14e2078c35b01a2 0xcf4219852705c6))))) (q (q (q (q (w 0xa1c002880702e2 0x3de273840f0626 0x1e94425819d0c55 0x99416984e703f6) (w 0xf14082832d0a3e 0xd9407b822b049e 0xa1c00283130b02 0xb0626f80f1051a)) (q (w 0x201c21984490125 0x3dc11f824f020a 0xc440b58287000a 0x3c41d7828d0582) (w 0xc5c1a9849106b6 0x3de062877c81e3 0x16d43a283e90896 0x1406e85890dee))) (q (q (w 0x20a4418882f050e 0x9c2143c7690782 0x266c29c89b50caa 0xc4c26d852309f2) (w 0xb0624c82870812 0xa1e0788499050d 0x16740db851903e1 0x13e44da86970a72)) (q (w 0x102400483130a46 0x3c416084990b06 0x12544824287850e 0x124407882870916) (w 0x1c2488828850f 0x3c60788287104e 0x98a0a0c1410009 0x11bc15c843f03d6)))) (q (q (q (w 0x4b609685490ab2 0x58c11f81290209 0x25e00b80968253 0x6a0f5c0171091) (w 0x6e51886730792 0x2182131c0c50779 0x3243f742878a86 0x52e0a588268573)) (q (w 0x12160c40b0971 0x5444ad4037806e 0x12169c8370ef6 0x1dc09e42e38516) (w 0x20e203bc48d001a 0xa54070414b8296 0xcb606486b0862f 0x4ba1a9c28b01c1))) (q (q (w 0x13bc416436985b2 0xa5e14b800486db 0x321c4c3910425 0x78414041a38346) (w 0xe8e13a800304fa 0x9d400182cd0585 0xe9e07185f88587 0x1eca1d7c00d0699)) (q (w 0x212a1dec79b0ca2 0x5bc160413b8276 0xdd444581348583 0xf4606d82d28797) (w 0xeba1ebc5bf0f65 0x84c3f643af8022 0x20c05c82c287b3 0x21e2161c0db02a2))))))) (q (q (q (q (q (q (w 0x256c2fb82c30c7a 0xb0e06d8151018a 0x9d4001842f0c49 0x38c447827f033e) (w 0xffe129818504a6 0xc5e18b83810f45 0x17641d688eb0535 0x163434282570842)) (q (w 0x209417b893f0ab2 0x1e7414a800504a6 0x1eac27685670f5a 0x18e40e4858b09ba) (w 0x1934441867f0da2 0x147c35586a50d4e 0xde43d988e90896 0x84c1c087a5002e))) (q (q (w 0x1eac27287a9097a 0x1212bc88909ba 0x126c2f4429b85c2 0x1412b8292875b) (w 0x22243d280e3052a 0x13940744257862e 0x125c2f440e988be 0x1d741ab848d1322)) (q (w 0xcd446d42938656 0x165400b87a50afe 0xa5612b87b1010e 0xc5e12b85bb0f61) (w 0x22f400280cb0f45 0xa5614a83170f66 0x16c425085150759 0xc5e506859905d2)))) (q (q (q (w 0x4760b6824f0239 0x1ec439d8317010d 0x119a043c29504ae 0x27f214ac43b0fa6) (w 0xb8414f4317820a 0x374017429f867a 0xd5e24c875c85c3 0x1e9c22a87a505c2)) (q (w 0x21c38c82570f62 0x4941f6873a880b 0xc64104811f0eba 0x9c208fc417061a) (w 0x47c4da81258a92 0x1cf401f8069004a 0xc405480a5009a 0x122c291803309b6))) (q (q (w 0x93c0b98415002e 0x1c0c2ff87a1080a 0x1e9c22a87a50b12 0xce12b87b1010e) (w 0xde424c88af0eb9 0x1bdc2da80330f56 0x1ec422a87a50b12 0x1e8404387a704ae)) (q (w 0x21c2c787a68067 0x100424585e8823f 0xba104c9910972 0xb843d2427181b6) (w 0xcc08f87190526 0x1ec43d080870f4e 0x21c3d3849104ae 0x6a40d581ce8067))))) (q (q (q (q (w 0x73e24887a4823f 0xcc149c7a3000e 0x21c3d382570f62 0xb8600387a28067) (w 0xa4e20783850525 0xcc14981711181 0x21c3d382570f62 0x122c1ad85e88527)) (q (w 0xcc14987a3092a 0x1ec2019c0870f4e 0x21e231845d05c2 0xaba149c4fb0009) (w 0xa8c35586a50352 0xa2c3cc813f09da 0xde420d80c9000a 0x13743d587ad0f3a))) (q (q (w 0x12443d342af86aa 0x1e9412b879b0b7e 0x1e8c27287a9055e 0x1e8a157c4ef0f42) (w 0x22c07042e1872e 0x123c2f4408b9182 0x22e17084890116 0x10c404582af0f65)) (q (w 0x1434397408b85c2 0xccc2518633046e 0xbf40c586610d8a 0x5a439d83bd0eba) (w 0x6a402e893702de 0x38c27682a30aaa 0xde412b879b0f3a 0x1eac25e87b3028a)))) (q (q (q (w 0x5bc49b40e189ba 0x37406085550e76 0xa2c00284990eba 0x5143d480e10f32) (w 0x13bc3d0820909ca 0x1e9400b84dd0f56 0x11dc08a813281c3 0x7e405385a90102)) (q (w 0x180416483330456 0x9640268057023e 0x8944d880bb0a7a 0x38c0a7869b05fa) (w 0x1aac304864d0cca 0x4fc35280c30e12 0x5bc1ab841b06f2 0x30c38c873b082a))) (q (q (w 0x4fc35585ff0eea 0x1e6c3d6879d01c6 0x13743d5837904ae 0x15e3d287a30836) (w 0x1e8c02b83530f31 0x384043845f0f42 0x22c3d280170f66 0xce019879a80af)) (q (w 0x5c0e740818b7a 0x15c3d880810f66 0x1e9c2e0803280af 0xadc2dc403380ae) (w 0x145445240818a4e 0xeb2043c0330f62 0x21c00b87a50942 0x1ec412b879b07ae)))))) (q (q (q (q (q (w 0xce02b87a70066 0x1202bc2eb0009 0x9cc0024087832a 0x3862b480048117) (w 0x1208ac56f0009 0x15cc002411f8aea 0x4fe14480048267 0x120cac25f0009)) (q (w 0x9a40cb41cf84c2 0x66e134819a832f 0x12104c2ef0009 0xb64002422585da) (w 0x97e4dd800484af 0x12130c8bf0009 0x22f400242739176 0xa2e51b80048513))) (q (q (w 0x12157c42d0009 0x15400242b791ba 0xb2627f800480ab 0x2482015c02b0009) (w 0xc7c00242d984d2 0xbae4b2800485c3 0x12103c2070009 0x9a417a42db85b6)) (q (w 0xbb6294800484d3 0x214a002c3690009 0x180c42242ef8042 0xc36168821285eb) (w 0x14240c084e51095 0x253c110895513fe 0x213414c87a50656 0x186c186418189ba)))) (q (q (q (w 0x213414c87a50c7e 0xc36195894f09ba 0x88418684e50f11 0x2ac30a430d8532) (w 0x212c3c489630466 0x1e941298185034a 0x1374426821309ca 0x2154195894f061a)) (q (w 0x2ae11082990302 0x606008800d07f1 0xc3617a80d71099 0xc7e2ce81cf0ac5) (w 0xd4e22a8427086d 0x1cba1abc0170bd5 0x238443c41f983f2 0x36c117822086d3))) (q (q (w 0x20f21c2c4dd107e 0xa643d1838509ca 0xe5e01a88d2870b 0xda0fec0d703f9) (w 0xcbc3ab43ad89b6 0xef605587f0865f 0x2ae01080ab10a5 0x26442943d78fe2)) (q (w 0x203c1d387da87db 0x10ac21483ae874f 0xfe615887fc875f 0x694202c4db10dd) (w 0x10a600b8852883b 0x22a1a1c4710685 0xd6c3824087810e 0x1bfc216c48b092a))))) (q (q (q (q (w 0x35c04c43898712 0x124404b838881af 0x2ae00b80aa812f 0x21121c4c53b104d) (w 0xa64019442f8192 0x2ac01e842e8533 0x10f62048276886f 0x12e213bc49504ed)) (q (w 0x10f413b85150676 0x10dc22d848901d2 0x201a055c4950156 0x324101427782f6) (w 0x262101c49504ee 0x2ac1018017007a 0x2ae04d80328133 0x1d242d88511040d))) (q (q (w 0x42401a876b028e 0x124c413803300be 0x8844228a3d0136 0x25e04b809908d6) (w 0x25c06d84930ed5 0x5c1f6409788d6 0x156401e889508be 0xf604b8099056e)) (q (w 0xaba04bc0990135 0xb9c28a800d0332 0x16c415b859711a6 0x123c04b8099006a) (w 0x35c11086fe806b 0x26401e8431006a 0x5c2788852806b 0x8a01ec0170042)))) (q (q (q (w 0x85c01284b9092e 0xf5432a85370a6a 0x225c21c854d12b2 0x24340a9802b044a) (w 0x8e00b885308be 0x4ec26e853b0619 0xd413a80230dfe 0x8e01e80330722)) (q (w 0x228a01ec5d90199 0x4fc019409785fe 0x33608787d88137 0x35e3ec80070fb5) (w 0x139427780231051 0x181c4aa40238b0e 0x23ec11a8729082a 0x243415e86f50c2e))) (q (q (w 0x4ec02f845f05c6 0x1394277884b1052 0xa4403e80330fe2 0x240a011c0230fb6) (w 0x90c4ae410f872a 0x142426286cb0c3e 0x2024427805f0b62 0x62426e884d097a)) (q (w 0x80e27788288277 0xb1415f82bd0276 0xaf4469884b018a 0x43c17887da8277) (w 0x2554272884b0f12 0x70426e884d018a 0xda087c9e10276 0x8c424810f09ca)))))))) (q (q (q (q (q (q (q (w 0x43e14b80328047 0x8c09dc4f10065 0x92c0194023877a 0xb2433482e0840f) (w 0x16ec3724217920e 0x1034138872a844b 0xa7c3a642438a72 0x36c51f8145028e)) (q (w 0x217c01987dd00be 0xb94085424b89ba 0x66c3c5817684ef 0x103413b833d041a) (w 0x5de28c853907a6 0x37c0db860503f5 0x156c2ce82b102ee 0x92c2a485570ab2))) (q (q (w 0x13e426d857d0b72 0x12843c684df1056 0x1dbc291849b09c2 0x90c3ee4177894a) (w 0x5dc20b83130a32 0x137c41584a50ede 0x148c24d84a10f1a 0x5de27c84dd10be)) (q (w 0xbdc26e826b10bd 0x212418c876f01d6 0x66e18987dd02ee 0x20ea075c0eb090d) (w 0x15642a480070476 0x148c2be819b0b72 0x217c0bb884909be 0xba4085419b89ba)))) (q (q (q (w 0x90e28a878c841b 0x24f2125c4170679 0x87c36642778a2e 0x68a10fc005011a) (w 0x27c297806708ce 0x23424f806d0dd6 0x9be205826e813f 0x11a2148c40b08d1)) (q (w 0x28614880a100e6 0x53c148c4990e6d 0x9bc0c0429f82ae 0x2474111848b092a) (w 0x12111c499037a 0xab40388323028a 0x88c0fd8005895a 0xa7c24c84ad028a))) (q (q (w 0x4aa0fdc14f032a 0xc7402b807108da 0x4ae0078499055a 0xa1402180470141) (w 0x126425681fb0256 0xa7c2c08145032a 0x1cc10f4043827e 0x226424f84a70f1a)) (q (w 0x10c3a6872b0ede 0x57c0ad8145032a 0x27a021c157029e 0x21a023c2e30592) (w 0x47c02382e104ae 0xb8c42f80071076 0x212431181950506 0x1d34395876f01f2))))) (q (q (q (q (w 0x7e00f8828808f 0x55c0218499008d 0x5140ad815f029e 0x122c24a8180810f) (w 0x243b380b302fa 0x11402080a08013 0x21c25684910012 0x53c0ab8043008e)) (q (w 0xa440a2815b02be 0x53c0ab8043008e 0x260a2815b02be 0x15c37d88d108d1) (w 0x12c4cc82ad063a 0x148c24580ff0092 0x10624c8009028a 0x1254009817d097d))) (q (q (w 0xcac02080b30916 0x55c20840418932 0x124424c80410087 0x57c0a7876e8083) (w 0x188c036813c808b 0x1140ad815f0e56 0x57c48840478082 0x10602080470093)) (q (w 0x10e02184990091 0xb6c00284d504ad 0x1c3b5811f06ba 0x12b43bc84910eda) (w 0x13742c08195029e 0x10424c813f09b6 0x1602181450012 0x1c445489330dc9)))) (q (q (q (w 0x95c0ad815f0e56 0xc941df832105c2 0x6540218005008a 0x160048041028a) (w 0x1ca439980070e4d 0x1060a787788013 0x90a021c1570ead 0x4542d68997006e)) (q (w 0x1261728978808f 0x12bc0f880c1063d 0x105c00b86d90afe 0x16545068277002a) (w 0x1b042b6834d069e 0x12e2e08820802b 0x1bf202bc0170d81 0x1b941a6804b08b2))) (q (q (w 0xd2400a86b70d9e 0x5602b86d90d82 0xcb2025c4f30065 0x116c07e4057802a) (w 0xcc17180370dca 0xd341a58579052e 0xec436083bb09c6 0x5435881fd076e)) (q (w 0x5c011408780ae 0xe62488038813f 0x472050c1670291 0x6ac07640b3881a) (w 0x24e18d809281db 0x4ba07cc16304a9 0xe7c0fe40fd825a 0x13a401940ff86aa)))))) (q (q (q (q (q (w 0x4ae2708032823b 0xca096c28d0065 0x194019413d849a 0x186030803280cb) (w 0xca09fc1d50065 0x7040df40338366 0x55e0e081bc8293 0x65a0afc1c10331)) (q (w 0x704150417d8382 0x1a60e080688303 0x54a0cbc1c1118d 0x18ec27e41538382) (w 0x15fc2ca831f0282 0xd3402b8115069e 0x541db83bb09c6 0x21c41086c10762))) (q (q (w 0x50624886e4810f 0xedc1dd84e3010e 0x21e00a86c10762 0x1ada0ccc2ed0dbd) (w 0xe5c36041ab8562 0x96435a41b380ae 0xbf4140827b01ca 0x394252876681cb)) (q (w 0x72c0e6805900a6 0x138c19f865f034a 0x1abc1d883b70776 0x1934266818309ce) (w 0x1adc2c487030c3e 0x136c371811d0366 0x14442728821002a 0x1b0408a834f0692)))) (q (q (q (w 0xd3c0cc808700ae 0x56360834d00ae 0x12443c680538b76 0x20841db83bb0762) (w 0x14c372405789ca 0x15e02b86d880b3 0x324358834900fd 0x1fc029882080ff)) (q (w 0xd2421c40538282 0xdd431c800080ff 0x1d1422388af0a7e 0x5432f833f01ba) (w 0x1d9a043c0530db2 0x1ab404380e58932 0x1be444180c50d5e 0x20842c486f70b6a))) (q (q (w 0x1fe03f845d08be 0xd2403f85710e15 0x1b7a02cc05900ff 0x1b8c14c853b051e) (w 0x16441084dd0426 0x16fc02986d90d6e 0xcb403f86e5002a 0x16607180fe80a7)) (q (w 0x1aba03fc053021d 0x1b8c03f853b09de 0x14c171408789ba 0x21e41080870dbe) (w 0x15a03fc07f1041 0xdc0a04057810e 0x21c36c805700fe 0x16f40d5405780a6))))) (q (q (q (q (w 0x1fe02b8053002a 0x17c05540878dbe 0x15c2488224821f 0x1c02b4141802a) (w 0x2d20ccc1410db2 0x7bc37440b586f2 0x23d410d866d0842 0x6ae2da854506f2)) (q (w 0x2d40d6839907c2 0xcfc1bc86390392 0x1a0447a86f91106 0x4ac37184bd0e02) (w 0x1b6400a85890dee 0x1aba05ac0570282 0x14e205ac0b50096 0xe9405485230062))) (q (q (w 0x10542c3859f00d2 0x1b942de86b702e6 0x6ce02b80150b76 0x137c0dec69f0dc5) (w 0xd3418f81050366 0xd3c0cc86b1023e 0x21c2de86b700a6 0x1b6400a86ad016a)) (q (w 0x3920ccc0570282 0x17fc0cc86f108fa 0x1ab405a85890e06 0x50436c808701c6) (w 0x15c00a85bb0dca 0x542be81bc802b 0x21c35680b500ae 0x1b8a00ac1410db2)))) (q (q (q (w 0x1fc36f853b09b6 0x54273811d0d5e 0xfda00ac1410db2 0x6c025869f0312) (w 0xfa42ec867107ea 0x54451f801907ba 0x21a406e81fd1046 0x1bdc2da86f91106)) (q (w 0x6641b84e70b12 0x21aa00dc11f0115 0x22ba02bc87309ba 0x20d4429807f86f2) (w 0x1fe2da807e810f 0xac2044c23d0111 0x133205ac02702fa 0x15c405a80e58a96))) (q (q (w 0x1ec0288756816b 0x1f9420483db016a 0x117441a811d0a76 0x15c41da885310de) (w 0x146289845f06d6 0x1de4068819d0849 0x187c0eb8109039a 0x19c41b086830bfe)) (q (w 0xb405f80b70bb2 0x10fc2a9842b069a 0x10c40c1817d032a 0x1ff41bc881f0982) (w 0x14ec3f2805f00a2 0x214c437845d106a 0x117c1b58571076a 0x1d4021875701ca))))))) (w 0x15c403783db00e6 0x117c02887fd06d6 0x21c5130816 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6936846554941240811728777723265028),(1,1491011),(2,100609676443681),(3,8120885333),(4,1117010369560313872),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,9798992004),(11,2072663),(12,623959260964815701985058160671),(13,959370086669647924),(14,4650127341642977171128645392187717407325093894),(15,7896107239004271452201),(16,14362288214),(17,139104932773974),(21,139102516387892),(23,544975689166798865),(24,138554371768461),(25,100617059360808),(26,139103321989175),(27,1026874047126208553),(28,15101165654),(30,207996898847158495410928009220),(32,1116979577060073505),(33,4665521253387961101304082920833065),(34,123155906043937),(35,5132068667451404914076358388645929),(36,869289846577012881),(37,1646632),(40,569521637376460095374033952888),(41,80273342496821),(42,118761551708212),(43,8053940326),(44,3800484190580992712759),(48,79723788034088),(50,79723788017704),(52,900795251014271017),(53,869283249305419806),(59,8301962662114248286341),(60,7564034360067358957701),(62,139103321989303),(63,1860043276791914527),(64,1126035162612236463),(65,30528070408617471045271574),(66,16980287671),(67,103372308125991633848950815),(68,515041392917188862464918388871),(69,1098981675118133300),(73,4989982850318530796942535959953552),(74,1396146124410372127),(75,11437373171306787676191),(76,139103321989173),(77,12281348136),(78,13691510880),(79,16980582614),(80,905329638645047431),(85,12952436776),(86,35737819144211),(87,7416370328338242347144),(88,117655798071382),(89,923344037020311688),(94,1787975785739886598),(102,9298113876332685008950),(103,25389877416327517323706372),(105,1787965338030366724),(106,207263780880439),(107,963886880704634934),(111,73752998410183410258919596),(112,16712114228),(115,188022327271443),(116,1139547610023633089),(117,1860034478551121951),(118,3800470679781909127175),(119,134154848739524),(120,1013416031312355400),(121,1771072099553707737096),(123,262474421489161483201370562578),(124,9039773895311985205405),(126,5091471663011821478496366448844940),(127,3800484190580992712726),(128,3969998169230718453386984154138543687526268969),(129,14905446623357811671084),(130,12953534641),(131,1477224663142154281),(133,123155772080181),(134,544961945942671368),(135,106107771453449),(136,1135017063770292289),(137,1135023660840157249),(138,16980549684),(141,22951944259),(142,1876008),(143,16443416628),(145,13209409048328652120137),(146,16846069956),(148,106114751651997),(149,1892392),(150,12953509928),(153,16443547700),(154,12101501009351378804744),(155,1130507972356915223),(156,106115489849489),(157,2039848),(158,11879456808),(159,1122344),(161,7637807818416556556438),(164,1035927981061619753),(165,75264044950195159594098772),(169,105565330513961),(171,1035923583015108649),(175,1026915284114505769),(187,1040454673654882400),(188,10330568534581466963999),(189,139101979811997),(190,774709854475821097),(191,4464575984431777783839),(192,136352328237097),(194,11363757328498919055401),(197,15237402456538739040278),(200,544958097047863313),(201,4464607518425262399510),(202,12282388532),(203,136351656091689),(205,127008626974816),(209,981903480318443653),(213,8376890212484819703487613400268804),(214,1022569605905532875519182684169),(215,138552894808188),(216,262474118076966323544475885574),(225,136353871921272),(226,3456759802610970305608247312536236397586276356),(227,3948067158065498464297),(228,1477236208014245893),(231,12550823988),(232,1771072098454196109320),(233,4464575992129231691817),(235,693321382779867170224564674591),(236,1013428677374386333),(237,49183504813245866964854251157456994308),(238,1013427027637182621),(239,1008906928287907880),(240,262463237633895815541051154436),(241,14610298719827592028177),(242,6287809439765410196378456122703894),(245,139103255052384),(246,12953509973),(248,12483674284),(251,869298092913451057),(252,1603336999258169389),(254,8322211925),(255,105015844151461),(256,12819341489),(257,136903559659592),(259,12953460776),(260,139100905775156),(261,12101951378110745747497),(262,9335061413729120550965),(264,10920927395334150545449),(265,16711688264),(266,138552828133500),(267,62870046294222966287826996),(268,421967749342159459622661977496996930535428),(272,16711688244),(279,3800484172986658922518),(280,10920927390935567114248),(281,1387177408666705956),(284,1950081180720349201),(285,74962403836138957664043208),(290,216058464477190),(292,1013427027637182623),(293,869298093988085920),(299,103915527053364),(302,116560446799925),(303,1116998818513469492),(304,16979959860),(305,32039854985043497655377926),(308,76169410960153049849495605),(309,544983387828838422),(310,106115557081140),(312,544975690777485329),(313,16980082740),(316,13134536697924534214661),(323,138555176222816),(324,16980123700),(325,869298640253255708),(329,123709488275508),(330,74962403836138957664043213),(332,16711688232),(333,106115556941876),(334,13209409119247152111689),(337,463918595073040422),(339,27808430166968156451012616),(340,123159731503134),(341,138546787295285),(342,12819292332),(344,12953509940),(345,13909299928128272351273),(346,7563957791726800871560),(348,116561117970485),(349,75564874335441879278280861),(352,1013428677172764817),(353,2535563674273743246024384264347679),(359,119688268305299409180672066),(360,10920936402533539455012),(361,693322591705857941982692057110),(363,463918595073040425),(364,10469679157),(366,139100905914525),(367,123159530176565),(369,16711606324),(371,16980123821),(373,16980041780),(375,16644751446),(376,139100905988253),(377,255046176679795866753950859272),(378,116556286443604),(380,14905446628856175190060),(381,1697913690206576695),(385,15237573608719084118071),(386,32038895686787773401235486),(387,824256599887757462),(388,106115691372716),(389,981897982156210240),(391,3210062267336079253535),(394,13209409044479287631951),(395,869298094659068061),(400,8523220018653901873302),(403,1139548158973976733),(404,1333105625097642020),(407,1117010369560412188),(408,11363649248705133297709),(410,139104731275453),(411,15237474523479364001833),(417,123622995624126565484666912),(418,12101528030948740333609),(425,8449622215536330580174),(427,1116958684795822145),(428,8486511133003174191143),(429,123709353992393),(431,906280311418238056168472035369),(434,1035945576267456614),(435,123709555335328),(436,13909299928128406593577),(438,136904499298376),(439,1031444175731146949),(440,1026932878649892996),(448,16711868629),(450,9187433417936868925471),(451,1130530513351966886),(452,64080447601123426092638249),(453,1040455772629557383),(455,609136323133382041685091147919),(457,30528771538038851413549064),(461,1117002668415320073),(464,13134568225872584286281),(465,767554863178799545422083964932),(466,1117019166727536681),(467,117659959279639),(468,15385147562958698979373),(469,16779108542),(470,1040384846008320041),(471,117112150016204),(473,1823994134176776196),(474,1099002018566676676),(476,32644797613767974040477737),(478,136903559659584),(481,1099002018566676690),(482,135255903707313),(483,105563585945664),(485,3579060206902842671112),(486,9298190405637694103591),(488,5679698671254388260722214271524895),(491,14362001472),(492,136902620020800),(494,188023401275399),(497,123709353959584),(499,2951807853051380940808),(506,138551350992993),(508,1116993320955412532),(511,8377397775155182643885397886017577),(514,136354810757222),(523,12953575596),(524,136901479456832),(526,9150616450848994435111),(527,1333122117302255623),(532,139104865665144),(534,1117016416941842552),(535,136353669906485),(537,106115557081245),(538,841831266642862133021472489478),(540,14497259716),(544,138005085618389),(548,9113547359708362563741),(550,2287643984012358369288),(553,153933775552517),(560,1878069770868924493),(566,102265185853586),(568,1261055727171272711),(570,13208332683068297371689),(572,13134545706772720951337),(574,1261030437732663313),(576,423332035787267096031237719812147538821151),(593,222655534047238),(602,2072805),(607,105563720646689),(613,31133566511758590756855849),(630,56630687752199),(636,15503728817),(640,1139528367697477686),(641,1612345298024652847),(643,15052993570294320373764),(647,1639378441399271468),(653,139105000005837),(656,201218077605934),(661,1117015861279785025),(662,8523413684433733386406),(664,222656809418758),(665,9261305960982004490390),(669,463918595274367017),(678,139104060375253),(680,1121512867729408064),(682,3800421132486070943752),(686,1261055728781877256),(690,136347764326487),(706,7932955736241568268423),(711,123709555220625),(713,1135026966690889852),(720,154487222870038),(728,16980476092),(729,13208364209366677250121),(730,3383639),(740,11437445226701668032534),(741,1751936540138848260),(743,1769950938648330244),(744,1787965337157812228),(745,118211727753246),(747,1769972931565568044),(748,1842008532686258180),(749,7674633752569565028492),(750,137455463686303),(751,3800358072196891148295),(752,125908511531204),(753,3547445),(754,125908578640077),(755,10920765248154372284424),(757,1135043453593067585),(758,4464575975085928947734),(759,869283245211238428),(761,7121262956101197553687),(766,139103657795686),(767,3547417),(776,1603340847884836900),(777,11363649245956354228265),(780,391851654850535432),(781,3481897),(783,3547433),(784,2398324448454615752712),(786,1783483730447679532),(790,138552894521374),(791,1261038134314115080),(792,13134644785966536564804),(795,1261038134985228295),(796,13134644785966536564809),(797,137455463833775),(798,3416373),(802,4464607518425262374934),(806,3547447),(807,14905446628856040955950),(809,123151745458229),(811,11953868506667541897220),(812,10330613578273650974737),(813,110629920827419988448559150),(814,7121298993149788815517),(826,108210298300759652438523911),(827,421967749342159459622661963987299036446724),(831,3481929),(832,3514697),(835,544983387358937110),(838,215511728767022),(847,544992185599582249),(852,3514711),(857,869299194304897169),(860,1261061226876813329),(862,13423403159),(863,3514721),(867,1035951067986968641),(870,7563957791725995540620),(872,3481959),(882,1008886589873487968),(886,112163072237632),(887,16980541645),(890,126038486647587183983501353),(898,1117012568181407864),(899,11437373174605322534943),(903,983009019209995691255138590738),(905,138548935098453),(912,936861435589664925),(913,15385471822129722204201),(929,1117010369560707136),(930,188022595969055),(937,126454307012661),(938,959367336615452819),(946,67707225059972261620408361),(954,1261048032200409105),(955,13208332683068834127879),(959,2398292924906894180369),(960,32038895664264827462058000),(961,3099395317541934088198),(966,1008926177124515936),(968,139101979730077),(983,136349911810133),(997,123155772080213),(1002,7379517371482253041727),(1009,1026943868732211265),(1021,123709554925713),(1025,136353133355128),(1027,14228357173),(1029,1540278907021221919),(1031,100066162040855),(1033,1333121018260430853),(1034,1116971880478941217),(1035,32644723813290777401393160),(1037,26297162171447533185196040),(1038,10367534088020646502422),(1040,1116972980930379896),(1057,136354543009912),(1064,1130507972356915350),(1074,6936718953624775114885),(1078,16710942820),(1082,139104731693249),(1084,11363649245956488470569),(1086,1540287703248683081),(1089,3416421),(1090,227054990180374),(1091,391851652635869192),(1095,3383607),(1096,2547993),(1097,923346238124040346),(1099,139102919524565),(1103,188022327238678),(1104,1396149973036736534),(1106,16980582636),(1110,15237474523478155927574),(1111,188022327394335),(1114,16980541628),(1115,7010555477762455625873),(1121,1603340847884836932),(1122,3416405),(1125,16980287693),(1126,118761551667401),(1129,16980418748),(1130,139104663568468),(1132,13208364209366676987945),(1135,136349911810101),(1142,16980222140),(1144,1116979577060253719),(1146,3383655),(1148,16980287676),(1149,10920927384338698674184),(1150,15503130696),(1151,2924873),(1152,9150454358652784410640),(1153,1387141674270367780),(1155,7674633752569565028488),(1156,13134536697924198768681),(1159,8412616123095850721344),(1162,16845750444),(1164,391851654179627046),(1172,4464575966839457521686),(1175,11437445230550092947487),(1177,846764701413154949),(1180,1261024939570503688),(1186,6937173413731375992851509940633687),(1189,436896997308620808),(1192,864776896066879541),(1194,117658213859381),(1196,108313439338637),(1197,1261048030589878294),(1198,10920927384338228887560),(1199,846764701547470995),(1200,900806792731754519),(1201,10920927395334150496294),(1203,136903425425480),(1206,15237474523478155927583),(1213,109960826789897),(1219,227054990114871),(1224,123709555318944),(1227,139105000005820),(1228,1071983718196297894),(1229,134706147893431),(1236,9298059818841827450941),(1237,9297978755151536250903),(1238,9298185943824139460677),(1240,11437373174605322436639),(1242,137454927274174),(1256,13208332681418425950249),(1257,13208332683067693391913),(1260,2809977),(1262,3800466176181677662239),(1263,869298093987987615),(1268,1396149973036736543),(1270,2150190453584401461496005454520324),(1277,123709554950289),(1278,869298093987979421),(1279,139104060186781),(1286,139102516682909),(1289,1639378441399271473),(1298,1612420065151172678),(1304,544994935452770340),(1311,66522601144328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be24c88f1110d 0x17c021873302b6 0xed4429886f06f2 0x117441a836b0ae2) (w 0x47422f80510ffa 0x9c0be404389b6 0x144c26683db040a 0x204c01e40278812)) (q (w 0x16f40ef403d8652 0x1d6465878c80a3 0x131203dc4e71055 0x216205ac50d031a) (w 0x1d205fc7f302ee 0x126c3c640758936 0x94c33a824481cb 0x23d4381864d097a))) (q (q (w 0x215c14485890dee 0x171c19a8711132e 0x20342ca857f017e 0x2fe0f5859f0656) (w 0xac416f820d11f1 0xcd205fc0bf0fba 0xdac1d241418afe 0x1e3421d80ef08ae)) (q (w 0x166c42884a10066 0x1d34219863b0a92 0x32441d84270182 0xce189857f0336) (w 0x128422781a305bd 0x1d34219863b0b36 0x3d407d86e50182 0xac42bf85870066)))) (q (q (q (w 0x115c087882a8067 0x28fc3e5883b0876 0x51c2a4855901b6 0x12943a6863b0ede) (w 0x1f742bf829b04da 0x63442b40f58066 0x24a417f811d0cee 0x12943b780db13d2)) (q (w 0x3143a68433041e 0x94c06089030172 0x1c0c32685e301ea 0xaf401987dd0b12) (w 0x66c42c885b101a 0xbc025882a8067 0x1acc19e872b00d6 0x228449482f7040e))) (q (q (w 0x1c0c060874d0c9a 0x36c154402f8b12 0x66c42c802f00d7 0x114c31b85ce81eb) (w 0x148419e86e1028a 0x87412d82f7078a 0x9fc140851f07ca 0x17fc32685ed0326)) (q (w 0x43e0d285890e06 0x203407a80ab00d6 0x1ae2bf819b10b2 0x1d3407ac6b30e55) (w 0x1c0c2ff80c108fa 0xdbc07741778b12 0x194c0c4883b10ae 0x1acc395805b039a))))) (q (q (q (q (w 0x5f62c487030c3e 0x15242cd84a10216 0x15fc0ce81570c76 0x1e43c6410b8336) (w 0x7c424d84a1002a 0xa1431d826704ca 0x1294189857f10a2 0x1dbc068847c80f3)) (q (w 0x1294359872b00f2 0x1c0c2ff80c10e9a 0xac4096810b0b12 0xa940f140798626) (w 0x6740da810d03e2 0x99431d81f08217 0x15fc085858510a2 0x3ba07dc0fb0626))) (q (q (w 0x1284236878d1126 0xc4c2c2854f0936 0x15c40be400f801e 0x126c0c484a110ae) (w 0x7a4007819d039a 0x1d34329883b01f6 0x187c42d805b0182 0x3143b7817701a6)) (q (w 0x1624381812d0626 0x1acc395880d0562 0x1e4060874d094a 0x1ac3ee83130562) (w 0x24c18b400f8066 0x3743b785ef094e 0x1acc395805b147e 0xac418980c10e9a)))) (q (q (q (w 0x1d32019c581025a 0x5340aa876f0576 0x91c395891504ca 0xcf4127823f020a) (w 0x3d2035c313028a 0x30451f874d00b6 0x4b4035803301a2 0x1bda019c3130562)) (q (w 0xbc2c480ab115a 0x216401987dd01c6 0x1a7c025402f8336 0x162406a83791056) (w 0x1f72019c19b10b2 0x3c424803300a2 0x215a028c0bf10c2 0x112c309837900f6))) (q (q (w 0x156414a406b913e 0x10cc293863b1336 0x1dbc060809d0e9a 0x20ec2c3806b01ba) (w 0x160401782bd000e 0x1bdc2da87030bc6 0x21240cd88590b12 0xcc3ee80510562)) (q (w 0x20ea007c00f1092 0x11c46582090f96 0x12842ca80170f1a 0x21840f5849b03d6) (w 0xce08a86ee805f 0x20ea023c49b03d5 0x11c3c688cb0196 0x1622028c1eb0942)))))) (q (q (q (q (q (w 0xaf43ee885706d2 0x1d3447687910a36 0xbc023878d00a2 0x21840f584a10b2a) (w 0x12843c880e4805f 0xe8441540478e9a 0x2f436d84070a1e 0x23b441d82dd0102)) (q (w 0x1e341e088cb0a2a 0x94c33a83310936 0x20343a680470fba 0x19342bf84a10b2a) (w 0x1be444187030bc6 0x1fcc2c486f711ea 0xbc0958859097a 0x1d2023c86103d6))) (q (q (w 0x32c02340518942 0x7ac028883b10ae 0xbe017811d10c2 0x1284017803301c9) (w 0x1fcc2de886103d6 0x126c185400f801e 0x5042508033005f 0x232c15c8032808f)) (q (w 0x23b2017c4a1005e 0xbe01780518282 0x54017849b0025 0x5042d8402f8942) (w 0x232c02882b880d7 0xbc250849b001a 0x3c2e080170042 0xcc24d800c80eb)))) (q (q (q (w 0x8401784a100ea 0xbe00785c1002e 0x1fbc019879112a1 0xacc2c440759196) (w 0x94c476812b057a 0xcc3fa80750fa2 0x126c008851500d6 0x126c008406b8942)) (q (w 0xbc250805100eb 0xb62028c0170042 0x230a03cc7d105e2 0xf04203850f121e) (w 0x126c16e80110102 0x63405e87410db6 0x178c44189030196 0x1e42c487030df2))) (q (q (w 0x15fc2ca85b1057a 0x1ac3fb87e9005a 0x1d2035c4a10fea 0x12d4250806b0a2a) (w 0x1284465807480d7 0x1ac023827280eb 0xbc02880750fde 0x16ec2e080170042)) (q (w 0x16ec155402f801e 0x21a44d6801c808f 0x47402581a90c9a 0x64c32287030df2) (w 0xac43f380db0b12 0x147c2918871008e 0xb443b88230a72 0x10c410a84a50ef6))))) (q (q (q (q (w 0x1f9a00ec5bb07ea 0x1dec02382b104e2 0xfd42188215094a 0x103439a85bb106e) (w 0x762dd801d080e 0x7424d84a10021 0x16ec0178431042a 0x36c087401d801e)) (q (w 0x11c15887e70156 0x1dec2bf882310e2 0xfd42188215094a 0x24544da40478b76) (w 0x126c0088519082e 0x8541fa80470a46 0xe1a028c5bb0862 0x79c31d81b9071a))) (q (q (w 0x742508051008e 0xfd421882150afe 0x7600785bb005e 0xdc08683cd0fcd) (w 0x1cd4155805b0562 0x741158207049e 0x3c2dd83f503fa 0x324145401d805e)) (q (w 0xbc1fa8121003a 0x16ec389800f0b76 0x1aca00ec00f005e 0x9c44f4873505ee) (w 0xaf43ac89fd0ef6 0x178c32689030182 0x712023c5890e06 0x63431689e90602)))) (q (q (q (w 0x11c3268021031e 0x1f9c381825305f6 0x208c055812d0b12 0x12c41b820710ee) (w 0x862028c5bb07ea 0x11c05c82ff031a 0x36c43b882313d2 0x474028886880d7)) (q (w 0x4ac43840518b76 0x9aa028c5bb00a2 0xbdc18987e71356 0x26ac0ce868680eb) (w 0xfac1c589990fce 0x26d42ab859b0952 0x4c429183d700ea 0x54406d808280eb))) (q (q (w 0x6740dd87e7006e 0xe8a03cc44310d2 0x1934441827901b6 0x7cc2c487030df2) (w 0xbdc18984170fce 0x1e426c89990976 0x148c43b8075071a 0x20dc26d88690afa)) (q (w 0x156411d407589be 0x18b418c89b50a92 0x148c26f80750ef6 0x172a03ac8470b0e) (w 0xf450986d7018a 0x1c0c30f803d8172 0x442c48a310782 0xac424f818903a6))))))) (q (q (q (q (q (q (w 0xb4411869f0fce 0xd0c062850680f3 0xde408383450962 0xf042ff86810103) (w 0x162400887030e02 0x2f625382b1093e 0x1f9c2c483370ded 0x21a42738837017a)) (q (w 0x18b425383d700f2 0x208c1fa85c10ef6 0xf5a03cc0510b76 0xdbc2f040bd93ba) (w 0x32e24d84a1017f 0x20dc05e8869108e 0x1d4438886909ce 0x187c1e4803c81ab))) (q (q (w 0x16240c487031462 0x208c221803703a6 0x62016c4c1005a 0x35401683d7017a) (w 0x14403a887100f2 0xfd42dd85c1003a 0x110200ec00f005e 0x148c4da802d8a92)) (q (w 0xc644d582d2807b 0x1c0c2ff803d0626 0x161c1c884670b12 0x9e409a81aa807b) (w 0x1bdc38088830d02 0x21a42c484bd0df2 0xac2028c05f1046 0x1c042ff86810102)))) (q (q (q (w 0x14426085890e06 0x129c24f85930782 0x14ec4ee87e70ef6 0x211c411803d10e2) (w 0xbc1fa85c107ae 0x1e0a01ec00f0b76 0x74c1e080518172 0x129c24f82b10b26)) (q (w 0x1a7c3bb877b0fce 0x162437b88f50032 0x6641b84e710d2 0x20dc00c84df10e1) (w 0xfd42e083d7007a 0x6600785bb005e 0xf2430f841f00a1 0x16240e98a310e06))) (q (q (w 0x21a422180370312 0x20dc27384df10e2 0x14609883d0807b 0xe4438185ff0c5a) (w 0x254448805080eb 0x1d42c440518ef6 0xdac0e9886880eb 0x55c142407986a2)) (q (w 0x3bc092854f0c76 0x128424d859300f2 0x15fc16980d10562 0x17fc0d7831310e2) (w 0x1d43f385890e06 0xf3c21f40798722 0x6dc48a85190a72 0x26d44cd84f910a2))))) (q (q (q (q (w 0x20a040c5230626 0xeb40a88095833a 0x20406884511332 0x21a4250862d0b26) (w 0x109c221831309b6 0x28fa040c5230936 0x2f606d805f02a2 0x1e404080750fcd)) (q (w 0x16ec00c8847007a 0x74007802f07ea 0x139c15580368033 0x7f431680bd106e) (w 0x1f9a00ec431042a 0x16ec00c801d03da 0x66007802f07ea 0x1aa00ec12d0fcd))) (q (q (w 0x63c2c487030c9a 0xbec010862d008e 0x16ec41b858907ea 0x12c4348871003a) (w 0x81c2dd811d0256 0x3c017801907ea 0xbc1fa80190156 0xa407e400f801e)) (q (w 0x76248800e8033 0x1d0a014c0170042 0x161c00e82150b7a 0x2764457402f8052) (w 0xde424c877b007b 0x3c2de8871106e 0x11e00e80210052 0x7241cc83150355)))) (q (q (q (w 0x23d40d686810c72 0x1bdc38088830b6a 0x1ae25e83790df2 0xde424c803d0ec5) (w 0x3c02387ed0fee 0x164a01ec01d0042 0x1254245804786b6 0xbc01e800f0b7a)) (q (w 0xd6c18540758052 0xf403a84950916 0x5e2017c00f005e 0x4ac2c487030bfe) (w 0x124424c80210ef6 0xa4007802f106e 0x11c10a403d8b7a 0x16f401e8491092a))) (q (q (w 0xf6014800f0916 0x402023c12b005d 0x1d14457844706ea 0x1bdc44185b501ba) (w 0xf0402385890df2 0x136c3b1830b0fea 0x124424c84950042 0x3c017848b0fda)) (q (w 0x137c01e87f90fd2 0x14ec3f3402f805e 0x44029403d90e2 0x11e245800d0026) (w 0x1f84035811d0fbd 0x162400187e70fae 0x1d600e80290042 0x1d4c03cc1710cb9)))))) (q (q (q (q (q (w 0x3c24a80468103 0x108441880f6808f 0x39c225844706f2 0xf042c486f70b6a) (w 0x1cb409f82b4817b 0x1d4c3b9817104e2 0x126407180bd105e 0x841038075008e)) (q (w 0x11e007802f003a 0x1dcc396805d1271 0x11c055405d905e 0x203c4424047805e) (w 0x1f5c3f083790932 0x3c01085890dee 0x25c1ff4075803a 0x21c44358773017b))) (q (q (w 0x1d424c80e30b92 0x1c0c37b864d0bc6 0x7401080290b12 0x1da206ac047001e) (w 0xcf2072c53b02fe 0x51c12787510536 0x9c451f872d028a 0x394417877300be)) (q (w 0x3c03a80e30932 0x8401780d5008e 0x38c1354047803a 0x8402382f700ea) (w 0x3400a4047803a 0x1004006c0130022 0x102428c85388023 0x2203ac00d0027)))) (q (q (q (w 0x209c3b582710b1e 0x8406b8465000e 0x3c2c384990922 0x125403a40d5805e) (w 0x10fa03ac417048e 0x414204853907aa 0x15242ac859d001a 0x148c24583ab092a)) (q (w 0x148c06a807501cb 0xbc00780470916 0x1d6017812d008f 0x20f4289829d0a71) (w 0x1bdc03585b511ea 0xd940038589100a 0xa42488021042a 0x3420480f104ea))) (q (q (w 0xbc023848b092a 0x23d414e4029801e 0x162437b83c50b6a 0xa4248802106ca) (w 0xbc023858101e2 0xdac0134029801e 0x202013c5570a92 0x3c28f85270246)) (q (w 0x9c1d2406b805e 0x23d403585b9004f 0x1d42c486f70b6a 0xa4248802101e2) (w 0x122c24a800d0562 0x11c18985810b0e 0x172014c00f005e 0x674091828501a2))))) (q (q (q (q (w 0x4342ff85b511ea 0x99428f87030dee 0x4141e2858912f6 0xa41158207049e) (w 0x3c424884990042 0xbc02383130b02 0x16d44a24029801e 0x162406f86f7036e)) (q (w 0x156c01084f90026 0x266c24885570ab2 0x3401485230756 0x11c189848b092a) (w 0x32014c02f001e 0x115424784891322 0x10840628000808f 0x1dc142400190fa))) (q (q (w 0x244047855f00a6 0x14940db8229071e 0xc442c1875500f2 0x1d6025802880d7) (w 0x1a1a03bc48b0019 0x38c26f883f034a 0x7401080d7000e 0xe44007807501e2)) (q (w 0x642003c02f0052 0x84255871d0be6 0x5cc0a280750922 0xbc1c8800f01e2) (w 0x3ac37b401d8052 0x69424880210b12 0xa400383e3003a 0x1cb438b8075001e)))) (q (q (q (w 0x740718a3f00b6 0x51403a84910042 0xf8c017817302d6 0x137c0148007001e) (w 0x59438b40078052 0x1454006400f82de 0x8624f800c803b 0x1f72014c49b0019)) (q (w 0xcc014402f8b7e 0xc0431240298942 0xc12019c3a305fe 0x1d6140827f04b2) (w 0xe2040c2530309 0x4d400040398582 0x45c029400180be 0x1cc0308065024e))) (q (q (w 0x1c92029c13d056a 0xba435940618bce 0x23e08e886680cb 0x72048c8cb0385) (w 0x7625088a50936 0x128424d88cd0e09 0x24443d40d588ae 0x211a06bc42f0b7e)) (q (w 0x35c073c381003a 0x2162078c0c90b7e 0x124441d40f58bfa 0x3de06480f10702) (w 0x217a07dc381100d 0x3c607880f70922 0x3de3f9847b0ffd 0x11ec41f40fd8fde)))))))) (q (q (q (q (q (q (q (w 0x324073410190e2 0xe0407e40e78b3e 0x42e1c285d281fb 0x1294085847b00a1) (w 0xa3c0668253034a 0x137408082130722 0xddc1be826280a3 0xa641c080508203)) (q (w 0x14607880e701fa 0x146028838105bd 0x242073c12d0fc9 0x246028842f00a2) (w 0x58c20680730111 0xb5423681268113 0x2c0b6893300da 0x134059839a8017))) (q (q (w 0xddc1f983e680db 0x94c06d85df04c6 0x70c03680e702a2 0x11cc23f881f10e6) (w 0x35441a84a50ef2 0x11ec42284830eae 0x21bc42f809110f6 0x14407887fd0256)) (q (w 0x11ec05f884481fb 0x40430d81da817f 0x20c1f385fb0076 0x3140c4805f12b6) (w 0x1c8c09240838172 0x21bc0ed83ab0c2e 0x41a085c189103e 0x42c080861111fe)))) (q (q (q (w 0x168c2d3808301b2 0x1f9406280b90626 0x2fc43381890586 0x11cc23f881f10e6) (w 0x211406a883500be 0x12943bc815108f6 0x1a2041c0f10ffa 0x2cc03980a5007e)) (q (w 0x1ccc0b6824f0016 0x128404183f107f6 0x1ff425281c30936 0x3f406a883501e2) (w 0x11ec42284830eae 0x14442f809110f6 0xd403e87e48017 0x12242478352806b))) (q (q (w 0x5c4023842e807f 0x2c07887fd11be 0x12e40b880fa808f 0x123c244800d0812) (w 0x2e023800b08b6 0x2c028c3810571 0x2ca005c0f1008e 0xfec2594047827e)) (q (w 0x1ccc0a8883500d3 0x1ccc35c85ff0d86 0x70a03ec83501b6 0x211406a807d008e) (w 0x12943bc800b0192 0x11e07388df10be 0x11c42f80d70ff9 0xc9c00c8370808f))))) (q (q (q (q (w 0xba446989ff01de 0x1ff446f817b0ada 0x174401d83988033 0xea43c0862507f6) (w 0x8cc10888fb12c6 0x17ec31e861b0cfe 0xee0c4805f0bee 0x187403ec6bf0965)) (q (w 0x1902041c3fb11f6 0x20c0f1823300fa 0x6240a8805f07f6 0xe9203ec0c501a6) (w 0x1acc219863b0a66 0x256c068807d0e66 0xb0c3f283130076 0x31405c80cb10ce))) (q (q (w 0x15fc252877902a2 0x21cc005801910f6 0x20d446f8047103e 0x35c21787fd10be) (w 0x354217400b90be 0x1daa005c4910016 0xe040054019870a 0x129406480188077)) (q (w 0x92a00cc28f04ba 0xec00c40478092 0x6600580510016 0x44a01dc5bf10e1) (w 0x641c0801d0192 0x124416f40198016 0x2e00583810032 0x2c00cc56510a5)))) (q (q (q (w 0x12624c885e803b 0x217c44380531029 0x127c382806d0932 0x14ec060875702c6) (w 0x20d4005885306f2 0x22440a4051894e 0x1b40d18821110e 0x119c06087570eaa)) (q (w 0x127c382849910be 0xde425380510fca 0x20d43fe885310de 0x65c09540518016) (w 0x26d44cd844080a7 0x119c02983110a46 0x14400587fd0956 0x2c094806a80fb))) (q (q (w 0x1f442f805311be 0x14621787fd00a2 0x1ff402880e301cd 0xe92029c00b10a6) (w 0x129c24f87050bca 0x14c00584ab08ce 0x8a42af838e80a7 0x10cc29281b70642)) (q (w 0x58c2c18311067a 0x4640a1809280d7 0x58c188824f020a 0x3043ab806b00fb) (w 0x1f9406880530b06 0x2c429805101c6 0x14621780490ffa 0x8bc43340538096)))))) (q (q (q (q (q (w 0x38c02884e700a6 0x21bc00588530fca 0x1ac1c888fc80d7 0x3440e8406b80a2) (w 0x11240ae805b00fa 0x93c08283390e66 0x49203ec3110456 0x160440185b906c6)) (q (w 0x1f419e84330a4e 0x139c43381890622 0x1ff4060875702c6 0x10bc029806b00a2) (w 0x217c124842e80a7 0x1463fe805100a6 0xb34481818d011d 0x2e4506867710f6))) (q (q (w 0x25c48c80c50352 0x1de4439881f04a6 0x2c429837900a2 0x3043ab80e70ffa) (w 0x3244ee88450ffa 0x21c355864d0bc6 0x214c028877910de 0x4ac029c00b106a)) (q (w 0x1f644780bc80d7 0xc4c4cc809510cd 0x1f43f284db0a46 0x17dc2fa83730c7a) (w 0x1ac02f895b1296 0x20d4029801710f6 0x54406e87fd10e6 0x2c42980510ef2)))) (q (q (q (w 0x1cca035c04b00a7 0x184403286cb0472 0x27fc17385090612 0xf74285878280cb) (w 0x220c2da84790c22 0x20e0c485f70bea 0x1acc29c82270865 0x1c40188309049e)) (q (w 0x93c0b680a9014e 0x11f402687330826 0x19443d80830212 0x1f9405c80c10eae) (w 0x139c433822f0312 0x3743fe886f0192 0x214c028877902a2 0x1ac02983910016))) (q (q (w 0xc6029839111fa 0xde4421806d00dd 0x214c0608757106a 0x1ff4018885f0016) (w 0x2d404b867680a7 0x193444180c50172 0x1aac35281a9097a 0x10c043891910ce)) (q (w 0x21cc40f858f1086 0x214c41a837904a6 0x1ff401a887b0016 0x1de4029814d0e66) (w 0x10e018885f00a2 0x10c23282c11085 0x1d5c029814d0e66 0x217c02887790182))))) (q (q (q (q (w 0x21bc073800b0062 0x65c021c12b0ffa 0x1c14013863a80a7 0x1604245849500f2) (w 0x1d5c06488450626 0x1ff402180530182 0x11f2013c03110be 0x93c399807f0bea)) (q (w 0x3743fe886f004e 0x2c42980510ef2 0x6c2013c043106a 0x2574108837b030a) (w 0x186c119844b113e 0x17d42fd863d0b6a 0x10e0c4805f0bee 0x6dc18386bd0a59))) (q (q (w 0x155c2ad859d05ca 0xc4c2dc833d00f2 0x14c01385830a46 0x1ff4060875702e2) (w 0x9c27c803110be 0x77421740278ffa 0xc442f80c10eae 0x10a2013c0270ffa)) (q (w 0xc601385eb0016 0x9c42f85bf0031 0xbc445a40198016 0x14e24c801880a3) (w 0xde4032c12b10dd 0x1de402080dd110e 0x2c41a885300a6 0x136c433406b804e)))) (q (q (q (w 0x221c1bc886f0086 0x10406e8179061e 0x21cc03580530ef2 0x2c41a802710a6) (w 0xad4421401d803a 0x17c09e88df02de 0x6400e804d0736 0x10b442f4019906a)) (q (w 0x6406488450062 0x7609489de8033 0x9e21888d500a1 0xc647d86f50c2d) (w 0xd643d80350ff9 0x10626e80e30fc1 0x1f82011c02310a9 0x10e26e87f7051e))) (q (q (w 0xef2028c13b0031 0x16fc029c0190016 0x1ae00580190046 0xc411a80390e51) (w 0x6422f8023058e 0x212c02f89550016 0x1ac424805309ca 0x14400580191072)) (q (w 0x32400580190406 0x64005809e8073 0x216404c87f680a7 0x1402035c01909ba) (w 0x14ec3e887dd01d2 0xe400c800b00d6 0x27ec38e406b80a2 0x117c24c8761029a))))))) (q (q (q (q (q (q (w 0x84c0a9406d828a 0x1e6195815280e3 0x21b203fc56710e9 0x20403e81e510f2) (w 0x17dc2fa863d111e 0xe4020886b00a2 0x6426e87e104a6 0x23403986cc80fb)) (q (w 0x129c24f8433001a 0x544127877313fa 0x19644ad872d028a 0xf4060875100fa) (w 0x104064883f00fe 0x13743fb85770fc2 0x1fe01c80510032 0x10cc2ee858b0059))) (q (q (w 0x30439f8163003a 0x14ec4ee87610aee 0xb600c803900a2 0x1b4c34086a90001) (w 0x1f44016825c8003 0x14401c807f0a76 0x12644fd805c805b 0x1d4403e845f02e2)) (q (w 0x216406480c1107e 0xf41c887f70082 0x137401c802d00d6 0xe9a020c0510032) (w 0x1b402ec5550932 0x10429d825d0fba 0xe400c800b005a 0xf2016c05100be)))) (q (q (q (w 0x1e4016403d8b7e 0x14400c807100a2 0xb413a8042805b 0x13bc41740418032) (w 0x1c6272801880d7 0x1e6016828f0031 0x204203ec40d0019 0x19f427288831212)) (q (w 0xe41a08347068a 0xdb203fc01900a2 0x13943fa408189ca 0x4dc1e54083851e) (w 0x16cc28f85210b72 0x129c00683c10002 0xa3c3b1849f064a 0x6840d382450dc2))) (q (q (w 0x15ec04182f3033a 0x277400c802d00be 0x106401c80510082 0x1fa2000c02d0032) (w 0x10600c802d051e 0x15540a289fb097d 0x117c24c876301ba 0x402180790fe6)) (q (w 0xe402f85510082 0x64016827500a2 0x84c27787ec8003 0x606480190002) (w 0x3043a880270075 0xb400c84dd107e 0x9c3a7403b8002 0x304016807110d2))))) (q (q (q (q (w 0x52a020c0010b7e 0x64005804109ca 0x184a020c391005a 0x187c2f1823113da) (w 0x1b5409a865a8087 0x1ba432780430d06 0x69c06285d90766 0xbcc0e380b90342)) (q (w 0x402f8041097a 0xe401d837900a2 0x19ec2da811a8083 0xec0208341068a) (w 0x5e201dc0510072 0x12643b986f50bee 0x3d44318287058e 0x20fc42c84e508be))) (q (q (w 0x400c803909ba 0x1dc2020c03b00a2 0xec27288570932 0x17c00086190032) (w 0xe4020837900a2 0x1b5451285b880e3 0x314068804310a2 0xde40e384bd0aaa)) (q (w 0xb1c02f82f3033a 0x1c84341820a80f3 0xcac06282690086 0xde40e3805f05e6) (w 0x1cac3a6840d00e6 0x1e40a2815b0932 0x344658287058e 0x15ec192849f094e)))) (q (q (q (w 0xb400584c10296 0x10403880c10722 0xe402880010076 0x3c4fd40438032) (w 0xb1c01882350e2e 0x1cdc22f8027050e 0x17c000802d0ede 0x10c30c801900a2)) (q (w 0x1c426080c10296 0x401680190016 0x14401d805f0722 0x1fc01c804106f2) (w 0x1aa007c0c90082 0x9c088403189ba 0x3c27780c10e8e 0x9e00c8001005a))) (q (q (w 0x9c02985bf0429 0x1c92005c0010016 0x1bd42fb847d0ff6 0x1da44b080c10e8e) (w 0x21414382c70932 0x204277882b08be 0x3c00080510072 0x259c0058019005a)) (q (w 0x6064800f0032 0x2e4c8836700ed 0x42000c0070001 0x4055400f8812) (w 0x1c272887a8023 0x9e00080290033 0xb6003887b0852 0x640168027013d)))))) (q (q (q (q (q (w 0x9440c1801a8033 0x9f40cf81028037 0x16fc00c40278502 0xb405587fc805b) (w 0xee016885e8073 0x111a020c0110ff9 0x9d400185d10846 0xa4c01d404381c6)) (q (w 0xb42028c001000e 0x223c30d827f0036 0x40d285f50bf6 0x1de406d81510212) (w 0xa4c42f805f094a 0x101400087570536 0x20d408e80510ffa 0x1a3200dc00709ce))) (q (q (w 0x274426985d706ee 0x9fc168854103ea 0xbfc44788f50c36 0x3cc2fa85fb0602) (w 0x1de406d862f089a 0x56402f8873094a 0x139c41a81a50036 0x214c202811d000e)) (q (w 0xf0c42f401b800e 0x4cc42984270036 0x101200dc001000e 0x47400d80518a76) (w 0x6e00384e7106a 0x1c429803f0a55 0x1c3f283f90032 0x1ba00cc0010036)))) (q (q (q (w 0x641bc811d00be 0x136c43784e7106a 0x217c00d87e5000a 0x660008007005a) (w 0xfe2016c0010561 0x1c00d87e50032 0x1fca00cc4e50002 0x15200dc0010442)) (q (w 0x4171403f8002 0x40b0821680a7 0x21ec014885280ab 0xe2035c5bf03fa) (w 0x1ac42240398002 0x1ae00080070032 0x211423d88d310f5 0x4e43bc40718032))) (q (q (w 0x1de0ae81510e66 0x1b0c35980690e65 0x256c22685ff05ee 0x1dc252877901b6) (w 0x441a805f0536 0x1a4028885280d3 0x1c420e84e7106a 0xe403587fd0536)) (q (w 0x1ebc00080070fca 0xe60038019108a 0xe2010c4a70041 0x4110403989ca) (w 0x8e0fe802280d3 0x5603180670029 0x22a031c0071089 0x407040678002))))) (q (q (q (q (w 0x1c6000811e80d7 0x73a03bc0010329 0x412b40798002 0x206000826c80ff) (w 0x982041c00104bd 0x406740858002 0xde0008036810f 0xbaa015c0010055)) (q (w 0x414d40898002 0x1600080048117 0xa2046c0010135 0x1c42f40018002) (w 0x1dbc02286208053 0x20ac02f84a5011f 0x1fcc09d81a509de 0x217c26e885900d2))) (q (q (w 0x1ea048c039000e 0x137442c813b0a76 0x217c04888490072 0x47201cc039000e) (w 0x1ee19584e50302 0x20d2048c3891071 0x102028c85300a2 0x124401c4041800e)) (q (w 0x214c29d88348073 0x1fdc26e87428127 0x14ec27583d8812b 0xf5c00c87430276) (w 0x84c2738834812f 0x1c04b80110a76 0x25e01c807b07ae 0x2661c882130809)))) (q (q (q (w 0x264008806900a1 0xe40038097012a 0x1f92008c01900f6 0x46008800709ca) (w 0xe63f780691089 0x14600380531089 0x1ee051840300f9 0x124401dc0070075)) (q (w 0x1f4029801080fb 0x20d440e81d680fb 0x1c43784e701ba 0x6403182ef0836) (w 0x14c08e807d09b6 0x126401d40198022 0x14c00c80070ef2 0xb43fe40198022))) (q (q (w 0x6400880070077 0x8da008c01100a6 0x4401b401983f2 0x256432815e80fb) (w 0x78204bc00710cd 0x118421a40998462 0x254033409b918a 0x91c03c81190022)) (q (w 0x5ac07c833d020a 0x168408440798116 0x2540278530812b 0x9403d8174809f) (w 0xdc44ac849707de 0x10e428a8537075e 0x3c25c854d0876 0x1ac0158897010a))))))))) (q (q (q (q (q (q (q (w 0x1fda012c01108be 0xae26e853b00d2 0x25a035c5a3102d 0x232c010407b8022) (w 0x214c000887a8043 0x1c43d8017000e 0xeba042c5bf0003 0x117401f835b092a)) (q (w 0x2142488028807f 0x21a042c00710a6 0x62043c121015a 0xb2c25183330c66) (w 0x114c3ba80870eae 0x62c33085f50d8a 0x12f4001814f05fa 0x38c07f84ed0002))) (q (q (w 0x2141bc82a30352 0x1f9403d804b106a 0xd5c0244001800e 0x21400380010ef2) (w 0xd5c0424001811a 0x1c00080648033 0x609d80410276 0x694140850300e9)) (q (w 0x58c00e40418002 0x5402a401d8116 0x8d43bf40158826 0x241c04040498002) (w 0x2025c13902ce 0x13bc1ab405580fa 0x93c023406580aa 0x22c32c873302da)))) (q (q (q (w 0x137c43740478002 0x17d403ec96d00eb 0x13bc00e8779008e 0x25b4362401d8002) (w 0x61c26f886f0c22 0x4400088670a1a 0xf7c31883fc808f 0x111c259853f0cae)) (q (w 0x220c35486bf115e 0x11c01986470c96 0x219c34a80e310e6 0x1de2019c0110002) (w 0x171424180330096 0x1c3c2ec87150ce2 0x2dc251804d0826 0x11c422981090e66))) (q (q (w 0x1d5c0ac80e30cb2 0x427787fd003a 0xce03e8000803b 0x1040fc850d0771) (w 0xcc26f886f097a 0x223c47a801710f6 0x742fb85f51106 0x15400180e300ca)) (q (w 0x4277886710e6 0x1c27787e50022 0xce277885e803b 0x21ea00ec007003a) (w 0x1c2df84ef0112 0x13bc01d4041803a 0xec02080328077 0xda00ec01d000e))))) (q (q (q (q (w 0x5e0088001002e 0x20d441583d90222 0xfc00ec01d000e 0x44bd80608067) (w 0x148425186e68077 0x1d1c4d48333045a 0x11d41c1803b02de 0x1b4433089d311b2)) (q (w 0x26c4324888f0c36 0x20043b487d5029e 0x441687d7034a 0x124392403b8022) (w 0x38c005803b02d2 0xc40d284911052 0x1c41a845f004a 0xcc3eb801d0656))) (q (q (w 0x1c41a400b8002 0xcc00583d9003b 0x2c029801c8017 0x259c031400b8066) (w 0x137401e400b8016 0x2c00ec0370032 0xd62012c0010022 0x1f7442f808f09ba)) (q (w 0x2c02f80250063 0x5c01840258002 0x2c003805f004a 0x4400e40178002) (w 0x14ec424401d8002 0x217c26e838110b2 0x5c010801d0fba 0x5e000800b000e)))) (q (q (q (w 0x6200ec05310bd 0x5c003801d00a6 0x67417b8998802f 0xdcc2fa80eb130e) (w 0x5444a585230212 0x1f94049877910de 0x660008443074e 0x1f8200ec02b0001)) (q (w 0x137400e876113ba 0xe4402f80190002 0x11041d5401d8002 0x1ff4233886f0632) (w 0x110c03887e50126 0x1fda010c00100aa 0x9600087d10a76 0x7401084dd00d2))) (q (q (w 0x76003839100aa 0x1c00e801b10bd 0x1ff200dc0170016 0x76003802d00a6) (w 0xda00bc0170036 0xbd400880010a76 0x110c01b401b800e 0x6c3ec814b0043)) (q (w 0xe4400b80631076 0x5e00080110016 0x69402f814f0c41 0x12643b6401b8002) (w 0x12443ed80b10036 0x418787788037 0x150413c80988057 0x220c447861b0e0e)))))) (q (q (q (q (q (w 0x15742fb85f50bf6 0x1dcc431814f0c42 0x15c02f802b09ba 0x126400880010a76) (w 0x1b402e87e08057 0x6c01587e509ba 0xc02f80070922 0x1244048401b8002)) (q (w 0x6c00382f50fb2 0x400b800b0722 0xae11580128037 0x17c437837900dd) (w 0x37a016c00100a6 0x6740db80f30056 0x342ab8559128a 0x148c03b84950756))) (q (q (w 0x19a006c0010916 0x210c00981ff0402 0x16d4006831d055a 0x1de406e855d0bea) (w 0x214c01685230932 0x1c402980070922 0x1dc00b800b00be 0x144000801b000a)) (q (w 0x24c437400d8036 0xe4401280690fca 0x146442140138002 0x3c0728539082e) (w 0x148c24587fd078a 0x1c00984dd0afa 0xe2007c49107ae 0x5c005800f000e)))) (q (q (q (w 0x2e006801d001a 0x400880370051 0x3e218800a801b 0x1cc4af85db00fd) (w 0x1ff41ab800c8027 0x4a00bc00710be 0x5a009c01502c2 0x90403f40158922)) (q (w 0x604000401b825e 0x24bc1bf8480803b 0x96000800b05ae 0x5bc039801b0569) (w 0x254026805b0012 0x12643bc80dd1086 0x3c1778005000e 0x5c3d7800b0002))) (q (q (w 0x1c3fe801d002a 0xdc41540058016 0x23a00ac0110002 0x17c42c87dd034a) (w 0x12940088001006e 0x110c277801509ba 0x1fca00ac00500a6 0x400880150042)) (q (w 0x1f8c01140158922 0x440058005002a 0x1dbc17e8024802f 0x2a00dc85b008a) (w 0x101c009401d8f96 0x6c024809d0e56 0x16fc424801d01c6 0x5c00a8023034a))))) (q (q (q (q (w 0x400280530006 0x8c26e86c70016 0xbc0058005002a 0x1400a802300a6) (w 0x16fc3b2401b8016 0x540118017003e 0x2c000801b000a 0x5401184dd0d8e)) (q (w 0x132a00bc00b000a 0x1f743ed87d7019a 0x8c2cf80530fbe 0x5c00d8005002a) (w 0x4400780010016 0x5401184dd0d8e 0xd7a00bc00b000a 0x13c18086d10dce))) (q (q (w 0x202c0a880250d4e 0x416b837f01c6 0x31c021401b8016 0x3cc2da830303c6) (w 0x196402d815d0bea 0x2c00080e30836 0x104c00986ec803b 0x6c3b1801d0e3e)) (q (w 0x1f4427681a5078e 0x12f43fc87e900a6 0x3dc26587ed0fe6 0x1fdc3fa80230b3e) (w 0x543f8800509ba 0x44000800b002e 0x212c277801e8027 0x2c0008005002a)))) (q (q (q (w 0x14ec1b640178022 0x5c00284dd10c6 0x1200fc0010022 0x164005402189de) (w 0x1f540a780248053 0x8441884990ed2 0xa413a80030026 0x540118017003e)) (q (w 0x9a009c00b000a 0x191c30b823105f2 0xecc2e882cf0136 0x2ec063837506f6) (w 0x8c1aa805f1036 0x9d400180150836 0x38c2c38057003e 0x400b80050026))) (q (q (w 0x84417401f8016 0x1426e8013003e 0x1402987de8027 0x1aa00fc0110026) (w 0x132c1bc835500be 0x12f400280150046 0x2c0008017003e 0x5c02987d6802f)) (q (w 0x5e00280130042 0x4c00b80530fc1 0x1fb2009c00509ba 0x1fdc3fa80290042) (w 0x4c3f8800509ba 0x1f42008c011002a 0x14009801100a6 0x32008c32b000b))))))) (q (q (q (q (w 0x84c00388530922 0x202009c0050722 0x4e41278149116e 0x1de439980a10632) (w 0x9d4001801b003a 0x1c43981a5099e 0x12f420d80ed03fa 0xe44109801300f6)) (q (w 0x560058001000a 0x2ba00bc1d90009 0x5c4127824b073a 0x113200dc0050116) (w 0x16c0a680f303ee 0x6943bc801b0012 0x5c400980e30886 0x217c20780170116))) (q (q (w 0xe441098007002a 0x260078001000a 0x217c004831900f1 0xe441098007002a) (w 0xcba004c001000a 0x4c22180090186 0x3c00283910426 0x1c03a40098016)) (q (w 0x141c882130012 0x4e03480048013 0x22c1fd89010031 0x106c3ab847b054e) (w 0xd5402f80c303fa 0x1ec41a885f001a 0x14003800904ea 0x1403480010016)))) (q (q (w 0x5a00ac491001b 0x1744167839307e2 0x2ec063837506f6 0x119420d881b0f5e) (w 0x17c1aa801505de 0x1c01a883510e6 0x2413a800300f6 0x4005800f001a)) (q (w 0x20a000c0130022 0x4c0008005000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h111 h116 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4079,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1104 85),(R u120 Z2045 120),Z3445⟩,⟨Z300,(R (R Z1366 u28 28) u59 59),Z2344,Z3658⟩,⟨(R u12 (R u10 Z566 10) 12),Z1570,(R u101 (R u85 Z2736 85) 101),Z3863⟩,⟨(R u21 (R u1 Z849 1) 21),Z1784,(R u127 (R u121 Z3038 121) 127),Z3985⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R u57 Z2076 57),Z3517⟩,⟨Z401,(R u92 (R Z1445 u76 76) 92),(R u127 (R u111 Z2425 111) 127),Z3715⟩,⟨Z671,Z1596,(R (R Z2830 u56 56) u63 63),Z3904⟩,⟨Z943,(R u37 Z1874 37),(R u64 Z3162 64),Z4022⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4118,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1218 120),(R (R Z2169 u74 74) u110 110),Z3569⟩,⟨(R u12 (R u10 Z471 10) 12),Z1504,Z2541,Z3763⟩,⟨(R u111 Z765 111),(R u37 (R u1 Z1666 1) 37),(R u57 Z2927 57),Z3946⟩,⟨Z989,Z1905,(R u64 Z3283 64),Z4040⟩⟩,⟨⟨⟨Z173,Z4139,Z173,Z173⟩,(R u121 Z1268 121),Z2263,Z3614⟩,⟨(R u12 Z521 12),Z1538,(R u120 (R u116 Z2680 116) 120),Z3820⟩,⟨Z805,Z1737,(R u121 Z2944 121),Z3965⟩,⟨(R u21 Z1052 21),(R u37 Z1961 37),Z3337,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4083,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1111 85),(R u120 Z2051 120),Z3467⟩,⟨Z331,(R u92 Z1422 92),(R u111 Z2409 111),Z3665⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1580,Z2753,Z3874⟩,⟨Z898,Z1791,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3997⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,(R u121 Z2096 121),Z3524⟩,⟨Z405,(R u21 Z1461 21),(R u111 Z2430 111),Z3722⟩,⟨(R (R Z720 u74 74) u110 110),Z1600,(R u120 Z2842 120),Z3908⟩,⟨Z954,(R u37 Z1882 37),(R Z3183 u58 58),Z4026⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1224 120),(R (R Z2194 u44 44) u59 59),Z3577⟩,⟨(R u12 (R u10 Z475 10) 12),Z1515,(R (R Z2567 u52 52) u58 58),Z3780⟩,⟨Z780,(R u101 (R u65 Z1692 65) 101),(R u121 Z2931 121),Z3950⟩,⟨Z1001,(R u37 Z1911 37),(R u64 (R Z3290 u56 56) 64),Z4044⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4146,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1288,(R u37 Z2284 37),Z3632⟩,⟨Z530,Z1542,(R u120 (R u116 Z2686 116) 120),Z3825⟩,⟨Z812,Z1753,(R u121 Z2976 121),Z3969⟩,⟨(R u85 Z1062 85),(R u111 (R u101 Z1986 101) 111),Z3372,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4087,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),Z2055,Z3501⟩,⟨Z346,(R u92 Z1429 92),(R u127 (R u111 Z2414 111) 127),Z3689⟩,⟨Z634,Z1585,(R u120 Z2790 120),Z3888⟩,⟨Z904,Z1818,(R u57 Z3112 57),Z4006⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4108,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1193,Z2117,Z3547⟩,⟨(R u1 Z417 1),(R u85 Z1475 85),(R u64 Z2455 64),Z3739⟩,⟨Z724,(R u64 Z1626 64),(R u120 (R u116 Z2886 116) 120),Z3913⟩,⟨Z962,(R u101 Z1890 101),(R (R Z3208 u110 110) u128 128),Z4031⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4128,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1235,(R u111 Z2214 111),Z3596⟩,⟨Z512,Z1526,(R (R Z2615 u52 52) u59 59),Z3789⟩,⟨(R u12 Z784 12),Z1712,(R u121 Z2935 121),Z3954⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1934 101),Z3321,Z4050⟩⟩,⟨⟨⟨Z287,Z4152,Z287,Z287⟩,(R u92 Z1329 92),Z2330,Z3641⟩,⟨Z550,Z1546,(R u120 (R u116 Z2691 116) 120),Z3840⟩,⟨Z819,Z1761,(R u121 Z2980 121),Z3973⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2011,Z3417,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4091,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1140 21),Z2064,Z3510⟩,⟨Z373,(R u92 Z1438 92),(R u127 (R u111 Z2418 111) 127),Z3696⟩,⟨Z647,(R u127 Z1589 127),(R u120 Z2795 120),Z3900⟩,⟨(R Z932 u81 81),(R (R Z1843 u44 44) u52 52),(R u121 Z3138 121),Z4018⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1206 u56 56),(R (R Z2165 u74 74) u110 110),Z3560⟩,⟨(R u12 (R u10 Z462 10) 12),(R u85 Z1493 85),(R (R Z2487 u110 110) u128 128),Z3758⟩,⟨(R Z748 u47 47),(R u92 Z1643 92),(R (R u120 Z2909 120) u128 128),Z3941⟩,⟨Z981,(R u101 Z1896 101),(R (R u127 Z3259 127) u128 128),Z4036⟩⟩,⟨⟨⟨Z157,Z4134,Z157,Z157⟩,(R u57 Z1248 57),Z2252,Z3608⟩,⟨(R u12 Z517 12),Z1532,Z2646,Z3811⟩,⟨(R u12 Z790 12),Z1729,(R u121 Z2940 121),Z3959⟩,⟨(R u21 Z1045 21),(R u101 Z1941 101),Z3327,Z4054⟩⟩,⟨⟨⟨Z292,Z4159,Z292,Z292⟩,Z1358,Z2340,Z3651⟩,⟨Z557,Z1554,(R u37 (R u21 Z2710 21) 37),Z3859⟩,⟨(R Z826 u76 76),Z1773,(R u121 Z3028 121),Z3978⟩,⟨(R u21 Z1080 21),Z2026,Z3434,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4080,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1106 85),(R u120 Z2047 120),Z3446⟩,⟨Z318,(R u92 Z1375 92),Z2345,Z3660⟩,⟨(R u12 (R u10 Z567 10) 12),(R Z1575 u63 63),(R u101 (R u85 Z2742 85) 101),Z3864⟩,⟨Z883,Z1785,(R u121 Z3040 121),Z3987⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),(R u57 Z2080 57),Z3519⟩,⟨Z402,(R u92 (R Z1446 u76 76) 92),(R u111 Z2426 111),Z3716⟩,⟨(R u10 Z677 10),(R u127 Z1597 127),(R u127 (R u120 Z2837 120) 127),Z3905⟩,⟨Z944,(R u37 Z1875 37),(R u64 Z3172 64),Z4023⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4119,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1221 120),Z2170,Z3570⟩,⟨(R u12 (R u10 Z472 10) 12),Z1507,(R (R Z2562 u52 52) u58 58),Z3764⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),(R u57 Z2928 57),Z3947⟩,⟨Z990,(R u37 Z1906 37),(R u64 (R (R Z3285 u56 56) u63 63) 64),Z4041⟩⟩,⟨⟨⟨Z174,Z4141,Z174,Z174⟩,(R u121 Z1271 121),Z2266,Z3616⟩,⟨(R u12 Z522 12),Z1539,(R u116 Z2682 116),Z3822⟩,⟨Z806,Z1749,(R u121 Z2945 121),Z3966⟩,⟨(R u21 Z1057 21),(R u37 Z1962 37),Z3339,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1112 85),Z2052,Z3488⟩,⟨Z332,(R u92 Z1424 92),(R u127 (R u111 Z2411 111) 127),Z3666⟩,⟨Z621,Z1582,Z2770,Z3875⟩,⟨Z899,Z1810,(R u116 (R u92 Z3098 92) 116),Z3999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4105,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u121 Z2100 121),Z3525⟩,⟨(R u10 (R u1 Z408 1) 10),(R u21 Z1462 21),Z2435,Z3724⟩,⟨(R Z721 u110 110),Z1606,(R u127 Z2849 127),Z3909⟩,⟨Z956,(R u37 Z1885 37),(R (R Z3205 u110 110) u128 128),Z4027⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1226 120),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3578⟩,⟨(R u10 Z478 10),Z1516,Z2586,Z3783⟩,⟨Z781,(R u101 (R u65 Z1698 65) 101),(R u121 Z2932 121),Z3951⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1912 37),Z3317,Z4045⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4148,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u10 Z1305 10),(R Z2299 u47 47),Z3633⟩,⟨Z531,Z1543,(R u116 Z2687 116),Z3830⟩,⟨Z813,Z1755,(R u121 Z2977 121),Z3970⟩,⟨(R u85 Z1066 85),(R u111 (R u101 Z1995 101) 111),Z3384,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1131 21),(R u120 Z2056 120),Z3505⟩,⟨(R Z349 u69 69),(R u92 Z1431 92),(R u111 Z2415 111),Z3690⟩,⟨(R Z640 u5 5),(R u127 Z1586 127),(R u120 Z2791 120),Z3889⟩,⟨Z908,Z1822,(R u57 Z3124 57),Z4011⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4109,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1194,(R u10 Z2135 10),Z3550⟩,⟨(R u65 Z443 65),(R u85 Z1478 85),(R (R Z2457 u44 44) u47 47),Z3745⟩,⟨Z745,(R Z1627 u28 28),(R u120 (R u116 Z2892 116) 120),Z3915⟩,⟨Z967,(R u101 Z1891 101),(R Z3209 u110 110),Z4032⟩⟩,⟨⟨⟨Z151,Z4130,Z151,Z151⟩,(R u57 Z1239 57),Z2220,Z3601⟩,⟨(R u12 Z513 12),Z1527,(R (R Z2616 u52 52) u59 59),Z3791⟩,⟨Z787,Z1724,(R u121 Z2937 121),Z3955⟩,⟨(R u116 (R u92 Z1030 92) 116),(R u101 Z1935 101),Z3322,Z4051⟩⟩,⟨⟨⟨Z288,Z4156,Z288,Z288⟩,(R Z1339 u74 74),Z2332,Z3644⟩,⟨Z551,Z1547,(R u120 (R u116 Z2692 116) 120),Z3841⟩,⟨Z823,Z1765,(R u121 Z2981 121),Z3974⟩,⟨Z1076,Z2016,Z3427,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R u57 Z2067 57),Z3512⟩,⟨Z375,(R u92 (R Z1441 u76 76) 92),(R u127 (R u111 Z2420 111) 127),Z3707⟩,⟨(R Z666 u69 69),Z1591,Z2796,Z3901⟩,⟨(R Z933 u81 81),(R (R Z1844 u44 44) u52 52),(R u127 (R u121 Z3143 121) 127),Z4019⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1215 120),(R (R Z2166 u74 74) u110 110),Z3563⟩,⟨(R u12 (R u10 Z463 10) 12),Z1496,Z2488,Z3760⟩,⟨(R Z749 u47 47),(R u92 Z1644 92),(R u57 Z2923 57),Z3943⟩,⟨Z982,(R u101 Z1898 101),(R u64 Z3276 64),Z4037⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4135,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u57 Z1251 57),Z2255,Z3609⟩,⟨(R u12 Z518 12),Z1533,(R u120 (R u116 Z2674 116) 120),Z3813⟩,⟨(R u12 Z794 12),Z1732,(R u121 Z2941 121),Z3961⟩,⟨(R u21 Z1046 21),(R Z1957 u110 110),Z3328,Z4055⟩⟩,⟨⟨⟨Z293,Z4165,Z293,Z293⟩,(R (R Z1363 u28 28) u59 59),Z2341,Z3652⟩,⟨Z558,Z1558,(R u37 (R u21 Z2716 21) 37),Z3860⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,(R u121 Z3029 121),Z3979⟩,⟨(R u21 Z1081 21),Z2029,Z3436,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4081,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1108 85),Z2048,Z3460⟩,⟨(R Z323 u5 5),Z1393,Z2346,Z3661⟩,⟨(R u12 Z570 12),(R Z1577 u63 63),(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨Z894,Z1787,(R u121 Z3041 121),Z3993⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),(R u57 Z2083 57),Z3521⟩,⟨Z403,Z1447,(R u127 (R u111 Z2427 111) 127),Z3718⟩,⟨(R Z718 u74 74),(R u127 Z1598 127),(R u120 Z2839 120),Z3906⟩,⟨Z945,(R u37 Z1878 37),(R u64 Z3173 64),Z4024⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4121,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1222,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3572⟩,⟨(R u12 (R u10 Z473 10) 12),Z1511,(R (R Z2563 u52 52) u58 58),Z3775⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3948⟩,⟨Z992,(R u37 Z1908 37),(R u64 (R (R Z3286 u56 56) u63 63) 64),Z4042⟩⟩,⟨⟨⟨Z179,Z4143,Z179,Z179⟩,(R u121 Z1274 121),(R Z2273 u76 76),Z3619⟩,⟨Z524,Z1540,(R u120 (R u116 Z2684 116) 120),Z3823⟩,⟨Z807,Z1751,(R u121 Z2973 121),Z3967⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z3341,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4085,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,(R u120 Z2053 120),Z3495⟩,⟨Z334,(R u92 Z1425 92),(R u111 Z2412 111),Z3668⟩,⟨Z622,(R u127 Z1583 127),Z2771,Z3881⟩,⟨Z901,Z1811,Z3105,Z4001⟩⟩,⟨⟨⟨Z88,Z4106,Z88,Z88⟩,Z1187,(R u121 Z2106 121),Z3545⟩,⟨(R u10 (R u1 Z411 1) 10),(R u21 Z1464 21),(R u64 Z2449 64),Z3733⟩,⟨(R (R Z722 u74 74) u110 110),Z1614,(R u127 Z2850 127),Z3911⟩,⟨Z957,(R u37 (R Z1888 u5 5) 37),(R Z3206 u128 128),Z4028⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,(R u120 Z1227 120),(R u111 Z2201 111),Z3579⟩,⟨(R u10 Z479 10),Z1518,Z2592,Z3784⟩,⟨(R u12 Z782 12),(R u101 (R u65 Z1703 65) 101),(R u121 Z2933 121),Z3952⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1913 37),Z3318,Z4047⟩⟩,⟨⟨⟨Z284,Z4149,Z284,Z284⟩,(R (R Z1310 u28 28) u58 58),(R u111 (R u101 Z2317 101) 111),Z3635⟩,⟨Z532,Z1544,(R u116 Z2688 116),Z3833⟩,⟨Z817,Z1756,(R u121 Z2978 121),Z3971⟩,⟨(R u85 Z1068 85),(R u111 (R u101 Z1998 101) 111),Z3388,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4089,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1132 21),(R u120 Z2057 120),Z3508⟩,⟨(R Z352 u69 69),(R u92 Z1433 92),(R u127 (R u111 Z2416 111) 127),Z3691⟩,⟨(R Z643 u5 5),Z1587,(R u120 Z2793 120),Z3891⟩,⟨Z926,(R (R Z1839 u44 44) u52 52),(R u127 (R u121 Z3132 121) 127),Z4013⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4111,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1199,(R (R Z2138 u44 44) u58 58),Z3551⟩,⟨(R Z455 u74 74),(R u85 Z1481 85),(R u111 Z2468 111),Z3746⟩,⟨(R Z746 u47 47),(R u92 Z1633 92),(R u120 (R u116 Z2897 116) 120),Z3916⟩,⟨Z979,(R u101 Z1892 101),(R (R Z3210 u110 110) u128 128),Z4034⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4131,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1242 57),Z2250,Z3602⟩,⟨(R u12 Z515 12),Z1529,(R Z2617 u52 52),Z3792⟩,⟨(R u12 Z788 12),Z1726,(R u121 Z2938 121),Z3956⟩,⟨(R u116 (R u92 Z1035 92) 116),(R u101 Z1937 101),Z3323,Z4052⟩⟩,⟨⟨⟨Z289,Z4157,Z289,Z289⟩,Z1341,Z2333,Z3647⟩,⟨Z554,Z1548,(R u116 Z2693 116),Z3854⟩,⟨(R Z824 u76 76),Z1770,(R u121 Z2982 121),Z3975⟩,⟨(R u21 Z1077 21),Z2020,Z3432,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4093,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1144 21),(R u57 Z2070 57),Z3514⟩,⟨Z379,(R u92 (R Z1443 u76 76) 92),(R u111 Z2421 111),Z3708⟩,⟨(R Z669 u69 69),(R u127 Z1592 127),Z2804,Z3902⟩,⟨Z936,(R u116 Z1864 116),(R u127 (R u121 Z3144 121) 127),Z4020⟩⟩,⟨⟨⟨Z113,Z4116,Z113,Z113⟩,Z1216,(R Z2167 u74 74),Z3564⟩,⟨(R u10 Z469 10),Z1500,(R u57 Z2490 57),Z3761⟩,⟨(R u111 Z757 111),(R Z1656 u128 128),(R u57 Z2925 57),Z3944⟩,⟨(R Z985 u81 81),(R u101 Z1901 101),(R u64 Z3277 64),Z4038⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4136,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1256,Z2260,Z3610⟩,⟨(R u12 Z519 12),Z1536,(R u120 (R u116 Z2678 116) 120),Z3817⟩,⟨(R u12 Z795 12),Z1734,(R u121 Z2942 121),Z3963⟩,⟨(R u21 Z1049 21),Z1958,Z3331,Z4056⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1364 u28 28) u59 59),Z2342,Z3653⟩,⟨(R Z559 u76 76),Z1559,(R u37 (R u21 Z2719 21) 37),Z3861⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,(R u127 (R u121 Z3036 121) 127),Z3981⟩,⟨(R u21 Z1083 21),(R Z2034 u56 56),Z3437,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4082,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u120 Z2049 120),Z3465⟩,⟨(R Z326 u5 5),(R u92 Z1421 92),Z2354,Z3663⟩,⟨(R u12 (R u10 Z576 10) 12),(R Z1579 u63 63),(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨Z896,Z1788,Z3052,Z3995⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4103,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),(R u121 Z2093 121),Z3522⟩,⟨Z404,(R u21 Z1449 21),(R u127 (R u111 Z2428 111) 127),Z3721⟩,⟨(R (R Z719 u74 74) u110 110),(R u127 Z1599 127),(R u127 (R u120 Z2841 120) 127),Z3907⟩,⟨Z946,(R u37 Z1879 37),(R u64 Z3174 64),Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4122,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1223 120),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3574⟩,⟨(R u12 (R u10 Z474 10) 12),Z1513,(R (R Z2565 u52 52) u58 58),Z3776⟩,⟨(R u12 Z778 12),(R u37 (R u1 Z1678 1) 37),(R u121 Z2930 121),Z3949⟩,⟨Z995,(R u37 Z1910 37),(R u64 (R (R Z3288 u56 56) u63 63) 64),Z4043⟩⟩,⟨⟨⟨Z180,Z4145,Z180,Z180⟩,(R u121 Z1277 121),(R Z2274 u76 76),Z3620⟩,⟨Z528,Z1541,(R u120 (R u116 Z2685 116) 120),Z3824⟩,⟨Z811,Z1752,(R u121 Z2975 121),Z3968⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),Z3347,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R u120 Z2054 120),Z3500⟩,⟨Z343,(R u92 Z1427 92),(R u111 Z2413 111),Z3670⟩,⟨Z631,Z1584,(R Z2777 u56 56),Z3887⟩,⟨Z903,Z1813,(R u57 Z3111 57),Z4003⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4107,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1188,Z2112,Z3546⟩,⟨(R u10 (R u1 Z415 1) 10),Z1470,(R u64 Z2451 64),Z3735⟩,⟨(R (R Z723 u74 74) u110 110),(R u64 Z1615 64),(R u127 Z2852 127),Z3912⟩,⟨Z959,(R u101 Z1889 101),(R (R Z3207 u110 110) u128 128),Z4029⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4127,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1228 120),(R u111 Z2203 111),Z3589⟩,⟨(R u10 Z484 10),Z1525,Z2594,Z3786⟩,⟨(R u12 Z783 12),(R u101 (R u65 Z1704 65) 101),(R u121 Z2934 121),Z3953⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1932 101),Z3319,Z4048⟩⟩,⟨⟨⟨Z286,Z4151,Z286,Z286⟩,(R u92 Z1325 92),(R u101 Z2322 101),Z3639⟩,⟨Z538,Z1545,(R u120 (R u116 Z2690 116) 120),Z3835⟩,⟨Z818,Z1758,(R u121 Z2979 121),Z3972⟩,⟨(R u85 Z1073 85),(R u111 (R u101 Z1999 101) 111),Z3399,Z4068⟩⟩⟩,⟨⟨⟨⟨Z35,Z4090,Z35,Z35⟩,(R u21 Z1133 21),Z2059,Z3509⟩,⟨Z359,(R u92 Z1435 92),(R u111 Z2417 111),Z3694⟩,⟨Z645,(R u127 Z1588 127),(R u120 Z2794 120),Z3897⟩,⟨(R Z930 u81 81),(R (R Z1842 u44 44) u52 52),(R u121 Z3137 121),Z4017⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4112,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1205 u56 56),(R Z2164 u110 110),Z3559⟩,⟨(R u12 (R u10 Z460 10) 12),(R u85 Z1487 85),(R u111 Z2470 111),Z3756⟩,⟨(R Z747 u47 47),(R u92 Z1637 92),(R u120 (R u116 Z2898 116) 120),Z3940⟩,⟨Z980,(R u101 Z1894 101),(R u127 (R u111 Z3257 111) 127),Z4035⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4133,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u57 Z1245 57),Z2251,Z3606⟩,⟨(R u12 Z516 12),Z1530,(R (R Z2618 u52 52) u59 59),Z3810⟩,⟨(R u12 Z789 12),Z1728,(R u121 Z2939 121),Z3958⟩,⟨(R u21 Z1044 21),(R u101 Z1938 101),Z3325,Z4053⟩⟩,⟨⟨⟨Z291,Z4158,Z291,Z291⟩,Z1355,Z2335,Z3649⟩,⟨Z555,Z1553,(R u116 Z2697 116),Z3858⟩,⟨(R Z825 u76 76),Z1771,(R u127 (R u121 Z3026 121) 127),Z3976⟩,⟨(R u21 Z1078 21),Z2022,Z3433,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4097,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1156 85),(R u57 Z2074 57),Z3515⟩,⟨Z400,(R u92 (R Z1444 u76 76) 92),(R u127 (R u111 Z2424 111) 127),Z3712⟩,⟨(R Z670 u69 69),(R u127 Z1595 127),Z2806,Z3903⟩,⟨Z941,(R u37 Z1873 37),Z3158,Z4021⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4117,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1217 120),(R (R Z2168 u74 74) u110 110),Z3568⟩,⟨(R u12 (R u10 Z470 10) 12),Z1501,(R Z2537 u81 81),Z3762⟩,⟨(R u111 Z763 111),Z1659,(R u57 Z2926 57),Z3945⟩,⟨(R Z986 u81 81),(R u101 (R Z1904 u69 69) 101),(R u64 Z3280 64),Z4039⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4138,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u121 Z1265 121),Z2261,Z3613⟩,⟨(R u12 Z520 12),Z1537,(R u120 (R u116 Z2679 116) 120),Z3818⟩,⟨(R u12 Z796 12),Z1735,(R u121 Z2943 121),Z3964⟩,⟨(R u21 Z1050 21),(R u37 Z1959 37),Z3335,Z4057⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1365 u28 28) u59 59),Z2343,Z3656⟩,⟨(R Z560 u76 76),Z1565,(R u37 (R u21 Z2720 21) 37),Z3862⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R u127 (R u121 Z3037 121) 127),Z3983⟩,⟨(R u85 Z1103 85),(R Z2035 u56 56),Z3439,Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
