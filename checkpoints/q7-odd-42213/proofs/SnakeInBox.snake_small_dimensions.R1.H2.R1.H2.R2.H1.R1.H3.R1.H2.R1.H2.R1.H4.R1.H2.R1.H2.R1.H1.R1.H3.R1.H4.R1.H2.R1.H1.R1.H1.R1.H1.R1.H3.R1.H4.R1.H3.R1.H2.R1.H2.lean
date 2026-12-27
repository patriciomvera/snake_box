import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s2695455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (lf 1466531) (lf 8486466157489704943750) (lf 893035)) (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 62128917192721) (lf 132506789224625)) (node (node (lf 30238650327059) (lf 1597475) (lf 30238650327059) (lf 30238650327059)) (lf 33538661720085) (lf 1810525) (lf 1711436586065690684)) (node (node (lf 86322065875085) (lf 876611) (lf 86322065875085) (lf 86322065875085)) (lf 139101174472877) (lf 9445746397716005126304) (lf 3277083))) (node (node (node (lf 2483101701) (lf 3228003) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 1925325) (lf 110016382146554406048989228)) (node (node (lf 113811198828687) (lf 117657408552976) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 16174948497) (lf 2007251)) (node (node (lf 14429905047) (lf 16643981347) (lf 14429905047) (lf 14429905047)) (lf 12819292327) (lf 123709890977949) (lf 9445872513899808129212)) (node (node (lf 10551960966121102983190) (lf 138552827412566) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 35738221944865) (lf 130307766132933) (lf 3260715))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (lf 2617548809) (lf 14832771277) (lf 7584211047)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 6241689621) (lf 16980549861)) (node (node (lf 1319049) (lf 138550545711156) (lf 1319049) (lf 1319049)) (lf 12819341499) (lf 6376054863) (lf 141303956119745)) (node (node (lf 35736342749201) (lf 136354877866086) (lf 35736342749201) (lf 35736342749201)) (lf 9445602264933595480224) (lf 128108608413863) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 14966989007) (lf 62129856946225)) (node (node (lf 1946329107) (lf 117658348077086) (lf 1946329107) (lf 1946329107)) (lf 1080969475564880016) (lf 794711) (lf 1153058410315284712)) (node (node (lf 981886983818403986) (lf 123158187999296) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221912093) (lf 1843297) (lf 3449251)) (node (lf 10805813393) (lf 15369543813) (lf 7584161893) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1106053) (lf 1106053)) (lf 6778363941) (lf 14027382921) (lf 1941739)) (node (node (lf 918828892453707908) (lf 3473791) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 14027448465) (lf 9445818464107209818288)) (node (node (lf 47830836371463) (lf 14362632278) (lf 47830836371463) (lf 47830836371463)) (lf 1387141674136010772) (lf 6241869853) (lf 1711436585126035516)) (node (node (lf 121508719763613) (lf 16107724912) (lf 121508719763613) (lf 121508719763613)) (lf 139100905971869) (lf 6913040483) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (lf 6912663591) (lf 1794243) (lf 132507057823949)) (node (node (lf 1187857) (lf 15771762704) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 712787) (lf 2023635)) (node (node (lf 100615985488007) (lf 100067638165556) (lf 100615985488007) (lf 100615985488007)) (lf 16711606453) (lf 139103322218653) (lf 25636585582)) (node (node (lf 122606352326811) (lf 15772418144) (lf 122606352326811) (lf 122606352326811)) (lf 1441187618913386528) (lf 9003074085041039229092) (lf 3178801))) (node (node (node (lf 2617434119) (lf 3211631) (lf 2617434119) (lf 2617434119)) (lf 3288637449) (lf 13758931085) (lf 7584210991)) (node (node (lf 10134659219) (lf 10469859356) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 6376054807) (lf 16712130791)) (node (node (lf 32437673631771) (lf 117659958689846) (lf 32437673631771) (lf 32437673631771)) (lf 16845856923) (lf 123710025195735) (lf 1157561459784024256)) (node (node (lf 53330676293661) (lf 16643981419) (lf 53330676293661) (lf 53330676293661)) (lf 680003) (lf 8781695141208057757862) (lf 3178813))) (node (node (node (lf 1140924421) (lf 3449251) (lf 1140924421) (lf 1140924421)) (lf 1925295) (lf 16040714439) (lf 13577312605488510992432)) (node (node (lf 3557007381) (lf 10604077086) (lf 3557007381) (lf 3557007381)) (lf 3959857203) (lf 189124053827670) (lf 8389615675)) (node (node (lf 51129505521691) (lf 15772155968) (lf 51129505521691) (lf 51129505521691)) (lf 68723570810925) (lf 123710025212113) (lf 3383707)) (node (lf 12953329809) (lf 56630687948871) (lf 132506789404901) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 127556637982856) (lf 1941613)) (node (node (lf 43432789811215) (lf 86871082516496) (lf 43432789811215) (lf 43432789811215)) (lf 8707709976289488437388) (lf 15101206733) (lf 1007699)) (node (node (lf 10671546515) (lf 15302156388) (lf 10671546515) (lf 10671546515)) (lf 12148056213) (lf 6510321693) (lf 141304224719037)) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405471) (lf 1876069) (lf 3375401))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (lf 88859811120685952352403462) (lf 5436448837) (lf 132507057627309)) (node (node (lf 44533509398537) (lf 86871887822876) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 14430134419) (lf 2056371)) (node (node (lf 7896026205551422750854) (lf 117659824472116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1581237) (lf 1826911) (lf 141304224751857)) (node (node (lf 8191075032088930599054) (lf 126459138850916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 17248559295) (lf 9003074085041038983332) (lf 3473717))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (lf 1333122666856742920) (lf 8707854109071898083468) (lf 132507192058063)) (node (node (lf 10403111059) (lf 138548935098396) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 122609976631495) (lf 16577781943)) (node (node (lf 120407194837147) (lf 12214689846) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026781) (lf 123710025097375) (lf 3227907)) (node (node (lf 88521357631633) (lf 136355548954736) (lf 88521357631633) (lf 88521357631633)) (lf 1728707) (lf 1908841) (lf 3408193))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 16040714383) (lf 13577312604388730732592)) (node (node (lf 12147925139) (lf 138549069316126) (lf 12147925139) (lf 12147925139)) (lf 12282405043) (lf 14832853203) (lf 16980599003)) (node (node (lf 33537319477269) (lf 14362001475) (lf 33537319477269) (lf 33537319477269)) (lf 95509714816837451367415836) (lf 123710025113761) (lf 3293449)) (node (lf 8265006124671624773776) (lf 15503843527) (lf 16175145191) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (lf 810742502000967812) (lf 12175328519692063703106) (lf 68727060930637)) (node (node (lf 96217938927759) (lf 100065222246416) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 123709085556881) (lf 1666398938913718322)) (node (node (lf 12282224791) (lf 1335403) (lf 12282224791) (lf 12282224791)) (lf 170427993702422) (lf 8389369885) (lf 139104127525053)) (node (node (lf 1302559) (lf 14362173526) (lf 1302559) (lf 1302559)) (lf 864796144299327662) (lf 13134550210374361710628) (lf 3522857))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 7315497029) (lf 8855504637150434525356)) (node (node (lf 7674566190327676371080) (lf 100066027552796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703087) (lf 6241804309) (lf 9224480056518695862450)) (node (node (lf 1237129) (lf 12080472116) (lf 1237129) (lf 1237129)) (lf 136352328237236) (lf 6510338127) (lf 141304224686273)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 106115557105825) (lf 13208364209916567371814) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 7449747535) (lf 1080995317913796814)) (node (node (lf 14161240211) (lf 100066161770526) (lf 14161240211) (lf 14161240211)) (lf 132504104607889) (lf 1108007568553951382) (lf 17249018103)) (node (node (lf 120407194820755) (lf 138550679928886) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 1008928926708973726) (lf 3318163)) (node (lf 12953329823) (lf 5167947781) (lf 66528037642343) (lf 3522881))) (node (node (node (lf 1187977) (lf 3441021) (lf 1187977) (lf 1187977)) (lf 7315234853) (lf 62127843434513) (lf 141303419363537)) (node (node (lf 12147925125) (lf 12215148598) (lf 12147925125) (lf 12147925125)) (lf 12282388627) (lf 14967070875) (lf 2072701)) (node (node (lf 85837127663781805736280084) (lf 15301640259) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021045) (lf 141302345375905) (lf 3211543)) (node (lf 417827) (lf 127008023109831) (lf 16712016101) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 548869) (lf 548869)) (lf 1859747) (lf 14027382981) (lf 909419)) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (lf 15906250925) (lf 12396644407632502292496) (lf 9445818464107210014928)) (node (node (lf 47830836371475) (lf 1335363) (lf 47830836371475) (lf 47830836371475)) (lf 1387141674136125476) (lf 6510321755) (lf 1711436586065559612)) (node (node (lf 121506572230805) (lf 1925187) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472861) (lf 1153045214564843680) (lf 3326235))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (lf 3691372583) (lf 1695939) (lf 110016824881924623630434348)) (node (node (lf 783713206245908614) (lf 123154966773776) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879702671) (lf 132506252353681) (lf 2007219)) (node (node (lf 100615985488019) (lf 16644333688) (lf 100615985488019) (lf 100615985488019)) (lf 12282290327) (lf 139103053766813) (lf 9335178535360133824700)) (node (node (lf 10551960966121102983182) (lf 125359358771296) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 1441187618913386528) (lf 128108474179749) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (lf 7046750245) (lf 15906513101) (lf 62129856897103)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 4362477585) (lf 1531274456344330260) (lf 16980549813)) (node (node (lf 87970997764232) (lf 105565330604086) (lf 87970997764232) (lf 87970997764232)) (lf 12685107355) (lf 6376054815) (lf 141303419248833)) (node (node (lf 53328528793617) (lf 138553901154406) (lf 53328528793617) (lf 53328528793617)) (lf 1597507) (lf 127008828350631) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 16040730831) (lf 62129856913457)) (node (node (lf 3556941843) (lf 123155906297886) (lf 3556941843) (lf 3556941843)) (lf 1080969475564863632) (lf 991319) (lf 2056315)) (node (node (lf 981886983952621714) (lf 125357211287616) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311917) (lf 53332690051105) (lf 3482023)) (node (lf 12953329821) (lf 125907840311429) (lf 8121032805) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 1204357) (lf 1204357)) (lf 3557072901) (lf 15637995657) (lf 1958123)) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 47832447049751) (lf 15033172003) (lf 47832447049751) (lf 47832447049751)) (lf 12148170901) (lf 68725718605853) (lf 141304224768237)) (node (node (lf 121506572181645) (lf 16643981379) (lf 121506572181645) (lf 121506572181645)) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (lf 6912532487) (lf 1925339) (lf 132507057823917)) (node (node (lf 18143082831881) (lf 131951059927056) (lf 18143082831881) (lf 18143082831881)) (lf 16040452263) (lf 745555) (lf 2023603)) (node (node (lf 118208171532423) (lf 105565196386356) (lf 118208171532423) (lf 118208171532423)) (lf 1581239) (lf 139103053652125) (lf 25636585566)) (node (node (lf 122606218076311) (lf 131956428636256) (lf 122606218076311) (lf 122606218076311)) (lf 175926222913568) (lf 8707908163813707907236) (lf 3375413))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (lf 7046832165) (lf 15906611405) (lf 7449927759)) (node (node (lf 10403094675) (lf 15771861020) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 5839052823) (lf 16712130775)) (node (node (lf 10404369013426366930962) (lf 123157516910646) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9224227824150620029082) (lf 123710025195679) (lf 3162371)) (node (node (lf 53330676293649) (lf 16644923512) (lf 53330676293649) (lf 53330676293649)) (lf 811075) (lf 9076843046387410583718) (lf 3277117))) (node (node (node (lf 1188959098322862084) (lf 3473785) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1532067) (lf 13893165199) (lf 111225344864161882050265136)) (node (node (lf 3556941829) (lf 15771877406) (lf 3556941829) (lf 3556941829)) (lf 3557187603) (lf 1794139) (lf 1007707)) (node (node (lf 33537051025429) (lf 131954281152576) (lf 33537051025429) (lf 33537051025429)) (lf 68723570810909) (lf 141302345490653) (lf 3522823)) (node (lf 15100813457) (lf 12027664488512300269574) (lf 136904835916005) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 127557309087880) (lf 68727060930661)) (node (node (lf 9961593097067841052678) (lf 9663963152) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1433647) (lf 16174948557) (lf 1007667)) (node (node (lf 12282159251) (lf 15435874339) (lf 12282159251) (lf 12282159251)) (lf 9002857884217955877012) (lf 68725987057693) (lf 141304224653533)) (node (node (lf 8117414157133615939724) (lf 123159664394326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691307167) (lf 59930162520133) (lf 3408169))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (lf 100617059360903) (lf 6241787981) (lf 139104127590605)) (node (node (lf 82209907429036952849055752) (lf 10469269532) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 14698569875) (lf 1859795)) (node (node (lf 1237141) (lf 123157382692916) (lf 1237141) (lf 1237141)) (lf 16711688373) (lf 6510338139) (lf 141304224751841)) (node (node (lf 8191210140627843104918) (lf 15772450916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953559217) (lf 1892455) (lf 3506485))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (lf 1333122667527847944) (lf 1695823) (lf 132507192058031)) (node (node (lf 12013723795) (lf 10603487262) (lf 12013723795) (lf 12013723795)) (lf 106114751766673) (lf 122609976533143) (lf 16577650871)) (node (node (lf 102814874558611) (lf 15772074038) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311931) (lf 122610245099679) (lf 3252619)) (node (node (lf 106113677910173) (lf 138554572243056) (lf 106113677910173) (lf 106113677910173)) (lf 1859779) (lf 62129454243941) (lf 3440961))) (node (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (lf 4094042157) (lf 8781650092566125265038) (lf 132507192107241)) (node (node (lf 99516339626131) (lf 12080021539) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 14832853147) (lf 16980598971)) (node (node (lf 51129505521685) (lf 14362894422) (lf 51129505521685) (lf 51129505521685)) (lf 106115557187765) (lf 141302345490593) (lf 3244303)) (node (lf 1335331) (lf 15503909063) (lf 16712016103) (lf 3293521)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (lf 1026919682631049378) (lf 1695949) (lf 68727060930605)) (node (node (lf 113810124972175) (lf 105562780467216) (lf 113810124972175) (lf 113810124972175)) (lf 7449468943) (lf 132505178579089) (lf 2023669)) (node (node (lf 14429708439) (lf 1925283) (lf 14429708439) (lf 14429708439)) (lf 1396146124410372118) (lf 68725718491165) (lf 9445872513900345131228)) (node (node (lf 52229017165851) (lf 15772336214) (lf 52229017165851) (lf 52229017165851)) (lf 864796144299262110) (lf 13134568226422339960868) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3506535) (lf 13221798021) (lf 13221798021)) (lf 819750800901554310) (lf 7315628109) (lf 9298240007368015970476)) (node (node (lf 7674638247921714299016) (lf 105563585773596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4362477613) (lf 761925) (lf 16980582645)) (node (node (lf 10805747849) (lf 15772057652) (lf 10805747849) (lf 10805747849)) (lf 4094124083) (lf 6510338079) (lf 141304224555201)) (node (node (lf 18144022470673) (lf 15435915366) (lf 18144022470673) (lf 18144022470673)) (lf 12953460897) (lf 13208337187768711561254) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3359091) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 7449731143) (lf 1080995317913600174)) (node (node (lf 7748434236364146507923) (lf 105563719991326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864788446912544912) (lf 1108003719927611542) (lf 17249018101)) (node (node (lf 837756402579759250) (lf 12885450816) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977645) (lf 1008928926708908190) (lf 3326211)) (node (lf 15100813471) (lf 6778560517) (lf 7584161895) (lf 3547567))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 62128917192781) (lf 132507057856721)) (node (node (lf 99516339626117) (lf 12885426211) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 14698569883) (lf 68727732019261)) (node (node (lf 88521223397525) (lf 15302418532) (lf 88521223397525) (lf 88521223397525)) (lf 139100906021021) (lf 1153045214564942032) (lf 3227927)) (node (lf 811043) (lf 118211393151111) (lf 16712081641) (lf 3539285))))) (node (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (lf 1351717) (lf 13356277897) (lf 876643)) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (lf 12684992677) (lf 15101206735) (lf 9445818464107210014896)) (node (node (lf 47832446984211) (lf 1597603) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136125460) (lf 68725987057755) (lf 14020088513050138345532)) (node (node (lf 103914386186381) (lf 1925315) (lf 103914386186381) (lf 103914386186381)) (lf 103915996946589) (lf 1153045214430625952) (lf 3440925))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (lf 6912598055) (lf 1794255) (lf 110016824868412175078228012)) (node (node (lf 927837190414786694) (lf 125353990062096) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 8855446076609906966672) (lf 2056439)) (node (node (lf 118208171532435) (lf 16912449571) (lf 118208171532435) (lf 118208171532435)) (lf 9076653868811560468630) (lf 139103322218701) (lf 9445872510601273245884)) (node (node (lf 10551960966121102950414) (lf 126458870415456) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 175926223011888) (lf 130307497435301) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (lf 7046832167) (lf 14832738501) (lf 62129856897071)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 7583834161) (lf 1761367) (lf 16443547829)) (node (node (lf 1269787) (lf 12214362166) (lf 1269787) (lf 1269787)) (lf 12819325083) (lf 6375989279) (lf 1157563659344281792)) (node (node (lf 53330676293663) (lf 16107044971) (lf 53330676293663) (lf 53330676293663)) (lf 565315) (lf 9076870068535266394310) (lf 3391803))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 14027448463) (lf 62129722499121)) (node (node (lf 29139004465157) (lf 125354929586206) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 8120967255) (lf 1024123)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 6510321697) (lf 3514795)) (node (lf 15100813469) (lf 1026932878448541828) (lf 8121098345) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (lf 6778429477) (lf 127557309087940) (lf 1925347)) (node (node (lf 17043571204103) (lf 3539327) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 123709085573265) (lf 9445818463007429755056)) (node (node (lf 47832446984199) (lf 15033720928) (lf 47832446984199) (lf 47832446984199)) (lf 12685058213) (lf 6510321741) (lf 141304224719085)) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7084401006900703232156) (lf 15504023779) (lf 3293473))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 1053962173398220994) (lf 139104396091597)) (node (node (lf 26940249612297) (lf 136349106503696) (lf 26940249612297) (lf 26940249612297)) (lf 12819226767) (lf 679955) (lf 2056419)) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (lf 16711688375) (lf 1135030266232520908) (lf 25636487262)) (node (node (lf 122606218076303) (lf 136354475212896) (lf 122606218076303) (lf 122606218076303)) (lf 1441187618913386528) (lf 9003056068993060733092) (lf 3391797))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (lf 1333091880531165192) (lf 14832738445) (lf 7449927727)) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (lf 106114751783057) (lf 52232641372183) (lf 16712130743)) (node (node (lf 87421711769747) (lf 125356540198966) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 123710025162959) (lf 3187075)) (node (node (lf 10625756950164884652048) (lf 16912449643) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1614019) (lf 9076870068535266164902) (lf 3350935))) (node (node (node (lf 9731907719) (lf 3539321) (lf 9731907719) (lf 9731907719)) (lf 1925307) (lf 16040845519) (lf 13577312605488510795824)) (node (node (lf 10182836931262867980292) (lf 131951999451166) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3959873587) (lf 6376104027) (lf 1007675)) (node (node (lf 51129237069845) (lf 136352327729216) (lf 51129237069845) (lf 51129237069845)) (lf 68723570745373) (lf 123710025212065) (lf 3178761)) (node (lf 15101075617) (lf 12027736546106338197510) (lf 15638257893) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (lf 125906229502117) (lf 127557309071496) (lf 62129722662989)) (node (node (lf 87420906365063) (lf 10939924496) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 14027432081) (lf 811059)) (node (node (lf 14429642899) (lf 15436374118) (lf 14429642899) (lf 14429642899)) (lf 1499191) (lf 8389369933) (lf 141304224653501)) (node (node (lf 8117414155484147122316) (lf 125358687682646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015911309471) (lf 13134568226422340206660) (lf 3424553))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 7315529805) (lf 139104127590573)) (node (node (lf 88520417992841) (lf 10940022812) (lf 88520417992841) (lf 88520417992841)) (lf 4362477615) (lf 981902380672499858) (lf 1859763)) (node (node (lf 10805764233) (lf 125356405981236) (lf 10805764233) (lf 10805764233)) (lf 2039989) (lf 6510338135) (lf 141304224751809)) (node (node (lf 8191210140627843072142) (lf 131956697071716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12953559201) (lf 61029808365639) (lf 3522869))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (lf 1333122667527831560) (lf 5436465223) (lf 132507191861423)) (node (node (lf 14161207443) (lf 10940039198) (lf 14161207443) (lf 14161207443)) (lf 132504104607917) (lf 1108007568553951430) (lf 2039929)) (node (node (lf 120407060603027) (lf 131953610063926) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 122609976598687) (lf 3260675)) (node (node (lf 123705863954589) (lf 138555109113976) (lf 123705863954589) (lf 123705863954589)) (lf 1613893) (lf 66527500755045) (lf 3473729))) (node (node (node (lf 9731907717) (lf 3391869) (lf 9731907717) (lf 9731907717)) (lf 7315267629) (lf 1712209) (lf 141303419363565)) (node (node (lf 10537312389) (lf 12080930868) (lf 10537312389) (lf 10537312389)) (lf 12148170899) (lf 14967070931) (lf 16846119099)) (node (node (lf 51131384602653) (lf 15033172035) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472891) (lf 141302345474257) (lf 3457297)) (node (lf 303139) (lf 14430036103) (lf 136905372803301) (lf 3375445)))) (node (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (lf 1026915284114751620) (lf 1679555) (lf 68726792429645)) (node (node (lf 96217938911367) (lf 9664225296) (lf 96217938911367) (lf 96217938911367)) (lf 11142328842871013425166) (lf 16175079633) (lf 2056437)) (node (node (lf 12282159239) (lf 16107044899) (lf 12282159239) (lf 12282159239)) (lf 170427993604118) (lf 105181121531399715726917660) (lf 9445872513900345131196)) (node (node (lf 52229017165847) (lf 131955757547606) (lf 52229017165847) (lf 52229017165847)) (lf 860289795624386718) (lf 130307766132963) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3539303) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035923583015338118) (lf 100344827939109294114897932) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850316) (lf 10469531676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702993) (lf 761877) (lf 16712114405)) (node (node (lf 1319061) (lf 131953475846196) (lf 1319061) (lf 1319061)) (lf 8254890043) (lf 6376087639) (lf 141303956250849)) (node (node (lf 35736342749213) (lf 15772467302) (lf 35736342749213) (lf 35736342749213)) (lf 17248559281) (lf 13208364209916567142438) (lf 3473719))) (node (node (node (lf 11208417415) (lf 3391859) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 7449862223) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 10603749406) (lf 1220629) (lf 1220629)) (lf 1080969475564880044) (lf 1108007568553853078) (lf 16712114409)) (node (node (lf 981871590655615122) (lf 13087801408) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977629) (lf 1008928926440472734) (lf 3350935)) (node (lf 123705863954577) (lf 15369609413) (lf 8121032807) (lf 3211591))) (node (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 53331750395921) (lf 141303419347153)) (node (node (lf 810733704834072708) (lf 12886237248) (lf 810733704834072708) (lf 810733704834072708)) (lf 6863008549520194945170) (lf 16846119067) (lf 68726792364093)) (node (node (lf 103914654638235) (lf 15435874371) (lf 103914654638235) (lf 103914654638235)) (lf 106115557138605) (lf 1013431976714698912) (lf 3277079)) (node (lf 1351843) (lf 127007486173319) (lf 1117024664621465828) (lf 3359063))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557138469) (lf 15638077639) (lf 1007723)) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (lf 11611185293) (lf 16174948559) (lf 8892402629997261095088)) (node (node (lf 30238650327047) (lf 14362001443) (lf 30238650327047) (lf 30238650327047)) (lf 1387137825643986964) (lf 8389369947) (lf 14020088513050138345532)) (node (node (lf 121508719730843) (lf 16107044931) (lf 121508719730843) (lf 121508719730843)) (lf 139100905971885) (lf 1859683) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (lf 3691307015) (lf 1925327) (lf 139104396091621)) (node (node (lf 927837191354310790) (lf 126453501706256) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 1728595) (lf 2023651)) (node (node (lf 118209782145171) (lf 16912769148) (lf 118209782145171) (lf 118209782145171)) (lf 1499317) (lf 123709890863261) (lf 210014909087838)) (node (node (lf 88521357615255) (lf 15033262176) (lf 88521357615255) (lf 88521357615255)) (lf 175926223011872) (lf 9003074085041039229124) (lf 3457327))) (node (node (node (lf 1543626759) (lf 3342701) (lf 1543626759) (lf 1543626759)) (lf 7046750217) (lf 15906480325) (lf 7584211023)) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (lf 7583703057) (lf 6376054855) (lf 1135043461982748852)) (node (node (lf 17044376608787) (lf 13087719478) (lf 17044376608787) (lf 17044376608787)) (lf 12550824091) (lf 105784551419033653416149022) (lf 1157563658807279808)) (node (node (lf 35736342732817) (lf 16108052592) (lf 35736342732817) (lf 35736342732817)) (lf 581699) (lf 9076870068535266394278) (lf 3522875))) (node (node (node (lf 1140924423) (lf 3424633) (lf 1140924423) (lf 1140924423)) (lf 1532079) (lf 14966972615) (lf 13577312605488510992464)) (node (node (lf 1946329093) (lf 126454441230366) (lf 1946329093) (lf 1946329093)) (lf 3691421747) (lf 991329) (lf 8389615707)) (node (node (lf 18143888236565) (lf 12885778496) (lf 18143888236565) (lf 18143888236565)) (lf 33538661785629) (lf 12986944728738600452128) (lf 3547567)) (node (lf 123705863938193) (lf 1630279) (lf 13282196226605860044900) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (lf 6778298373) (lf 114362498449544) (lf 2056427)) (node (node (lf 25840603766799) (lf 85771570872336) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 132505178595473) (lf 1007715)) (node (node (lf 10256777031044682629126) (lf 15301640227) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12685058197) (lf 8389402717) (lf 141304224719069)) (node (node (lf 8117288054694580748428) (lf 16912449603) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9298023808194401697964) (lf 8634112179769926238370) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (lf 56628540137479) (lf 1679437) (lf 139104396091565)) (node (node (lf 44532435656713) (lf 138548129792016) (lf 44532435656713) (lf 44532435656713)) (lf 16040583343) (lf 14698602707) (lf 2056403)) (node (node (lf 118209782145159) (lf 13087703092) (lf 118209782145159) (lf 118209782145159)) (lf 2039991) (lf 1135028616763637916) (lf 210014909087838)) (node (node (lf 7010483411371519295630) (lf 138553498501216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12953575601) (lf 9003074083391570215076) (lf 3424565))) (node (node (node (lf 79187223900077411688054791) (lf 3375473) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1333122667527847972) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (lf 132504104607919) (lf 12617996332616565440534) (lf 16577781975)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026805) (lf 123710025162911) (lf 3195139)) (node (node (lf 10805829789) (lf 16913358972) (lf 10805829789) (lf 10805829789)) (lf 1630403) (lf 9076870067985174806694) (lf 3375425))) (node (node (node (lf 9731907719) (lf 3187075) (lf 9731907719) (lf 9731907719)) (lf 1053944579064430754) (lf 14966972559) (lf 13577312605488242360368)) (node (node (lf 10537312403) (lf 136350046027806) (lf 10537312403) (lf 10537312403)) (lf 3691405331) (lf 14967087323) (lf 8255135803)) (node (node (lf 51131384569883) (lf 138551351017536) (lf 51131384569883) (lf 51131384569883)) (lf 95507501207548606221221916) (lf 141302345490641) (lf 3211529)) (node (lf 123708011454609) (lf 14430101703) (lf 136905372803303) (lf 3391821)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 745551) (lf 62129722662957)) (node (node (lf 113809185431687) (lf 98965710602256) (lf 113809185431687) (lf 113809185431687)) (lf 7449485359) (lf 132506252353741) (lf 679987)) (node (node (lf 10671546503) (lf 1925155) (lf 10671546503) (lf 10671546503)) (lf 170427993702438) (lf 6241755165) (lf 141304224522429)) (node (node (lf 8117414157133615890572) (lf 126458199326806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015642808479) (lf 13134568226422340206628) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (lf 127005338427527) (lf 6241755205) (lf 130307497500845)) (node (node (lf 6493974569610265067656) (lf 98966515908636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719377) (lf 761939) (lf 1728691)) (node (node (lf 1319063) (lf 126455917625396) (lf 1319063) (lf 1319063)) (lf 2040001) (lf 53332690001951) (lf 141304224686305)) (node (node (lf 8191210140077751713934) (lf 136354743648356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 17248559293) (lf 13208364209916567371846) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 6376005711) (lf 131407143362735)) (node (node (lf 12013756563) (lf 98966650126366) (lf 12013756563) (lf 12013756563)) (lf 132503030833297) (lf 999917328870719638) (lf 25233924200)) (node (node (lf 102815008776339) (lf 136351656640566) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 1008928926708973774) (lf 3293443)) (node (lf 10805829777) (lf 6778626117) (lf 7047274597) (lf 3506497))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 62128917192783) (lf 132507192107217)) (node (node (lf 12147990677) (lf 12214255651) (lf 12147990677) (lf 12147990677)) (lf 12550856883) (lf 16846151899) (lf 1135045110511911098)) (node (node (lf 51131384569877) (lf 15033983072) (lf 51131384569877) (lf 51131384569877)) (lf 103916399665309) (lf 123709890896033) (lf 3178773)) (node (lf 319523) (lf 15503777927) (lf 16175145189) (lf 3391829)))) (node (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (lf 1026919682161262724) (lf 1794253) (lf 68726792429613)) (node (node (lf 113810124955783) (lf 13087408144) (lf 113810124955783) (lf 113810124955783)) (lf 11879702695) (lf 15101206673) (lf 2007267)) (node (node (lf 14429642887) (lf 16107462768) (lf 14429642887) (lf 14429642887)) (lf 1396146124410372118) (lf 139103322218715) (lf 9445872513900345000124)) (node (node (lf 52229017165839) (lf 136353804124246) (lf 52229017165839) (lf 52229017165839)) (lf 1581121) (lf 130307497681093) (lf 3244331))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (lf 3288653861) (lf 14027432133) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 13087506460) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703085) (lf 565269) (lf 16712114357)) (node (node (lf 1220745) (lf 136351522422836) (lf 1220745) (lf 1220745)) (lf 11585104750433446281242) (lf 6376087583) (lf 141303956250817)) (node (node (lf 53328528793629) (lf 131956831289446) (lf 53328528793629) (lf 53328528793629)) (lf 17248559265) (lf 13208364209366475784230) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3539315) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 14027448519) (lf 1974385)) (node (node (lf 29139004465171) (lf 13087522846) (lf 29139004465171) (lf 29139004465171)) (lf 1080961229026328720) (lf 9076798001593970114710) (lf 17249018089)) (node (node (lf 981886983952629915) (lf 117660629778496) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311925) (lf 1004422578034032798) (lf 3416479)) (node (lf 123708011454623) (lf 13758931077) (lf 66528037642341) (lf 3293511))) (node (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 62127843418129) (lf 141303419314353)) (node (node (lf 1237015) (lf 548899) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 9224371956933029675162) (lf 1711436586065690716)) (node (node (lf 121506840682651) (lf 15436636262) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472885) (lf 1153045214564941984) (lf 3293463)) (node (lf 1368227) (lf 127008023044231) (lf 1925227) (lf 3408215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264a4ebc1bd074d 0x1caa4ecc4e709c6 0xa1c0c649db8dca 0x1a4439549dd850a) (w 0x1c403b801a93bf 0x20a643b882893c3 0x112404349e390a2 0x1c9434e872093cb)) (q (w 0x1c9644187fc8e43 0x279e2dd86950635 0x276a4f4c8830f6d 0x21dc43a49eb8a76) (w 0x16ac34f85b093db 0x96c11183168b57 0x1c3a887530f3e 0x1aac35a85c68b63))) (q (q (w 0x27c6320872893df 0x5ee0bd80cb02b5 0x63c0cb834302c5 0x1cac349831893e7) (w 0x1d9444387bf13eb 0x1d9640088050ec2 0x27de2a8854b0859 0x42c4fcc2e70631)) (q (w 0x27f6441888093f7 0x1c0c39589ff90e6 0x280e37285431403 0x28160a680f30319) (w 0x281e08881170035 0x135e26b86a909b9 0x28262a684dd87de 0x1cba505c9ed10a1)))) (q (q (q (w 0x22043964a0d8d1e 0x189c49a4a0f8ed2 0x2752508c93d1282 0x2582509c6bf0d86) (w 0x25ba50ac7350e66 0x285e50a89af0e82 0x9ba50cc6a50e35 0x218a50dc3910726)) (q (w 0x1f3a50ec8811106 0x16da50fc3a3141e 0x21a43c24a0d941a 0x21dc3e847858f5e) (w 0x288e43887e49443 0x28960f681d911c5 0x2052513c49d0af5 0x1a62514c8811106))) (q (q (w 0x1b8242dc76910b6 0x22043954a2b8d76 0x1eba516c7cf0ed2 0x27a43d54a2f90d2) (w 0x1fda519c3171463 0x189c2d34a3590ee 0x28e63b487aa946f 0x206251dc3f30b95)) (q (w 0x28843d648199036 0x28fe40c8566947b 0xea2520c3f309b5 0x1b943934a438fa2) (w 0x291e5198306948b 0x1ca2524c54f09b1 0xfd426b4a4b8dca 0x293e44187ce949b))))) (q (q (q (q (w 0xeaa528c5d51345 0x294e44087690f9e 0xc5c52ac9e90f9d 0x73c0d74a578756) (w 0x1f4c517830894b3 0x1de40874a5b8746 0x29760e781b08ef3 0x161252fc7b7062d)) (q (w 0xb9c1834a61893a 0x2996349872694c7 0x20cc533c883109d 0x1afc35d894094d3) (w 0x29b6349872894d7 0x1dfa537c6270e41 0x20443f547598eb2 0x1dfe12d84190f46))) (q (q (w 0x29c636186bb127d 0x1e92539c3f50035 0x291a3d2c25b0eba 0x1a8426d4a4785ce) (w 0x1eb443b886494eb 0x29e634a859894ef 0x29ee1c486c30e3d 0x28a62b38a2913b5)) (q (w 0x1cb23bdc8610ef5 0x10fc2094a7d8c82 0x21dc3d64a7f8822 0x248c4c6801a9503) (w 0x2a0e350871e931b 0x14ac542c62d0e41 0x1fe440d87b2950f 0x2a2e52788809513)))) (q (q (q (w 0x1fe2546ca530e59 0x7b449547f99036 0xf3c5394a8f9266 0x264c0f6895e94e7) (w 0x7940f189609523 0x2a562b9871e9527 0x2a5e0f281cf11c5 0x219a54cc6110e41)) (q (w 0x2a763e98a9b90d2 0x2a861d58a9f8dae 0x135a551c5491499 0x220c4194aa58a9e) (w 0x1caa554c827154f 0x189c3414aab8dd6 0x2abe39b849d155b 0x13fa558c6930e55))) (q (q (w 0x14942bd4ab38de2 0x1e8e3d1825a956b 0x220255bc0ef0285 0x13cc2bf4a6794ce) (w 0x2aee53387289573 0x215436b876310d5 0x2af6234865c8ec7 0x119c27784450859)) (q (w 0x13fa55fc5830b0a 0x1cb2560c4b302aa 0x1a4c1834ac38c7e 0x22043d68ac58e56) (w 0x1f3c3e887690ebe 0xc643af87b8958f 0x298c564c2e70f5a 0x235446f801a9597)))))) (q (q (q (q (q (w 0x46c08f811511ab 0x25cc50388e091bf 0xbf246fc8df1212 0x7fc199823b04ce) (w 0x2b3652a83a6940f 0x21e2517ca2f10f1 0x28bc3814acf90d2 0x296a569c30915a3)) (q (w 0xe9a56ac20d058a 0x1eb43af8ad78fa2 0xb9c56dc30515b3 0x2b7e289870295bb) (w 0x1cc4570c9a10dca 0x257c39a8ae095c7 0x21e4571899d15aa 0x83418487af0ec2))) (q (q (w 0x26540e4835d15c3 0xdc07a85ad1182 0x24c419b895f0072 0xc12571c0dd066a) (w 0xd744eb8ae5947a 0x3bc0d788c111c2 0x4f4571801b0196 0xcdc4af80dd0266)) (q (w 0xcd4498894905ce 0xcbc11d82a70552 0xb0c4504ae383fe 0x2243e880bb075a) (w 0xf743af84050806 0xc144ca87ad0b5a 0x7241ae80e915c2 0xfcc2e185c11182)))) (q (q (q (w 0x2b8603c81428177 0x72c0e288a111be 0x75c4f24ae78372 0x2b040ca81910aba) (w 0x268438986f10e2a 0x1844216870902aa 0x26542d685a907ba 0x1eb443a8303041a)) (q (w 0x12f41d387d10ebe 0x266c2b083cf15ba 0x2ba60058ae705ce 0x1cc44ce82c514ad) (w 0x2ba41af89a114af 0x2c10c80bb15ce 0x2524173895f0442 0x97414f8ae30552))) (q (q (w 0xfc419b832f0476 0x1b8419a893103fe 0x17042e183f30d92 0x265205dc3cf00c2) (w 0x81410686110b52 0x1eb443a83030e12 0xd7c1d387d10ebe 0xb9c52b89a10a1e)) (q (w 0x230403e80b694af 0x6e40e581c91142 0x2ec4f0801b14ae 0x257c49882a9053e) (w 0xcdc19a89490476 0x1b241e786e1065e 0x1704030822103fe 0x1c0a05dc3f30b86))))) (q (q (q (q (w 0x1ebc3b086e510f2 0xb9c1af83030b83 0xcdc4a4895f041a 0x265435f8931065e) (w 0x1aec4d0850f0d7a 0x1d8637287028b87 0x1ebe15981b90759 0x2ee1f985c30175)) (q (w 0x1bda2e1c6e50e01 0x13de134826709ee 0x27aa4f0c9e910e5 0x1c0a52bc7691102) (w 0x1f3c43983a70aca 0x1b9418b87b71106 0x278418b456586be 0x24a23dbc6e50e06))) (q (q (w 0x28024f0c32f066a 0x1da452f4ae38dca 0x297e3e783a68ed3 0x21d2573cacd062d) (w 0x21a43e94ae99442 0x138405d4aeb8f2a 0x119c27c85568177 0x201a2abc1b5035e)) (q (w 0x2bb63e084cf0ece 0x212237ac6f50d71 0x193c577c4191446 0x2006434880095e3) (w 0x1eea579c1c50755 0xc5c3ddc88710d2 0x21843a84af58e56 0x2be6003879f15ef)))) (q (q (q (w 0x169c2d682890c75 0x2bf61c3826e95f7 0x2bf23cac8690f29 0x2bdc3f34afd86f2) (w 0xc0a57bc419000e 0x148c27f4aff85ce 0x18cc2d34b0182a2 0x2c1634a83169607)) (q (w 0x9ba583c2e7062d 0x16621bdc37b0716 0xd141cc4b09841a 0x1d6a585c1b50362) (w 0xbd406d475b8eba 0x201640d88048ebb 0x1caa586c0750829 0x8341274b0f8dc6))) (q (q (w 0x1bfa589c5e11623 0x1bc435c4b158dca 0x1b9429d8af4962f 0x2c6e43987029633) (w 0x2c764a6861312a9 0xa0e34582830d05 0x8ea58fc6830c7a 0x2ba43804b21853e)) (q (w 0x2c9630d87009647 0x1a593c6610e01 0x169a3a8c7530ea2 0x110c31e47538d7a) (w 0x6ca594c6850d16 0x3fc18e4b2b829e 0x2cbe21c86fe965b 0x1f023ccc7670f31))))))) (q (q (q (q (q (q (w 0x2cc618b87c18ece 0x96a599c7670f69 0x1e7c12d4af995f2 0x2cd634785948f3f) (w 0x9ba3f3c7e70831 0xddc137437386e6 0x2ba43844377870a 0x215642b8854966f)) (q (w 0x281a59cc6b10625 0x86a503c6b9065a 0x2c4a59dc30d050a 0x1d9c42c4b3d858a) (w 0xbf23b3c7d90ce2 0x18d42d44b3f81ae 0x1d343a580069683 0x1d360a681b28e97))) (q (q (w 0x1af4535820d1371 0x1e5e42b87969687 0x2d163af88750ec1 0x2d261d38b478fa2) (w 0x1fda590c1ff1641 0x144445c47f79442 0x1ff652787fc9443 0x16a2527c2e70635)) (q (w 0x2b345834b4b8d7a 0x2d3629884d8959b 0x1c0a5a7c14d0321 0x2d4e1828b518d26) (w 0x1d7e3af87ad10ea 0x36a3d6c2d70179 0x1b943824875829a 0x21f43d98b528e0b)))) (q (q (q (w 0x2d5603980b890fb 0x1e425abc35d1199 0x3a45724b599106 0x2b6656c830295cb) (w 0x1ae25adc6130dfd 0x1ae25aec349068e 0x288c40744f789ee 0x1f45aa480f8832)) (q (w 0x2d7e1a1838e9447 0xeb25b0c2a90149 0xdf41b94b638586 0x1c9c533866886e7) (w 0x2d9632482b906fb 0xc725b3ca310609 0x15f25b4c3ab14aa 0x117c2be4b6b8a9e))) (q (q (w 0x2dbe441882696db 0xc1c5b8c6950b2d 0x21a43da882b16e7 0x1ed643f88790fb6) (w 0x166c34a84c1060d 0x1eac41386ff0b2e 0x184c2f0820d10e6 0x2aee55d866896eb)) (q (w 0x2fa5bbc6b50b5d 0x19043934b798132 0x2dbe5b7888096f7 0x17f2533ca670cdd) (w 0x2df62078411093a 0x172a5bfc869110d 0x2e0636485eb0b1a 0x13525c1cacf1055))))) (q (q (q (q (w 0x152426a4b858a9a 0x12c426d4b87895e 0x1bfa5c4c6d3024e 0x2e362ca8b8b8d1e) (w 0xdce1bf89cf06e5 0x65a5c7c4690cb5 0x19343bf4b91850e 0x14643b04b938c96)) (q (w 0x2e5e53485b6972b 0x214a5ccc58d0b8d 0x214e41b866910d2 0x20dc43488870e51) (w 0x1b9411485bd1737 0x214c2dc4b9d8c82 0x1624320861310a7 0x2e862a189da973f))) (q (q (w 0x1ef43978693063d 0x20e44348857110e 0x278c334431f906e 0x2e8e32085b693c7) (w 0x16da5d2c6410cd1 0x152c0b04ba78d1e 0x12442c24ba9835e 0xc7c2dc4bab8a4a)) (q (w 0x20ae434882a863f 0x8243838b830b2d 0x17ec49e4bad8c3e 0x220651c8880975f) (w 0x160a51ccb7f106d 0x27dc46b4b7f8a62 0x20e24fbc92f1276 0x153c2c1483990ae)))) (q (q (q (w 0x122c2a685829763 0x2ed629385849767 0x2ede2a485210afd 0x2be2419cb591065) (w 0x5240a3808d011e 0x2360dd81a1034a 0x23c2047c6130e01 0x130a0ddc9a10a86)) (q (w 0x1a3c3954a899512 0x20b642b882c96b3 0xd2a433cacf10cd 0xf54207434b829e) (w 0x2ee61ea8598959f 0x273a5ddc6270e39 0x15c2e54bbd8e3a 0x2f0629881b4977f))) (q (q (w 0x2f0e37f8a0b0ce1 0x16125e2c6cf0b9d 0x1d6c0034bc78886 0x2f2611489c08eb7) (w 0x2f0a5e5c54909ad 0x138c4cd4bcd8dca 0x17942f189b4979f 0x2f4e04c81b497a3)) (q (w 0x1c0a5eac095017d 0x11d42c14bd78a32 0x287e3208a1e97b3 0x104a5edc5890b71) (w 0x240984bdd87ee 0x20142674bdf8016 0xb0c455488b9116 0x14645014be1858a)))))) (q (q (q (q (q (w 0x1f625f2c36517c7 0xcc0cb47d98fb6 0x2fa62c485ba97cf 0x274a5f5c09b08e5) (w 0x229a5f6c8af058e 0x104a5f7c9bf058e 0x1ae25f8c49d0be2 0x28e439640cf819e)) (q (w 0x20de434883697e7 0x9ba434c5310afd 0x17121bac38106ea 0x18fc2e74bf58b1a) (w 0x2ce03d80b297ef 0x1e2a5fcc2c712d5 0xfdc5f8478b8fb6 0x25641b288b897f7))) (q (q (w 0x270c1b288c697fb 0x294e5298ba097ff 0x3006478810b12b1 0x300e38d86ad0b5d) (w 0x3016473810b129d 0x301e01982870439 0x2d824f2c03513c9 0x7f4603405980b2)) (q (w 0xbf610082fc96c3 0x197237bc60f0ded 0x182c32c465d8c16 0x10061e784008cb3) (w 0x12d22c7c3d30b1d 0xf341f244b587a2 0x8ee0ff823a87cb 0x196a11ec1ff0479)))) (q (q (q (w 0x182431c465b8c16 0x18ee304863a8c73 0x87231ec6090c79 0x7f410c421d83fa) (w 0x87e0fe821e8433 0x2af210dc1fd0435 0x7f459d4abd8c16 0x2d0e35d8b429677)) (q (w 0x2e3a59fc347167d 0x18043124b8f8c16 0x188e30086228c4b 0x8c2310c6010c41) (w 0xf1c1f5423183ee 0xfb61e383ec87d7 0x162a327c6030c9d 0x1b045a0458b8c0a))) (q (q (w 0x288e0f08a229683 0x300a603c10b0639 0xf3455f4c038d82 0x2e7e2e98b9e957f) (w 0x2e725c9c6031725 0x7d42d84b9d8bb6 0x1d5e3ab80068b63 0x1a3a7c74f000d)) (q (w 0x1dac02740078eaa 0x1d563cd825a809f 0x96a3b5c79d04b5 0x1e9c14e425b8f42) (w 0x1e6e3e1833e853b 0xcfa3cec7c5067d 0x1f8c20c433f8f8e 0x1e9e3f284188f43))))) (q (q (q (q (w 0x10623e1c7e90831 0x1fb420c47c58fd6 0x10f63f7843c8833 0x162a3e3c8210b15) (w 0x207c2c547e3904a 0x162e411858a8fcb 0x1a623f4c85d0d31 0x220c3c3469990be)) (q (w 0x1e6e441879a8f0f 0x10f23cec8770f39 0x21dc3f4443d90ee 0x1dd642b87748fd3) (w 0x1e2214ec8570539 0x1f6c02747899036 0xcfe3ed833e809f 0x1e823aac86f0ea9))) (q (q (w 0x21c43a747a190de 0x1dae438876a8e9f 0x1f923d3c8710f4d 0x21843c747db90e2) (w 0x1f1e43087c68f1f 0x1a3f2c84b107d 0x212c12d40079096 0x1f0e42587c284b7)) (q (w 0x1e323b8c8110ee1 0x20443ef478d9022 0x1fae40887f28fbf 0x1d5a3f6c8111015) (w 0x20443e247579022 0x1e0e3e687828f8b 0x6a3e6c9850035 0xf4400d44238846)))) (q (q (q (w 0xf361e6801a87a3 0x6a3f7c9010035 0xf3c00d43c38786 0xf4e1e9801a879f) (w 0x6a20ec41d0035 0x25ec00d44298852 0x202e4ae801a8fe7 0x6a408c9910035)) (q (w 0x25cc00d481b9312 0x20864a3801a903f 0x6a411c97f0035 0x24bc00d482592ee) (w 0x212e44f801a907f 0x10b200dc8bf0035 0x241421640198032 0x3e007842c90af))) (q (q (w 0x215a00ac0150859 0x246c3e6442d9236 0x163e101858e8f9b 0x1fba42bc201167d) (w 0x240c1e147ef83e6 0xf4e10183d28787 0x162a3f1c1fb0fc5 0x7ec3ed458b83f6)) (q (w 0x1f1e0fd87c68fb7 0x202a3f9c9110fe5 0x249c408480b91fa 0x206e48f881a9023) (w 0x208240fc909103d 0x2454411482191f2 0x209648688249047 0x212a41fc8f5107d)))))))) (q (q (q (q (q (q (q (w 0x22d400d484b912a 0x21761068b728037 0xe8a42fca9f0759 0x166a430c9fb14aa) (w 0x29e4181486f841a 0x1c45fd4871841a 0xd741af88d090ef 0xbac1748af89107)) (q (w 0x225618483050416 0x21c6540882910e1 0x3c00a80191319 0xf8420a489f9396) (w 0x1f4245fc5f7093a 0x44c4c648fd8ebe 0x2dc41814901823a 0x21fc43c8b331056))) (q (q (w 0x8342f086130e02 0x24be0858318920b 0x2e8444687c10631 0x1c7a4a3c10b05ce) (w 0xc124aec639051a 0x25ce17386d714ee 0x217a4bbca9d074d 0x25dc36b497b86ba)) (q (w 0x9d421c877e92ef 0x25fe2cb85990c02 0x261649e8641126d 0x275a4c4c2c91541) (w 0x177c49a4991953e 0x177c4df4a77927a 0xd9445b4a798baa 0x257438d4b3f86be)))) (q (q (q (w 0x2dc6245857a92bb 0x27ea430c35d10c1 0x165a5b3c2e716ce 0xc0c34787b1105a) (w 0x184c10685e1120a 0x1ca2482c9050d26 0xb9418c4b738c7e 0xa8415680b697f7)) (q (w 0x27b45c585969813 0x12ac57b4b8b9052 0x1e6412a4af7895a 0x8941158af89817) (w 0x3036110824e95f3 0xb3616982cd04dd 0x162432082290b71 0x303e2998aaa85a7))) (q (q (w 0x11de23b847b0831 0xc4c31c86b10e45 0x65c5b0807f0102 0x304e35784da9823) (w 0xeb260ac22917b5 0x180c3344c17858a 0x7d41274c198c02 0x12bc5804c1b83ee)) (q (w 0x36a580c6f10aa6 0xbd460ec4b1024a 0x1892079c0f3029a 0x26da60fc7c5108a) (w 0x1c7a610c5e50bc2 0x96c3e54c238de6 0x14c4395437186e2 0x309626c86e30f97))))) (q (q (q (q (w 0x1cb2613c2290b75 0x154c44f4c298a76 0x16245d14c2b8aaa 0xf9c1f989c1185b) (w 0x5400c880a985f 0x1a4c18b4c31801e 0x30d6113831a9867 0x30de03e80750181)) (q (w 0x231a5eac06f17a9 0x4ac5264c3987e6 0x1e2e3c581a09877 0x1f044fac9fd13e9) (w 0x20562b3881d102a 0x25e44c786130b29 0x273240ec3c50796 0x30f630086070e02))) (q (q (w 0xdba61fc6e5011d 0xcf43aa836f8f92 0xcf638486ff0c0e 0x135a3e4c6070dfd) (w 0x1ba43814c418aaa 0x30dc5ea898c9887 0x31163098b1497ab 0x311e092812b1319)) (q (w 0x188a624c2970e51 0x1e8630087a11086 0x312e14a8c331891 0xb2e16587550f51) (w 0x1ea636783f309a9 0x165a626c2750c45 0x1a542dd4c4f8c0a 0x1f2630087c898a3)))) (q (q (q (w 0x314e0fb81f504a1 0x310a139c2730e11 0x10c45c6470986a6 0x12c2dd44318c3a) (w 0xa5c14a8bda971b 0x3156416886a9887 0x31325c6c0491719 0x16242ca4c57886a)) (q (w 0xc4c358871e98b3 0x181c301872698b7 0x317e376872a98bb 0x171262dc6c318b5) (w 0x18046274c6187e6 0x318e01d83cc989f 0x942632c2350649 0x543f94c67804a))) (q (q (w 0x9ca634c00f0032 0x249c1b9427384ea 0x7f4631437386fe 0x318e07f84d686ff) (w 0x135a635c12d0649 0x31be07f8c6d8a62 0x31b2618c9691861 0x31ce07f8c7187ce)) (q (w 0x21aa63ac6ed0e51 0x641e74c779072 0x1f14422862098f3 0x31f6426864e98f7) (w 0x207a63fc353074d 0x266c00c800f002a 0x2f560e88bd49903 0x2bae1d58aeb04a5)))))) (q (q (q (q (q (w 0x136a641c7c10639 0x321636983f5025e 0xe9a643c7d9074d 0x22343954c89945a) (w 0x14ac291889e9917 0x323e3798722991b 0x311e6238c2b09ad 0x27d25e4c5f11791)) (q (w 0xeac3e789f593d2 0x324e41982529923 0x16ea64ac6f1113d 0x16242eb8c1508b6) (w 0xfcc2094c978452 0x3fc1f384d69933 0x32662f88c989937 0x32762438493113d))) (q (q (w 0xdfa64fc6f30e39 0x1f0441e4ca1802a 0x2c8e59183a69947 0x14ce29c85330f89) (w 0x30c23b4c7690f21 0x16ea652c5530aaa 0x175c2c482291926 0xb54167826e9927)) (q (w 0x137c35985ca994f 0x32a6287895889bf 0x31e61f783f518f1 0x271c00c80151035) (w 0x1f3c4f483189957 0x32be1ef8414995b 0x2ba41d64cb1892a 0x32d61f984d69967)))) (q (q (q (w 0x104a179c2f30625 0x12242094cb780de 0x29fc1f284109973 0x80458b842c9977) (w 0x104a58bc3d3079e 0x8ea65ec4a100ea 0x32fe2e585c50556 0x104a658c0751961)) (q (w 0x1292660c06f0942 0x104a661c41314fe 0x163a661ccc308c2 0xbc206458f8c1a) (w 0xf942064cc58826 0x2fe61618bf8998f 0x2da2664c53b1519 0xb146484ccb8452))) (q (q (w 0xf7c24a840e9923 0x328c18e407580ea 0x8fc3344ca38b76 0x333642a859717b6) (w 0x333e1fa812f09ad 0x103a668c4b107a1 0x11d42b34cd387ca 0x2fee3e08bfa99ab)) (q (w 0x2f266bc081032d 0x196a66cc2d10132 0x1341f54cdb88c6 0x33761168316809b) (w 0x115622c84550b6d 0x58a66fc35f0e01 0xa40444ce181a2 0x159a671c0bd017e))))) (q (q (q (q (w 0x12142c14ce588fa 0x292674c55119cf 0x33ae0d981b1055a 0x2212676c4250a96) (w 0x1b941be4cef8fd2 0x22c05f437d8c82 0x11340c580888117 0x2e405f82810062)) (q (w 0x33c623384008317 0x2aee30986e51575 0x1c6a54ac56d1529 0x12d435c4cf38e6e) (w 0x33de313871a99eb 0x20be41787f90985 0x292267cc34302c1 0x1545df4cfb8236))) (q (q (w 0x33f631485aa977f 0x13625fbcbf70e59 0xdac5714cff8242 0x12043384d018a26) (w 0x341603883d09a07 0x341e31582150b51 0x2ee2e280bb0b8d 0x1d4a684c58d0b51)) (q (w 0x2e02685c5eb0b1a 0x163405d4d0d8472 0x1a32687c6c90bd6 0x5bc0d04d11893a) (w 0x14641b58a0082df 0x174c2cb4a018dca 0x9cc1d64d138b12 0x12742c1427386c6)))) (q (q (q (w 0x7dc0fc83169a2b 0x1cec372898e9a2f 0x27a44314d198afe 0x1af42c686b89a37) (w 0x347e29d81a09a3b 0xc64690c7bf0f12 0x348e4a280ff038a 0x514691811b11b9)) (q (w 0x13e427d86cb09b2 0x2412691c94505ce 0x1b943f44d2586be 0x1ccc18c898f0f72) (w 0x4dc69189750afe 0xf2c1e484d901fe 0x1b2c27984f909f6 0x15fa691c94505ce))) (q (q (w 0xcdc4ad4d278e82 0x15fa691cd231a53 0xcd44964d2b8e66 0x2d22691cd231a5b) (w 0x7b46934d2f86ca 0x14640de8d2e9a4f 0x14ec3c5888c9a5f 0x54446e4d3193d6)) (q (w 0x1d942674d33917a 0x25c269bc5431a6b 0x34ee6918d3989c2 0x22f444e82c310c1) (w 0x76c0f281eb11ba 0x15fc4ad892d0372 0x34ec4ba8337066a 0x348c4b884f309f2))))))) (q (q (q (q (q (q (w 0x2c9c3944861928a 0x22144398b27874a 0xd7c3f4885b0fa2 0x1b941e583c905ce) (w 0x261c4c78d2d1a77 0x1cf43998d3d92b6 0x13844ba4d3f9a4e 0x13e44308d3f1a83)) (q (w 0x2514691897109e6 0x348e69f857e90c3 0x42c5d085431115 0x15fa445c3c9078e) (w 0x350e3998d3f83b6 0x25f2695cd2b12e9 0x218c36b85d90f52 0xcc449682e710b6))) (q (q (w 0xf2c1e484e312e2 0x15fc68c8743130e 0x13ec273897503da 0x21844c584f309f2) (w 0x2ddc1894d19928a 0x35160e483a696ef 0x31542ca4d4786ba 0x13e439b8a2698ab)) (q (w 0x315436b4d4989e6 0x31561e583c50bbe 0x352e03e80f5032d 0xeaa6a6c49f0af9) (w 0x25d46a48987058a 0x353e3ec898f09ce 0x25f427187a912e1 0x353c43647a98bb2)))) (q (q (q (w 0x35244c387a90dae 0x13e42738975131e 0x71c69947a989f6 0x13e46a64d338382) (w 0x6e4699889d09e6 0x1ea627389750f52 0x262a699c0ff0631 0x34644ad88610f52)) (q (w 0x35263098c548f53 0x6e4372885b14bd 0xb9c1e583c90afa 0x17644c44a5f86be) (w 0xd9428c8b489a9f 0x35460dc81e5117a 0x15fc2be849d0e89 0x13cc27c8d511aa7))) (q (q (w 0x34643d486f912b6 0xd943b047a990c2 0x355627389749a33 0x1ea6430898b0f52) (w 0x1662430c3f10b89 0x85c4bc8d578bc6 0x5841a38313040a 0x35661e583c50786)) (q (w 0x30404d849b001d 0x2274039807d016e 0x260c16282c3130e 0x201a6adc1cf0566) (w 0x216c58d478b8f16 0xf2c1e482e706be 0x2c6e23a857c900f 0x27ca5b6c54d16d9))))) (q (q (q (q (w 0x5740078d5d8106 0x5726afc9830786 0x3a6b0c1e503b6 0x153c504857d0922) (w 0x12142be4d638236 0x357a6b3c54d1acb 0xf0c6b1815d01ea 0x31826afcd671306)) (q (w 0x25f42c68d698d9e 0x178c2ee863f12f2 0x7045508a8d0ba2 0x14c42a782c311ba) (w 0x124403c857d113a 0x32c06880190286 0x357e4c18d671abe 0x18b44bc8c55130d))) (q (q (w 0x2a5439086c10c22 0x353c4be4a958ae6 0x136439b86cf130e 0x12444c78a950af6) (w 0xd2450480191aa2 0x227406c80d10686 0x7ac0ed8d6102be 0x260c6af81b903ca)) (q (w 0xf241e38d369a9f 0x1e2c2674d378216 0x1e2e2a183c9078e 0x353c6afc4e312e1) (w 0x353e6aa895b0f52 0x35ae00c800f0785 0x260c2208d6d8916 0x33e667c8d589adf)))) (q (q (q (w 0xd74544ca890609 0xf141e482e701d2 0x1a8467d8d5e9ab3 0x178c36b4d718d36) (w 0x85c414897910ca 0x24b46b8831319f2 0x5841a383431ab2 0xd1e1e188bd02ba)) (q (w 0x17444b883ef1989 0x219467cc6d709c6 0x19344be4d719052 0xfbc03b875517e2) (w 0x3b41b189710eee 0x1c24381872909c6 0x28d44f689fd0986 0x201c67c886510c6))) (q (q (w 0x149c4c7800f0dca 0xf0c1a381650a52 0x260447f83c91306 0x14041e280050006) (w 0x346445e40039ade 0x642928527131e 0x27b427189711412 0x2272002c5011306)) (q (w 0xd9403c8b49038e 0x11144c788bd082a 0x282400c85250a4e 0x1b5c27185d112e2) (w 0xc068800510ca 0x353c28089831ade 0x1ea44a2895b1aaa 0x3b62f286d68007)))))) (q (q (q (q (q (w 0x344076800510c9 0xd1e1f0840e800b 0x352424283ef12f2 0x14a4293898f001e) (w 0x1dc0a1811b02ba 0x35844c184e312e2 0x1600283c30eef 0x2d1636b8b4510c9)) (q (w 0x256c6aa80051a9d 0xe00189870f52 0x22f407c8d591259 0xc06581830786) (w 0x25144ad8d4f0a02 0x160c23281b48007 0x1cec00785510266 0xc141b5898f0a4a))) (q (q (w 0xd14599892d05ce 0x58445e87fb01f2 0x60c26183c302ba 0xf244c180dd0196) (w 0x160f68501078a 0xb7c67cc48d0b05 0x25e4360871d0c4e 0x3c1e08551041a)) (q (w 0xdac4c785250e76 0x1fec5998a63060a 0x260c17380e90986 0x7b428083c50792) (w 0x353e198892c9a33 0xd0c1a483451a32 0x5740b0826104ce 0x1ddc4c34d19917a)))) (q (q (q (w 0x153424285830e86 0x3c0f684e312e2 0x260c1e18d190a4e 0x28244b84005800a) (w 0x260c00c877789c6 0x3a41824d1981a2 0x263c45e836b1adf 0x2ccc68c85250a4e)) (q (w 0x22f268cc2e70ff6 0x1ddc07480190a4e 0xf244c18d190986 0x353c0688501078a) (w 0x1ea40018d55000a 0x1b3c26d4005928a 0xf141068d569a33 0x163465f4d4f8796))) (q (q (w 0x25f44bc86cf07e6 0x355e2e885dd0bc6 0x353c41488650dad 0x8626bac9791ae7) (w 0xe0c3904d778512 0x35ee0f68d549af3 0x29026bec14d1179 0xf1c6134a418d9e)) (q (w 0x1dc1e84d7f8796 0x263c36086b90962 0x25f42c686cf0dca 0x138c4b88d571afe) (w 0x25e43718d330286 0x215c1738d4f0fd2 0xf244818331125a 0x20a443687c10796))))) (q (q (q (q (w 0x25146bd8863154e 0x5726a7c00310ca 0x3d44ba89711ac6 0x32c1e184e709c6) (w 0x1ea44c18d7b1a9e 0x1b5a001c0050006 0x35b2001c0031aae 0xc6af4005892e)) (q (w 0x353e1f984108007 0x23726b1ccc5198d 0x3fc69a4d6d9afa 0xe9a69ac3c9078e) (w 0x3a41ae84c30fee 0x1fde69683c50792 0x22f42888d7b8392 0x347c46e4d7d92b6))) (q (q (w 0x1e243e783ab1ab6 0x347e18c87bf13d2 0x5f438f8731130d 0x1f5c40c85670902) (w 0xb0c29d83490756 0x5fc44e88dd02c6 0x3fc0a181e1039e 0x51407a80771a3e)) (q (w 0x34d20bfc2e70d76 0x50c08d89710a6a 0x237444e80f500e6 0x5fc0dc81c50396) (w 0x35f44ad8335125a 0xf2c1e28b0882ff 0xf24371885a9a3f 0xa40a14d358796)))) (q (q (q (w 0x17326c0c0f5032e 0x8842e88d8387e6 0x27a442a8b070ce2 0x1f3c3ea897d0c22) (w 0xeac31f86410e46 0x12041648cc90692 0x73c44e88dd02c6 0x1ea43658d8103c2)) (q (w 0x1cc44c383c30d76 0x36164a280031316 0x46c18c8d2111b9 0x13844b88d8501fe) (w 0x34864a282e7028a 0x72c0cb807d1139 0x356c1d54d858372 0x1bcc69a81630f9e))) (q (q (w 0x1ea46c28d210e3e 0x262c07a82e70d76 0x34861e189450006 0x46c6adc0770285) (w 0x50a6c2cd3901ea 0x36140b14d8781fe 0x24b4690834302fa 0x35f40bf8501066a)) (q (w 0xc4c5895b0786 0x3a0bfc9450f52 0x34862c285510886 0x350c2a88bab001d) (w 0x58c0b081d50a52 0x350e39989830686 0x58c0ea8d210afd 0x14a4390871f0de6))))))))) (q (q (q (q (q (q (q (q (w 0x350c39986bb1306 0x22740e387f69a43 0x14042a88583091a 0x1c7c292800f03b6) (w 0x22f40b0815d0692 0x25d43998d431a42 0x1aec3d4898302fe 0x256c1e180031316)) (q (w 0x5fe001898b066e 0x136a690cb331061 0x646a1c4d908ce 0x1b2c06880d91306) (w 0x18cc520858e9afb 0x1aec06b86b90e46 0x35e06880d90d96 0x14ac4ba8d7b1179))) (q (q (w 0x35f406b85010a4a 0x1ccc6a040d792b6 0x35f635d8d7b8e3e 0x35f66be85251a81) (w 0x35b26c2c1d715c1 0x33e26b6c1c50392 0x71c46e889d0aa2 0x5e26c4c1b9037a)) (q (w 0xd7407483050f0a 0x362419a892d05ce 0x25d43998529117a 0x35ec0a2850109c2) (w 0x25c46be80190d76 0x260c19b895b01ae 0x216c3d5830481af 0xb9c1ae80e902f3)))) (q (q (q (w 0x34b43c2c3cb0792 0x35f669b88dc9af7 0x36266bd88bd029a 0x25e43958b6f0b29) (w 0x149439086110c66 0x14c42a685d10032 0x36244b884d90dc2 0xf2c1e289830e66)) (q (w 0x2dbe06880d90d76 0x136426d84670ab5 0x34de46e8d3712e2 0x34dc0a68d7b1179) (w 0x34a406880d916de 0x27ea5b7c6a50dc6 0x2dbc06b4d378f82 0x2dbe36486e081af))) (q (q (w 0x14042614d7b8be6 0x1ecc38d87f91b13 0x25d418286e30e66 0xf2427080e90f0a) (w 0xb9c1a686bb078a 0x2a223c2c335125a 0x2a261e283c901d2 0xcd41c6828d0f09)) (q (w 0x256c1a1814d117a 0x14c429b8d2a8f0b 0x24bc3df8805099e 0x5f40c3892d05ce) (w 0x23740af810b0712 0xd0c1e483c70f0a 0x1b84399855a830f 0x5340be81430816))))) (q (q (q (q (w 0x136c23380cb0d76 0x34406c86cb09b2 0x35b428887f68a6f 0x22f40af8a4912ea) (w 0x1e1606880d90d96 0x256c0c389710a6e 0x5fc06b8343066e 0xc4c587a9128a)) (q (w 0x5fe372880681af 0x24b20c3c87f0ec1 0x221419a87e905ce 0x46c29bc8dd13d6) (w 0x1fde37283cb0792 0xe9a524c5d11989 0x1fdc4a24d2b995a 0x262c4ba80d7131e))) (q (q (w 0xb9c69647f78006 0xf2c1e485369b17 0x155426e45378dca 0x262c4a287f70a6e) (w 0x35c4c789750006 0x362c42d44dd92e2 0x263c1e583c90dca 0x35b469445378fea)) (q (w 0x5340ab87848fef 0x1dc19b83c312b6 0x14dc26180dd0286 0x143c1e283c90352) (w 0x55e4b8811b131e 0x256c0d4cb3f1691 0x6e40ec81cf066a 0x14dc26180dd0286)))) (q (q (q (w 0x263c28783c50792 0xf4403b89710236 0x46c0ab84d90962 0x55e4b886cb1206) (w 0x2c1a29bc2c30755 0xcd449687858452 0xfcc2f98a7e9adb 0x263c52b87f49b17)) (q (w 0x70c6984a5791ba 0x34c607f8cb1113a 0x34c42fc83350435 0x1dc04183df007a) (w 0xf0c0ae8261001e 0x5144c180d119c2 0x1acc65f4d3191ba 0x29041f985f31b1b))) (q (q (w 0x1f3c4f48d6d12fa 0x256c496835f074e 0x50c0dc8337066a 0x2b326c7c6cb128a) (w 0xcdc4ad8acd86be 0x25f419a8229125a 0xf0c06c87f71482 0x3746988d8f00ee)) (q (w 0x13740ab8a570986 0x25141e283c912e2 0x143c001898b0f52 0x138406b898f12ea) (w 0x260c002415792ea 0x261c2808a5f000b 0xcd44968d3b100e 0x33bc4ed44dd8dca)))))) (q (q (q (q (q (w 0xf2429887f78dca 0x137452bc2e70796 0x16da26ec335125a 0xf1c32089f11472) (w 0x13740ab4a5f8796 0xc4c580d7131e 0x262c69489450f52 0x17bc37040038006)) (q (w 0x17ac5b740d78d92 0x13760dc8bd882af 0x1ea626a805f09b1 0x4ac5ecc3fb09ad) (w 0x20f43e08d6c99df 0x25f4698c5d11afe 0x297a6b6c9450be6 0x47c5264a5f8bb6))) (q (q (w 0xcd452b892c9b1f 0x364e3c487be9b23 0x16526c8cd911b1d 0x2fcc2db46fb8df6) (w 0x365639889870c82 0x36526cbc5db130d 0x1cc46cb83cb078e 0x36444c786bb0dc2)) (q (w 0xc4a28d8f0a62 0x196a6c8cd6d0d96 0x172c2e2823708da 0x118425780149b2b) (w 0x104c53f84db09ae 0x365e02a805d0d96 0x3666365873d0dc1 0x1acc6cdc11f09b5)))) (q (q (q (w 0x36526cec3ff0d96 0x136c26b86a11b32 0x1b2c1ff85cb00ba 0x365e6cb85ca9b3f) (w 0x36444be83ff1b3a 0x1b2c00189831ada 0x364602e84da9adb 0x6826cec1e50afd)) (q (w 0x18dc10c4da18382 0x1d0469e46378b5a 0x25d469ec7330e7a 0x2efc65d4da389c2) (w 0xfdc370869f0d7a 0x369636480090be6 0x25c400189451b46 0x125c00a4da39ada))) (q (q (w 0x15fc2c284f908c2 0x13e4230855e9b4f 0x1e2a6d4c57f0b0a 0x25d40a28da90372) (w 0x1e2e4b888dd0216 0x14a46d4c88b131d 0x443c584f302ba 0x1e2e4b888dd12ea)) (q (w 0x23743c587331b51 0x297a3c5c97512e2 0x1cf44c789870dca 0x2cc441e4da98e66) (w 0x297c2df86931b57 0x8a41e583c70c82 0x104c55f84148b7f 0x260c24e807103b6))))) (q (q (q (q (w 0x16fc4c34a5f8006 0x25d46d4878b14be 0xc6b68da312fa 0x368c4be8d31128a) (w 0x8a457a478b928a 0x1e2c6b68d3894bf 0x34c617383048f17 0x50a69cc35d0609)) (q (w 0xfd453f43bf877e 0x25f42ea89789adb 0x2a0e3578a829b47 0x36a63c584e71315) (w 0x10426d6c53113b5 0x1b0467b4daf87ee 0x36c6271898a99ef 0x153c0ae4db38f16))) (q (q (w 0x31544bc415d89f2 0x31dc2db4db58c66 0x364c18c4db78dae 0x1cdc6d34d938342) (w 0x2f1e5e387209b4f 0x136a6dac6111b69 0x1c8c34d86a107ea 0x369c4c3811f1b6a)) (q (w 0x5429483430692 0x15340ae8d6102c6 0x444c184f90a9e 0x1cec0f6857e8693) (w 0x47c1a48a4c9b4f 0x262c0018db312e2 0xd266d489750f16 0x2a8a526c2e70fd1)))) (q (q (q (w 0x76c6a94db3823e 0x263c1cf888b11ba 0x36cc4b884f309f2 0x354e2a78c3a9117) (w 0x295c0ae80f71259 0x47c1fa814309ae 0x35846af80710022 0x104c24e898682bb)) (q (w 0x263a52bc5d10bca 0x222c008898b02ba 0x1e2c6d489750692 0x15f20aec9450006) (w 0x13e455c488b892e 0x29fc5e580149573 0x174408f83f51412 0x219427186d712e2))) (q (q (w 0x24b417386e50fd2 0xf2c1e489830662 0x263c0ae895b00e2 0xc6d489750692) (w 0xe4a2878b1316 0x103a0aec4910af9 0x256a1a4c49107ba 0x1a0a3c5c1ed1aa2)) (q (w 0x189c57e8d11054a 0x1e2c4c7873714de 0x1e2e4c18903093a 0x122c002c0150009) (w 0x1c6c2c286f1092e 0x35864c187370c4e 0x355a6d4c5491abd 0x36ce206841500ae))))))) (q (q (q (q (q (q (w 0xf8400c80150785 0x25c46b38db307ba 0x221c54d86d709c6 0x15f42988da913b6) (w 0x1e2c6b0898f093a 0x104a3c5c6c51306 0x35861e1807107ea 0x1b5a3c5c5f70f15)) (q (w 0x36d65538da990c6 0x2a826dcc97d1afe 0x7ac4ad889d0586 0x276a6ddc1b903da) (w 0x263c4318dbd93fa 0x161429887370dae 0x36a6dfcdbb0afa 0x45407882f50962))) (q (q (w 0x178c24e8dbe9b83 0x523c5c78b12f2 0x35aa551ca091546 0x189c64f4d6b802a) (w 0x122c4c18004993f 0x42c26740058882 0x2ecc2a8897111ba 0x36fe29883c9078e)) (q (w 0x160a6b5c9831ad5 0x36fe0028d6b1b7e 0x1a0a6e1c4ef1a29 0x35fc308897d0be2) (w 0x11b441488390b2a 0x36fc6b587ff1006 0x160c2f183cb078a 0x36ea002cdc3000a)))) (q (q (q (w 0x2fc23ffc9790bc6 0x35ac3bb83f10272 0xd944be88bd0a42 0x27b455387031afe) (w 0x263c43288630dca 0x1ffc00287370dae 0x164bc85e30a02 0x22f43ffc3651689)) (q (w 0x142928527131e 0x25142f1833112b6 0x164bc878b0a02 0x15343c5c11f17b1) (w 0x22fe03b88be9007 0x138c4b88dc11ac2 0xc002849d0bee 0x2f66248840e800b))) (q (q (w 0x47c1fa83491545 0x260c6af834980e2 0x36ee147863a9ac3 0x36e62e885ed1b71) (w 0x357a6dfcdbb0b56 0x370e242840f07de 0x13fa6e2cdb91289 0x36fc3568dc78a3e)) (q (w 0x3e410b803d0b5a 0x370425785490786 0x370c6b586c50006 0x37144a280051ac2) (w 0x36e420a4dbf9abe 0x36e64a28dbf0922 0x36fe1e18dc11abd 0x35840018db907c2))))) (q (q (q (q (w 0x36fe03b8dbe9b73 0x35860018d611b72 0x2aca6dcc5510af9 0x29042fe4dc38a92) (w 0xfd4038811f1976 0x358401c80050daa 0x371407883c29b8b 0x2f645514dc58072)) (q (w 0xf0c038811f07ea 0x2a8e4c180f901e2 0xc3c3914bd99b8a 0xf943578447088a) (w 0x138c4b88aa317b2 0xc3e6b080f90d86 0x263c40e8519105d 0x37407b88bd061e))) (q (q (w 0x25e42ef83c50792 0xc3e00289871ac2 0x88c17681bd06e1 0xc7418c83a50756) (w 0x357a47fc98111fe 0xb1447f88dd0236 0x50c19880ff12b6 0x262444e48ff85fe)) (q (w 0x6e40f681eb12b6 0x1c46df49818bbe 0x185c3ec87c111fe 0xc36b8c5510da) (w 0x26044a28d490bbe 0x35844bc8005130e 0x1b045dd4005861e 0x15242a68d6a861f)))) (q (q (q (w 0x22f46ac895a91ff 0x263a4c0c1e503da 0x1d0c39b895b02fe 0x2a8e1b58a8882ff) (w 0x1494293898f117a 0xf8440e4bbb8a02 0x1dc4c385d1081e 0xf0c0bf8d71198a)) (q (w 0xfbc08f81150b06 0x14846b587770a9a 0x25c44c78aa3117a 0x2eec280898109c6) (w 0x1cec2c1417f85ce 0x35ac6ac854d12b6 0x5fc294851f117a 0x138c4b889811776))) (q (q (w 0x35aa0bfc50105ce 0x2f6628f881d890a 0x14846b54c558882 0x140455188bd090a) (w 0x5fc62a898f0882 0x2bb44fd417f85ce 0xf243fb4aed8216 0x1ee418c47f78796)) (q (w 0x1b8c26c87e901fe 0xf2425784ff0d4a 0x5fc17380030796 0x25c44a28005125a) (w 0x17444b94c5589c6 0x256c45e841306ba 0x7b40f28135097a 0x12141f78d671302)))))) (q (q (q (q (q (w 0x5fc62a8d6b0eee 0x25c44a28005125a 0x138c4b888ff09c6 0x1dde03b840e826b) (w 0x45426983c307be 0x20a468f4c55823e 0x25ca6a4c5d110ca 0x260454a84bd069a)) (q (w 0x263c36b88631a6a 0x2a5617385310fee 0xce269ac6cf1b05 0x1b5454a85850e76) (w 0xb9c29887f7131e 0x24b40bf81350922 0x368a3fbc945000a 0x36cc20983dd07e6))) (q (q (w 0x138c4b887f70ba2 0x35fa3fbc1350922 0x2904431897d154e 0xf0c6ab84b10dae) (w 0x31543fb807100ee 0x12442718971128a 0xd7456d47f7826a 0x79425e895b117a)) (q (w 0x15f40dc898103da 0x5fc09a84910fee 0x2514002892d05ce 0x24b41738bba800b) (w 0xb9c5514135866a 0x263c45e8335125a 0x1fde0ed855e82ff 0x263c4c38d3b12b5)))) (q (q (q (w 0x2606399873d0e82 0xd741618ae50745 0x7944ad889d117a 0x16140dc81ed03d6) (w 0xcd449682e71302 0xd8c5924135826a 0x262c09a89449303 0x2e8c4be4135800a)) (q (w 0x2a8e2e98c2c952b 0x152c572caed11b9 0x2bb629883c9078e 0x2bb46b5855115c9) (w 0x25c429883c9078e 0x2a22572cd2d11fe 0x7944ad88bd06ba 0x1404002898b066e))) (q (q (w 0xcd44a2892d05ce 0x4d4572857b0b06 0x4d64a280051316 0x2512544c28d0c75) (w 0x144c581351a7a 0x1404290817e826b 0x25146a88d2282ff 0x144c58d2712b6)) (q (w 0x144c5894502fe 0x5fe09a881d0df2 0xa3433d85f90c71 0x2074378871f0e36) (w 0x1aec09a86e117b2 0x262c0bf898f0e66 0x13fc40e4005800a 0x1a943548bd90006))))) (q (q (q (q (w 0x4d40bf898f000a 0x35ac2a58d7c8007 0xc47f846112e2 0x4d42488135128a) (w 0x16162866e8007 0xc0a09ac0031a81 0x12c4520417f86be 0x1b2c6cb8cbe8cf7)) (q (w 0x163440ec5f307e6 0x347c4fa882695cb 0x13542f080ff0a62 0x2b9435989791482) (w 0x16fc4be83f3103a 0x25c436589451306 0x201a2dfcd2d026a 0x263c403c6e50a1e))) (q (q (w 0x1b8439f873112b6 0x261c0018975128a 0x201c4ba4aed8b7e 0x2bb435d898f0006) (w 0x251419a892d0d96 0x34a42df89870bf6 0x16fc09a89708b7f 0x126c04080c0826b)) (q (w 0x201e1c48a6e8b7f 0x103a4a2c3f10825 0x47c26b807108c2 0x2c96038842295db) (w 0x35525d1c0710285 0xe09a898b0006 0x35ac5c48b250821 0xc4c1890318f2)))) (q (q (q (w 0x4fc66a8414826b 0x6fc2618a35102e 0x37407788bd0a22 0x25d446e82f901b6) (w 0x13e447f85530786 0x12bc26c8c850a62 0x1b4c1e283c9026a 0x262209ac0030242)) (q (w 0x1764195895b0396 0x261c44e897512fa 0x124c24a849107e6 0xcbc4c584150822) (w 0x2a8209ac1350006 0x33ec46e81bf8382 0x256c16184e712ea 0x29044be85dd0656))) (q (q (w 0x1c444e83c30962 0x262c090813500f2 0x4d600186d3065e 0x23fc1e2c4af09b1) (w 0x1b4c24888179ad6 0x117c6aa889d8006 0x4d403b84150822 0xc197898b0242)) (q (w 0x16b46bb85a6826b 0x36c245ec6a10d66 0x4d44b88003065e 0x237624e8414826b) (w 0x17dc2f68a95130d 0xf1c36b8863154e 0xcbc4c585d10796 0x184433848ff8006)))))))) (q (q (q (q (q (q (q (w 0x23fc09a495b8e46 0x23fe39b8a6e826b 0x35ca54ac6d30649 0xcbc496898b0bc6) (w 0x4d44bc8003064e 0x2c961ae8976826b 0x357a5ddcc0b1061 0xc09a84051712)) (q (w 0xf0e09a802f0786 0x205e00186d3102d 0x282440b83dd1ae9 0x357c09a80030242) (w 0x4d60018327125a 0x295c4be83f31abd 0x4d61e181350bba 0x104c4bc8d490dad))) (q (q (w 0xfd41a4889d14ae 0xc08e89831412 0xc9c4968d5f00e2 0x4d66aa81350006) (w 0x262a1e1c41f0ab5 0x4d60018135065e 0x8c240bc5310af9 0xa1c10c489d8f1e)) (q (w 0x12cc0aa80da92f3 0x331422383e494af 0xffc6684bd9881a 0x302e36784d709b2) (w 0x105423480570801 0x13b420c4c2d881a 0xec10c4c558876 0x16a43a9828519a3)))) (q (q (q (w 0x29bc38d86ad19ab 0x2faa68fc7310c4e 0x1ce43904beb8912 0xdec6474d238706) (w 0x3ac3ad4c8f84de 0x12bc6e14d2981c6 0xd140b04d2d8a3e 0x121424880149a77)) (q (w 0x35061a0826e9a7b 0x32ae4e3800f1955 0x336066830b05f9 0x1c04012875b18a9) (w 0xc2e1818703060a 0x2b7a6a4cd3b0361 0x1c0a56fc6e506d6 0x48426b4d5186d2))) (q (q (w 0x974133838e9aab 0x7d40fc817e9aaf 0x136425387e882ff 0x14c429a89070d96) (w 0x23dc18b87b915ea 0x7ec0fc81f7065e 0x6e40a14d598dca 0x1f3c12683ab00ca)) (q (w 0xc5c3de89e90f2e 0x7dc19788f7058a 0x3746afc1f503f2 0x35644928731123a) (w 0x24726acc33711f6 0x3564485873d1abe 0x356606e833711f6 0x27a46afc7cf0749))))) (q (q (q (q (w 0x35ae19a88f29ac3 0x242c399892502fe 0xc6c3dc8a8109c2 0x46408d88f7120e) (w 0xcdc47d81f903ee 0x7146484d7181fe 0x1cc4485891d0a76 0x2a040bf89250e66)) (q (w 0xcbc47b831d0f72 0x3fc6b888d303ee 0x35646b5833711f6 0x356609084da91a7) (w 0x1b5a6b5c3651321 0x16e26b8c79710d6 0x248263bc6d718ee 0x12743434d7389c6))) (q (q (w 0x2e6611a8b989aeb 0x2fa6bbc4e71215 0x306a6bec4a303d6 0x360e2f28d7f858a) (w 0x36a26cbc6cf197d 0x36c668b8da393d2 0x1cdc48e87691b05 0x1da26d9c1f903ee)) (q (w 0x1fba6dfc1f903ee 0x13bc00780150032 0x160c2c2846f089a 0x7ac2518d7d0182) (w 0x19415982c31126 0x360c6298c1b123a 0x224e6d989171b7e 0x8543298c9f04dd)))) (q (q (q (w 0x189c2d48683061a 0x244c487849d0b1a 0x17942ee85e3123a 0x23ec6d988930ba2) (w 0x7cc19a83311242 0x1b0c19388f7122e 0x224e10a8b4083e7 0xcd449081f31aed)) (q (w 0x360e1a6872283e7 0x16e2630c58d18c1 0x1eec3944bf397e6 0x36fe2988b7a9b67) (w 0x7ec0fc84a90fd1 0x14d43934dc38dca 0xcd46b945358dca 0x14c43728af49b8b))) (q (q (w 0x7cc49281f903ee 0x24820f9c32711ee 0xc9c47b83351b62 0x244c19a89210bba) (w 0x135408f8d8c9b63 0x36c43678d8d89ae 0x17440f98dc5120e 0x345c4f488630dae)) (q (w 0xc9c47b83351242 0x37144838db107e6 0x36c6236801483e7 0x37160f9817f11e5) (w 0x23ea6e4c31b11ed 0x370c3dc4dcb866e 0xcbc4904d179a2e 0x345e68b88f709c6)))))) (q (q (q (q (q (w 0x18e254cc34d1531 0x37362278dc3851e 0x1b8c3f487b9160d 0x23cc0fd81f903ee) (w 0x27a458341fb83e6 0x35fc6e8c7911b9f 0x7e446983069aff 0x234e0f988f303ea)) (q (w 0x22cc6e9c5290e3d 0xc1c18180e9069a 0x7cc47981f503f2 0x37546e787aa9bab) (w 0x1ccc19788f703f6 0x12a40fb84e11216 0x35cc35d81f311e6 0x16120fdcd17124a))) (q (q (w 0x1b445cc4d1788c2 0x35ce17b834a9733 0x1ebe68887af0b09 0x143c308890b093a) (w 0x21fc3b087010a02 0x5fc5408b330fa2 0x17ec0f988f306be 0x373e35d89250dca)) (q (w 0x1c0c43f8b331b89 0x373c39e890b0a1e 0x1aec492835f0dca 0x2c1a6e2c1f311e6) (w 0x17ec3704dcf8f82 0x37140fd89070d96 0xd7c28781869b8b 0x234c492890b1666)))) (q (q (q (w 0x23cc6e287310e7a 0x1fba485cdcb03e6 0x34345c4841107c2 0x19448983f315ca) (w 0x93448785d10bb6 0x7dc1628b3d1836 0x7cc47981f5122e 0x242c48e81fb120e)) (q (w 0x306e6e587b10f2e 0x35fc47b48d391a6 0x7cc47981f7065e 0x23de2e8890b123a) (w 0x372a0bfc17f1249 0x1aec0bf48f791ee 0xcdc47d88d30dc2 0x23cc3658c1b11ee))) (q (q (w 0x5fe0fd890703e6 0x234e36b8d1b160d 0x23de07f81211b91 0x23ee1f080770821) (w 0x36c233dc1150cf5 0x290426b8a7f095e 0x19ec3f7811f177e 0x16341f985c511f6)) (q (w 0x7ec48389170d9e 0x7e40fb88f68fdf 0x19720fbc1fb120e 0x7ee342868d08c6) (w 0x24842f187ef121d 0x19412847ef82fe 0x234e2ee88d291ef 0x23ee31684970d19))))) (q (q (q (q (w 0x160a483c525178d 0x2a1a485c1eb0946 0x176436b490f8706 0x54437b86b8922f) (w 0x2dea48ecb5d10ae 0x1f040fb49259472 0x5fc49086d710da 0x17743f7891283ef)) (q (w 0x1fbe0bf89210ba2 0x3a40a181e51165 0x314c183806501ba 0x7dc43687991666) (w 0x7d40fc87ef0dae 0x7cc479817f1242 0x5fe0bf89211aee 0x1f1a0f9c3cb0b15))) (q (q (w 0xf2c3f141f58796 0x7e61e587da83ef 0x315a2c5c44f1b75 0x1ce448746658cca) (w 0x1f6e2ea8be88f8f 0x2ea3f1c5d517b5 0x1b0464f40bb8d92 0x22ce3648d1c8fdf)) (q (w 0xb4a479c60118a9 0x180460f42d38bb6 0x244e0e28cc8921f 0xb8a490c6bd1a3d) (w 0x1572170c2e104ba 0x1732171c559084a 0x30522acc5c90d4e 0x17d4490455d8bae)))) (q (q (q (w 0x10c621984308b93 0x173620880391975 0x24862ee85e31361 0x2f1e281850d0831) (w 0x201a584c5891611 0x6465048078a52 0x30566e6819697d3 0x8a46e74c1b8e42)) (q (w 0x310c3b4824e983f 0x1d5a3b4c2290bae 0xc6c0138b8d018a 0x20a44f483070b32) (w 0xb9c3c987911502 0x8342c483150006 0x2e360bf82290bae 0x1d5c37384ad0d31))) (q (q (w 0x8c21c8661189a 0x20c42cc859712fe 0x9441278045183e 0x1e8c3aa8843171a) (w 0x16ec64b83150006 0x1da42c482290bae 0x1574301820d05ce 0x2bdc34c497f82fe)) (q (w 0x5fc21c87a10dd2 0x1bbc25586988f43 0x198413a897f0f42 0x307c41885990b2e) (w 0x180c64b83150006 0x944022824f0aba 0x162411485d70b76 0x84e10983068ddf))))))) (q (q (q (q (q (q (w 0x65c00581d502c5 0x1e865b0821d032a 0x2bde378852314f5 0x2112515c7311455) (w 0x127c2c247eb8fd6 0xc1c69085989887 0x2c1658285b8989b 0x1c82629c9b318d1)) (q (w 0x3f262ac62f070e 0x58262bc0110012 0x6de0da81b7039e 0x15fa2b2c2e70ac9) (w 0x14a43914c699a2e 0x3286414885c993f 0x2e2c42e84c110dd 0x21b44328b331052))) (q (q (w 0x8342f1861301da 0xb9c65683a49717 0xab41458d409993 0x6cc52e818f0322) (w 0xc5c024810e855b 0x15c26b4d0d8632 0x287436b4d1780a6 0x1cb268ec9db143b)) (q (w 0x185c3bf4a6794ce 0x5fc2cc85970872 0x1b3c1f98b868873 0x240378cd2970f) (w 0xfb63f083ec9a3f 0x5fc29e85410efd 0x21fc3ec83a49a83 0x35fe4c082c11aef)))) (q (q (q (w 0x36c624c848d001d 0x36ee4ae86350e35 0x232515c6cb1455 0x5fc5c9408d82fe) (w 0x22560bf88949727 0x1d2a57cc17f15f1 0x5fc003474b82fe 0x1d3e0bf874e800f)) (q (w 0x1d423adc17f0eb5 0x5fc3ab475182fe 0x1e8e0bf87a28eaf 0x1e7a3d2c17f0f49) (w 0x5fc3aa479f82fe 0x1dae0bf876a8eab 0xcf212dc17f04b5 0x5fc3bf433d82fe))) (q (q (w 0xb2e0bf82ca8eff 0xc2a1b8c17f06e1 0x5fc694430b82fe 0x191c32589be82ff) (w 0x3bc07a898c9a53 0x2ac40e28ada9b8b 0x11c0d14dc98a76 0x5fc0a580478342)) (q (w 0x31862f68c608347 0xf3c63c84f901b5 0xf8426c84db190a 0x16ac35a82030d66) (w 0x10bc2fb86270b52 0x27043208b9313a2 0x1b044e5863f18c2 0x16c26e5c1210da6))))) (q (q (q (q (w 0x255c4fa80c5020e 0x26dc270899f1b96 0x83410384e713aa 0x1cb43018ab1026a) (w 0x1cac3768c0f13b6 0x1f3c4f480dd0a76 0x2a041818025040a 0x2ac40e283a70fa2)) (q (w 0x1e8a6e5cdc90a76 0x31c0d04dcd8eae 0x179c12940c7818a 0x179e3268297041a) (w 0xa6c2f380410349 0x1e043f2825b0532 0x11e30180470296 0x1dbc14c806b0bcd))) (q (q (w 0x1d5c3a7879f1082 0x11f410380470ea2 0x1b54301853b08f6 0x10643c181a2808f) (w 0x3a42b38459008e 0x1bb40128603097a 0x31c3968c0f0e56 0x4d429d81c50f0e)) (q (w 0x1f4c3eb87951032 0x37240e283a70f9e 0x2ac40e28ad91b96 0x8344ca40478a76) (w 0x11c643888c818f 0x9f43434047838a 0x174c5f9414b8512 0x1db20d1c5890c82)))) (q (q (q (w 0x54412425b8e96 0xa6e4d48019001e 0x8b43268db3160d 0x1b4c09384d8845b) (w 0x83418344598962 0x16122f3c2e708fb 0xa340cb474b83da 0x345c0a1428d851e)) (q (w 0x115c333476d823e 0x218c4fe86470e4e 0xe32333c86b10aa 0x193a3b7c25d04ce) (w 0x3a45a94781852e 0x1e0e4f68a810a32 0x1f9622584430af9 0x221a420c35d1add))) (q (q (w 0x8a4394824f0f2a 0x2d4e37286410bb6 0x138c64085ed1ad1 0x10ac21384210c16) (w 0x12743414c878c1a 0x1c7268bc6090c16 0x3726304860f0d82 0x17126e5c4e70535)) (q (w 0x183430585c700c2 0x183c361871c9b9f 0x138c4e54dd58c12 0x376635d871c9baf) (w 0x1ae26edc6e513e1 0x2a6c36b42f185e2 0x377e3208aba9bbb 0x3766304860f1bb1)))))) (q (q (q (q (q (w 0x1ca44ed853f1725 0x16a41998cd09bc3 0x98c35e85f50ea6 0x372a6f1c60d0c12) (w 0x109c21085f71a2e 0x1d0c6e54d178856 0x10846f189cb1a2e 0x266a68bc42b084e)) (q (w 0x11d45bf4de39bae 0x1904372866f0e4e 0x215443189fd0bb6 0x272c4e380ed10d6) (w 0xecc6e489cf1b96 0x109c21082b30776 0xef44d98d170856 0x186c3bf43bb9396))) (q (q (w 0xeee19b83ba8c37 0x254c68bc2290639 0x94a6e4c0ff0242 0x8341844de58452) (w 0x8346b8824e9bcf 0xcc44a9893b0452 0xeec2eb82b30656 0x9ec1ab87a29bd3)) (q (w 0xc0c2cb8b8d0ed2 0x1e445408829154e 0x273c106824f0f26 0x376449d822905ce) (w 0xcb41d9833312a6 0x16242ff82b3077a 0x1e121d9c3bb0bae 0x272a1ddc79113d2)))) (q (q (q (w 0x93a1d9cde90766 0x7bc2c243bd8776 0xb7e2f882de83df 0x16a21f6c75b07d9) (w 0xdcc6ea4769840a 0x169a1b9c9cf04d2 0x98c5c6c5a919a2 0x272a668c60d0c12)) (q (w 0xfcc4cd84e3066e 0x378a6f4c3b3137a 0x8ea6f1c6c90d9e 0xb7c24f8d1f0656) (w 0x272c2738c871352 0x378c2e785c5066e 0x98c1d989bd1bd2 0x183421082690c16))) (q (q (w 0x35a42f882dc85bf 0x182c13184e31336 0xece16f860d04d2 0x272a643c1bd1541) (w 0x128c34143b38766 0x17bc05d89a90e7a 0x98c1d982db05ba 0x183430482690c16)) (q (w 0x16c58543b385be 0x3bc1e74de380be 0x37a60f0814301ea 0x1f044fe8ab1062d) (w 0x232a6f5c86d10c6 0x15ac38e4ded993e 0x276c1a689cf0e46 0xacc304860f074a))))) (q (q (q (q (w 0x37be29882df12d2 0x9ec22a8cdd0efd 0x1a4c34786eb086a 0x27c45d2866f18ea) (w 0x260c2ff85d90c82 0x27a41d989bd0566 0x24ea22ac9fd154e 0xc7266ec9cf06be)) (q (w 0x9ec2cb4df1899a 0xd6c3d24df384ee 0x28f41d24df5869e 0x377e2e98dde9bef) (w 0x8bc325817f11e5 0x1cac18287010ec2 0x2a044f68b070e52 0x1f3c3e889e913fa))) (q (q (w 0xd7c37282e7074a 0x1af419a8cd091e7 0x8a410683bc9bf3 0xcd449d43bd8bae) (w 0x26f46fc89b3077a 0x104a6fcc2b30766 0xbac57c4dfb80f2 0xcbc4a94dfd85d2)) (q (w 0xc5a6fccdf91bff 0x1f041148c5198a2 0x38064318aa710da 0x116c1f5875b0fc1) (w 0x10401082ef099a 0x3804127831d0e52 0x8a44ed8de5062e 0x21b43cc87c10dca)))) (q (w 0x177436b886313fa 0x2e2466083cc88b7 0xc92266c40d197a 0x116417c854f0736) (w 0x1b4c1368269024e 0x2a840dc80b88fc3 0xacc2138269014e 0x65ec2df12d2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,13577312605488242360385),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(35,436884902009806879),(38,1468220762757849127),(39,130868802688602808906743815),(44,113260906021007),(58,112713230590085),(69,7674638256168252801039),(70,47522051017481405818504279895360806916),(71,14020088513050473963580),(89,673463562728653939856134774792),(93,9187550532977523703905),(99,1026938368556441637),(102,102266796662933),(103,75566940623001154357469331),(107,1153058410181042407),(118,25233924209),(121,968373436358566035),(154,67),(165,8892402627796626940069),(171,1153058410180960485),(174,1013431976714674336),(183,708130115659367595909417508886),(188,36875853429412795251048468),(189,837758051981418645),(191,1842008535035191302),(195,237502900961340),(197,66800826099900788803485832),(209,508963389520461862),(212,6641530496802959663136),(219,549711270910478344306795102350),(221,1135024764445753439),(223,4464580475936307404817),(247,9445746396615688069265),(249,222108194734179),(250,218259904036963),(251,224307217989731),(252,216060880781411),(253,77380144848956866029813934),(265,11363649242107861958661),(268,98967590576260),(269,125356406571173),(270,125355869642884),(271,125356406513796),(278,549495783079452719),(280,10847144912193109417990),(285,100067236438150),(286,126455515504774),(301,1193490186344906756),(313,114859759342597481028755488),(321,9445818464106941382829),(326,8744747577974843482260),(333,1008926177124515936),(334,15680227885003563122702),(342,38884422116383384638206448489983033492),(357,277330607695589446404865884176),(358,8633945523490613641361),(361,1612350795918647351),(367,15772164273),(368,131954281685136),(369,123160269340830),(376,75566940623001156505231541),(377,9002857887516692086932),(382,837769598330101906),(389,34714098371530974360876913147404806476809793323014),(391,9445872513900143747260),(399,272378244514564324464737435670),(414,7707625167041847724932197085708316),(415,15975429839976319565850),(419,1031438677165801605),(420,1053968221987332231),(421,75564874335441879278280861),(439,117268165960611931365933084),(440,307041168527758110209454997532),(441,1153050710176604284),(442,9335106449725394895010),(443,8633927506343123763357),(445,9335106447525364908189),(446,37783101313563761341874224),(447,108312969494662),(473,15772475569),(477,163284389388341),(478,463926290647785520),(479,1157531217173840008),(481,1008928925903593630),(482,1108007568822427798),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(498,125358017388676),(501,1468220762757849094),(502,30830486412040401280090116),(512,1035945575865442438),(524,15053020595190753755202),(526,923326993851793540),(529,932334193106534532),(532,986377388634980484),(534,119860593524899),(536,114861087508177387602452557),(540,3969686470582679748221268326546125840978395172),(542,126034501605920164077404172),(554,1022649702295895571256320696375),(556,122060220588179),(557,4612231010611578200112),(571,123314603042287727034376258),(574,1387164214124494868),(602,119861130453138),(614,596757224566127750275044491409),(619,122060220711062),(622,1153045214563803169),(623,609136625549340423124380074134),(635,623996137740767002339090776239),(665,14942340134597927993410),(666,1720443784515035223),(667,175926222782481),(683,554661822473859659052858130574),(684,1071984270166769830),(686,1612349146651205687),(690,4612122903329062166566),(709,138554573168781),(711,15436906723),(725,1062977070777794724),(728,421967748591690496340042733038596064854020),(735,72845344589573134576918664),(736,169882935853116),(737,208915598770236),(740,9335174030110769250484),(742,1044960471164297352),(755,1387164214258737172),(781,20771479616327491572077834781940203566),(784,13429734148748914294828),(785,13429788193594314162220),(786,13429788191944442740780),(795,4949494796995776018053911488659588),(796,1080994217999302828),(797,1135039063399170220),(798,1135037413527748780),(807,13503521126143398363182),(812,131957436235982),(813,131957436039342),(814,131407076245678),(818,1639378441399312433),(819,13909394532861196697679),(829,15503909011),(844,1945622115810689074),(887,7261835529744121302002566739296260),(890,74357940935341590908985522),(891,138555311210682),(893,881451091441421184915596673085),(898,1711436585126035516),(900,1711436584052072507),(912,1153060608667254972),(914,3383639),(933,1153045214430625985),(934,67102393472023290916814995),(935,1769950938648330244),(936,1787965337157812228),(937,9187541525778134745284),(938,1751958533056086060),(939,1823994134176776196),(940,3318039),(941,1842008532686258180),(942,7748447747163028619411),(943,15385147558008749203476),(944,208915598639164),(945,24764162152),(946,188572552847382),(947,11843318661460032880688),(948,9003074085041039228965),(949,1769972931565568044),(950,999917325514866823),(951,864795044384989340),(952,3318025),(954,3481873),(955,114362498449541),(956,14462634679850460397574),(957,3252503),(959,262470492037476332793191841836),(960,13503521126143398363185),(961,1878069768117198877),(962,170431214968885),(963,3383583),(964,3514655),(965,122060220784775),(966,3318049),(967,3252519),(970,3449129),(971,3481897),(972,3547433),(973,15237560077027937501210),(974,15385134029617613914138),(975,1783483730447679532),(976,37887561966790434683153743409721876628),(977,1819512527466643500),(978,1842030525603495980),(979,14499618272979467206722),(980,1108007568553951367),(982,72845455256526777146785932),(983,53174312725013603862994049607857086524),(986,115154169283443240294711316),(987,4612100382582146220070),(989,3137847),(992,3547447),(993,14794766178158820032578),(994,14942340130748496445506),(995,1139543210634780829),(996,208915598762076),(997,25637412986),(998,129202415255684),(1004,3547457),(1005,13208413748962578186278),(1007,3318087),(1008,71032693905572118595420307),(1009,13208413752811003355174),(1010,1067476821644779680),(1011,14610298737421724516418),(1012,1878068121400131634),(1013,2990417),(1014,3318105),(1015,9445872508951535780027),(1017,1026900988382969956),(1019,8302039255747332260001),(1020,3514709),(1022,2810177),(1023,4612231011163078926365),(1024,3449175),(1025,123709488226439),(1026,3514711),(1027,77380587593330983592960157),(1029,864771401797632064),(1031,12950091770787864870978),(1032,1134987379439861884),(1034,29319919527915764756774934),(1035,1013430876397371487),(1036,3514721),(1037,1080944183911415920),(1038,9187532518028922773686),(1039,963850593599782998),(1040,819735405523927094),(1041,1035908187637710950),(1042,1008886589873487968),(1044,3416421),(1045,3449189),(1046,3481957),(1047,1607835650009628692),(1049,2941225),(1051,3449191),(1052,3481959),(1055,810728206269186100),(1056,1387144422915194909),(1061,657604719426961424),(1065,279807698323500495343442067494),(1066,3481969),(1067,100067639189659),(1069,1860053722890649650),(1070,107605761626497342771732500),(1071,4464580475937112850464),(1072,9076870068535266394319),(1075,3121529),(1076,1153045214430232671),(1079,13134568226422339960885),(1080,15385052987364913676341),(1082,63475173286816934754680979),(1083,132506655137927),(1086,15790975927630359339028),(1088,3137845),(1089,1134992872366907445),(1093,8892344075504718553248),(1097,9335097462319832539309),(1098,6247244621162532862840330510303238),(1102,14647174191377277050886),(1103,1117012568181407864),(1113,9224493560170953719986),(1118,8560320690527531335812),(1119,132506520920197),(1129,544992183452082214),(1130,711649014467035166),(1134,1085495068646211720),(1135,83021986971678),(1145,37782732189509659102978096),(1147,1333140813227802660),(1149,77380587593332632860598448),(1150,11843372695856515293204),(1151,9335137994716412084412),(1152,1116993323036344440),(1154,563012082606768181),(1155,9445872500153832145056),(1157,1153054010859307153),(1159,307042076661112988414421516332),(1161,495449289687171103),(1163,206716307120231),(1166,41875671944170399535920279178701938843),(1168,126459139006569),(1170,1616859344019447902),(1175,1396163716932059167),(1186,1044962121103302792),(1187,562997785868541983),(1197,61149619874779626261293144548225712176),(1198,633901773896676373164203933900),(1209,4464580473187998277652),(1211,544992733879042080),(1212,98967120617604),(1213,36573843258872980180303901),(1215,108202661339683947196882988),(1216,14020088513050473668653),(1218,1080990366486618164),(1220,4464621029774571339793),(1222,1116972980930379896),(1224,4464580475937112711197),(1259,1441187618913247261),(1260,15034138745),(1261,25636610142),(1262,6383316631413488566420),(1263,25636356179),(1264,16710549556),(1265,13171484235866900856880),(1266,108313439240333),(1267,886458763716739087168616841238),(1268,3383607),(1269,210015110307871),(1270,3416445),(1271,1071984270166614182),(1272,210014909112423),(1273,544759509646406076895413289100),(1274,227055459819542),(1275,8302039248048467902494),(1276,170427993726998),(1277,1396163716932083743),(1278,3383679),(1279,3137917),(1280,68725785403421),(1281,563000536795152415),(1282,56826191963905616159858828),(1283,41543425797410182436457304481902772358),(1284,123709488226454),(1285,3121521),(1286,115465624137407002751778886),(1287,27716862046),(1288,8744567407048492089396),(1289,134702322122872),(1290,1157564209166024768),(1291,1157562001754161216),(1292,9445872512251077689564),(1293,8633945526239057166495),(1294,25703686248),(1295,34155954856766561480736800),(1296,819740900598718518),(1297,936835043887792261),(1298,106113677393950),(1299,1153054010859307228),(1300,4612122919274464018464),(1301,1139547611097530583),(1302,21542944862),(1303,3121461),(1304,2548021),(1305,169878237888550),(1306,3416405),(1307,76473561187228334476247236),(1308,3137895),(1309,9076843046387410722982),(1310,2629941),(1311,15827743316089871400992),(1312,127008023134358),(1313,1873533183140954144),(1314,210015110414430),(1315,247727119113945108),(1316,114362497933417),(1317,25636610158),(1318,15385134050509878386741),(1319,1396146124611698710),(1320,8412724170455587283040),(1321,4612077867332318527519),(1322,2629943),(1323,8080475631340185878675),(1324,7010478906672380297358),(1325,19647258416743740181053460),(1326,8191070527389791600782),(1327,549495785696714802),(1328,1153054010859290784),(1329,1387138925356941332),(1330,210014103650355),(1331,4169459613798282952752),(1332,3023207),(1333,136905640345652),(1334,25636487219),(1335,9445872508951536042172),(1336,139104663568436),(1337,968383332164452484),(1338,1108020212937572502),(1339,8855464075059792781364),(1340,1080990362527146085),(1341,9445872513898734067869),(1342,210014305050718),(1343,127557107761288),(1344,3416373),(1345,1153060607593439420),(1346,9445872508950931939516),(1347,9445872508949925167261),(1348,1135039063399170237),(1349,3137857),(1350,495447640419729440),(1351,810736450055700532),(1352,963858837386477632),(1353,88521222914112),(1354,7932955736241568268438),(1355,88521222914078),(1356,1153060607592603709),(1357,3449209),(1358,3088705),(1359,21542936680),(1360,544992733878943776),(1361,1612350795918647366),(1362,1013428126947205270),(1363,3383655),(1364,2941285),(1365,25636356187),(1366,77380587593335931865440464),(1367,9335137999664684245217),(1368,25636356147),(1369,9335052421375286984858),(1370,9445872500154973159629),(1371,720662262109593736),(1372,1153045214363123867),(1373,4612194985665400447024),(1374,131407076188334),(1375,77379886544987041975279776),(1376,9224371956933029240979),(1377,25637544030),(1378,14094699632679931117588),(1379,1445707160989499412),(1380,169878237913110),(1381,247727118979612692),(1382,4611978782643293831200),(1383,114362497957957),(1384,1391681012522254396),(1385,37783433282875301464145940),(1386,34155880939183128199823380),(1387,228702781145120),(1388,2398346974700297814048),(1389,2398346974700297781268),(1390,2398346975800010735636),(1391,1711436584387518493),(1392,87970997764241),(1393,68725785722940),(1394,9187532518029124100278),(1395,2398346975799809458208),(1396,3121473),(1397,3837215527698195283976),(1398,968387732627292295),(1399,13540387581146570522690),(1400,2271904730338006202848682145497134),(1401,1441205211434975263),(1402,549490835277103142),(1403,1153060607526084765),(1404,262474420603587145679784525828),(1405,5111771407403575510474127448834244),(1406,9335106447525834768546),(1407,1387141674270367780),(1408,1139531116677685405),(1409,76473561146694288360972484),(1410,108210298332288151586267174),(1411,170427993727014),(1412,13134550211474074665013),(1413,549703412597448901392638066830),(1414,1044949475913769093),(1415,25637642334),(1416,10920940921526195453990),(1417,10920981453922841788454),(1418,208915598770268),(1419,42041825443638678169279933591151755396),(1420,4612122897831168360479),(1421,1013431976714305617),(1422,8855464076159572877366),(1423,5192920853161189796119410466488524),(1424,100067437764742),(1425,4612235516959917572128),(1426,4464580475936642957341),(1427,945901049773373143999855468604),(1428,5192920853161189796119410466226348),(1429,67102393593621030745907350),(1430,170434436194342),(1431,14020088513049064480837),(1432,238047958810662),(1433,3547445),(1434,13134635782615975370820),(1435,1445724207111176252),(1436,9261364506677514371220),(1437,15302369445),(1438,10920981453923647135782),(1439,810733703222796349),(1440,9335097462319832473764),(1441,136905640345637),(1442,563016480854868028),(1443,176480005619772),(1444,563000535318757408),(1445,9187541525778134745252),(1446,1108003719927218271),(1447,66497856775239681491239059),(1448,1711436584052031539),(1449,4612194981813820981284),(1450,7674566190327676371077),(1451,8855139778499468304437),(1452,25636397150),(1453,14020088513050473963612),(1454,9076897086833086128283),(1455,9298023808193998979227),(1456,15302172813),(1457,1441187618913255441),(1458,4501514520123631452207),(1459,3210003715043230998548),(1460,2398324453952576552982),(1461,8302025743298779676831),(1462,8302025743298712887456),(1463,1153058410180968679),(1464,9445818456959444811983),(1465,25637544058),(1466,15200680133767885266997),(1467,604186074244114431924260602004),(1468,62870636662092569238446216),(1469,1720442135448969310),(1470,74961887345325338613285000),(1471,1153045213624926303),(1472,1121523316177813670),(1473,3121509),(1474,9076811512392852299974),(1475,127008694296791),(1476,118210789040275),(1477,563016481458921525),(1478,73753182904656193364852908),(1479,131957435981998),(1480,66497856833789775383339156),(1481,33551491928950896100589612),(1482,208915598376989),(1483,13614192579538177507398),(1484,8781695141208258961583),(1485,24093081710),(1486,563012082741067831),(1487,4612194981816907989030),(1488,210015110225951),(1489,87970997764231),(1490,13577312604388730921008),(1491,13208422760010325221446),(1492,37389060829265809130654960225495433358),(1493,1153060607928934560),(1494,309521885896220999690805018669),(1495,1121524412400402484),(1496,9445746393866908729503),(1497,9445818456958974943392),(1498,9445746390018416705693),(1499,9445746396066401747101),(1500,13134969046789176180772),(1501,1607842244797431816),(1502,77380476926381189179605116),(1503,9076843046387410083975),(1504,7010483411371250794591),(1505,309521886228293921513503588400),(1506,8781690634858913120422),(1507,15053020599040051101762),(1508,9150670556171292041255),(1509,1013430327111630998),(1510,37783101313563760603562032),(1511,15772336249),(1512,131956697145449),(1513,67102393539577835217404049),(1514,614081130122138649675026276472),(1515,1711436586065297437),(1516,1067480670338154694),(1517,13208364209916567396390),(1518,1044962121102721159),(1519,963870386419851397),(1520,131951059542065),(1521,562997786203906077),(1522,562997786539450397),(1523,66497856797758229383905413),(1524,8634058124478226407589),(1525,8781650092015765151889),(1526,1135039057157390385),(1527,1080990364070625329),(1528,1085494518890414216),(1529,4058752127208774156326),(1530,9076870068535266418886),(1531,115461492611737123309273182),(1532,131954280636433),(1533,238056280350742),(1534,9297978754048064987190),(1535,9298194926832661831741),(1536,9297978755151536250903),(1537,77380587570812985120686244),(1538,8486322015906839584791),(1539,1396163716931960863),(1540,7047444454062500708488),(1541,8523395679379461947524),(1542,1333157305902301220),(1543,25636380763),(1544,344406301646204036991230573804805711626385),(1545,1130538760830238870),(1546,594282856124500891624589729940),(1547,1441214007528095776),(1548,1657386792460812336),(1549,5192923328738667914020240177209492),(1550,7932901679850289528979),(1551,238051180077109),(1552,136354743591017),(1553,9445872510600199241915),(1554,14094443011074927771798),(1555,13208337187768711561271),(1556,210014103674911),(1557,9150589481488032718968),(1558,8818588628804915822788),(1559,886440029462144617835840471141),(1560,981897982156210240),(1561,170432557146150),(1562,1396146124410241031),(1563,7674638256169058181253),(1564,968383331761438748),(1565,122060220391559),(1566,208924121587772),(1567,1711436585461653564),(1568,968387732626989206),(1569,1153045214430232721),(1570,1711436585461653596),(1571,74961333834901890245099640),(1572,210014908588079),(1573,1720545485649223727),(1574,257522057164172478927826354196),(1575,1603340298196131876),(1576,108210298305266001851637798),(1577,1026940575633997924),(1578,9445872508950931742893),(1579,98966516703367),(1580,13134568226422474448964),(1581,77380587498732848476881044),(1582,25636462686),(1583,25636356155),(1584,1108016365720871127),(1585,122060220710935),(1586,74357461157846294518423702),(1587,10920940886889431367685),(1588,1153045214430617760),(1589,74356870862035935812698271),(1590,118210788769887),(1591,118210788319255),(1592,118207567093831),(1593,118203875909655),(1594,25636487227),(1595,4464607518978239905830),(1596,70730204196258027511496836),(1597,2271899778577775274351287710793772),(1598,15053047628335000698926),(1599,1441220604597854240),(1600,981902380337037398),(1601,238047958712342),(1602,118211594346631),(1603,4464580475936307404829),(1604,549490835948273696),(1605,28992028766),(1606,9335169515514481582200),(1607,5132053815798301307210009802981533),(1608,4169387534761150644246),(1609,3800484181233130405896),(1610,9335183041156771053688),(1611,1612345298226110519),(1612,1085494518219407496),(1613,122060219670551),(1614,1117025213370474616),(1615,76473782561670216627486877),(1616,126041880375620437686001684),(1617,31435871780650792790573078),(1618,8228216242957416915008),(1619,8892384591956164354210),(1620,1135007168165814326),(1621,1080983771162443888),(1622,176475307655190),(1623,1044949476517675141),(1624,127557107327109),(1625,1715907196182986784),(1626,127008492937366),(1627,1044949476047986823),(1628,1044948926292172936),(1629,1044960471164190852),(1630,39050291555657995141083268690079588456),(1631,74357498236005667501949062),(1632,1085495066833854599),(1633,72544109475056877080543368),(1634,127557309087877),(1635,8560316185279173542020),(1636,2398346975800010866710),(1637,3800322043399737966614),(1638,70622499260159227230391534353090650210),(1639,122060220588167),(1640,1099007517265797300),(1641,8412652158497523302532),(1642,616567892747024033093128790196),(1643,66498484090639526938181777),(1644,72845455265533977341075596),(1645,131957436063918),(1646,1135036310793756733),(1647,14020088513050138124341),(1648,981886983952621719),(1649,515044718053547161499015979150),(1650,106389051217826614702506001),(1651,1153045214564835488),(1652,1153045213557817503),(1653,549707643026093256057979797638),(1654,557139212270719285252192338054),(1655,999917328669073543),(1656,1035950524204638342),(1657,76473782561672966145056988),(1658,619044377583625478490983645330),(1659,9445872513900143747292),(1660,9445746397715132317841),(1661,1108009217821393055),(1662,8892375604549394137252),(1663,1108007568553951415),(1664,563003286043926557),(1665,111225344855152483302244369),(1666,950348591616041092),(1667,73753367372096930460377261),(1668,9003074085041173471396),(1669,1121526065091354820),(1670,93702007797178551429742610),(1671,1121527164602982497),(1672,9445818463007429894320),(1673,13134590746619634556964),(1674,1153054010859307168),(1675,170431214968854),(1676,1040449725517054102),(1677,3088695),(1678,68727597760606),(1679,8412652158497523376263),(1680,2924853),(1681,9335137998564367016093),(1682,563012082606809141),(1683,1121520017173348545),(1684,131956831281231),(1685,2398346975799809409046),(1686,1139534415481462938),(1687,68723839066141),(1688,1387141674270367764),(1689,170434436194354),(1690,1071984270166909094),(1691,1950106471098654751),(1692,11363487112521276694548),(1693,981889732597473426),(1694,1053966022494265479),(1695,1153045214564941983),(1696,262472003526792244406432153644),(1697,1108003719927685270),(1698,1441205211435073565),(1699,1441205211435016221),(1700,4503234731599910820776388678795406),(1701,8117414157133615865989),(1702,1013431976714305681),(1703,1044962121572974728),(1704,14020088513049064284205),(1705,123709487833223),(1706,122060220711095),(1707,1135012671898681519),(1708,1108003719927611575),(1709,87970997764229),(1710,4462669916623847844076646281920645),(1711,226503757889584),(1712,170978420686896),(1713,1044960471835836614),(1714,1013431976714690720),(1715,1013430876867518624),(1716,1071984270166999255),(1717,4612231011161266708509),(1718,1044953324808372359),(1719,1387141674136125469),(1720,19932323944),(1721,75564874335441879613825181),(1722,8892402629997261234352),(1723,209461327659056),(1724,9445872506202152771741),(1725,140754200461543),(1726,8892344050210917433480),(1727,4612235519708696641581),(1728,8117414157133615906949),(1729,9335178535360133824573),(1730,87421241950353),(1731,87970863448087),(1732,1531345374844321812),(1733,1121523315238346888),(1734,74357498236003469619675318),(1735,14899929223),(1736,9076766473646993891463),(1737,28411786127989469291429910),(1738,609139043437913678975786860679),(1739,70126220951342272520568966),(1740,9187577559523157352663),(1741,1108003719927611527),(1742,1153045214564941981),(1743,75264192600716641195188359),(1744,86441664383082863341518865),(1745,20871848040),(1746,140754200354951),(1747,1139534415682830529),(1748,27649843304),(1749,197366028582950),(1750,25637412989),(1751,1044962120297414791),(1752,8634089656273022886021),(1753,20871856238),(1754,24093073512),(1755,4464607518978239905862),(1756,8302025739450421870751),(1757,633901773896676373163666931885),(1758,27716984926),(1759,1720497661390233703),(1760,118209647952019),(1761,1080994217999302797),(1762,1116979029250982008),(1763,76473782476094126723580058),(1764,1396245091530760295),(1765,1008926177124515961),(1766,262463237744553761983627837444),(1767,1108014716520554631),(1768,163281168146470),(1769,77380587633871626576560285),(1770,1153060608599883957),(1771,16644923479),(1772,1153060609539793084),(1773,210015110439015),(1774,28253823080),(1775,563012082741321776),(1776,7748189990480797316851808225034271),(1777,549705528586604144961552375943),(1778,10920940922625841299464),(1779,1387164214594281492),(1780,60150036978055297937506438),(1781,207264250519590),(1782,626473226745202420112413917212),(1783,115464222788411777093460145),(1784,11437409215498043187238),(1785,13134550210374361653293),(1786,15089914069593136472110),(1787,169878909059120),(1788,136904970141873),(1789,127557309087889),(1790,262474420603564631530274086916),(1791,16712032310),(1792,1697914241036107831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695455,get4 s2695455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd465e812d1b09 0xb6c25184050072 0x1774134826305ba 0x26f44e5845b12a6) (w 0x260c15982df0766 0x1f3458683f50f9a 0x246c26683f50fc2 0x1cdc4e7845b12a6)) (q (w 0x182416d84a30d06 0x9a413182dd0c16 0x26f46fc89cb1352 0x260c15982df0766) (w 0x116e6fc89cb179e 0x37e44e584e51335 0x6e41d544e588b6 0x2c3616f89690566))) (q (q (w 0x25a415981c90755 0xfd43e64bcf85be 0x2b8407780f5099a 0x4b45868bcf1196) (w 0x21b470087d912a6 0xecc4de85dd1236 0x128422d8df91396 0xb7c13182dd05b6)) (q (w 0x37ea266c4e504d2 0x23ac26684e587ce 0x1b5c43687d915e6 0xb7416d82b30942) (w 0x26f42ee826904c6 0x25a46fc89cb0766 0x1de222dc45b05be 0x1d3e17784cd8e9e)))) (q (q (q (w 0x1bfa12dc25b00d5 0x37fa3bcc6e70a0e 0xacc19a893b077a 0x17d44d983b3137a) (w 0x116c134826305ba 0x46c26b4b0d85be 0x32f66f586d6979f 0x37e629882291bd5)) (q (w 0x271c33f86810b06 0x2bcc22a81b91352 0x1f6442a83a50756 0xacc436886310d6) (w 0x272c1d989bd08b6 0x1b5c16f8969161a 0x2c344e5845b0ba2 0x272c2e886d688ab))) (q (q (w 0x37aa6ffc45b161a 0x37fc7008e0398e2 0x1154475811b0452 0xecc4de845b0ba2) (w 0xc9c38e8cdc88ab 0x182430784d90d42 0x37a266ec34d0da6 0x1a8464284db0816)) (q (w 0x14c44ed89cf0e3a 0x26a40e488cb19ba 0x246c307812d1762 0x11544a986d30c12) (w 0x19fc16d886313fa 0x9a413182dd0d02 0xd341d581b908b6 0xb7c4b482b3074a))))) (q (q (q (q (w 0x37ba340c86d0fb2 0x48466e83250d46 0x23ac1cd8af31352 0xacc13683a50d02) (w 0x11544a986d312d2 0x218c4fe886d0fb2 0xb7c13182dd0cfe 0x2ef222ac45b04d2)) (q (w 0x1824307834d06be 0x174422a86d68d03 0x115658689cb08b6 0x11544cd8b0d1bad) (w 0x116e57c824e88ab 0xb72586c7c11be1 0x2ef613482df04c6 0x128466085f71a3d))) (q (q (w 0x98c16d8bbd0842 0x9a411e806105be 0x364211ec4550766 0x19143bf42df80c2) (w 0x18343048b4a8767 0x2c444198bda8843 0x1aec69289ce88ab 0x8f434289c70dc2)) (q (w 0xcb44b486090c16 0x20ce36683291276 0x26cc588c6bd19a1 0x20ce19488331697) (w 0x1b242e38dcf0475 0x26f405d89a8977b 0x24ec1c687850a52 0x9b43058263066a)))) (q (q (q (w 0xb146af42638c1a 0x25a41a6826313d2 0x1aec6ec871b066e 0x1a144e3860f139e) (w 0x254c304860b047a 0x2aa44bf42639066 0x2ef2554c20d1a26 0x2ef630682690c16)) (q (w 0x24141b483571551 0x26f458889b30c26 0x254c199893b177a 0x26cc10284209553) (w 0x26f41148b9f16a6 0x2aa44b48bbd058a 0x8f434289c704c6 0x20cc4a986090c16))) (q (q (w 0x271c1968aa884c7 0x98c39a89cf0e7e 0xb141de89b28843 0xcd44a98cd11276) (w 0x1aec2108969065e 0x2ec4de8731138e 0x182c13187331352 0x8a42b247358c1a)) (q (w 0xcd44a9893b0e7f 0x182c05d89bd065e 0x273c21089690c1a 0x307c44648338e6a) (w 0x24144e34aa99bb6 0x24ec1af82630e7a 0x273c41989a9066a 0x2d2c21089690e6a)))))) (q (q (q (q (q (w 0x8141844263866a 0x2a9c4158ccc8843 0x1624439887910f6 0x20e444489f08e6b) (w 0x18543bf48338dca 0xd341d24b118c2e 0x2d4e51883029697 0x26cc5dec20d0605)) (q (w 0x2a043c289bd0bd6 0x33063e787d113d2 0xe92666cd77011d 0x33766ed8cd19516) (w 0x26cc3c2820d16a5 0x1a042f785f5137a 0x25a413186df0dba 0xcd449d82e7066e))) (q (q (w 0xe925a9c32f12a6 0x2d4c4e382c51982 0x254c49d868105ce 0xcdc197833512d2) (w 0x98e13186dd0dbe 0xc0a340c2050b5d 0x192c39346dd85d2 0x1d544214b538a72)) (q (w 0x83c1ed85989983 0x1b0c1c48c9e841f 0x19ba6afc6090c1e 0x1d4222bc4570c8e) (w 0xe926c8c79f044e 0x13b437f4dcf858a 0xd5c3804dd98dce 0x1b945bd4def8dd2)))) (q (q (q (w 0xd8c16083a49be3 0x182436085ae9bff 0x10cc3384e058c1a 0x38265d389f09c0f) (w 0xdca6ebc2631bad 0x2921b9c9cf0e76 0x5846f180f115c2 0x153c58581b309ae)) (q (w 0x10ac213811b03b6 0x9b41cc89cf1abe 0x271a052c37304d2 0xd346ea82c50e6e) (w 0x23ac0de89d70756 0x1b5c43687d9014a 0x272c1938dd71336 0x273c6af88cb04c6))) (q (q (w 0x26f2052c37312d2 0x135c1f38e0107e6 0x375c4cd89db0a62 0x218c4fe832712a6) (w 0x29413189cb0dae 0x193c1b18d7e82c3 0x1d6c3a8884d0f3e 0x260c2ff8dc9044e)) (q (w 0xc6417782ed0dca 0x7407f831d0532 0x58408f81150f9a 0x276c22e886d0f82) (w 0x25a419389530e52 0x1b5c43189fd0dca 0x266c13189cb014a 0x33a052c3311bae))))) (q (q (q (q (w 0x1944d981430d82 0xc941108253167a 0xbe4162860d0c1e 0xd746f389b2819f) (w 0xdc01c88cb1c0a 0x22a20b0c0dd01ea 0x272c0dc81eb1312 0x3bc5a7437384c6)) (q (w 0x1f8419080ce884f 0x33e09086d312d2 0x2ccc3e681611ab5 0xe6c54a416190da) (w 0x1a843518cfb05be 0x484369826d04d2 0xe941a6835d1bda 0x183c16280cf02c2))) (q (q (w 0x21b43cc87d90c12 0x272c052893b0dae 0x25a41b9812104c6 0x1cdc24e8688819f) (w 0x182430580cf138e 0x98c19c40cf847a 0x375c4cd80a5019e 0xe92067c9a9139e)) (q (w 0x1d1425188a90586 0x7946d6857f0afa 0x21b43ec87831196 0x140437c886313fa) (w 0x21944f6835f0ec2 0x26a4052893b0dae 0x33c4b482631396 0x1cec2948d78819f)))) (q (q (q (w 0x98c4b989ca82c3 0x33ea16fc0a51276 0x1c741ce869b0d42 0x266c16f834d0782) (w 0x58446580e91bae 0x183c39d832b12a6 0x8f4304826d04d2 0x9a60f680a51276)) (q (w 0x1943d18c4b04a9 0x38c07581430eae 0x260c2ff80dd0602 0x27f443687990f82) (w 0x98c4e586d710c6 0x15f4204814284db 0x1c0c4b9850101ba 0x135c0f682631396))) (q (q (w 0x50c11388f685bf 0x1e6406e830104da 0x98c4e586d710da 0x302c3c289bc84db) (w 0xb9c699891b01ea 0x102c20285aa8643 0x1824102820d1366 0x9b4531437389ae)) (q (w 0x2ccc190814306e6 0x21b43e082e71a66 0x272c052893b0dae 0xd5c1b588cb04c6) (w 0x36b469982df06d2 0x254c1738dd71336 0x1f044f689fd0656 0x1b5c436886510c6))))))) (q (q (q (q (q (q (w 0x7b413489cf0dca 0x26a4052893b019e 0x2622052c2631396 0x35d44e340cf838e) (w 0x8f4304860b0bb2 0x17444d482631396 0x35a44cd423d814a 0x26f4306860b1bae)) (q (w 0x29605285d1047a 0x16e211ec2c312f5 0x19045bd82698d1e 0xb7e086875084db) (w 0x292190c69b0e39 0x29613189cb09ce 0xe94583823f0605 0x98e3ec87c11666))) (q (q (w 0x1e68680070ef9 0x21d21b9c2270ead 0x72c29b439d85f2 0x17fe02d81b08857) (w 0x1d42304c6c10b51 0x8243d1460b81d6 0x6ca307c7c50c1b 0x5c41d2475b872e)) (q (w 0x1f0c406851c82e3 0x187e30f87008a3b 0x1df629085271861 0x1f0e39186e30e4d) (w 0x1c023e6c737100d 0x53c0d747e18dd2 0x8341ae8308900f 0xd6c1088308901b)))) (q (q (q (w 0x187e1b1861e909b 0x2f6a43ac73714c1 0x127420648a9847e 0x124465548cb8be2) (w 0x189c2fb868c91d7 0x246e1a987e091ef 0x1dfa49dc2c51831 0x1e7a4a9c3e9044a)) (q (w 0x8e42e5489d913a 0x260e00f8c6692d3 0x7e00f802504a9 0x216a4cdc32712b1) (w 0x22424d4c6070c0a 0x1e7a4d9c1db03d6 0xd6c18442b7856e 0x9d412a49bd840e))) (q (q (w 0x12742fb840c938f 0xb9c10385b09397 0x273e04a80628b63 0x29820f9c7c503e5) (w 0xe0c4a14b4f83ca 0x141c3f34bdb9172 0xaf415b47e78a2a 0x268c29488c4856f)) (q (w 0x189c2fb85aa857b 0xd6c1a7845a9897 0x319e195894a88b7 0x357e4a585291171) (w 0xadc14a825b04a1 0xa5609a87510f3e 0x93a15bc3570db9 0xa5609a8af9052a))))) (q (q (q (q (w 0x1b7647885291161 0x300a0b5c16b0745 0x23fc39b834d0842 0x14a45a744218c4e) (w 0x35e60ed88b09aeb 0x35fe39b873912c1 0x372628e843b1c0d 0x37226eac03312f1)) (q (w 0xe926e4c45709da 0xd9c1844dd786b6 0xba442d4ded840e 0xa5617482949c0b) (w 0x24f2703c2290b79 0x169a705c9330e6e 0x1cdc4aa4e0d8d5a 0x17a42d34e0f9296))) (q (q (w 0x384e31a82189c23 0x5de0bb8173074d 0x9ba708c58d1c21 0x29455f426f814a) (w 0x286e0528a1a957f 0xdea594c0a51651 0x2941bb437b814a 0x2bee0528afa86ef)) (q (w 0xdd258fc0a5163d 0x29457e4375814a 0x3e052800e95fb 0x52166c0a50599) (w 0x29400c4015814a 0x329e0528ca68033 0xd2263cc0a518f1 0x29440e4349814a)))) (q (q (q (w 0x2b960528ae4903b 0x323a69ec0a51a79 0x2946d84c8f814a 0xab605282ac9b63) (w 0x216a052c0a517d1 0x20fa5f4c6e905da 0xb143384e15801e 0xdbe3aa836e9c2f)) (q (w 0x386619381cf11b1 0x386e00780191041 0x644084e1d9a7a 0x121469e800f1c3f) (w 0x1d5c3064d3d8922 0x6400a88228c1b 0x5470a4e21801e 0x165a711c0191c2b))) (q (q (w 0x35240da4e258b12 0xc0a6a4c117013e 0x5470f4e278d26 0xd6c3d14e1f801e) (w 0x389c3814e29869e 0x1fc04086389c4f 0x230a715c1970e46 0x166a54bca971af2)) (q (w 0x3d44124d798c26 0x53c1374e2d81de 0xdec0cb819100fe 0x7b40f288ba9c5f) (w 0xe5c1ca826e9c63 0x38d62918c309c67 0x3c00c80150035 0xab60a682ac9c6f)))))) (q (q (q (q (q (w 0x38e61ad82110605 0x38ee0f281eb111d 0xab270dc0151c35 0x76c29482ad8222) (w 0x38fe32487289c7b 0x388a156c0170559 0xe92720c54b0aa2 0x16023c0c7290f02)) (q (w 0x9ba2c0c7370916 0x25ba595ce331656 0xe92721c7430e6e 0x19243344e459892) (w 0x38c0758dcc9c8f 0x392e5c9872c9c93 0x103a726cb8f0b8d 0x374a727c49107be))) (q (q (w 0x282c0474dd38e66 0x44408b898c9417 0x394e290889e9ca3 0x395615482a70369) (w 0x395e2468499113d 0x1cdc72cc4a30b09 0x39762a8889e9cb7 0x33b272fc5510b01)) (q (w 0x35244c64ced82b2 0x33da730c0f101f2 0x19045d34e638e6e 0x399e31a826e9ccb) (w 0x133a734c41f0abd 0x2cd45ad4e6b87ce 0x16a4223863a966b 0x1fdc2bd4e6d8b5a)))) (q (q (q (w 0x106c20f84430b0a 0x21623fbc95d0e36 0x18fc2e34e6f8fb2 0x391a739c7291ce3) (w 0x29b418c4c499892 0x186e30c861a9ceb 0x6273bc111107d 0x10e273cc5210a4e)) (q (w 0x17c2ff4e7b8d1e 0x39f62ac89c08bff 0x16aa729c5271ca5 0x385273fc62907ba) (w 0x388a70ac5211cf2 0x276a740c51f0a4a 0x7944664e838992 0x3a1e0a6898c9d0b))) (q (q (w 0x1a62744c491113d 0x16b20bfc17f03ee 0x1dfa34cc69b0d4e 0x1882745c5150a0e) (w 0x1e343d14cc19982 0x3a3e1cb83249d1b 0x1a32748c4970b09 0x2a044204e938926)) (q (w 0x30dc4564e958f72 0x3a6604d80be9d2f 0x227a74dc2c91991 0x227a74ec51f0a4a) (w 0x2eac2bf8ce90a3e 0x3a865d589ac9d3f 0x3a8e674854b113d 0x3a7a681c2c91a05))))) (q (q (q (q (w 0x287a74fc9ad03b6 0xd340cb4ea58592 0x3a7c7508ea29d4f 0x5ba74fc9ad03b6) (w 0x383438d416f82ea 0x3836360863307ba 0x33d2751c32f129d 0x38d267ac857029a)) (q (w 0x2a9c3774e358a56 0x31343d583db1d53 0x8342c483bb060e 0x82c2d84c4d85ce) (w 0x11b42388b0a8b63 0x155c5c046578cae 0x196c15582af0562 0x2c2e6bd894e8aaf))) (q (q (w 0x3aa2755c5f91299 0x165c41888270f32 0x209e1738589041a 0x38722abc6570aad) (w 0x15fc2c18ce90a3e 0x3aa62a58e1a9c3b 0x2172756cded1129 0x1b82757c3091532)) (q (w 0x2d8459c4eb18bf2 0x2d866e181929673 0x370e2a58ab91b8d 0x9ba6e3c6510ab1) (w 0x33541874eb38696 0xcd42ed896b0c4e 0x1a942e886bb0db2 0x25942eb89630d4e)))) (q (q (q (w 0x19443454cd58d92 0xf041a58ca69d6b 0xcc38981968697 0x1dfa75bc5ad0b4e) (w 0x191c73d4eb98c92 0x317c396872b0c92 0xf8407a8eb69cf7 0x384c2d64eb78d82)) (q (w 0x2632709c6c10b4e 0x85c2d64ebb80e2 0x1742e54ebd87c2 0x294243868c9d7f) (w 0x169c3788ca707ba 0xc3c3f786ad0b52 0x24d2760c6270d82 0x179449e4ec38bc6))) (q (q (w 0x3b1e2f289be9d8b 0x1e5c41c820f0ddd 0x16243dc87bd1052 0x9b2764c2e7041a) (w 0x23ba136caa713fa 0x39342e54ecb9d3e 0xc9411a8eb29d9b 0x1b044db4eb38da2)) (q (w 0x3b062fb8ec09d9f 0x23da768c065081d 0x17644d848f7893a 0x194c1ba4ed3936a) (w 0x1fbc65346858d0a 0x371e1f88dc6994f 0x3b5628f85251861 0x3ad2581c3dd1605)))))))) (q (q (q (q (q (q (q (w 0x1e5412a4eb5890e 0x3b661f38bd89daf 0x9ba759ce331d65 0xb445bc4edb8c5e) (w 0x544042889e96f3 0x3b766468191032e 0x218275dc0771d75 0x35cc13748618ca2)) (q (w 0x3b7e76487849ae7 0x35d44a54ee18bae 0x28c43c24ee39172 0x3b9e17388411dcb) (w 0x1a0a712c5d71c49 0x2a2c55846558caa 0x3bae57383a71dd3 0x76c5308ce91d01))) (q (q (w 0x1ae0e5806a9ddb 0x3bbe5c682850b51 0x1b0435286a7061e 0x3bc62fa87310c4e) (w 0x9f65c6827d0b51 0x9fc236890b05b5 0x1ab42c6830f0cba 0x127434182a504fa)) (q (w 0x189c36089ad11ee 0x148c3914ef38bee 0x8842ac4ef58de2 0x6d277cc63f1def) (w 0x36044bc4efb9c66 0x17a46844979832e 0x3bf619789549a13 0x19a277fc5d71899)))) (q (q (q (w 0x3b8477e4f0190a2 0x3882782c9bf1e07 0x1fdc5d58c690de2 0x344a783c52903ca) (w 0x88442949e393c6 0x2e415182dc9a27 0x1d5c7144f098182 0xc1c17582949e17)) (q (w 0x2cf214ac7910f56 0xe92175c2231ba2 0x3c364388dd18fa2 0x35ca733c6f31ccd) (w 0x18d639186351c66 0x35ce319852b0e35 0xe6604382610731 0x1a943668d5f0e3d))) (q (q (w 0x76c70e4d5f8d76 0x299a70ec94b11b2 0x7942c28f0f88ea 0x22e42ed86410a52) (w 0xb1435d894b1616 0x1e143dd8a7c9e23 0x252c5d58e1c9e27 0x3c562d883029c3b)) (q (w 0x16b2689cd130649 0x253a016c02f005a 0x3c5e31f86411a1e 0x93404980ab0755) (w 0x27a43cb829d0f9e 0x19241118b070f7a 0x1d5c3a88e290ee6 0x110c4ae4093858a))))) (q (q (q (q (w 0xa760f285848157 0xdec38f8e670e41 0x2ae055871a8ee7 0x2102733c2351d1d) (w 0x231c7518e8f85ce 0x3c641ae8df69e33 0x7944344f19918e 0x3c7629487729e37)) (q (w 0x16142c185251c81 0x1278fc1db0e66 0x24a423a8e0714d2 0x2e32534c32f1e3e) (w 0xeca790c7150716 0x254c5cb43b38c86 0xd3c1d98455000a 0xece2c482c506b6))) (q (q (w 0x14ac24a808108a1 0x310a4a9c63307ba 0x70446788ad0a52 0x2e5e4d681b9037a) (w 0x3c8e16287d90755 0x116a792c2070605 0xa3c0c9445b8602 0x6b405c82e09e4f)) (q (w 0x37140c9829100e2 0x152c44f8edd010a 0x14a40ed856f0aa2 0x3b740c084fe835b) (w 0x12442428291113e 0x6b46a6857d05c2 0x327c35086a31d66 0x14a408c81db1246)))) (q (q (q (w 0x38cc6328c8e8523 0x25c73442e18da2 0xfdc11c80631a3e 0x25e03c81431b8a) (w 0x196a632cdf70611 0x172c11a8cdb1b72 0x50a11ac6d10b8a 0x347e1fb84051b8a)) (q (w 0x169c2d6871512f1 0x8d41fb8d1f1b8a 0x17b42c686c10232 0x16b2734c52903b6) (w 0x1dc1f08143006e 0x642a5857c9d67 0x384c4c683dd0806 0x8d41fb83f11d66))) (q (q (w 0x17b42c686c10232 0x31a464a423583b6 0x7942948ea10e3e 0x27f45584c95935a) (w 0x3ba67748ada9dbb 0x327c1cb86111a25 0x1ab435a85870c6a 0x344e29486c10d4e)) (q (w 0x25e403c8b4113c9 0xce24bcc1970286 0x2c6c0024f29873e 0x1e6413688590a62) (w 0xd3c22d8af90f22 0x19042ed82c506b6 0x399e3688e669637 0x12d2795c4f902c5)))))) (q (q (q (q (q (w 0xc1206cc0d909f6 0x27f454084b59562 0x3cb61d287cf0fa2 0x3cbe1738df70609) (w 0x39fa630c6cf18c1 0x17c46e34e7f8bee 0x55e35e81569b8f 0x23ea584c5d71611)) (q (w 0x1cdc6ba48fb8e6e 0x24ee2f2893a9aeb 0x374a798c1eb1a99 0x1af47584dd38d76) (w 0x3cce39e8d149d63 0x23da75ec6c51d79 0x17c443048f78e6e 0x35ce3608d7290c3))) (q (q (w 0x379279ac5d91749 0x1b3c26f4de58bba 0x96e09a825a89bf 0x33b21e3c3c707d9) (w 0x1b043b943ed8022 0x33b63608f1c8ee7 0x38f26a4c0111a91 0x180430d4e3d802e)) (q (w 0x2c463008b108c37 0x209a22ac5d708a9 0x174c4f148278bae 0x1bbe10686ee93c7) (w 0x398239ac5db0e69 0x1b0431a4e61884a 0x372660c8dc88c6b 0x116a21ccc4f0871)))) (q (q (q (w 0x176c534445b803e 0x1e0e1b5878294d3 0xab26a4c4251a91 0x3bc71e42ad81de) (w 0x3b262eb8ec89c7b 0x398278ec7371dd9 0xdec31a4e6181ee 0x1aec3998d7a8c6b)) (q (w 0x3ce641c8e069e6f 0x2e0465f805d0aad 0x17cc36483f117d6 0x1740d84beb8b1a) (w 0x10a41fb80951702 0x1bc429181511582 0x254c0e88beb0536 0x3cca5f5cf37121a))) (q (q (w 0x21a279dc1b90a62 0x76c67448698372 0x223434a8b309e7b 0x2fce3208a7d17e6) (w 0x1c7c39086f31db5 0x1bac21c4edb86f6 0x1cac1a786470d1e 0x17841628f2d0e5a)) (q (w 0x2c1c4d584c90446 0x27f4416873113f2 0x1eac3d88b6f13d2 0xb9c7708307134a) (w 0x4d435d832f1296 0xa5279fc20d09c2 0x27f414ac829041e 0x3d062c4820d110a))))) (q (q (q (q (w 0x31927a1c54314f9 0xcbc4a54f4586ba 0x17cc4d28c4d1e8f 0x31362708f3f0ba2) (w 0x10142678e2d1b0d 0x18fc2e283e707ee 0x22343df88050e5a 0x54467a4d878f82)) (q (w 0x2d044f2819299eb 0x130c5f582050a02 0x2a0451a8531060e 0x12a426287b91b0e) (w 0x1b24197894b05ce 0x1aec5b78eb70e62 0x27961ea858d0bf2 0x3fc11085570b8d))) (q (q (w 0x1b241cf89f9160e 0x1c2c3b445578b1a 0x27945408cf5060e 0x3adc70985570f72) (w 0xe7c26288e3152e 0xd342c686c905ce 0xb14797835d1186 0xcbc4a587311356)) (q (w 0x24cc2fc86bb16de 0x223456185c48e17 0x1d9426787c107ce 0x1c2c085854313f6) (w 0x24cc25486c90b1a 0x1c2e197894b0bf2 0x1a6438f83d51b11 0x1a6635d86e10d4a)))) (q (q (q (w 0x190478984c71c0d 0x1a6439889ab0bb6 0xc14183834d040a 0x1ef45408a351072) (w 0x1c2c4d287850f72 0xcbc2fc894b05ce 0x12a44998c4d1346 0x35d4783470b89c2)) (q (w 0x2eac6e18e208ed3 0x27e460281db19d2 0xb9c18387ab13d2 0x1ccc35d8b0b041a) (w 0x1aa43528f37065e 0x1844616868293cb 0x20b45848e2507aa 0x12741ae83090f62))) (q (q (w 0x22e2561c20d1dc6 0x1fdc16285291e8a 0x13141068ac31dfa 0x1a9479b832f0b22) (w 0x1aec39986e113ca 0x1b8427089e51dc2 0x16ea4f2c6bb0e66 0x18fc41c86831db2)) (q (w 0x150c603831f0f7a 0x3c7424e88d70216 0x150c78f88d69587 0x24f47408bf3090a) (w 0x8a42c48ac30fee 0x27944f089370bae 0x1aec26286e10d4a 0x1c2c79b85910e66))))))) (q (q (q (q (q (q (w 0x26fc1628f1893cb 0x1aec49b87691683 0x3872616cf370e66 0x76c6748bab1d52) (w 0x3d047a188d9189b 0x278c22a86170456 0x3c144a88641058a 0xcbc399820d1dc2)) (q (w 0x147c3fb4cf59e6e 0x13246414d898de2 0x1574641cbf3107a 0x24a44c2893d0452) (w 0x17442fd8c2d19ea 0x13842628f3713ca 0x2796385832f0b22 0x3c64797834d1ba5))) (q (q (w 0x26c477889bf058a 0xcbc39986bb1616 0x3b941824b0b8d4a 0x23144a6835d05ce) (w 0x33d61978d751de2 0xaf46e1c35d1e5d 0x25344da87f7058a 0xd341ae8d5e857b)) (q (w 0x31360cc8c4c8fef 0x313446c85431e59 0x1ccc77e82c50fee 0xd3434c47f7865e) (w 0x28d41838305040a 0x1e143dc86999502 0x33d415e87f705ce 0x1a9419784a9098a)))) (q (q (q (w 0x1ccc79b86e11616 0x1c2c4f284e10d76 0x131c53488d6857b 0x24f42ed8bf30a86) (w 0x24d41148ef1130a 0x1b8415e8929126e 0x1aec39989e5065e 0x3ce215ec70b1e6e)) (q (w 0x3c4c3de87f7898e 0x24d44da87850c82 0x3aac2fd85f9185a 0xcbc26282bd0ba2) (w 0x258215ec70b13ca 0x1e5c377470b866e 0x132c70349e5954e 0x8a43dc88350636))) (q (q (w 0x250a34cc6410d32 0x2c2e1978a69866e 0x2c2c19b8eff12c9 0x138415e870b1e6e) (w 0x30b619b892a9617 0x25aa585c2bd1616 0x24ac77882e70d32 0xcdc66a896312ca)) (q (w 0xcbc53484a90dc2 0x1a6635d84e1142a 0x17e450ac33712c5 0x13843858f370d32) (w 0x16ea15ec2bd1616 0x1ee441a831d0996 0x8a464182d28d33 0x150c4fa4b0b8bae))))) (q (q (q (q (w 0xe944738c050f9e 0x26fc71082c51e7a 0x33d65538e069907 0xaf26afc4c70f9e) (w 0x111438d42bd866a 0x39762a58e5c9c3b 0x28da754c6ad0e45 0x1c42094a378bee)) (q (w 0x9bc35688929db3 0xa9457e87ef061e 0x23dc31385f70d06 0x2f4c5954ee3936e) (w 0x3a1c0c84bd39c66 0x14a41c48d811746 0x2ea2743c1db01ee 0xb7479882670542))) (q (q (w 0x2fc0c580b90502 0x3c407c898d012a 0x76c03c8d85093e 0x1244242800e8543) (w 0x20c6b2800e9753 0x64472881ab02a2 0x14a41c48e87032e 0x3b2a6b2c1db01ee)) (q (w 0x11bc44f4e878216 0x396c05f8ea109de 0x22b403c81eb1216 0x83452d82b30586) (w 0xd740de8ef3136e 0x35d474f88cf11de 0xe7c4d68737093a 0xfdc2074ea1927e)))) (q (q (q (w 0x111c60a813f1b8a 0x6b435882e09d97 0x76c4918ecb0522 0x6b672e856f0a52) (w 0x20e430888890f85 0xb863208aa313c6 0x3bd40a88f271655 0x8e41fb8063013a)) (q (w 0x12144c6889f00e2 0x6b42be8e3d0922 0x360410f82e11382 0xd341ae88cf0a52) (w 0x2744162839f1246 0x24fc106859103b6 0x2cae1628f2c85c3 0x20d455380490529))) (q (q (w 0x1904551858908aa 0x360410f82911382 0x233c34e870f0e1a 0xd341ad835d05c2) (w 0x164410685e11656 0x24fc07f839f1392 0x76c4ab89d1058a 0x61415481ae852b)) (q (w 0x1a9c35a8d13064a 0x8647198c8f0b5e 0xf742288083010a 0x248c2b78e5d0c66) (w 0xb862ed85290d82 0x15f2386c1510365 0x19042ed82e11e1e 0x274473485291382)))))) (q (q (q (q (q (w 0xd7479642e183b6 0x26dc387c2e1119e 0x3fc4d68e9f052a 0x255c4e882c5127e) (w 0x22345408ac4852b 0xb141d58f230fa2 0x25c7984ac5841a 0x2b140e088ad093e)) (q (w 0xd7446781e512ae 0x164416288ef1e5a 0x27047a08a7c812f 0xd6c4e485e1012e) (w 0x371204bc2c51e5a 0x384c4bc8d1f12d2 0x36042f6858d0da2 0x2be4105830692f3))) (q (q (w 0x20dc2db85bd0d2a 0x29f444688871666 0x25e44e086410bb6 0x14a40f28097136e) (w 0xd3c1ad835d119e 0x4240818f2d069a 0x13144ab829511de 0x3fc4d6898b1392)) (q (w 0xb1449f84c90996 0xaf42708ea113a2 0x40c18a83388207 0x255a081c39f057a) (w 0x1cdc7438109864e 0x40c15e84e1135a 0x83c3068438852b 0xfb44c6460d8bc2)))) (q (q (q (w 0x2c0c1f883f7113e 0x17b42c68ebd0ab2 0xc5c110860d136e 0x2ac434786eb0dda) (w 0x27a44fe88290e56 0x19043e787d11382 0xeac31f86470c92 0x41408681c7151a)) (q (w 0xa844ab88cf115a 0x272419381db1aca 0xe7c27089ad1316 0x40c36184c901fe) (w 0xaf414a89d1058a 0x23bc0858108852b 0x40e15e8103052a 0x69403c81eb0115))) (q (q (w 0xacc1618787115a 0x8341848a5b0f56 0x24fc1ae8ef3136e 0x233c0de849d073e) (w 0x1cdc74f88ef1aea 0x22e15e84e1135a 0xf9c1d187fd099d 0x150c193808a852b)) (q (w 0x26b439b8e9f11de 0x1ff608182bd09c2 0x17c46e38b211d69 0x2f641a68294958b) (w 0x157c3788cf30e3e 0x17c45628e9d0af6 0x127425484c510ee 0x1b0c6ba88cf037a))))) (q (q (q (q (w 0x3a7c47785430116 0xaf427089ad0e6e 0x373214ac7fd0206 0x8240228149028e) (w 0x93c12985bb0342 0x83c3cb88390f12 0x20a43de87bf0c9a 0x175c34c8c07063e)) (q (w 0xa544e082290b12 0x6f4081898b1392 0x23bc2a18d75119e 0x13844d687371d3e) (w 0x164415e87fd12ae 0x2fc2378e9c808b 0x1e40f5890b1cb6 0x1cdc15982c3115a))) (q (q (w 0x1147714147893a 0x23bc2a1808b028e 0x248c39b849d1d3e 0x40c15e84e1135a) (w 0x3b2c34e8290808b 0x4642be8e5d035a 0xa42045c52903b6 0x227c378815116c2)) (q (w 0x76c0458491090a 0x8ac7a0408b8a52 0x22c4e08a7d0346 0x233c2948d81043e) (w 0x3cb41a6835b06ba 0x1644162839f1392 0x46449f89d10bc2 0x87c04541a383b6)))) (q (q (q (w 0x22e0ed81191b02 0x13844d681a31d3d 0x37120d1c2bd008a 0x240404b8143007e) (w 0x14a445680791a96 0xeac46781b90382 0x3cb4563834d06ba 0x13144ab81a311de)) (q (w 0x274416284e1135a 0xaf449f820d008a 0x27d43d58306812f 0x834081809705ce) (w 0x233a04bc2bd127e 0x83416285291e8a 0xecc30a89e28347 0x233c04589c10c82))) (q (q (w 0x262c4e4834d06ba 0x17842c882c5073e 0x319449f820d13a2 0xb140d1857d08ea) (w 0x14c449f820d13a2 0x150c47781db0a7a 0x68c56589568347 0x25c2a188ef1d3e)) (q (w 0x13844d6893f041a 0x25e0228103057a 0x127c56741a3864e 0x6b645684c300f2) (w 0x22b210fc1c702ea 0x3dc4778c110382 0x87c46785291aca 0xeac1f3834d0372))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c3fa84cf074a 0x26b425489f50eca 0x2744162810309c2 0x25c3618591008a) (w 0xa4615e81a312ae 0xf5c03d847f0879 0x88c3e88d411622 0x1940e38aeb0756)) (q (w 0x27241508143115a 0x1784162839f1316 0x76c29e854113a2 0xd441b0854311de) (w 0x2fec3fd407b919e 0xf5401d84c30626 0x3b5a01dc077081e 0xe9418987d3040a))) (q (q (w 0x50c03d82f500ca 0xfc401d8e51131a 0x15d474e8d491cc2 0x40c25485010e2e) (w 0x270436185e1058a 0x27440d189571616 0x3a7c0ed8531008a 0xa442a188ef1aca)) (q (w 0xaf404b84e1135a 0x88c1768b108077 0x215418e83191c2e 0xeac3e787d513d2) (w 0x15f44568475038e 0x3594467803b1e62 0x150429e88ef03b6 0x255c14885310a86)))) (q (q (q (w 0x262c2f080970346 0xb1408184e1135a 0xee15e804513a2 0x26b474f81190e1d) (w 0x1ee49f89d1058a 0x10d431287eb0905 0x2154267866907d2 0x221c44481c11002)) (q (w 0x176c53e8a8d14ce 0x240204bc2c50c82 0x16342f689791d6e 0x325404b89c10347) (w 0xd74467852903ca 0x23bc796834d06b6 0x26b425486f900f6 0x2744162810309c2))) (q (q (w 0xec4db86c1008a 0x18d203dc2bd127e 0x227c37881510eb6 0x14a42be8491090a) (w 0x1c4c2d440979246 0x27042c685ed046a 0x2a04420869313e2 0x8143e787d113fa)) (q (w 0x27441628c65074a 0x233c49f835d0d82 0x76c74f8119012e 0x1ec298854311de) (w 0x26dc02284e1135a 0xe7c19c82bd0076 0xf9c10f407b857a 0x1fd426783a50756))))) (q (q (q (q (w 0x233c4fa87650f9e 0x12a41938d6512ae 0x87e15e84e1135a 0x1fc2d08267191d) (w 0x103c20980d11e56 0x3cc40c881970286 0x14a407b8079093e 0x6f40e088cf115a)) (q (w 0xeac1f3834d0372 0x1d943e784cf074a 0x23bc193895713ea 0x26b449184a9043e) (w 0x87e36082bd09c2 0x35043d183d90ead 0xc7411382230986 0x1f3c3e889e9146a))) (q (q (w 0x71c4c683ab0186 0xa840a188ad00ee 0xe7c4c589c90952 0x255c0ed89d1058a) (w 0xd842a188ef064e 0x2dda061c8cf06a2 0x30c72883e1042e 0x1c4c74e8d491cc2)) (q (w 0x76c29886c10a02 0x150c4778d651d3e 0xd3415e84e1135a 0x91c0598d408187) (w 0x184418e8e170446 0x1c8c4f4877510aa 0xeac37887cf0faa 0x124424281c7113e)))) (q (q (q (w 0x3cc42be88ad08ea 0xd341b083510186 0x2744162898b1392 0x233c0ed85310d82) (w 0x23bc19389571aca 0xaf427089ad0a86 0x227c1f684288167 0x39441f883f70542)) (q (w 0x18fc75e8b030ab2 0x2704394858d0bda 0xc6411082290d26 0x1f3c4f489fd063a) (w 0x35944ab80b3074a 0x150c477832703b6 0x26dc360807b043e 0x1144e882c50076))) (q (q (w 0x26b4491839f0206 0x2b1201dc2bd09c2 0xcac4b6404590ee 0x2ce15e803b00f7) (w 0x233c0b7808d0359 0xf9c4db86c1192a 0x133c10682070416 0x28d43c48805060e)) (q (w 0xd343dc87bf1502 0xb9c0858b6713f6 0x272425480b312ae 0x3a7c47785431316) (w 0x26b401d896d0e76 0x24fa046c2bd09c2 0xec4b6808d0662 0x3ba41d3403b857a)))))) (q (q (q (q (q (w 0x2ce01a83e4811b 0x30e1fb82371701 0x26947788ee11345 0x1cc42fd8d7b0dc2) (w 0x384a081c9330d76 0x13142c685571b0e 0x3c4c4d286c90be6 0x5be4d589331296)) (q (w 0x95471488710f25 0x268c10685e105d6 0x50c032807702de 0x4344718a970eae) (w 0x4d407f84c90216 0x230c499894b134e 0x9320b7c9ab058a 0x2fac11388a300ce))) (q (q (w 0x150c2a088e30126 0x3adc7098d870a62 0x269c09a84c50b1a 0x1ef43cb834d073e) (w 0x27a43e783ab0372 0x26ac162894b1266 0x1b2435d8d7b0be6 0x2cf41b98e288127)) (q (w 0x176c22d41ad85d6 0x6b44d18093134a 0x33243de83010f2e 0x374162816f13f2) (w 0x24cc4a589a7026a 0x40c38589ab1186 0x24cc07480e301d6 0x138425f83351296)))) (q (q (q (w 0x24e01d84a9065e 0xeaa081c5db17e5 0x13844d6416f82e2 0x1cc0a140938126) (w 0x1bcc14487a082e3 0x87e57b872118b6 0x29846268d890abd 0x794634857f0ac2)) (q (w 0x2c2c62942358a52 0x2eac3b48d891956 0x79463484c514c2 0x131479b82350a52) (w 0x8d619786bb0e66 0x8de49480e91171 0x24dc123c0e9118d 0x16247708ac28523))) (q (q (w 0x231214ac2290bae 0x22ea150c93501d2 0xa5215ec92b01d2 0xa4419782370bf6) (w 0xa8435d87331af6 0x2c2c770893c852b 0xa441978237052a 0xa8435d87331af6)) (q (w 0x8d6049803b046a 0x8d214ac3e71da1 0x3c444aa4235866a 0x3014664431f97b6) (w 0x25946418bef0a96 0x13e40c74373926e 0xf666b08b068767 0x2f841ec81031421))))) (q (q (q (q (w 0x40e11485310b22 0x19ac46d8d3710b1 0x226c320854b17f2 0x3354495896b1862) (w 0x1be418f83730206 0x55c19781650ac2 0x15fc298847518d2 0x2eac19b829d093e)) (q (w 0x18446e9834d03ca 0x1aec75886a50e36 0x14a42e487330a52 0x19043fb8f128207) (w 0x2c1c46687bd0bb6 0x2fca18fc22901d2 0x176c162816f1abe 0xc7c45b893d130a))) (q (q (w 0x3bc415e82910452 0xcbc7588237066e 0x8d40ab803b0206 0x40e19a80930e66) (w 0x25b43e88b970751 0xd341c18bf910e2 0x274460d88ad1842 0x3a7c24e849f11de)) (q (w 0x79429489b70b0a 0xbe473342358ac2 0x2e8c1bd8077131a 0x248c08c808b0286) (w 0x1cec6ba81e50a52 0x27f45ac85988117 0xa463c987911052 0x7043cf86491519)))) (q (q (q (w 0x954021825b0ea2 0xd3c1ad8291167a 0xb1410685431e1a 0x1945dd8b0884b7) (w 0x46404581431382 0x7944db893f041a 0x1cec4b682c51842 0x23bc19c8d7513a2)) (q (w 0x27444b68c2104b6 0x12fc11a8d750e76 0x3a407180eb119e 0x24c01d80dd127e) (w 0x40c4db898b1392 0x14a410f8a7a8117 0x2ce464f421f8712 0x14a43618c15032e))) (q (q (w 0x79410f87370712 0x22c049803b01ba 0x1f3c0b581a0843f 0x6f43df89e90f12) (w 0x133c04883c682d7 0x1e1c39288ad034a 0xe8c53087cf03d6 0x1e7c02283611d3a)) (q (w 0x88c17687511382 0x301c49782270452 0x27240de814702d6 0x42c18a85431316) (w 0x3a7c47780918212 0x51e198896d0ac2 0x1a3c3758b110b29 0x27f4414872b18be))))))) (q (q (q (q (q (q (w 0x1f3c3e886470c92 0xb142a183ab151a 0x6f40a389d11842 0x3a7c477833112da) (w 0x24c2b084a9097e 0x39c04589b71316 0x40c10f88cf01c2 0x192430641478076)) (q (w 0x1a3c37586ed0c8e 0x27d4395872d021a 0x88c306416b93fa 0xc7434a82ed044e) (w 0x13242a0853d0632 0x1f444f4882902d6 0xb14070816f0f9e 0x1cec4e8896d0212))) (q (q (w 0x87c46781470e6e 0x24c01d89b70116 0x22e081898b1392 0x40c04985611d3d) (w 0x27042f68b98828f 0x3ca45468ea50c7e 0x22b44b682c50382 0x14c41a6838313a2)) (q (w 0x15fc64a849d093e 0x14a467681e50b0a 0xec49f80e9119e 0x1b0449180930ac2) (w 0x40c0a388ef0116 0x1f3404888ce82d7 0x2bf4760896c8123 0x39c07082a50122)))) (q (q (q (w 0x23dc24e88cf0d06 0x12a431387cd0bee 0x22c49180930076 0x40c0b5814711de) (w 0x2ac449781088123 0x3863e789e913fa 0x15845cb82c50756 0xcc44b640e78a86)) (q (w 0x5ac04889d101ce 0x40c049814711de 0xb8429880968123 0x1cec4b682c50232) (w 0xce40f2873713a2 0x3c840d140978e76 0x39e360858d0bda 0xb147a18b1b19a1))) (q (q (w 0x270407383388213 0x79404b88ef0212 0x38c07588cf0a52 0x272401d893f01d2) (w 0x1cec4b6808b1316 0x24c048873713a2 0x28411d40978206 0x195c1f884730ab2)) (q (w 0x26341f68019090a 0x394472e8d851746 0x16342f68ebd1606 0x39e19381db0d82) (w 0x8a4084c26913e1 0x270432085db028f 0x1f3c55389fd01ce 0x374193895702de))))) (q (q (q (q (w 0x3594467896d058a 0x33842d182f281cf 0x13e40a18413081e 0x22b424f8f3100f2) (w 0x133c1d583e70382 0x42c4fa87650f9e 0x7941c489570322 0x150c3608529064e)) (q (w 0x3840b7416b91de 0x23bc2a1816b119e 0x25b4162809701ce 0x24439b873b13a2) (w 0x12a404981030116 0x35a01dc03b01ba 0x6ac6c2408b8e62 0x6440cb80871e62))) (q (q (w 0x76c07b83890a52 0x24e2428db88123 0x24da04bc4e30075 0x2692070c9350baa) (w 0x308c13740e794a2 0x2352081c6c315fa 0x29e4769416b8032 0x1ab434f871e8343)) (q (w 0x24f42ec89368347 0x87e08b8e76834b 0x3aba11ac0ff13f1 0x96e1068a811052) (w 0x3c04148ca811941 0x241c62942bd8bc2 0x954021823085c3 0x1bc4e74231967a)))) (q (q (q (w 0x4a611c83f70252 0xf02124c2490611 0xbce1c18edb059e 0xc7e2a8809b0369) (w 0xdce1a883610f45 0xd9e1aa83670f45 0xea61a683a112b5 0x322a1e0ce4d1701)) (q (w 0x10bc3bf43c78f82 0x1ab43718e7287b3 0x2b0400c43e98d4a 0xd401780b8886b) (w 0x10f60e88e2e805f 0x18a22dc223160d 0x18e1fe85cf08e2 0x30d21fec0950171))) (q (q (w 0xd3443844bf821a 0x1e9463e455787aa 0x37c07287568b43 0x172601f88948b47) (w 0x34221b3c5a306cd 0x37dc5de45a38d82 0x195e1738bbc8c1b 0x19ae19b83351255)) (q (w 0x20e423e80e50ddd 0x1ee43de8a810f2e 0x1184344469985ce 0x18bc13f86888e17) (w 0x250c1ae88b884ff 0x1d5e3d5847c8e1f 0x1e64599898308f9 0x8344138e251062)))))) (q (q (q (q (q (w 0x1d6e11482e70bae 0x21ba3b4c6f11955 0x3484184477587aa 0x160423686888f0f) (w 0x121c20945818916 0x1da63b4895c8f27 0x290a3d0c4850af5 0x315408147cd8586)) (q (w 0x1fae1b983a68207 0x1fac3fac2b50755 0x389411f87e28fd7 0xb46168826e8fc7) (w 0x20a479a86410fc5 0x21544318aa710ca 0x37418447e390d6 0x1fee03c840e8fef))) (q (q (w 0x27123fec22904d9 0xaec1d648019276 0x17b420a482786c2 0x41608282de9137) (w 0xe9a16fc4891289 0x122474c492f9c52 0x84011859a9277 0x110c21f85a6928b)) (q (w 0x256e06e847c887f 0x275a4aec1eb0af9 0x42c4fa497986ba 0x124c0074a118a86) (w 0x79c6a64a51890e 0x29ee1a6897694f3 0x40a560cbbf0285 0x3bba561c26b04ce)))) (q (q (q (w 0x1ce44b64ac78e2a 0x72456c4acb8e62 0x72c4474acf86ba 0x2aac73d4aeb8392) (w 0x21c64388a429557 0x1b5a521c1211481 0x177463b486790ce 0x273257bc6050c06)) (q (w 0x337c40088c91aea 0x1f644f6885512f2 0x23a444688851112 0x1804298854f18ba) (w 0x17746db48018c0e 0xf9c1f989bb15f3 0x139c4d3880109ae 0xc9c195893912ce))) (q (q (w 0x272409086050c06 0x2fd2302c951065e 0x1a8426a48018ca2 0x2c6e16289129617) (w 0x1712302c6051331 0x19740a54b2b8be6 0x52e12e841b0926 0x25bc4788883008d)) (q (w 0xbb430d87009673 0x16342e38221062e 0x14fc49b863f126a 0x1ca471f808f0a8a) (w 0x24f437289db13e2 0x27ac4994b598e7a 0x27a44fe89ed16b2 0xd944eb87cf0fa2))))) (q (q (q (q (w 0x7242898b4896b3 0x24ac5b0c3650a27 0x39525b3c335066e 0x18418e823b01fe) (w 0x16342e285c70442 0x23c298863f126a 0x27f44f689db0e52 0x24dc3e787d113d2)) (q (w 0x1b941628cdd074a 0x24cc39e81db127a 0xd945ac88d716ce 0x22dc495894113c2) (w 0x1b7c19b86d9026a 0x36425acc335065e 0x2dde5838b678446 0x4d4381816d0f36))) (q (q (w 0x81c4f687cf13d2 0xc1406f83030416 0xe943e88a8105ce 0x1ba45bb4b97858a) (w 0x27a409a80df172e 0x82c10383050f9e 0x1f4454082e70606 0x337a374c2c5074a)) (q (w 0x16342d486e50c22 0x81437488c5118e 0x1b7c36d8303187a 0x27b454082e70c1a) (w 0x1f3c4f487850fa2 0x1ba644182c5074a 0x1cb415782b11781 0x2e042e3863f171e)))) (q (q (q (w 0x27e458380ff0442 0x23c44e1858d03b6 0x1b6437489b9135e 0xb9c306865f0dbe) (w 0x1f3c4f4878513fa 0x2d6444182c5074a 0xb9c42088d08db3 0x220c1d287d11502)) (q (w 0x4042a2830a8dd3 0x1b944fc89db020e 0x1d443f34b7785ce 0x5243ce47e7826a) (w 0x1ba461e8b76972f 0x27f454089ed0db2 0xe943e787d113d2 0x2d644418135058a))) (q (q (w 0x230c39e88cc8db3 0x26bc39e89d28dd3 0x1e6c1038b6696ef 0x5cc3e78ad915ce) (w 0x37c173816d02ee 0xcfc78a416d81ca 0x59c11387c11666 0x1d845a487b710fe)) (q (w 0x1b9417380df02da 0x5a43cd877e82cf 0x337c276845d0876 0x21fc4ed87290ec2) (w 0x2ccc15a82bb13fa 0x2b6c1828f2f0f56 0x27140b3c6e502ce 0x59a0b4c2e70e7a)))))))) (q (q (q (q (q (q (w 0x1ba45bb8169134e 0xb9c44181350db2 0x198466f416796b2 0x2ccc4fe887f0e52) (w 0xb9c1828f2f0f56 0x1e0c6e841698dca 0x255444182c51172 0x59c4a5873d12b2)) (q (w 0x22c20b3cb59065e 0xcdc59c8513008e 0x5b60b38b591106 0x16e410285870b51) (w 0x5ce3cb8839049e 0x9ba0bbc1210649 0x6c46be834505ae 0x122c5bc831f0136))) (q (q (w 0x1784334431f83d6 0x18411d45138c26 0x1c1a330c5c70b8a 0x3a428c8305145e) (w 0x1a9c57d46d986d6 0x5f40ad46e98d36 0x5f60d380d10686 0xa3c144817b0079)) (q (w 0x100c20483cf04c2 0x1b0426a87a90c72 0x5f438f87210d36 0x19b20bdc0d1034e) (w 0x190416483ab1cde 0x257c4ce88a1132e 0x12740558eb10d96 0x1c6c30884751af6)))) (q (q (q (w 0x147c69f417d8d76 0x5ec135815a834f 0xc341c6417b81a2 0x2ac6dd83430b5a) (w 0x1a9c20184070e3e 0x5ec26c84d70d36 0x1bc420f84af1a5a 0x7942bd849d034e)) (q (w 0x217a0bdc51f0afe 0x1a6c38f834d0bca 0x5042084639933a 0x16342ce859f0802) (w 0x109438d80ab0d72 0x177c4bd459d8de2 0x1b0436189951262 0x442ce459f812e))) (q (q (w 0xd0c1c6815b05ea 0x1bc420f871f1b76 0x1bc431c859f09f6 0x23041cf81b90a3e) (w 0x127404b899d03ca 0xeb42f2876682b7 0x1c7c38d834d0c22 0xb240ad84ff0d42)) (q (w 0x1bc41cf817b133a 0x69c23a857f0372 0x147c2bd849d012e 0x369c0bd8a9082b7) (w 0x56c28f857f0ac2 0x369c0bd415b812e 0x15ec24f815b1142 0x1c7a0adc0970a3e))))) (q (q (q (q (w 0x6e435d817d076a 0x5ec4cf417d893e 0x15ec2bf86f102fa 0x147c6d3815b012e) (w 0x5ee74a89f882b7 0x8f20bec95705ce 0xe0439041a7838e 0x15240ad423d8c5e)) (q (w 0xd0e04b893082b7 0x135201dc03b133d 0x15343d0438187de 0xed64148c58871b) (w 0x1a2227dc2690e51 0x15341c0459d88d2 0xee61dc87208703 0x339a2cfccc507a1))) (q (q (w 0x31e446546398a9a 0x3c6558e21079a 0x23ea336c0150032 0x38344da862d0772) (w 0x178c33685251756 0x174439d85e50bba 0x267c2f189948773 0x1d9e3698d588e0f)) (q (w 0x173a3cdc0971901 0x1b3c26a87a18d66 0x23ee35984d48f53 0x2862548c54d19f1) (w 0x1a6c5854a198d36 0x2ce669984da9617 0x8a43fe8c6f0635 0x1f0459c86cf1046)))) (q (q (q (w 0xb9c36b886d10c6 0x32ac1988e230772 0xcdc44f832b1c36 0x6421683d118f2) (w 0x56c5d5800f002a 0xee639d81ed0c72 0x8a47118699160d 0x19b471b833118a6)) (q (w 0xee432f8d751396 0x5470d8c79079a 0x18e4216800f0032 0x1cec0f6815b1756) (w 0x1a9460943b98656 0x286453a871a8d33 0x13d42ad49cb8d32 0x1cb253ac4d709b6))) (q (q (w 0x35025bcc5390c8e 0x1e7a5ccc36306a6 0x2712139c2730e12 0x1d243904bbb9832) (w 0x20dc45485969783 0xdf444288871052 0x184c2c48df10c82 0x22a6335893e86fb)) (q (w 0x3c925ecc079112d 0x1abc6124bdb86d2 0x9dc1274beb8d4a 0x10cc13b877e97df) (w 0xdba219c671049e 0xafc3bf851b058a 0x49c06d436f8866 0x1352219c4b105f2)))))) (q (q (q (q (q (w 0x1ca25fac3cf07a2 0x1b9466648819102 0x202c4c888d497f3 0x2f461ee8bd097f7) (w 0x257a602c0971291 0x211c3124c1189c6 0xd7402346258f4a 0x30662f585ac9827)) (q (w 0xe9260dc35f008d 0xb1466e4c2386be 0x1a063408308984b 0xfcc0ff82030b95) (w 0x35a61ac9090d9e 0x148421640d78e7a 0x80c0ff8bc4989b 0x2b9c79d890c978b))) (q (q (w 0x2084173856515ea 0x249c1af86e5065e 0x17ec19a8a2b107e 0x3400b86411036) (w 0x208441182290026 0x3400b832f103a 0x5c40582030026 0x1e122b2c013001a)) (q (w 0x20fc41088231b66 0x1b9419a832f103a 0x4c00680170406 0x176c1344c558aca) (w 0x17e4515891f13e2 0x20e4446855d1222 0x8a43c287bd0f82 0x20fc410881d1046)))) (q (q (q (w 0x341018335065e 0x315449380170026 0x17ac73645658aca 0x1be469289110d7a) (w 0x247c10181fd04be 0x5c197882084bf 0x2bfa62ac013001a 0x31761068c5b9dca)) (q (w 0x20e44bf4c658fe6 0x316c3de82bb069e 0x31541068785077a 0x4c19a883f1016) (w 0x2bfa62dc017001a 0x249c1af86e51102 0x171c31f820d012e 0x245436485ef18aa))) (q (q (w 0x202c10181ff18b6 0xcd441f85651212 0x5c00680131246 0x171c33a8d7a9103) (w 0x17d42d481ff0d92 0x316e10186bd03fa 0x1b943808c1f10fd 0xd7c62d882318aa)) (q (w 0x16a43088627124e 0x220448886bd0bea 0x20fc405820303fa 0x340098923066a) (w 0x22340844881802e 0x176c3de87c11072 0x315460fc2290f0a 0x4c19a883f0c82))))) (q (q (q (w 0x220448f8017001a 0x17ac1e04c559246 0x97c04b89268783 0x20fc4408c55122a) (w 0x248c2b28909066a 0x4c00680171016 0x159631385a284bf 0x1ca22d1c5271899)) (q (w 0x31363728881943a 0x144a407c80f0a8d 0x1fcc48f82c50ec6 0x3400b85ed0be2) (w 0x138c61a4c558026 0x316a62acc5518b7 0x202c48a8c550ba2 0x3156009800d002e))) (q (w 0x1f044fe8e751041 0x21b443180ff0242 0x196c23686d709ae 0x30d41f985d10be2) (w 0x31544938097103e 0x3400b82650c7e 0x62ac9150026 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,13577312605488242360385),(3,6287759922768080307516895232311300),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1333122667527708677),(22,9003056068993060249733),(23,7674732831760427630725),(29,139104865665144),(34,9445818460258180915382),(35,436884902009806879),(38,1468220762757849127),(39,130868802688602808906743815),(44,113260906021007),(49,609136323133350497794323972231),(53,79792683055667943508590596),(58,112713230590085),(61,136351723749440),(69,1139547611298930919),(70,3468280652822080651284),(71,14020088513050473963580),(72,626465669482842570164756783236),(73,1013430876330262687),(75,2072663),(82,981897982156251301),(85,633901773896676373164203933905),(89,125358017388685),(93,9187550532977523703905),(97,1121523316177625223),(99,1026938368556441637),(102,102266796662933),(103,4464621029774571315217),(107,1121530463808970977),(108,14363025563),(112,8486529193585601749044),(115,8486529217774857560160),(118,25233924209),(121,968373436358566035),(129,77380587593326032837787810),(130,14647106643980540108804),(132,115465624150921100235956262),(148,1040432129908023431),(154,67),(163,115465624150921100235956279),(165,8892375605099149762725),(171,140754200355045),(173,1153060607929049303),(174,1013431976714674336),(176,1139540463197888669),(179,9482761497892474323009),(180,37783101119884784887570452),(181,65894058146376852752597022),(182,9482761497892609032257),(183,1441187618107924501),(184,720658413684662405),(185,70620186768394771444939570350729330726),(187,9076766462650871070886),(188,36875853429412795251048468),(189,2398324456702160904214),(190,74960115971417532077940758),(191,71780786478927096825868539432771166214),(195,237502900961340),(197,66800826099900788803485832),(208,1080990369707925609),(209,1153060608063275196),(210,8855473082259047522356),(211,4464580475936642932753),(212,6641530496802959663136),(214,402913099930017104502027388348659302285316),(219,549711270910478344306795102350),(221,1135024764445753439),(223,4464580475936307404817),(247,9445746396615688069265),(249,262474119626695511910847709250),(250,218259904036963),(251,224307217989731),(252,216060880781411),(253,77380144848956866029813934),(263,1603338648727339013),(265,11363649242107861958661),(268,98967590576260),(269,125356406571173),(270,125355869642884),(271,810735354235617332),(278,549495783079452719),(280,3300910480223486312211331500863461071377514532),(282,170434436194357),(283,819754098697355285),(285,100067236438150),(286,9445872508950931841197),(291,1035913683047718933),(292,11363464594523072659465),(301,1032519373351505835929488498708),(303,12886237304),(305,15975173134797291036722),(308,13208422760010325221414),(310,15237519568823500128294),(311,102266259734690),(313,8032775134194596109512938606673952),(318,73753182904656193364852913),(319,77380587593335930254500013),(321,9445818464106941382829),(326,8744747577974843482260),(328,15385071003414905135124),(330,114362363207689),(333,1008926177124515936),(334,1153045214430625949),(336,1026919681556774933),(342,8191345248616664244371),(347,1387177408666705956),(350,34156213174253778937184276),(357,277330607695589446404865884176),(358,869296994543485073),(360,8892168410377017901201),(361,1612350795918647351),(367,1044962121035686024),(368,5192923325111779765714608624762980),(369,123160269340830),(373,4169419059958542409775),(376,75566940623001156505231541),(377,42540427918934616874873131766857859229),(382,837769598330101906),(389,34714098371530974360876913147404806476809793323014),(391,9445872513900143747260),(399,4888617854600751663623987992338568),(400,9445872513900546457788),(414,7707625167041847724932197085708316),(415,15975429839976319565850),(417,139102583685172),(419,1031438677165801605),(420,125909182636167),(421,348490686990447881973653780134568473649309),(435,262463237855265752723526688774),(439,18481602077245201230016834337777718414318681773814201830457382),(440,307041168527758110209454997532),(441,14905446628856040898589),(442,1139516821281816738),(443,851279847053607069),(445,1139514621251829917),(446,4612194982366798454878),(447,108312969494662),(448,1108009217821393103),(454,1153045214430683343),(460,505137571515252641315635175556),(462,63475357754257671850197139),(468,500937686014194698329746387982416809009185),(473,67405731997284298554245260),(474,15385071003415039746116),(476,139103322169537),(477,163284389388341),(478,463926290647785520),(479,1157531217173840008),(480,616568497357503289397765062822),(481,1008928925903593630),(482,1108007568822427798),(483,20871856222),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(492,507587455961990950708201242668),(498,125358017388676),(500,1720513061935964326),(501,1468220762757849094),(502,68010157747890537482051728),(510,62870046294216368882516103),(512,1035945575865442438),(524,15053020595190753755202),(526,923326993851793540),(528,6247608628430823146992894694826004),(529,932334193106534532),(531,8117414157133750182035),(532,986377388634980484),(533,175928370536465),(534,119860593524899),(536,114861087508177387602452557),(537,968374535534575763),(538,75566055071188231870718099),(540,484580867950477526198262923972349360717860),(542,626464157218677831915835392145),(543,9003056068993060839629),(554,4058747622506614882342),(555,13577312602189103489072),(556,122060220588179),(557,170427993727023),(571,123314603042287727034376258),(574,1387164214124494868),(602,14094699632680401018900),(607,1396163716932059143),(614,25994340227052891329839108),(619,122060220711062),(622,1153045214563803169),(623,70126220933327874010955926),(626,127557308653639),(635,623996137740767002339090776239),(637,14094924821460815765542),(649,13577366650333441073200),(654,2515281263158786803703400460992540),(665,14942340134597927993410),(666,1720443784515035223),(667,175926222782481),(683,15385471870511187009589),(684,1071984270166769830),(686,1612349146651205687),(690,1139543212379906212),(704,5192923329041194539364670300881056),(709,138554573168781),(711,15436906723),(718,77380144848943670346965168),(719,70125483000505182580785286),(720,277332120402588641210264829996),(721,1013431426018992285),(725,1062977070777794724),(728,6287809440369762425722977250328582),(735,72845344589573134576918664),(736,169882935853116),(737,208915598770236),(740,6247316433774291003500496737894420),(742,1044960471164297352),(755,1387164214258737172),(767,8191250673024489439367),(770,7181353014),(772,9335115478367811158180),(773,14647012061239258005510),(774,3726535069854014521392),(775,2150185509078721687468452836917285),(781,309519165997544756919495245870),(783,14020088513049668362285),(784,13429734148748914294828),(785,13429788193594314162220),(786,307042076882518952194490089516),(794,5132068668962635871980456785469597),(795,4949494796995776018053911488659588),(796,1153045214095073440),(797,1135039063399170220),(798,1135037413527748780),(807,13503521126143398363182),(810,77380144848956864553672879),(811,1387164214594297909),(812,131957436235982),(813,131957436039342),(814,131407076245678),(816,74357719601440902302056622),(818,1639378441399312433),(819,13909394532861196697679),(821,16710631476),(822,557138912068617926374031491174),(829,15503909011),(832,6247586343998958740120056403238932),(834,42540427911505465924779328036943560866),(844,138003139313814),(876,4612235516959112183837),(878,8302030215556687446044),(884,76171440408285519812329668),(887,886454532439467932373360197636),(890,74357940935341590908985522),(891,138555311210682),(893,881451091441421184915596673085),(898,1711436585126035516),(899,1117018066275606614),(900,1711436584052072507),(901,77380144857966263838302384),(902,67103463518288104782012566),(903,7084369465202650300469),(912,1153060608667254972),(914,3383639),(922,14056927951404959326309),(927,4612149942519683538997),(933,1153045214430625985),(934,67102393472023290916814995),(935,212945636062480596847296561156),(936,1787965337157812228),(937,9187541525778134745284),(938,1751958533056086060),(939,1855538575371026452),(940,3318039),(941,486445391383289909),(942,7748447747163028619411),(943,15385147558008749203476),(944,208915598639164),(945,24764162152),(946,188572552847382),(947,118211594469559),(948,5192923329948036491539030673555568),(949,1769972931565568044),(950,999917325514866823),(951,864795044384989340),(952,3318025),(953,77380587539282836839481501),(954,13134969048988400787509),(955,114362498449541),(956,208915598770267),(957,3252503),(958,8302030241949530955840),(959,262470492037476332793191841836),(960,7748786737422262079492633850814524),(961,229256563433501),(962,170431214968885),(963,1607818055877165076),(964,3514655),(965,122060220784775),(966,3318049),(967,3252519),(969,1085495067438268552),(970,3449129),(971,3481897),(972,3547433),(973,1139530566855147724),(974,15385134029617613914138),(975,1783483730447679532),(976,9076870067984168173734),(977,1819512527466643500),(978,1842030525603495980),(979,14499618272979467206722),(980,8781690632659889864870),(982,72845455256526777146785932),(983,53174312725013603862994049607857086524),(986,115154169283443240294711316),(987,4612100382582146220070),(989,3137847),(992,3547447),(993,945862663575195233759448121438),(994,14942340130748496445506),(995,1139543210634780829),(996,208915598762076),(997,25637412986),(998,1873533183140823057),(1004,3547457),(1005,13208413748962578186278),(1007,3318087),(1008,1711436585125773371),(1009,13909390029261569319013),(1010,1067476821644779680),(1011,37782842991578435641458692),(1012,1878068121400131634),(1013,14906410421716554874909),(1014,3318105),(1015,9445872508951535780027),(1017,1026900988382969956),(1018,175926222905376),(1019,1387190602873348132),(1020,3514709),(1021,114362498449553),(1022,15237519568823500128311),(1023,4612231011163078926365),(1024,74357830281905344760897734),(1025,123709488226439),(1026,3514711),(1027,57430876234641815261855886),(1029,864771401797632064),(1030,11363649248705133125652),(1031,2150173131189928875084353894891550),(1032,1134987379439861884),(1034,29319919527915764756774934),(1035,1013430876397371487),(1036,3514721),(1037,1080944183911415920),(1038,1121523315976626358),(1039,963850593599782998),(1040,819735405523927094),(1041,1035908187637710950),(1042,1008886589873487968),(1043,1441187617906622493),(1044,3416421),(1045,3449189),(1046,3481957),(1047,1607835650009628692),(1049,197370726719591),(1051,3449191),(1052,3481959),(1055,810728206269186100),(1056,1387144422915194909),(1061,657604719426961424),(1062,11363649248705133256724),(1065,279807698323500495343442067494),(1066,3481969),(1067,100067639189659),(1069,1860053722890649650),(1070,107605761626497342771732500),(1071,4464580475937112850464),(1072,1108018014988288207),(1075,25569468520),(1076,1153045214429700129),(1079,13134568226422339960885),(1080,257522056057354327554863267872),(1082,1139543211977179296),(1083,132506655137927),(1086,15790975927630359339028),(1088,67078330368104),(1089,1134992872366907445),(1093,8892344075504718553248),(1097,9335097462319832539309),(1098,6247244621162532862840330510303238),(1101,1040457421964214408),(1102,262474118076966323544475885574),(1103,1117012568181407864),(1108,98964100087860),(1113,9224493560170953719986),(1118,8560320690527531335812),(1119,132506520920197),(1125,1085494518890414276),(1129,544992183452082214),(1130,711649014467035166),(1134,1085495068646211720),(1135,83021986971678),(1141,8855450585157538005104),(1145,37782732189509659102978096),(1147,1139543212245655728),(1149,1108010317802823878),(1150,11843372695856515293204),(1151,9335137994716412084412),(1152,1116993323036344440),(1154,563012082606768181),(1155,9445872500153832145056),(1157,1153054010859307153),(1159,307042076661112988414421516332),(1161,495449289687171103),(1163,206716307120231),(1165,1711436585125814331),(1166,41875671944170399535920279178701938843),(1168,126459139006569),(1170,1616859344019447902),(1175,122113314174702018944679968),(1181,7637744768021773295752),(1186,13134568226422339477509),(1187,562997785868541983),(1193,1139536613564719249),(1197,1387190605624811570),(1198,1013431976714698897),(1204,74357498236005667501957255),(1209,4464580473187998277652),(1211,544992733879042080),(1212,1441187618443485213),(1213,36573843258872980180303901),(1215,108202661339683947196882988),(1216,14020088513050473668653),(1217,1333122666856620037),(1218,1080990366486618164),(1220,4464621029774571339793),(1222,1116972980930379896),(1224,4464580475937112711197),(1229,138550612820022),(1236,227056332455986),(1241,123705862897680),(1246,1387144422915153940),(1251,10920963441173062778888),(1253,77380587570808036982833302),(1255,59847953106111429574983815),(1259,1441187618913247261),(1260,15034138745),(1261,25636610142),(1262,6383316631413488566420),(1263,25636356179),(1264,16710549556),(1265,34156213174254881670037540),(1266,1052373858783932617113202999300),(1267,886458763716739087168616841238),(1268,3383607),(1269,210015110307871),(1270,3416445),(1271,1071984270166614182),(1272,210014909112423),(1273,544759509646406076895413289100),(1274,227055459819542),(1275,8302039248048467902494),(1276,170427993726998),(1277,1396163716932083743),(1278,3383679),(1279,3137917),(1280,68725785403421),(1281,563000536795152415),(1282,56826191963905616159858828),(1283,41543425797410182436457304481902772358),(1284,123709488226454),(1285,13614260143428863828028),(1286,115465624137407002751778886),(1287,27716862046),(1288,227054990057503),(1289,134702322122872),(1290,136904499298368),(1291,1157562001754161216),(1292,1153060609405583580),(1293,869299742987010207),(1294,25703686248),(1295,34155954856766561480736800),(1296,819740900598718518),(1297,936835043887792261),(1298,106113677393950),(1299,1153054010859307228),(1300,4612122919274464018464),(1301,1139547611097530583),(1302,21542944862),(1303,3121461),(1304,2548021),(1305,169878237888550),(1306,3416405),(1307,9335151512112632447172),(1308,3137895),(1309,9076843046387410722982),(1310,2629941),(1311,15827743316089871400992),(1312,127008023134358),(1313,127008023134391),(1314,210015110414430),(1315,247727119113945108),(1316,114362497933417),(1317,25636610158),(1318,15385134050509878386741),(1319,1396146124611698710),(1320,132505782591621),(1321,4612077867332318527519),(1322,2629943),(1323,8080475631340185878675),(1324,7010478906672380297358),(1325,19647258416743740181053460),(1326,8191070527389791600782),(1327,549495785696714802),(1328,1153054010859290784),(1329,1387138925356941332),(1330,210014103650355),(1331,4169459613798282952752),(1332,136901411995702),(1333,136905640345652),(1334,25636487219),(1335,9445872508951536042172),(1336,139104663568436),(1337,968383332164452484),(1338,74357203016031898994720918),(1339,8855464075059792781364),(1340,1013431976714281105),(1341,851246857006358560),(1342,210014305050718),(1343,127557107761288),(1344,3416373),(1345,1153060607593439420),(1346,9445872508950931939516),(1347,9445872508949925167261),(1348,1135039063399170237),(1349,3137857),(1350,495447640419729440),(1351,810736450055700532),(1352,9445746393866841620625),(1353,88521222914112),(1354,7932955736241568268438),(1355,88517128732700),(1356,1153060607592603709),(1357,3449209),(1358,3088705),(1359,21542936680),(1360,544992733878943776),(1361,1612350795918647366),(1362,1013428126947205270),(1363,3383655),(1364,563012082740944949),(1365,7748761916058974874990371670605860),(1366,77380587593335931865440464),(1367,9335137999664684245217),(1368,25636356147),(1369,9335052421375286984858),(1370,9445872500154973159629),(1371,720662262109593736),(1372,1153045214363123867),(1373,4612194985665400447024),(1374,131407076188334),(1375,9445746390018014355616),(1376,609136625549358407283098419335),(1377,9445872508950931792053),(1378,9445818460256972750982),(1379,636377653753832155586510692532),(1380,169878237913110),(1381,1157564208629350464),(1382,4611978782643293831200),(1383,3578961113415845969949),(1384,1391681012522254396),(1385,37783433282875301464145940),(1386,34155880939183128199823380),(1387,228702781145120),(1388,2398346974700297814048),(1389,2398346974700297781268),(1390,2398346975800010735636),(1391,1711436584387518493),(1392,87970997764241),(1393,68725785722940),(1394,1121523316177952950),(1395,2398346975799809458208),(1396,3121473),(1397,702640713217089569),(1398,968387732627292295),(1399,13540387581146570522690),(1400,2271904730338006202848682145497134),(1401,1441205211434975263),(1402,549490835277103142),(1403,66527634972710),(1404,544996034964373574),(1405,623995533130310267332200071364),(1406,1139514621721690274),(1407,1387141674270367780),(1408,1139531116677685405),(1409,9335151507164830122189),(1410,108210298332288151586267174),(1411,170427993727014),(1412,1603338098971279413),(1413,134705074331846),(1414,15975308257630592884774),(1415,25637642334),(1416,279807395833728110513388732462),(1417,10920981453922841788454),(1418,208915598770268),(1419,42041825443638678169279933591151755396),(1420,4612122897831168360479),(1421,508967237542486047),(1422,8855464076159572877366),(1423,633901471333153050184327495884),(1424,100067437764742),(1425,4612235516959917572128),(1426,4464580475936642957341),(1427,945901049773373143999855468604),(1428,633901471333153050184327233708),(1429,9187586565073077551302),(1430,170434436194342),(1431,14020088513049064480837),(1432,238047958810662),(1433,3547445),(1434,7708197100478707265419444872773700),(1435,1445724207111176252),(1436,93700827786607408032702514),(1437,15302369445),(1438,10920981453923647135782),(1439,810733703222796349),(1440,75264487744079729758052405),(1441,136905640345637),(1442,563016480854868028),(1443,176480005619772),(1444,563000535318757408),(1445,175934544551984),(1446,1108003719927218271),(1447,1153054010859290781),(1448,1711436584052031539),(1449,1720442134777831503),(1450,7674566190327676371077),(1451,8855139778499468304437),(1452,1157563659410702388),(1453,14020088513050473963612),(1454,9076897086833086128283),(1455,9298023808193998979227),(1456,68725986828317),(1457,1441187618913255441),(1458,4501514520123631452207),(1459,262463237744594294381683556356),(1460,2398324453952576552982),(1461,8302025743298779676831),(1462,8302025743298712887456),(1463,1153058410180968679),(1464,9445818456959444811983),(1465,25637544058),(1466,15200680133767885266997),(1467,9482761497890326970464),(1468,210014305001551),(1469,1720442135448969310),(1470,74961887345325338613285000),(1471,1153045213624926303),(1472,1121523316177813670),(1473,3121509),(1474,9076811512392852299974),(1475,127008694296791),(1476,118210789040275),(1477,563016481458921525),(1478,73753182904656193364852908),(1479,131957435981998),(1480,66497856833789775383339156),(1481,33551491928950896100589612),(1482,208915598376989),(1483,126035017970627493184659485),(1484,2535563672459985595237813312790574),(1485,24093081710),(1486,563012082741067831),(1487,4612194981816907989030),(1488,210015110225951),(1489,87970997764231),(1490,13577312604388730921008),(1491,13208422760010325221446),(1492,123709689569413),(1493,1153060607928934560),(1494,309521885896220999690805018669),(1495,1121524412400402484),(1496,9445746393866908729503),(1497,9445818456958974943392),(1498,9445746390018416705693),(1499,9445746396066401747101),(1500,13134969046789176180772),(1501,1657456611449176112),(1502,1387164214594281522),(1503,9076843046387410083975),(1504,626472622134718654160500687036),(1505,309521886228293921513503588400),(1506,1071983719337214115),(1507,15053020599040051101762),(1508,9150670556171292041255),(1509,1013430327111630998),(1510,37783101313563760603562032),(1511,122060220711071),(1512,1080976623732203625),(1513,4503148070054836992469201363058833),(1514,614081130122138649675026276472),(1515,1711436586065297437),(1516,98965240840208),(1517,1387177408264028205),(1518,1044962121102721159),(1519,963870386419851397),(1520,131951059542065),(1521,562997786203906077),(1522,562997786539450397),(1523,66497856797758229383905413),(1524,15237573608719084118071),(1525,210023566991510),(1526,1135039057157390385),(1527,10920940899535627329574),(1528,1085494518890414216),(1529,4169432591650762711078),(1530,74357129229031411410845828),(1531,115461492611737123309273182),(1532,4612194980714980540464),(1533,3894613877084271639452137652977693),(1534,9297978754048064987190),(1535,9298194926832661831741),(1536,9297978755151536250903),(1537,77380587570812985120686244),(1538,139102583701558),(1539,1396163716931960863),(1540,7047444454062500708488),(1541,8523395679379461947524),(1542,1333157305902301220),(1543,25636380763),(1544,117660630065216),(1545,436884901539864605),(1546,594282856124500891624589729940),(1547,1441214007528095776),(1548,75264635322576059558822052),(1549,563003284097769503),(1550,7932901679850289528979),(1551,508967237945057333),(1552,136354743591017),(1553,1441220604597805104),(1554,563012082741026876),(1555,13208337187768711561271),(1556,210014103674911),(1557,9150589481488032718968),(1558,136901277777972),(1559,886440029462144617835840471141),(1560,981897982156210240),(1561,170432557146150),(1562,127558852304982),(1563,7674638256169058181253),(1564,968383331761438748),(1565,122060220391559),(1566,208924121587772),(1567,1711436585461653564),(1568,968387732626989206),(1569,1153045214430232721),(1570,1711436585461653596),(1571,74961333834901890245099640),(1572,115465993126336620609208367),(1573,1139543212245418148),(1574,68727597809768),(1575,1603340298196131876),(1576,108210298305266001851637798),(1577,1026940575633997924),(1578,1076465874997551206),(1579,98966516703367),(1580,13134568226422474448964),(1581,127558852305017),(1582,463926290983346229),(1583,25636356155),(1584,130857387729111),(1585,122060220710935),(1586,564544788650871282852725973045),(1587,123158255108150),(1588,1153045214430617760),(1589,74356870862035935812698271),(1590,118210788769887),(1592,118207567093831),(1593,118203875909655),(1594,25636487227),(1596,8043748802220791185540),(1597,2271899778577775274351287710793772),(1599,1441220604597854240),(1600,981902380337037398),(1602,118211594346631),(1603,4464580475936307404829),(1604,549490835948273696),(1606,9335169515514481582200),(1608,4169387534761150644246),(1609,3800484181233130405896),(1611,1612345298226110519),(1612,1085494518219407496),(1613,122060219670551),(1614,1117025213370474616),(1615,76473782561670216627486877),(1617,31435871780650792790573078),(1618,8228216242957416915008),(1619,633901773564567400001813487778),(1620,1135007168165814326),(1621,1080983771162443888),(1622,176475307655190),(1623,1044949476517675141),(1624,127557107327109),(1625,1715907196182986784),(1626,127008492937366),(1627,1044949476047986823),(1628,1044948926292172936),(1629,1044960471164190852),(1630,544992735825158182),(1631,74357498236005667501949062),(1632,277331515939669825596911108140),(1633,72544109475056877080543368),(1634,127557309087877),(1635,8560316185279173542020),(1636,2398346975800010866710),(1637,3800322043399737966614),(1639,122060220588167),(1641,8412652158497523302532),(1643,66498484090639526938181777),(1644,72845455265533977341075596),(1645,131957436063918),(1646,4612194981814492168240),(1647,14020088513050138124341),(1648,981886983952621719),(1649,515044718053547161499015979150),(1650,106389051217826614702506001),(1651,1153045214564835488),(1652,1153045213557817503),(1653,549707643026093256057979797638),(1655,999917328669073543),(1656,1035950524204638342),(1657,76473782561672966145056988),(1658,15237506058024617820215),(1659,9445872513900143747292),(1661,1108009217821393055),(1662,8892375604549394137252),(1663,1108007568553951415),(1664,563003286043926557),(1665,111225344855152483302383633),(1666,950348591616041092),(1667,73753367372096930460377261),(1668,9003096605238333579428),(1669,1121526065091354820),(1670,93702007797178551429742610),(1671,1121527164602982497),(1672,9445818463007429894320),(1674,1153054010859307168),(1675,170431214968854),(1676,1040449725517054102),(1677,3088695),(1678,68727597760606),(1680,2924853),(1681,9335137998564367016093),(1682,563012082606809141),(1683,1121520017173348545),(1684,131956831281231),(1685,2398346975799809409046),(1687,68723839066141),(1688,1387141674270367764),(1689,170434436194354),(1690,1071984270166909094),(1692,11363487112521276694548),(1693,981889732597473426),(1694,1135030815786934396),(1696,262472003526792244406432153644),(1697,1108003719927685270),(1698,1441205211435073565),(1699,1441205211435016221),(1701,8117414157133615865989),(1702,1013431976714305681),(1703,1044962121572974728),(1704,14020088513049064284205),(1705,123709487833223),(1706,122060220711095),(1707,1135012671898681519),(1709,87970997764229),(1710,4462669916623847844076646281920645),(1713,1044960471835836614),(1715,1013430876867518624),(1716,1071984270166999255),(1717,4612231011161266708509),(1718,1044953324808372359),(1719,1387141674136125469),(1720,19932323944),(1721,9445872513899338244253),(1722,139104395993245),(1723,209461327659056),(1724,107599010140684363212816420),(1725,140754200461543),(1727,1157564208629153856),(1728,8117414157133615906949),(1729,9335178535360133824573),(1730,87421241950353),(1733,1121523315238346888),(1734,74357498236003469619675318),(1735,14899929223),(1737,28411786127989469291429910),(1738,609139043437913678975786860679),(1739,70126220951342272520568966),(1740,9187577559523157352663),(1741,1108003719927611527),(1742,1153045214564941981),(1743,75264192600716641195188359),(1744,86441664383082863341518865),(1745,20871848040),(1746,140754200354951),(1748,27649843304),(1749,197366028582950),(1750,25637412989),(1751,1044962120297414791),(1752,1013429776952729733),(1754,24093073512),(1758,27716984926),(1759,1720497661390233703),(1760,118209647952019),(1761,2398324456702026686484),(1762,1116979029250982008),(1763,132506654990502),(1764,61147003104702867452716371966354128924),(1765,1008926177124515961),(1767,175929444278332),(1770,12080947341),(1771,1441187618443624493),(1772,1711436585126060123),(1773,210015110439015),(1774,28253823080),(1775,563012082741321776),(1776,7748189990480797316851808225034271),(1777,549705528586604144961552375943),(1778,10921017483819506597896),(1779,1387164214594281492),(1780,60150036978055297937506438),(1781,207264250519590),(1782,1387137825308385300),(1783,1711436585125765173),(1784,1720443784716410974),(1785,13134550210374361653293),(1786,15089914069593136472110),(1788,207272907956279),(1789,127557309087889),(1790,262474420603564631530274086916),(1791,1441220607819128877),(1792,1697914241036107831),(1793,13909813387965023838246),(1794,15237560097920202006581),(1795,13208364209916567142455),(1796,115465624150921100235956294),(1797,9482765963555997745204),(1799,9482765964655509372982),(1800,9003096605238333579460),(1801,76473118411324069168709764),(1802,68010231742057156204273716),(1803,13577312604388730732609),(1804,815240053776629790),(1805,981897982156128310),(1806,77380587633871627314897093),(1807,1135026966690889852),(1808,1035947774888738918),(1809,981897982156111924),(1811,114859316620739711664037924),(1812,14905446628856040955950),(1813,344407298648360227072717044857660658319505),(1814,1008892638194090080),(1816,123705863176220),(1818,9335047910077265846336),(1819,981897982155915292),(1820,11363649248705133297709),(1821,123705862881296),(1823,210014909112367),(1824,8302039248048468779060),(1825,1157557610485874752),(1826,14094753691269427855407),(1827,13577312604388730470447),(1828,262463237744585288282276012038),(1829,945817323322278858333910155308),(1831,1013422629388877957),(1832,1116980128896811128),(1833,9150598491985956544632),(1835,9150598490336890331256),(1836,9445818456959310102673),(1837,9335137992517052792977),(1838,9150598493085333971064),(1839,76473450434699699634307231),(1841,9335178533710396661980),(1842,13208422761659592663110),(1845,12618469214426065682454),(1848,9076843046387410321519),(1850,1720545489340260374),(1852,1013431426018943123),(1854,74962182511230070920511590),(1855,132506520756388),(1856,9335065932723052249140),(1857,210015110225943),(1858,1080987616432488476),(1860,9150598490336890830968),(1861,309517049787010571166598676524),(1862,1301598570319036460),(1863,1387144423049437213),(1864,9445818456959310471328),(1865,9445818463007429730480),(1867,614081130122143153273781026832),(1869,34154552751089074196103185),(1870,9335169517714511872120),(1873,136904633532470),(1875,8117288054694178029629),(1876,9335151509363719110844),(1877,1121524412534521910),(1878,6247244621162532862840329503670278),(1880,140754200477925),(1881,73753035317191151109456005),(1884,2292187139941215097370564656316460),(1885,136349240860792),(1886,1044961022799421573),(1887,74357498236005667501695111),(1888,77380587593330981445533858),(1889,1026919679208005684),(1890,1080962874736451636),(1891,1080990362527146086),(1892,1400676115739500597),(1894,74357793388417197140197542),(1895,1139547061609234532),(1898,9335065932723052347456),(1900,127557309087879),(1902,27716730931),(1903,468430992873807925),(1904,56631627276341),(1906,169881459154997),(1907,463906499438485533),(1909,3468280652822214918176),(1910,77380587593328781549625396),(1912,9335174033410109513908),(1914,9335151509363181977757),(1915,1071984270166769703),(1916,1044962120431427623),(1917,549700692145365843807275499662),(1919,463926290647785492),(1921,9187559474197489819701),(1924,594274090083926924079702048904),(1925,2150098845719558045365482201071620),(1929,508963389050380341),(1931,75264081699513687138377782),(1933,1153045214430208095),(1935,76473745582598280105418804),(1941,1004404982089474194),(1942,3468280652822080782356),(1943,2398346975800010866708),(1944,123709958094993),(1945,1121528813467713696),(1947,139104932913377),(1950,140752589545631),(1955,136904230830134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe25e2c3f31789 0x138c4844c6f858a 0x2f1662a8915178a 0x2c5a62ac4e304bd) (w 0x4c006801707de 0x177470086d6962f 0x153c26b83e718ef 0x17744108bfb0236)) (q (w 0x5c009801b178a 0x139c486401b801a 0x1dfa00dc34d0036 0x145415a82bb05da) (w 0xc5c626845d09da 0x27f44ed8761074a 0x218c3ec87c113da 0x249c36b886d10ca))) (q (q (w 0x1774114801b0712 0x7f41008313069a 0x207c5e289191206 0x23d412f8c551016) (w 0x5c009800d1042 0x31dc70186d68037 0x207c5e281330452 0x5c009800d1042)) (q (w 0x136a5fdcbc50bba 0x8a43ed83e7165a 0x21b443187c1154e 0x1a8436287f30dae) (w 0x20845fd801b0d36 0x4c0068017103e 0x2f1447a85dd18aa 0x6e47a832704be)))) (q (q (q (w 0x8fc2fb84e50b75 0x379c18486951222 0x2b8425080dd060a 0xb0c162884b1036) (w 0x2a9c1d383a50372 0x21b443187d91666 0x1774090835f0dae 0x16ee00b8013001a)) (q (w 0x240c1ae80e91d59 0x18cc2d749119232 0x1b0410181fd07ba 0x2c5c257842c9233) (w 0x2c5e48c86c107de 0x10b4596c5550735 0x2c5c26d84d7095e 0x246613582651232))) (q (q (w 0x9941f78b2d09ad 0x38e45c94b1784d6 0x2ac462f872d181e 0x21b44318b3313fa) (w 0xe6c2a786d7121a 0x202c481826b04ca 0x14c4009800d002e 0x1fcc2ee84d71207)) (q (w 0x2f142dd89271232 0x7fc0bb81211016 0x3440f86d30402 0x33aa596c0170026) (w 0x1c8c22881850102 0x244445a852b039e 0x124c31683d50456 0x2a9c40d8b090fb6))))) (q (q (q (q (w 0x19043268b331052 0x1a84436886510c6 0x136436b8af90d5e 0x2cb41f3839b1206) (w 0x17741358265085e 0x249c48c87f30b12 0x2c5c5e2880b0b76 0x7fc36981770242)) (q (w 0x5c006881f0402 0x154c1cd45bb8026 0x2c5c2dd842d078a 0x1b4c0bb826b04ca) (w 0x207c090820103fe 0x8060098017001a 0x2f14135c22911a5 0x4c00682011042))) (q (q (w 0x149c0ae4201802e 0x38c075800682bb 0x80400d439b85ce 0xce200dc25f18aa) (w 0x182a100c2ff0daa 0x11ac0d8425f81c6 0x6a2ddc4d719d6 0x9ac491860b866e)) (q (w 0x22d62eb837c8fb7 0x34410832b0035 0x1f6e3ed80170026 0x6c3ed833111e9) (w 0x234e4fc883e8fb7 0x24542f986c91d99 0x99410181ff0fb6 0x240e273898c84cb)))) (q (q (q (w 0x3400b865f04ca 0x190448942658026 0x16da48cc2c51223 0x316a026c5b9009a) (w 0x27b458a49238bda 0x27943d84af990ca 0x9424f2c2e70f56 0x77c5d84b178776)) (q (w 0xf0636483c083bf 0x19a2596c4410afd 0x174c32086e51416 0x138c4c64a0b8c26) (w 0x5c006860b178b 0xcc400d4bfb8026 0x2c9e3728b2698ab 0x1fca62dc5311a39))) (q (q (w 0x245449389231716 0x99448687db0772 0x2fec40f8c55107e 0x5c006860b131a) (w 0x2daa132c01b0026 0x4b45e9460b893e 0x2e2e36584d49247 0x3cc2552c11b1549)) (q (w 0x127c2064bd38a52 0x27d443186d70ba2 0x1ccc24f829c98ab 0x4844108c55113e) (w 0x108c1e7842901fe 0x14a413283cd083a 0x287453e4c7d8a62 0x263441185d91907)))))) (q (q (q (q (q (w 0x136c645c6cb0d9e 0x212c5e9853118fa 0x23540de81c11c6e 0x108c1e78429154a) (w 0x2f4e13283d1083a 0x313263ec6cf1045 0x32562ec8c8f8c82 0x263426a86cf1046)) (q (w 0x9941e883cf1716 0x37725c5cbd31022 0x263441188870bb2 0x328636586cf13b6) (w 0x20fc62a8335113d 0x276c44687c113f2 0x136c07f81211042 0x23540e0884b1942))) (q (q (w 0x20445c585310a9e 0xf3c1e6842917a6 0x9941e8841d0846 0xf441e784da91ab) (w 0x1b2c4814b8b84ca 0xa6c0e288df1716 0x1074211842911aa 0xeaa46ac4c504ca)) (q (w 0x14c45fa4903995a 0x48464888209717 0xf441e784db01fe 0x322c298826511aa) (w 0x318c18c48d58a62 0x21b434987c117a7 0x176450e891713e2 0x315646a8265079e)))) (q (q (q (w 0x208c62a86cb113d 0x2fd436986cf1042 0x10a4211841d11aa 0xaac32d48d584ca) (w 0x30c262ac5cb0b8a 0x107421488d5065a 0x1ff2196c2650846 0x1aec50347fd8bb6)) (q (w 0x18fc40886e30b9e 0x1cb44ed872b1046 0xf441e783d314fa 0xccc4694a0784ca) (w 0x3fc503888d0f82 0x30c41e883cf09b6 0xcb441086cb11aa 0x994214841d0846))) (q (q (w 0xcb613286cb1716 0x14c4469c5df1a39 0xf3c3628b0b0fe6 0x281e132832d131a) (w 0x17442ef8afb18a5 0x323c4114b8b8cbe 0x347429884d50d9e 0xf341e98a071716)) (q (w 0x10a421183d1079e 0xcb44c68265083a 0xee46184a079022 0x1074214842311aa) (w 0x26346e58a0704ca 0x10a4211841d065a 0x31544114a0784ca 0xf4c32f85d10bb2))))) (q (q (q (q (w 0x31f41328423079e 0x2e2e196898d0bb2 0x1ca4298869317a5 0x218c3e089fd14fa) (w 0x208c32086d710da 0xf3c36986cf1042 0x2e2c196898d04ca 0x2ce61738b3897a7)) (q (w 0xf3c59c832b1041 0x108c46a8c3107a2 0x2f4c132841d0852 0x281c41f886d0f82) (w 0xcb44c68b8b0dae 0x2ce62f98cbe940f 0x281c5c5c4e31901 0x994214841d0846))) (q (q (w 0x17e435e8afa97a7 0x202c6928c5318c7 0x197c5e9889f066e 0x108c1e6842907a6) (w 0x2f4e37c8265083a 0x2f4c63ec79b1021 0x10a420e8423140e 0xb1c3384bd384ca)) (q (w 0x2be657c86d69917 0x8a441185f30b95 0x2ce2647c3d30442 0x2e7c4114c918d92) (w 0x208459c82c5191e 0x1a9419983291016 0x1fcc5e9883f079e 0x197c1e986f918c6)))) (q (q (q (w 0xca6132841d079a 0x1be46318b9f0fe5 0xf4c13283cd083a 0xccc6184b9f8cbe) (w 0x323c4118b9f058a 0x20fc1e783d31672 0x10a420e842317a6 0xb4a59cc82104ca)) (q (w 0x2ce436488231066 0x1be463187f31042 0xf3420e865f07a6 0x1b341784b3984ca) (w 0xf441e983291672 0x2f145e9883f04ca 0x108c2148a071902 0x281c63e8265083a))) (q (q (w 0x99420e84230852 0xbc435f8bc485e3 0x10742118a071902 0x2f4c41f82650852) (w 0xca64f68c4485e3 0xa342d782851721 0xdb4624877e851b 0xd6628d850b06b2)) (q (w 0x29121b6c1c114a5 0x7ba22bc4570c8e 0x23a0f7c7430946 0x1b9458a866706b2) (w 0x27f443289ed0c26 0x23e435885510c6 0xd6607880f9103d 0x44e089811d103d))))))) (q (q (q (q (q (q (w 0x305a037c06f07f9 0x358a08ec70515d2 0x146e2f9850b87e2 0x2a044f68b511779) (w 0x281e0e58b628d9b 0x291654089ed1c4d 0x2da529c3f91001 0x154c1e2446588ca)) (q (w 0x2ce61af8ad8962b 0x13525a8c2c51845 0x2d8e36785c508da 0x2e46234846d09ad) (w 0x2e125cfcebf197d 0x6325c2c6cf07f2 0x58a064c0c901a2 0xd5c5b34bc589e6))) (q (q (w 0x30c603c80c097a7 0x65a156c1cf0559 0xeb25afc18f16be 0xf12624c365038e) (w 0x1cf42bd4c638a92 0x163460c4c7d8916 0xfcc4654c198d7a 0x1bee34786fa9197)) (q (w 0x3b3a650c5fb1455 0x226c2004cad8d76 0x1ca244dc00900ee 0x27f43f389db08ba) (w 0x1f3c01280df0092 0xe9c59c8adb1a56 0x1b941738ae71692 0x277410c402586ca)))) (q (q (q (w 0x220c0748f2c93bb 0x70429b4b3991a2 0x334603c88dc999b 0x3a4a08ecb3f0239) (w 0x45426d4cd58c62 0x129623084a499db 0x31e663c83ef001d 0x118c02e80d50b3d)) (q (w 0x2e0462a8b9116c6 0xfcc3658d0f0b1a 0x106c231851a80bb 0x24d206acb2b18aa) (w 0x197c47a805d0bc2 0x24da2cfc93f0ba2 0x1ccc499859f0bb6 0x24fc53886cb0dc2))) (q (q (w 0x174432f83431d8a 0x11842208e228b3f 0x125c4fb4a7189de 0x6a2595c57f0b0a) (w 0x148445b866b038e 0x3a0471188971282 0x140424b848b0946 0x6a60cc81db1656)) (q (w 0x19ac571cb3f15c5 0x27dc5c8c52716c7 0x3c7c2c189410a62 0x66459585010352) (w 0x339c71141a983b6 0x76c29385211c82 0x2cae23a8bcc93ef 0x2fe459f89f7053a))))) (q (q (q (q (w 0xb1449a86130bc2 0x27de33581a9127a 0x339e24c848d1c45 0x301a67cc53117e5) (w 0x24c43ddcba10f76 0x6a42fa88d71b32 0x1af419789290452 0x2502689c157126e)) (q (w 0x2c344464d1f8686 0x176c6ed8bf3173a 0x24dc1148d13127a 0x1b84365893102ae) (w 0x17e435e832f1252 0x17e437086cb1a3e 0x176c5824b0d8d7a 0x1f0441b86410452))) (q (q (w 0x24f46ed888d110e 0x2c3439989410e7a 0xa345af4d1393c2 0x3572146c08307c6) (w 0x2b92695c41f0a4e 0xf8457d4d2d865e 0x149c1464d378b1a 0x322146c58d1a6e)) (q (w 0x16a4223858b1512 0x20fc06889dd1832 0x2e7c099805f051a 0x163436487410e7a) (w 0x79435e85eb065e 0x1ccc689893716b2 0x101465f405f961a 0x118c62a40c9977e)))) (q (q (q (w 0x30c1fb86610826 0x3240a180ef107e 0x1634364873d15f6 0x79435e85eb065e) (w 0x1ccc689893716b2 0x342a064c05f161a 0x1af406483dd0c6e 0x344c49b858d0bd6)) (q (w 0x3d401681428193 0x2d640f2805f0192 0x344c49b85eb0b1a 0xb635e8b0d0e66) (w 0xdba02fc0f51ab5 0x22345ad89db09da 0x1f044f6879710aa 0x1b9418e87b90f7a))) (q (q (w 0x19245fc83530c26 0x17841628abb0c8e 0x1ee425687e88193 0x171c17785870632) (w 0x3fc064822116ce 0xd4c1b1863f00be 0x7945fc8abb0dca 0x2d6416285e11282)) (q (w 0x2dbc494893d0e66 0x24e4496832f01ae 0x24ac00e802d126a 0x388a064c6c9066e) (w 0x20c36d8c691572 0x3d40f281970322 0x388c23a851a81a3 0x14042938521179a)))))) (q (q (q (q (q (w 0x184c1a68b3f01a2 0x24d42f082c514d6 0x24d41628bf9005a 0xcdc4958a6b005a) (w 0x207409840d18192 0x24f439e81a9065e 0x1a7c004800b01a2 0x2d3449841318192)) (q (w 0xa364fe8a1113b6 0x14c46f4850116c5 0x7ac48580730b0a 0x1f3c66688970946) (w 0xcbc4f08cbf051a 0x23d439e81a911ae 0x1b2419b892b0012 0x32453586a10d3e))) (q (q (w 0x34449e40c98262 0xac405340c98192 0x4c65cd855c81a3 0x161401ec13d0079) (w 0x86c223844b089e 0x86e58f82830d06 0x86c22581410b09 0x1be424e8b1f0d06)) (q (w 0x1b944f081310c7e 0xb449a80c9126e 0x278409889850e7a 0x32449b802d126a) (w 0x1b2c1a140c98dca 0x250453587330dc2 0x50401e40c98192 0x111c22784430b0a)))) (q (q (q (w 0xf638f871b1676 0x17ec49b89850261 0xf435686e3103a 0xd0c0ad838d1c46) (w 0x24a4064802d126a 0x29ac4a08733065e 0x18e409b8a08807b 0xa0e74083430437)) (q (w 0xf64a08733007a 0x2c07a8d2b1c29 0xdbe59b8c48851b 0x1b944ed89ff16b5) (w 0x6e408e8a8e8c6f 0xb1459f8a0a823b 0x2f7a4eec02d126a 0x3d414681430436))) (q (q (w 0x1b7c4ee89f703ca 0x24f449b832f0cd6 0x14042fd85f300ee 0xa3601e80c9005a) (w 0x79445b85190239 0x1b7c2bf411d8ac2 0x184c08e837d0a62 0x17ec2f9893d126e)) (q (w 0x24d401e80c90ba2 0x2d8a01ec28d005a 0x1f6466640c98a62 0x7ac6738584851b) (w 0xdf42f9893693bb 0xd0c4a085fb127a 0xb449a85d1098a 0x119c663437d8a62))))) (q (q (q (q (w 0x27dc5b1855f0a4e 0x1404298803d005a 0xdf426284ef14e2 0xdf62628d1f0ad6) (w 0x3a047118b911281 0x13bc1be89310a9a 0x29821bec5310a02 0x27de0f2837d0e7a)) (q (w 0x2d6c43989fd0f95 0x1b9406489f7127a 0x3a2a064c02d126a 0x2fe4323835306c6) (w 0x17841628b651576 0x27de30986e50cd6 0x27da4ffc6471d15 0xb449a8939125a))) (q (q (w 0x3962064c0c90a62 0xb0c1b64a6b83d6 0x152449888a91513 0x161463484971c46) (w 0x225c0d488d70daa 0x32449e873d14d6 0x2a2c66648a986fa 0x15844548a8f13b6)) (q (w 0x225c0d488d70a62 0x32449e873d14d6 0x32841a140c986fa 0x183a454c0c91282) (w 0x1cac62f8aab0dd6 0x192432389fd1052 0x333454687cf0fa2 0x235c21788970382)))) (q (q (q (w 0x15342a78e2313ba 0xb142f0834302b6 0x1ccc61688a9127a 0x14c41be80c91282) (w 0xb449a8939125a 0x1abc09b84d88193 0x1aec1a180ab0d96 0x3242bd857f005a)) (q (w 0x2cfc28c836e86fb 0xb241be89410c26 0x7ac0f28897116e 0x24d4693857f1256) (w 0xdbe49e80c9005a 0x4741628b2b0b05 0x2504309866b0bc2 0xb449a893d0192))) (q (q (w 0xdbc141836f0a02 0xa0e08a883e823b 0x235c262836d1a3d 0x225c33582c30352) (w 0xdb608e80c91216 0x2c7a1b7cca11281 0x12742bd86830896 0x27f4394863f0bf6)) (q (w 0xb0c37283ab0f9e 0xdb4498836f0df2 0x235c44b866b0382 0xb408e81a91216) (w 0x47c141411d8192 0x24dc4198aa28353 0x6a426b8c0b07ce 0xb4c4f0428391ea)))))))) (q (q (q (q (q (q (q (w 0x1ccc4a089371066 0xb449a873d127a 0x146c73c436d823a 0x2a2446b82ad0aea) (w 0xa0c498815d17b2 0x32439e893d1282 0xdb40168935007a 0x1ccc2b0816703ca)) (q (w 0x50c08e87411256 0x79401e883f01de 0x24ac399856102ce 0x32ea1b7c11d0e82) (w 0xb41b783f700e2 0x47436f836d007a 0x150c4fb863686db 0x24c41b6821f11ae))) (q (q (w 0x1ccc49e89410506 0xf4064811d0e7a 0x24e4496802d126a 0x24f44c28b1a805b) (w 0xf64a083431942 0x15644fa83231251 0x244c1d5863f0f9e 0x136c16280ff0a76)) (q (w 0x17cc1f980d50d66 0x24f43658591007a 0xf64a083431942 0x1744c282c51519) (w 0x23d401e89350bf2 0x25041a18ca1127a 0xcdc49581c50a76 0x1acc08d84da807b)))) (q (q (q (w 0x32636583f3103a 0x32449b8985028d 0xeac3e78aa713fa 0x24f4162859f062a) (w 0x4764a083431942 0x135c4f883e7174d 0x1f3c2988aa713fa 0x24dc4c283ab151a)) (q (w 0x4b449e82c50b3e 0x235c650811d1252 0x51e4a08343007a 0x290402e86b301a9) (w 0x4b40a385f307e6 0x1b2c47a811d1252 0x235c4a083431942 0x1d444b405d807a))) (q (q (w 0x8a467c8c3a823b 0x3bc07a8937065a 0x46c57089290192 0x72c45b832f112e) (w 0x167c02e81b90392 0x25041a18ca1127a 0x4c201ec03d11ae 0x20f43e082291866)) (q (w 0xf4616405d8aba 0xf40168932807b 0x176c1148bf2807b 0x4c624d8cd88193) (w 0x302c095812517e9 0x1f0441b8b048257 0x3a047488e22828f 0x388a10fc15b1766))))) (q (q (q (q (w 0x1524141c48b092e 0x1f8a191c57f0b0a 0xb3c32e432d8c26 0x1384498436d8d06) (w 0xfcc551893686df 0xbb45b3437d87ce 0xdb61b6868c8abb 0xf22cfc337127d)) (q (w 0x51c44346838a1e 0x2c820a3c729111a 0x1862e285c700c2 0x1bda2e2c0d91239) (w 0x13f65ae86b909fa 0xb3e1678375194d 0x235a1bac2fb01b5 0x1b3c5294837837e))) (q (q (w 0x24763148e109153 0x692068c47101a1 0x2f3c46b4471893a 0x27c6273893293bb) (w 0x1b4c67f49f7890a 0x27dc74089f094a7 0x2ae6271893093ef 0x2bee2428b871c45)) (q (w 0x11044f884711572 0xfcc27884d488e3 0x27dc29686cf14e2 0x1104271893115f6) (w 0x28a629d8a2889e3 0x15dc68a89851899 0x29c427389330aea 0x13c423889f71282)))) (q (q (q (w 0x11c4016893e88e3 0x28a446b44f19266 0x1b2c08d83c493ef 0x1104212852c95f7) (w 0x2c1627084f08a5b 0x2c360e28afb11ad 0x15842968afb1c45 0x24c4220803d0df2)) (q (w 0x11c449f84f1160a 0x388c58689f714e2 0x158458289310a5a 0xf449586f909e2) (w 0x1104238893f0b3e 0x11c623a850114e2 0x3822278c7630ce1 0x14b63208aa713fa))) (q (q (w 0x27723ffc5190ffd 0x32f24eec5310a76 0x3b0c49f49f78452 0x1c7a538c6f9007a) (w 0x35a435787230cea 0x27c2582c6a10d66 0x3b145388b0d91ee 0x2c6e37c803d127e)) (q (w 0x2cae2a985551c45 0x9f42ee858d126d 0x382c0ad4b378ba2 0x24fa59dc3431266) (w 0x1be401e8b5d89ce 0x1b043138b3696cb 0xf449f8ec514e2 0x388a538cb1b0df2)))))) (q (q (q (q (q (w 0x2c6e47a8c790f26 0xd0c7318a091d01 0x2e465b28932966f 0x22fc4f84b37966e) (w 0x24fc1a18b370352 0xb3a59bc6f9007a 0x1ab459b42cf8e72 0x17dc31386c104fa)) (q (w 0x13631f804c84fb 0xf449f827d1619 0x31844c2427d8df2 0xee44994b0d8c7e) (w 0x2cde495834316ca 0xd0a5cdc11b1b09 0x16da5cfc27d161a 0x2a9446b4ba787ce))) (q (q (w 0xf449f8343037e 0xd0c53883ef0df2 0x2cdc13e893d0592 0x17b415585ca979b) (w 0x196c36783f30b1a 0x2f641a345cb8cb2 0x12145048bcd0352 0x320a1a3c34307de)) (q (w 0x29c444b8f310a62 0x318449b8e81127a 0x24fc1a1827d0b96 0x2daa5e6c6f9007a) (w 0xd0c538883703b6 0x3a0437c803d127e 0x9f449e8bcd0592 0x1d8c3374837966e)))) (q (q (q (w 0x2f34164883708ea 0x24f459b8a71068e 0xf449f8b9f04fa 0x1c4207427d8df2) (w 0x24fc13e89f0868f 0xd0a13ec6f9007a 0x39d449448379aaa 0x3fc4f489fd106e)) (q (w 0x29c46d4834309ae 0x14c437c803d127e 0x20dc6da837c906f 0x9f449a8a710686) (w 0xdf637c803d127e 0x29c436b8a0f10c5 0x1be401e893f06fa 0x16541eb860e86fb))) (q (q (w 0x1a3c37584391622 0x24e44968c5f0e56 0xdf43238649126a 0x218c4fe88651052) (w 0x24fc13e8a710dae 0x261221cc6f9007a 0x197c1a1837d196a 0x1ea241bc4390a62)) (q (w 0x20dc07f831d0442 0x21b43e084390a62 0x18fc53889290dae 0x197c1be898507e6) (w 0x1be401e893f0686 0x388c0df811c8873 0x29c45528a0911ae 0x1be401e893f0686))))) (q (q (q (q (w 0xb1411c82f113e2 0x290c35984af0b9e 0x10e4367863f0cf6 0xd0c1be898507e6) (w 0x1be401e893f0cbe 0x4761a184390242 0x38721bec37f0821 0x1a84268840f088e)) (q (w 0x10e603b8d0486ff 0x24ac268c3b90685 0xf0a08ecb91023a 0x20c22843c38836) (w 0x29ec495408387be 0x18b426888378e42 0x3a042c28c790372 0x24cc7058b3b093a))) (q (q (w 0x24f453888f516ca 0x24fc1a183ef023a 0x20da507c6f9007a 0x29c431684d10a4a) (w 0x24f4705821f0372 0x24fc1a18933023a 0x1a22268c6f9007a 0xdcc15987df009a)) (q (w 0x218c5538977190e 0x3bb449e404d8dae 0x20de499811d1c16 0x11cc1ea80b516f9) (w 0x1844339889718b2 0x20dc46b804d199a 0x21943ec88290fea 0x162449586d710da)))) (q (q (q (w 0x22dc2f8893703da 0x15341c685291ac6 0x24e42688e2308a6 0x9f449a8a71098a) (w 0x6e424e8b3b141e 0x47449e8e0b043e 0xf449f83431266 0x22a2026cb650df2)) (q (w 0x74449140b58bd2 0x9f62a18636823b 0x13462c184710afd 0x2d1231bc3ff1a31) (w 0xed44284673967e 0x7a416c80c0876b 0x9de13b859a83d3 0xb662a4854d1c45))) (q (q (w 0x214a41bc1e70af9 0x214e32081470d1e 0x19a2157c2af0cb5 0xed632085d3076a) (w 0x79400580f51a55 0x22a608f8ba28ba7 0xdf633d83f306f9 0x201a491c49500dd)) (q (w 0xb360e882cd0722 0x94c33482211ce1 0xc9402c81ae8723 0xc1a0a7c2f7029e) (w 0x1ec44fc8d0d018a 0x25a217bc2e70f7a 0x1bd2403c6d107ee 0x13844cf46f58966))))))) (q (q (q (q (q (q (w 0x283e4ec899e92d3 0x206a538c6c51a0d 0x99448f481b85e2 0x8541c3831294f7) (w 0xabc2e743878d8a 0x2cde55c893e8b9f 0x1dac1e483cb1c09 0x9d432788490f4e)) (q (w 0x13b414b86630876 0x1d8466f8c3d08ba 0x1cac39483a50dae 0x27f43e8886510fe) (w 0x1be43d58a811666 0x31221e4c35f0dca 0x17c420843cb8586 0x198e1e783cd1036))) (q (q (w 0xc5a59dc4930829 0x55a5b2c6931b46 0x346c18e4b918e7a 0x10ec5774b9f8dae) (w 0x1b945a287010f02 0x1f64372870309da 0x27f443289ed10da 0x347422e86d710c6)) (q (w 0x17dc3044781989a 0x80c0fe86098c4e 0x36c20fec265123e 0x9d4380420398c6) (w 0x160a132c363074a 0x2d1c1d242758a92 0x2bd2577c365123f 0x1aec01d4b4785ce)))) (q (q (q (w 0x2f662ee8ec6979b 0x44a045c6bb0115 0x154c57d41138242 0x2f7e0f08d4a95f7) (w 0x5da581c6c11605 0x17a440041778da6 0x182e0ee860a9003 0x31aa5f9c4b119d9)) (q (w 0x1ce47604c2d8da6 0x189630086249893 0x1682095c6cf0255 0xb9c37745a18c06) (w 0x160639b85808ddf 0xf02388c711158d 0x10b433643c18b1a 0x146e20d851a885b))) (q (q (w 0xc7a179c73905e5 0x177c047431f8aa2 0x19b619a8b62811f 0x9ca1bfc6af06fd) (w 0x1b2406a42738f92 0x1f260e28a2881ab 0x27da1cdc1350735 0x313c55549f78bba)) (q (w 0x2e415180a69557 0xe944af42a38182 0x2d8e2f289d2958f 0x37545af8285032d) (w 0x1d0c0f68d14850b 0x24761ee891c989f 0x31562b08a970af9 0x298252bc2f914ad))))) (q (q (q (q (w 0x31660f68c4f09de 0x178c4dc4c6b8e86 0x11ce2458472994f 0x53465ec00f1035) (w 0x7cc3f44cbf82a2 0xf7421641f39352 0x16cc46580b5170e 0x1d9c41047e98cbe)) (q (w 0x1c0a3b3c3cf07a2 0x314a373c6e709da 0x26524d4c4970916 0x18c42284cc7812e) (w 0xe240cb4cd9810a 0x30444b64ce78a52 0x33b62988c0a9823 0x33e62f683e10b59))) (q (q (w 0x33fe08a811f1049 0x28ea19dc33b0631 0x28ee367858d0bda 0x3672491c0811245) (w 0x2dcc3434d058a42 0x1f3c2e8861113fa 0x1b941d389771646 0x341e2fa8d9896e7)) (q (w 0x2ec229bc1c70a6d 0x3882596c54f165a 0x15246a64d138932 0x79c04b89970a52) (w 0x344e2468d129a33 0x1fc4160848309e1 0x34a43d3877f1622 0x1cac39686eb0c92)))) (q (q (q (w 0x15844dd897d18be 0x68450e89bf0152 0x1ccc4e089531362 0x3884217873b12ca) (w 0x15f42c285310a9a 0x14a472d8d191a26 0x79e04b899703ce 0x120e246854d0af9)) (q (w 0xa72278c097132d 0x38823d3c7330a52 0x14a43d38491071a 0x1e9e278873302b6) (w 0x15ea3f8c1e5120d 0x7046444a1d8922 0xd341c189651a27 0x14c42a788e70fe2))) (q (q (w 0x229c29486e3143a 0x25da50ec4f103ce 0xe0c4b281c11242 0x153c47387f1069a) (w 0x35cc27881e7114e 0x367450e87a71382 0x79463447f18a52 0x14a40ad87f11c42)) (q (w 0x2f6455047f189e2 0xb243d389c1143b 0x25940e08737137e 0x1fc40f388a70e76) (w 0x388422f8aa49a33 0x239c0ea8b010afa 0x346e27885291a32 0x346c2a685491c41)))))) (q (q (q (q (q (w 0x70450e4d1b89e2 0x2704278854f11ce 0x1cdc4df82c90f4e 0x229c3f8873b12ca) (w 0x7540ae41e783ce 0x346c0f38d1911ce 0x1e9e0978a9483cf 0x1fc6130826705b9)) (q (w 0x3a6a386c1cf0e19 0x158450b8b7706ba 0xcdc420896e943b 0x346e19a803c9a33) (w 0x2cf268fc5fb1b31 0x26e44e183bb0452 0x2b6a693c5f90be6 0xb9c695c0e91106))) (q (q (w 0x160c0dc88d11a36 0x7b44b74d3792b2 0x234269bc5831a6e 0x7b40f2896f1a56) (w 0x232695c2e70372 0x296a69fc1bd1106 0x1e445782c3038e 0x35ec2f98b43082a)) (q (w 0x1eac4f487851386 0x234444180e91a32 0x387c2c28527088a 0xcd44a082e71a7a) (w 0xcdc4b7832f12b2 0x2fb40748f2e9687 0x3ccc4688883093e 0x2d0c2a58d050b06)))) (q (q (q (w 0xcdc4b7832f12b2 0x76c67483351282 0x341619789589687 0x3b244e18da51921) (w 0x256434f86bd1372 0x36c0a28da09a93 0x1e40388423115e 0x104c2af813f0272)) (q (w 0x127435486ab09de 0x17e468a8a61117e 0x29f44dc89d31d62 0x35246bd89c31d92) (w 0x234426781e507ce 0x25bc4938d190952 0x30040dd82e7066e 0x20143c487b91502))) (q (q (w 0x27ec3e0888d0f7e 0x23c419a89411342 0x1e2619789591686 0xcbc0f2856d1a6d) (w 0x23440748d3e924f 0x14c42a68e1f0a4e 0x25bc493858304ea 0x1e245a188f1066e)) (q (w 0x1f32493c3351282 0x7ac42088af1502 0x161446888830372 0xcdc4b78927053a) (w 0x2504197895905ce 0x152469e47cd866a 0xcd44a08d2b0afe 0x1f343c4832f12b2))))) (q (q (q (q (w 0x3fc0bd88d0924f 0x5ee17383c5176e 0x135c0e080ff1205 0x123422f8bed115e) (w 0x15dc0bd8e1f0916 0x1f3449385690882 0x250417387890d96 0xcdc19a895912de)) (q (w 0x5ee5a188f1065e 0x2f7c3e78ccd115d 0x20444f4834d1106 0x47c08a89f91992) (w 0x318c69e456981fe 0x15d45bb82c50ad2 0x5ec2b08a170d96 0x1f3657d8d3c8f13))) (q (q (w 0x1f3447887891a09 0x1f3c5088d048f13 0x285c24f88af199a 0x1e244d0817b0ac2) (w 0x3d465f81908f13 0xd3444184850922 0x4444ac88111992 0x1cf407f8119022e)) (q (w 0x158450b8b77058a 0x1f360bd85790aea 0x29740c9809d0731 0x3cbc0a8870d069a) (w 0x20445d180dd18ae 0x2764ac83ed05fe 0x24675815102cd 0x124424f832f013a)))) (q (q (q (w 0x2ddc16287411a7a 0x15bc2ba8561142e 0x12143e6817b0af2 0x27668d878911e2) (w 0x256459c81210375 0x7ac46888af143a 0x2ddc16281e503b6 0x3fc2b0817b142e)) (q (w 0x139445743999a36 0x23c40dd8ccd099e 0x2c4443741bb9342 0x15044dc82eb0bc2) (w 0x133c1ea83e10a7a 0x331403b83e7082a 0x6ec08b81111022 0x263c4d084a91a4e))) (q (q (w 0xb14664834f013a 0x20143dc882916ee 0x27e44f487cf0f7e 0x3fc68d832f12b2) (w 0x6ee2b0817b142e 0x3c240c6826102c5 0x22bc290807300fa 0x2044666856901ea)) (q (w 0x46c08f811511e2 0xd3444187cf0376 0x25644fc8cc913d2 0x3fc68d8399065e) (w 0x2ddc16287410e7a 0x2742b0817b142e 0x32452089c280e7 0x204425884d90a62))))))))) (q (q (q (q (q (q (q (q (w 0x1cc2b0817b16ee 0x32603880770d96 0x6ee6cf86b30c6d 0xb14429861102e5) (w 0x5ce2ed86410452 0x1e1477087bd1372 0x3d440881bb1386 0x1b6c0b386df01de)) (q (w 0x285c69580730286 0x3242b0817b16ee 0x3bc1fb88108193 0x6ee02f81430826) (w 0x39e4508842711e1 0x1c412a88110f22 0x220c02f81bb00ca 0x8342f0860d069a))) (q (q (w 0x27416289b90a36 0x349c69582e700e6 0x2ddc50b80c91342 0xa12064c56102f6) (w 0x10141f88c191cf2 0x1c409f88111922 0x16340b38eb30376 0x2743a080c90d7a)) (q (w 0x34ac18a82ff00e6 0x5ec5bb8a171a4e 0x1af40b940738ac2 0x1e1477087bd1372) (w 0x285c69380731386 0x34140bd856116ee 0x190402e40739a36 0x10342228d6280bb)))) (q (q (q (w 0x8a43208146813b 0x5ce41c86ee8193 0x279a0bdc5db1749 0x21b443187c1154e) (w 0xe660ae8c788377 0x13fe0a8852109fd 0x21b429ec7d90855 0x1cc27189d48ad3)) (q (w 0x15bc27089ae8adf 0x15d62f884008adf 0xd9e57f836714c5 0x26ba2bcc3f31bf5) (w 0x15bc4d087e909ce 0x2d8c65385dd1386 0x47c08a88108db7 0xfbc06887a88dbf))) (q (q (w 0xa8c51189c30a9a 0x127c03e82210452 0x33343e088af063a 0x1b6c36b8a9f10da) (w 0x3fc27389af03ca 0x23c436f8077023e 0x3462b789a10236 0xc7418c82ef16cd)) (q (w 0x21b441383510f82 0x1b6c36b8a9f1322 0x23440de898f139a 0x1b7c478801d01a2) (w 0x15bc4d080ff0236 0x1e2670089c281a3 0x290436783f30f41 0x884114863f1386))))) (q (q (q (q (w 0x218c4fe8deb0e5a 0xf9c1f987888f43 0x3443d0853109ae 0x1b6c36b856f1342) (w 0x344198896e81a3 0xcd44ea40d19336 0x3332068c0d10db7 0x18f23c4c6d7153a)) (q (w 0x1f82147c28f089e 0x171a3d0c3531aee 0x24fc36485f3181a 0x144c2c3863f0dae) (w 0x20ac42a89370b2e 0x21ec50587991536 0x8241b1887f10f2 0x1b9430985e11302))) (q (q (w 0x1f3602689408a27 0x10c43bf8dd91a39 0x27b442a8e171c8e 0x219443586671052) (w 0x1b9428987a101da 0x184c2f0892d1272 0x32da218c2c50f9a 0x15e41b7451387ee)) (q (w 0xb44998481112e 0x10c449f85f308ea 0x323c129436f926e 0x24a4032807100ee) (w 0xfcc197867b0822 0x1bec1ea84e11262 0x24cc2878bc30e0a 0x1e642f986c9005a)))) (q (q (q (w 0x21444f6882910b2 0x184c2f082c50ce2 0x10c449f836f0f9a 0x234c2cf436f926e) (w 0x10c63e6836f1256 0x167a37dc5e10ec5 0xca2382c92b01da 0x24cc547857d0a02)) (q (w 0x14c4382886509ce 0x1bec33884750862 0x24ac2cf86130bc2 0x33b2194c7cd06de) (w 0xd345ef8c5f0352 0xcf461f85011d16 0x23c4f689fd116e 0x3b443288630cce))) (q (q (w 0x24b449c88f50dca 0xae43e689370c26 0xca41638897057e 0x24ac2cf86d5166e) (w 0x3b215fc5e106de 0xafc3e6859f065a 0x191411285b88653 0x1f346ef82be865b)) (q (w 0xafe194892b058a 0x2ed2168c2d705a1 0x1af4683432983aa 0xdbe28c8aee867b) (w 0x136c35087470dc1 0x1a0c49944318d96 0xff441f45b9805a 0xf0c0408075092a)))))) (q (q (q (q (q (w 0xb145d7841280eb 0x7145148af308ea 0x1e403a8b2b11ae 0x2b8c3658bf303c2) (w 0x1f6421588970b72 0x24cc29889db111a 0x167c495803d005a 0x1e46f440758daa)) (q (w 0x14f444643fd87ea 0x19b41fe89db112e 0x23d4298807509a6 0x24ac01e802d1266) (w 0x1d62dc86d50b3e 0x225c07f83fd09ad 0x1f643e0842b063a 0x24cc47a89db111a))) (q (q (w 0x1b542cf892b005a 0x17e43708b5900ea 0xf437c86cb0d7a 0xcbc57289370452) (w 0xf7445e449593c2 0x46c63c805f09b2 0x277446b8afb039e 0x1b845ac84950a76)) (q (w 0x1be447a86bd0bf2 0x1b2c0168933007a 0x124c657403d80ea 0x10e41fa8c79107e) (w 0x136426b83c50962 0xb0c665449591ea 0x12841f98897126e 0x1dc07f84150822)))) (q (q (q (w 0xb449981c50352 0x484494811b11ae 0xafc49e85fb092a 0x1b2c03a803d126a) (w 0x14f636a859f1256 0x16242eb82291945 0xf9c1f989370b3f 0xf7c58d84af09aa)) (q (w 0x6a449480770a7a 0x17ec24a80ff0242 0xf449a82bf127a 0x187a01ec0750d96) (w 0x1d61b182bb1966 0x24c401684e11265 0x1d1c0ab402d807a 0x36442b86b8807b))) (q (q (w 0x6a603f87ac81b3 0xafe1fc854d1aa9 0x134224ac32b1255 0x36b43a288b703ca) (w 0x27f424a839f0ffe 0x24f476280ed10c6 0x2504016893f0fd2 0x24fc55c8933009a)) (q (w 0x14045a2453d805a 0x4846d68cb48b73 0x1b5c43189fd166e 0x1344a0853d1d86) (w 0x24fc273802d127e 0xb45ae453d805a 0x2d141fe8b3e8c8b 0x225c0f5857d0a02))))) (q (q (q (q (w 0x1b5c43687d9199a 0xb449f88f50bba 0xa0c6aa853d126e 0x1f34369812118c6) (w 0x19b63758b928ccf 0x39fc45f814b0431 0x38468e46838bee 0xb6402689410d06)) (q (w 0x24fc29e86670a62 0x191449940e1805a 0xb459b80e10c8b 0xf9c2988d5481c3) (w 0x199e4fe852d14fa 0x2cdc6d4853d126e 0x14f4070893d034a 0x24fa070c02d127e))) (q (q (w 0x1bee49b802d122e 0x176455283e70a59 0x14f449b802d127e 0x2cdc37d886313e2) (w 0x235c016853d127e 0x23d41cc45d981c2 0x19cc0ed8aa518c6 0x1cdc2be89410a02)) (q (w 0x318c0ed84d10506 0x235c08c893f0c8a 0x1b4c2ec893d01c2 0x5c2141c02d166e) (w 0x153c4f845d981ea 0xb449f8b370506 0x24fc2ee80e111ae 0x38629e8937005a)))) (q (q (q (w 0x1252141c6a30e45 0x1cdc10f40e181c2 0xce210fc6450686 0xc721a1c02d01c2) (w 0x8a42ee8e011936 0x35a224ac86d0f82 0x232c1b6453d91f6 0x112c2228d1d0ba2)) (q (w 0xc8c5d982d908e2 0x134429884e31262 0x24fc10f89410e86 0xd0c1cf8a8f005a) (w 0x262210fc6450ac2 0x3fc5cf42d98382 0x24fc3d484d70442 0x18fc0708929005a))) (q (q (w 0x24fc5868a7681c3 0x36f2191c21f005a 0x38443183438a62 0x24fc3e683230dae) (w 0xb449f8ab9005a 0xb4762893e81c3 0x3843e68c4d043e 0x3132070c02d127e)) (q (w 0x87c0708985034a 0x3863e6802d127e 0x3841f9802d166d 0x134626894081c3) (w 0x87c07081a5130a 0x267a016c02d127e 0x1cdc556404d89ce 0x6961118b3081c3))))))) (q (q (q (q (q (q (w 0x34c210fc2cf11ed 0x3202191c0e906d6 0x2cba222c51f0a4a 0x2d940a34437886e) (w 0x3140d644718452 0xa443ca8319003e 0x1f3c3e887d313d2 0x6b617385e1058a)) (q (w 0x954113894500d5 0xbdc3cb882d049e 0x25c40d683ab15e6 0x1d643b8820d0bc2) (w 0xb14173860d1c52 0x1aa268c2eb1332 0xb9c3068e290ee2 0x93c113825505d6))) (q (q (w 0x1ae10685e1058a 0x7c6868a310425 0xbdc3cb806b0002 0x1d6410685e1038a) (w 0xb14173860d1c52 0x2c42000c2eb1332 0x1f3c32389fd181e 0x14cc00083ab151a)) (q (w 0xd3c71484d10c2a 0x266417382eb0c1a 0x29c2000c2c512e2 0x1e7200fc58d0bd2) (w 0x14f2035c6ed05da 0x2ad2109c6cf07e6 0x118462942f78e6e 0x14f651c8c2689a3)))) (q (q (q (w 0x2dea30ac6371035 0x47c31b46459cca 0x1576177855c8ce7 0xb237dc56f1341) (w 0x152447543338666 0x1c1631c857f0b0a 0xd2e351869d0695 0x286c1c9862b03f5)) (q (w 0x28bc6a841fb875e 0x15c46e439397b6 0xebe24e8abf19e2 0x274227fc54b09fd) (w 0x206a315c33709ce 0xd1e33d83f3068e 0x17c0a180711035 0x8d43c187b88d3b))) (q (q (w 0x1d662908c63119a 0x160c46685311401 0x1d8e38284910a4e 0x3a41b581a112e5) (w 0x101c20188cd0dd2 0x32ac13a85210eb2 0xfbc1f987050ec6 0xdac56841a193a6)) (q (w 0x140429088cd0646 0xdac28c8ad084eb 0x206a374c3230807 0x3fc1df805f01de) (w 0x2f6411486d70376 0x23320ddc9bf07ce 0x15f420481bb0dd2 0xfcc0f6854904ea))))) (q (q (q (q (w 0x6ee1dc89d307ea 0x347213ac6e50dd1 0x23340ae853117b2 0x6840dd8c7904ea) (w 0xee41f989d30dca 0x6864d581ed14f6 0x6860d084e31339 0x27a44318bd90dad)) (q (w 0x2e1c5e580ff0632 0x6ee17384e3133a 0x218c2428a490dad 0x206c4f485d3001e) (w 0x2a9408f8115046a 0x17445e8840c877f 0x32ac29884911a3a 0x23341df8a0909ae))) (q (q (w 0xee44e986e50dd2 0x6840dd84e3133a 0xcdc4e8862b1356 0x6ee198802c8343) (w 0x49c40d41a18342 0xcac4aa4127825e 0x219c2e141a18342 0x17c41f98cc48663)) (q (w 0xb5616a8cd4877f 0x1dc46e85751c9d 0x10261ef841b0012 0x16122bacaf91341) (w 0x2302315c58309de 0x152451346e989c6 0x1d662f88c348e0b 0xc223b1c4e3132d)))) (q (q (q (w 0x9e61b485c304f2 0x26522e1c0971325 0xcdc01e477189c6 0x22142878a44807b) (w 0x19d42d48535040a 0xcdc4a1835f007a 0x1af44a580bb0c7e 0x25240ab85eb0b1a)) (q (w 0x8ea01ec959005a 0xf045c78cdb1db2 0x17ac2c686c90cc2 0x64a05dc1570e7a) (w 0x112c3f2855f0b8a 0x162c31d841b083e 0x2ec12e8d57171a 0x1d044a1816703ca))) (q (q (w 0x1b2401e85610e7a 0x55c2f5858d0d7a 0xf417f89e0807b 0x308c5748cde807b) (w 0xf6572803c82cf 0xf601e8ae51809 0xf0632d825d1719 0x6229ac7f5125d)) (q (w 0x18ec5c6458b8dea 0xf6197803c8b8b 0x3a31dc73302b5 0x1cc4d743e387c6) (w 0x27f40018aaa8cb7 0x19d63e888290f9e 0x2bca37ac5290e41 0x166446c88310fb2)))))) (q (q (q (q (q (w 0x10442e683d51736 0x20741f980790b0e 0x252c162820d0bc2 0x256435d8b6f0e66) (w 0x278419b89431a4a 0x330a3a0c03d129a 0x1acc26a84db0272 0x1e76364881d07e6)) (q (w 0x17cc5b787330e82 0x250c69289590d76 0x25344aa833713c2 0x1ed45ad4741807a) (w 0x1d044a447ad8dca 0x278469289428e83 0x1d0404b856f066e 0xcbc4aa803d129a))) (q (q (w 0x1ed61b187a48e83 0x153c09682030af9 0x1f3604b88c08407 0xeaa093c1270c29) (w 0x183230ac2c50fa2 0x26823f0c2e9069e 0x29023f2c95f1a4a 0x148400747ff8d66)) (q (w 0x1704406482b8a4e 0x250c016823706be 0x25346bd83370d7e 0x1cf445c8519007a) (w 0x18443d742378e82 0x21fc3b08cdf0a02 0x12745408b330fa2 0x386a2e0c35f0dca)))) (q (q (q (w 0x8dc14e85210a4e 0x1cf401e849d0a36 0x1d04197808b00e6 0x124c70d42379e8e) (w 0x11d43e446bf890e 0x107c2a98d6311b2 0x20823d7c50f07e6 0x2082029c053024a)) (q (w 0x136c35984b1177e 0xefc28d855b00a6 0x1b243d786bf1932 0x8dc2b085ef007a) (w 0x25241f983371286 0x25241f98d8d0e82 0x13843a085ef0d92 0x22c4ac403d846e))) (q (q (w 0xf61978741007a 0x14e32883f90ab1 0x336a092c4e112bd 0xaac02a84130cf2) (w 0xf418a8b811922 0x1ccc5b742378b1a 0x1b41e842ab8d76 0x35e22acc1430bb2)) (q (w 0x1afe106847d1a42 0x184c41489ed1669 0xe6e024839a8e83 0x2ccc4fc8b07060e) (w 0xc5a3d7c2e70f82 0xe6e17383190736 0x2c1c07f822109bd 0x47c40d44df93f2))))) (q (q (q (q (w 0x2f6c15b8e488f93 0x1f0459981a5097e 0xc43786bf1062 0x8341738613062a) (w 0x19845c78236897f 0x163401e83150d92 0xc7235fc1570bd6 0xc5400183190aba)) (q (w 0x20fe04b895e8abb 0x4146a08e6b01a9 0xf6c1eb879f0b0e 0x12fc1b4872510b6) (w 0x16442f0890516ea 0x12a437283150006 0x35601e82e70be6 0x864648841b1135))) (q (q (w 0x171424883dd1832 0x163405d825d0186 0xb406a89630d7a 0xf418a85f3066a) (w 0x30e4b5895f12ce 0xb206ac10116cd 0xf6e1af8105866a 0x268a25fc33712c2)) (q (w 0x1d1c25f8bf902ae 0x258437c865f058a 0xb9c13144bf866e 0xad4306862084c7) (w 0x1f14578884504ae 0x1ca4276843b08ba 0x1d8412bc70113b6 0xb9c131887f111a)))) (q (q (q (w 0xc2d98335005a 0x1b9401e89a7062a 0xf6c25f833712c2 0xe421edc33712c2) (w 0x9042c685a90c22 0xc1c4d182050486 0x1243cf825f08fa 0xd6c4fc8b0708b6)) (q (w 0xcd401682e7069e 0x269c18a80030d92 0x2ccc3cc87c10d76 0x2234162888910aa) (w 0x3c22121c5f3007a 0x2f1413087f108ca 0x148c295818d0536 0x33344518bdf00fa))) (q (q (w 0x46c67f811511c6 0xeac0dc81330272 0xe464b089ab058a 0x264c01e83150f39) (w 0x1acc6ca446580f2 0x38b425fc63707fe 0x17c60584650286 0xb41ae88c30722)) (q (w 0x264c1a686c9066a 0x1f3c1d581b9012e 0x22c4d582c513d2 0x4121c8c5f312c2) (w 0x3922232c0ff13f2 0xbac23e84ed844e 0xb9c1a7835b1626 0x188616283150006)))))))) (q (q (q (q (q (q (w 0x17c71684bf1815 0xeac03281b90286 0x2a043cb87d104aa 0x1784106847d0f62) (w 0xb9c04589ab058a 0xf43648335005a 0xf140078c0a897f 0x1cb45c685310c66)) (q (w 0x3b341fc863f04ba 0x268c2c68b810b8e 0x884113825f097e 0x2c1c22d88c30f3e) (w 0xb41ae834f06b6 0xe4423285f3066a 0x1b2412180971326 0xf44d383150006))) (q (q (w 0x258404589ab0d76 0xa6c3198d0a8487 0xfe41e28c0b07c6 0xcd401684df08ca) (w 0xe462f5803d0d92 0x11961108e710e59 0xb46648b070992 0x163401e86c9066a)) (q (w 0x119458344bf8bd6 0xcd41c8802d0a62 0x16342f584bf1326 0x1f3c4fe89e90d92) (w 0x22c4d582c5074a 0xe4601e89610486 0xe444d186570209 0x90c1d287d11502)))) (q (q (q (w 0x22c4d582c5007a 0x6c1ed865b12c2 0x2ac2bd4243866e 0xfe4357800f0a4a) (w 0xe4660584d709b2 0x14a454088411199 0x4dc4fc857f0f72 0xe46173839101fe)) (q (w 0xd341ae8e85120d 0x183424c8be087b7 0xf6e29283db0b0a 0xe42232cc690ed1) (w 0x32ac04b899d0a9a 0xb9c1ed84650a3e 0x2d5c56c4391936a 0x8341c881b903ca))) (q (q (w 0x18321c8c2e7136a 0x23121edc2e70c42 0x21545dd83db1082 0x1f4c3ea8a810f2a) (w 0x79416283ab0fa2 0xb821edc2e70372 0x2ccc131834d0c42 0x180c395888d0f32)) (q (w 0x2ac53386e30de2 0x15fc2c2853108ea 0x370a055c2c518d2 0x6b2150c8c50542) (w 0x1b7438e8ccd0c22 0x2a4455286af111e 0x38dc3e683f9170a 0x18341a6835d1192))))) (q (q (q (q (w 0x147c29285290542 0x1be418a80030156 0xe441ed82c505ce 0x55c04583350d76) (w 0x1ccc68d82ab0ba2 0x2ae01e86f90d92 0x5400c88d50f35 0x95a0d6c525001e)) (q (w 0x21fc4468761187a 0xc5400186e504c6 0x16cc12bc35f05ce 0x90c055865b007a) (w 0x302a150c3370036 0xa8408242ab8f92 0x191c113830a8543 0x2a044ed8729160e))) (q (q (w 0x2234062860113d2 0x59c3e787d110fe 0xb145a882631992 0xb9c37283150006) (w 0xb4062c35f02d2 0x196c150803d066a 0xcdc00d82430156 0x59e4fe8b748157)) (q (w 0x1be42f982130185 0x18fc48283570cbe 0x276c3948e3f0a62 0xcdc12180ab02ce) (w 0x198412e8b288187 0xadc276406180c2 0x116c583847d17b6 0xc5400187c11666)))) (q (q (q (w 0x15fa109c20d05ce 0xa8645d8e310efa 0x3fc26c84c912bd 0x2ef43d589e90632) (w 0x1cbc29882a106d6 0x18fc3288213111a 0x35c34f86a100c2 0x30c4b585ef0e7a)) (q (w 0x259c18a86c90b22 0x2ac01e82e70df2 0xa12030c3370486 0x22ec7188219006e) (w 0x111c22586d91832 0x9745c685c50c22 0xbfc37c83150176 0x163435e803d05ce))) (q (q (w 0x1844b18b910bd6 0x1b9419b82430156 0x25ba030c0ab0cd6 0x90c05580611e6e) (w 0x2ee42084061866e 0x29041f985870272 0x1ec441685f3103a 0xb9c10680e908fa)) (q (w 0x25ac2f0803d062a 0x25c4af810512c6 0x2ee359881c8157 0x257c01e83150156) (w 0xc5405d40ab812e 0x25bc04b895f007a 0x1f41d9855a8177 0x37ec26a82f10912)))))) (q (w 0x1e7409b8133023e 0x29041f9867b0236 0x2ac45d80bb0be6 0xc54364809712be) (w 0x25ac0308561007a 0xbb92de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,529872492695226070267557503029),(1,1491011),(2,13577312605488242360385),(3,6287759922768080307516895232311300),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1573027),(15,1085494519158710445),(18,37782842865465004040388637),(22,1474612),(23,7674732831760427630725),(29,139104865665144),(30,16711999542),(34,9445818460258180915382),(35,436884902009806879),(38,136353803935830),(39,130868802688602808906743815),(41,8892375605649576943782),(44,113260906021007),(46,62129320009783),(47,87971467542661),(48,16711999584),(49,609136323133350497794323972231),(53,1878034033922203674),(55,7674566198024459092103),(57,138555177050236),(58,4612235513111626752032),(61,136351723749440),(65,8707854109071897763973),(69,139104932995303),(70,3468280652822080651284),(71,933444573017660715312148398109),(72,626465669482842570164756783236),(73,1013430876330262687),(75,2072663),(78,1044960472708284614),(82,981897982156251301),(85,626472924366151042016800669725),(89,125358017388685),(90,1085494519158989007),(93,616566683636718958378264526912),(98,563012080190808117),(99,1026938368556441637),(100,549501283926335543),(102,102266796662933),(103,4464621029774571315217),(104,16912916604),(106,2150098843603716459574752566239236),(108,619044377583625476289812922523),(112,76473450493253093336817872),(115,8486529217774857560160),(118,25233924209),(121,968373436358566035),(129,77380587593326032837787810),(130,2039860),(132,115465624150921100235956262),(137,100615448461398),(142,549710363957796167558068674705),(146,117660629868608),(147,72544072541029185182908548),(148,1040432129908023431),(149,8523395679379462021252),(152,72845344585069535083765900),(154,67),(163,4501501007125658656806),(165,8892375605099149762725),(167,40877939517238254298639882952757133456),(171,140754200355045),(173,1153060607929049303),(174,1013431975707672733),(176,1139540463197888669),(179,14130768977492731273269),(180,37783101119884784887570452),(181,65894058146376852752597022),(182,9482761497892609032257),(183,1441187618107924501),(184,720658413684662405),(185,128459289270472276514873348),(187,968378385771675814),(188,36875853429412795251048468),(189,1657386792527913008),(190,74960115971417532077940758),(191,71780786478927096825868539432771166214),(195,237502900961340),(197,66800826099900788803485832),(208,16107708528),(209,1153060608063275196),(210,238047958810671),(211,4464580475936642932753),(212,72845455256526777952116878),(214,76472860120873842840051777),(219,549711270910478344306795102350),(221,1581108),(223,4464580475936307404817),(239,9445746393866908999839),(243,1139537164662710374),(244,8892267498363100954760),(247,1085491220019945617),(249,567659611894114294978831787170373013356594),(250,218259904036963),(251,224307217989731),(252,216060880781411),(253,5192893615759947253175826592841887),(254,16980418723),(256,105565331071029),(257,4990029902014842348417731548815493),(263,1603338648727339013),(268,98967590576260),(269,140752589611215),(270,125355869642884),(271,9335137994716411863202),(278,549495783079452719),(280,3300910480223486312211331500863461071377514532),(282,170434436194357),(283,77682671465276501625970886),(285,100067236438150),(286,9445872508950931841197),(291,1035913683047718933),(292,11363464594523072659465),(299,76166938826199303115431989),(301,1032519373351505835929488498708),(303,1787965339506745350),(305,1950094376806309941),(306,14020966716627682336813),(308,13208422760010325221414),(309,66527366144053),(310,15237519568823500128294),(311,102266259734690),(313,980563370873363775201135149088),(314,68723168157725),(315,107598382910851808959635501),(316,14020912673427523215380),(318,4612194980716792700959),(319,77380587593335930254500013),(321,9335178530961013309619),(326,238048629743633),(327,138554371768461),(328,15385071003414905135124),(330,114362363207689),(333,1008926177124515936),(334,1153045214430625949),(337,515045321926098099812703469702),(341,72544072572557129944285316),(342,999920074226901139),(343,131957436039359),(347,1387177408666705956),(350,34156213174253778937184276),(351,1040455223410811063),(357,277330607695589446404865884176),(358,477898356109135971996419629198),(359,9335137994714264248482),(360,1085469776657268881),(361,1612350795918647351),(362,9445818460806594437293),(364,4464621029774571331601),(367,1044962121035686024),(369,123160269340830),(373,4169419059958542409775),(377,5132053817308941951305837886832797),(379,9335137992517187403981),(382,837769598330101906),(391,9445872513900143747260),(399,596755108650588332469085413512),(400,9445872513900546457788),(401,1387177408398270493),(404,9445746390018416697501),(406,13208377720715449483311),(408,563016481123401788),(409,16711688244),(413,1396149423549374486),(414,1121528813736173783),(415,15975429839976319565850),(417,27717787773),(419,8855477605105967595652),(420,125909182636167),(421,42540265652215639209134905175349387421),(428,963869836059918422),(435,6247244621162348395399592877989894),(438,633898146602654646518383493313),(439,68723839205405),(440,307041168527758110209454997532),(441,14905446628856040898589),(442,7748474768760792842387),(443,851279847053607069),(445,1139514621251829917),(446,8560329699923728597126),(447,633901772900421572850433499272),(448,1108009217821393103),(451,9335083925129450070164),(454,1153045214430683343),(457,4612235508163019161645),(460,557140121105158535093331165341),(461,11437368665508002643989),(462,63475357754257671850197139),(468,500937686014194698329746387982416809009185),(471,5192893615759947235177922301583520),(474,4169450606049742061616),(476,139103322169537),(477,163284389388341),(478,463926290647785520),(479,1085494518219407493),(480,4949502226751890196112987790098612),(481,123160269267102),(482,1108007568822427798),(483,20871856222),(484,11400650854033223327797),(485,1441220604597608465),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(492,507587455961990950708201242668),(497,1031444175261311109),(498,125358017388676),(500,1720513061935964326),(501,1468220762757849094),(502,68010157747890537482051728),(510,7932996257091933094033),(512,1035945575865442438),(513,1391681012521934877),(516,1085491219617390725),(524,15053020595190753755202),(526,923326993851793540),(528,6247608628430823146992894694826004),(529,932334193106534532),(531,8117414157133750182035),(532,986377388634980484),(533,175928370536465),(534,68010121102126211715170406),(536,5111783786803894541264086122365078),(537,968374535534575763),(538,75566055071188231870718099),(539,1711436586065436741),(540,116009349562505),(542,626464157218677831915835392145),(543,9003056068993060839629),(546,9335065932723589333078),(554,4058747622506614882342),(555,115465993139847419222679600),(556,122060220588179),(557,170427993727023),(568,544996035031523383),(569,72846562295392469364818062),(571,123314603042287727034376258),(574,1387164214124494868),(577,8302025743298712567953),(586,13909844948899899170871),(594,8855446084306689687696),(602,14094699632680401018900),(614,25994340227052891329839108),(616,8412719720189254008932),(619,122060220711062),(622,1153045214563803169),(626,127557308653639),(632,139103657705574),(635,623996137740767002339090776239),(637,14094924821460815765542),(638,76171403532808471092543643),(639,9224385467181551575197),(645,8560329707073440440524),(649,1044962121102794887),(653,1121523316110786767),(654,2515281263158786803703400460992540),(662,1860048775491149894),(665,14942340134597927993410),(666,14906410421716555046944),(667,175926222757905),(670,14130674391454189142071),(683,15385471870511187009589),(684,522459663977790119690865098897),(686,11437458737499946008580),(690,1139543212379906212),(692,207264451928081),(695,16912449623),(698,76170222387180121214386262),(700,1044962121573073041),(704,626470506366910834173971660960),(709,609140252142259762632718696595),(711,15436906723),(718,77380144848943670346965168),(719,463926291654434838),(720,33854018585804027250196524),(721,1013431426018992285),(725,1062977070777794724),(728,6287809440369762425722977250328582),(732,995364245246640188),(733,549710363109187388973622886534),(735,72845344589573134576918664),(736,765124324423195948499841065013),(737,139103255052384),(740,6247316433774291003500496737894420),(741,1080995317578129614),(742,1044960471164297352),(743,609139043400997661833436848294),(745,1013422626704695429),(748,720662262109577349),(755,1387164214258737172),(767,8191250673024489439367),(770,7181353014),(772,1139543212245663908),(773,1013430876867125393),(774,3726535069854014521392),(775,2150185509078721687468452836917285),(778,228706002411552),(781,309519165997544756919495245870),(783,14020088513049668362285),(785,13429788193594314162220),(786,37480722248663321169739820),(789,1153045214363517088),(794,5132068668962635871980456785469597),(796,1153045214095073440),(797,1139547610023682263),(798,1135037413527748780),(802,115465624150917801633890374),(807,13503521126143398363182),(810,77380144848956864553672879),(811,1387164214594297909),(812,131957436235982),(813,138555176222816),(814,131407076245678),(817,8523125425466923597956),(818,1639378441399312433),(819,15237978979416872386663),(822,37178564594246758133350444),(825,127008023134343),(826,97023012147880760823234596),(829,15503909011),(832,6247586343998958740120056403238932),(833,8892366597351481647284),(834,42540427911505465924779328036943560866),(844,138003139313814),(846,8855157817642694377618),(863,1121528264114610350),(870,15385147562958699069493),(876,4612235516959112183837),(877,138550612820088),(878,8302030215556687446044),(879,1135025313731870844),(883,1711436584253612092),(884,117658214146076),(887,108209781791927237838544900),(890,9445872506202488275101),(891,138555311210682),(893,16913186940),(898,9445818456959310586071),(899,1117018066275606614),(900,1711436584052072507),(901,77380144857966263838302384),(902,8191340761509711290518),(903,7084369465202650300469),(904,77682819007702244307476660),(912,1153060608667254972),(922,14056927951404959326309),(927,4612149942519683538997),(928,126035128889807458127282244),(933,1153045214430625985),(934,67102393472023290916814995),(935,212945636062480596847296561156),(936,1787965337157812228),(937,9187541525778134745284),(938,1751958533056086060),(939,1855538575371026452),(940,132506654629974),(941,486445391383289909),(942,7748447747163028619411),(943,15385147558008749203476),(944,208915598639164),(945,126458199482470),(946,188572552847382),(947,7932829615108083712054),(949,1769972931565568044),(950,999917325514866823),(951,864795044384989340),(952,125358687854692),(953,77380587539282836839481501),(954,13134969048988400787509),(955,114362498449541),(956,208915598770267),(957,3252503),(958,8302030241949530955840),(959,262470492037476332793191841836),(960,2535600815799799992403616084795452),(961,229256563433501),(962,170431214968885),(963,1607818055877165076),(964,544992733878804497),(965,122060220784775),(966,3318049),(967,3252519),(969,1085495067438268552),(970,3449129),(971,3481897),(972,3547433),(973,1139530566855147724),(974,616566683673625959525132976272),(975,1783483730447679532),(976,563009331411771440),(977,1819512527466643500),(978,1842030525603495980),(979,7932955736241568268423),(980,8781690632659889864870),(982,2535581007550171806211996372992020),(983,15975267707640552390686),(986,123617277219031559224901678),(987,4612100382582146220070),(989,562997785868419103),(992,3547447),(993,945862663575195233759448121438),(994,14942340130748496445506),(995,1139543210634780829),(997,25637412986),(998,139102583488540),(1004,3547457),(1005,1335399),(1007,3318087),(1008,454899300452180016),(1009,13909390029261569319013),(1010,76170222706938443335385141),(1011,37782842991578435641458692),(1012,1085494519159070935),(1013,14906410421716554874909),(1014,3318105),(1015,9445872508951535780027),(1017,1026900988382969956),(1018,175926222905376),(1019,1387190602873348132),(1020,3514709),(1021,114362498449553),(1022,1860048775423967287),(1023,127008828481686),(1024,9076883578784258318534),(1025,123709488226439),(1026,3514711),(1027,1044962122311065735),(1029,864771401797632064),(1030,11363649248705133125652),(1031,2150173131189928875084353894891550),(1032,1134987379439861884),(1034,29319919527915764756774934),(1035,1013430876397371487),(1036,3514721),(1037,131951194325124),(1038,1121523315976626358),(1039,963850593599782998),(1040,819735405523927094),(1041,1035908187637710950),(1042,1008886589873487968),(1043,1441187617906622493),(1044,3416421),(1045,1013431426018943109),(1046,3481957),(1047,1607835650009628692),(1049,197370726719591),(1051,8302034753246813462673),(1052,3481959),(1055,139102583783488),(1056,1387144422915194909),(1061,657604719426961424),(1062,11363649248705133256724),(1066,3481969),(1069,1860053722890649650),(1070,107605761626497342771732500),(1071,4464580475937112850464),(1072,1108018014988288207),(1076,1153045214429700129),(1079,13134568226422339960885),(1080,257522056057354327554863267872),(1082,1139543211977179296),(1083,132506655137927),(1086,15790975927630359339028),(1088,67078330368104),(1089,1134992872366907445),(1093,8892344075504718553248),(1097,9335097462319832539309),(1098,6247244621162532862840330510303238),(1102,262474118076966323544475885574),(1103,1117012568181407864),(1108,118208238616711),(1113,9224493560170953719986),(1114,563012082741321822),(1119,132506520920197),(1125,1085494518890553540),(1135,83021986971678),(1145,37782732189509659102978096),(1147,1139543212245655728),(1150,11843372695856515293204),(1151,9335137994716412084412),(1152,1116993323036344440),(1154,563012082606768181),(1155,9445872500153832145056),(1157,1153054010859307153),(1159,307042076661112988414421516332),(1160,4169428084750654242847),(1161,495449289687171103),(1164,508963389251788831),(1165,1711436585125814331),(1166,1099010815733571789),(1167,563000535318757424),(1168,126459139006569),(1169,7563885733583007129735),(1170,1616859344019447902),(1181,7637744768021773295752),(1187,562997785868541983),(1193,1139536613564719249),(1197,1387190605624811570),(1198,1013431976714698897),(1204,136353804124257),(1211,544992733879042080),(1212,1441187618443485213),(1213,36573843258872980180303901),(1215,108202661339683947196882988),(1216,14020088513050473668653),(1217,1333122666856620037),(1222,1116972980930379896),(1224,4464580475937112711197),(1236,8892357587952733921380),(1241,123705862897680),(1246,1387144422915153940),(1251,10920963441173062778888),(1253,77380587570808036982833302),(1255,59847953106111429574983815),(1259,1441187618913247261),(1260,15034138745),(1261,25636610142),(1263,25636356179),(1264,16710549556),(1265,34156213174254881670037540),(1266,11400551763843150684164),(1268,3383607),(1269,210015110307871),(1270,3416445),(1271,1071984270166614182),(1273,544759509646406076895413289100),(1274,227055459819542),(1275,66527366463543),(1276,170427993726998),(1277,1396163716932083743),(1278,3383679),(1279,2535581008456939921856172757729324),(1280,68725785403421),(1281,563000536795152415),(1282,56826191963905616159858828),(1283,1441205211435073553),(1284,123709488226454),(1285,4612194981816908087344),(1286,115465624137407002751778886),(1287,136354475982934),(1289,134702322122872),(1290,136904499298368),(1291,1157562001754161216),(1292,1153060609405583580),(1293,869299742987010207),(1295,34155954856766561480736800),(1296,819740900598718518),(1298,106113677393950),(1301,1139547611097530583),(1302,21542944862),(1305,169878237888550),(1306,3416405),(1307,9335151512112632447172),(1309,127008962699430),(1310,2629941),(1311,15827743316089871400992),(1312,127008023134358),(1313,127008023134391),(1315,247727119113945108),(1317,25636610158),(1318,15385134050509878386741),(1319,1396146124611698710),(1320,132505782591621),(1321,122060220809399),(1322,2629943),(1323,8080498149338322731155),(1324,7010478906672380297358),(1325,19647258416743740181053460),(1326,8191070527389791600782),(1327,549495785696714802),(1328,1153054010859290784),(1329,1387138925356941332),(1330,210014103650355),(1332,136901411995702),(1333,1153054010859290769),(1334,25636487219),(1335,9445872508951536042172),(1336,8892375604550803300525),(1337,968383332164452484),(1338,74357203016031898994720918),(1340,1013431976714281105),(1341,1966243),(1342,210014305050718),(1343,127557107761288),(1344,3416373),(1345,1153060607593439420),(1346,9445872508950931939516),(1347,9445872508949925167261),(1348,562997786539450385),(1349,3137857),(1350,495447640419729440),(1352,9445746393866841620625),(1353,88521222914112),(1354,7932955736241568268438),(1355,88517128732700),(1356,1153060607592603709),(1357,3449209),(1360,544992733878943776),(1361,1612350795918647366),(1362,123709488152735),(1363,3383655),(1364,563012082740944949),(1365,945893788581408822570730930212),(1367,9335137999664684245217),(1368,25636356147),(1369,9335052421375286984858),(1371,720662262109593736),(1373,4612194985665400447024),(1374,131407076188334),(1376,609136625549358407283098419335),(1377,9445872508950931792053),(1378,9445818460256972750982),(1379,11806880083053258440752),(1380,169878237913110),(1381,1157564208629350464),(1382,4611978782643293831200),(1383,3578961113415845969949),(1385,37783433282875301464145940),(1386,34155880939183128199823380),(1387,228702781145120),(1388,2398346974700297814048),(1389,2398346974700297781268),(1390,2398346975800010735636),(1391,1711436584387518493),(1392,87970997764241),(1394,1121523316177952950),(1395,2398346975799809458208),(1397,702640713217089569),(1398,968387732627292295),(1401,1441205211434975263),(1402,549490835277103142),(1403,66527634972710),(1404,563016481123401820),(1405,136903896260767),(1406,1139514621721690274),(1407,1387141674270367780),(1408,1139531116677685405),(1409,1139538264443338957),(1410,626470506219363903182596628668),(1411,170427993727014),(1412,1603338098971279413),(1413,134705074331846),(1415,25637642334),(1416,279807395833728110513388732462),(1418,1108005919286091926),(1419,31435871586986661823938568),(1420,4612122897831168360479),(1422,8855464076159572877366),(1423,633901471333153050184327495884),(1424,100067437764742),(1425,4612235516959917572128),(1426,4464580475936642957341),(1427,115466436739913713262796860),(1430,9445746393866707402911),(1433,3547445),(1437,1085495067304034440),(1438,10920981453923647135782),(1440,75264487744079729758052405),(1442,563016480854868028),(1443,549490835277127718),(1444,563000535318757408),(1445,175934544551984),(1446,1108003719927218271),(1447,1153054010859290781),(1448,1441220607819128885),(1449,1720442134777831503),(1450,7674566190327676371077),(1453,14020088513050473963612),(1455,5111711971772587458231506138464396),(1456,68725986828317),(1459,262463237744594294381683556356),(1460,2398324453952576552982),(1461,8302025743298779676831),(1462,8302025743298712887456),(1463,1153058410180968679),(1464,9445818456959444811983),(1465,596749969571990183642462126112),(1466,15200680133767885266997),(1468,210014305001551),(1470,74961887345325338613285000),(1471,1153045213624926303),(1473,3121509),(1475,127008694296791),(1476,118210789040275),(1477,981902380337037433),(1481,33551491928950896100589612),(1482,208915598376989),(1483,126035017970627493184659485),(1484,2535563672459985595237813312790574),(1485,118208171507857),(1486,563012082741067831),(1487,544992733207773206),(1488,210015110225951),(1489,87970997764231),(1491,13208765033582005379170),(1492,123709689569413),(1493,1153060607928934560),(1494,309521885896220999690805018669),(1496,9445746393866908729503),(1497,9445818456958974943392),(1499,9445746396066401747101),(1503,9076843046387410083975),(1504,626472622134718654160500687036),(1505,309521886228293921513503588400),(1507,15053020599040051101762),(1508,9150670556171292041255),(1509,1013430327111630998),(1510,139104664338552),(1511,122060220711071),(1513,20771337532983820924986806187289886724),(1514,614081130122138649675026276472),(1515,1711436586065297437),(1517,1387177408264028205),(1518,1044962121102721159),(1519,990895282651799685),(1520,131951059542065),(1521,562997786203906077),(1522,562997786539450397),(1523,66497856797758229383905413),(1524,15237573608719084118071),(1525,210023566991510),(1527,10920940899535627329574),(1528,1085494518890414216),(1529,135254360244371),(1530,74357129229031411410845828),(1531,115461492611737123309273182),(1532,4612194980714980540464),(1533,1335383),(1534,9297978754048064987190),(1535,9298194926832661831741),(1537,77380587570812985120686244),(1538,139102583701558),(1539,1396163716931960863),(1540,7047444454062500708488),(1541,8523395679379461947524),(1543,25636380763),(1544,136353804714048),(1545,436884901539864605),(1546,594282856124500891624589729940),(1547,1441214007528095776),(1549,563003284097769503),(1550,7932901679850289528979),(1551,508967237945057333),(1552,136354743591017),(1554,563012082741026876),(1555,13208337187768711561271),(1556,210014103674911),(1557,9150589481488032718968),(1558,7932955736241568268447),(1559,886440029462144617835840471141),(1560,936845490254913676),(1561,170432557146150),(1563,7674638256169058181253),(1564,968383331761438748),(1565,122060220391559),(1568,968387732626989206),(1569,1153045214430232721),(1570,1711436585461653596),(1571,74961333834901890245099640),(1572,9335137994714264338594),(1573,1139543212245418148),(1574,68727597809768),(1575,132506252460225),(1576,108210298305266001851637798),(1577,1026940575633997924),(1578,8302034753246812422172),(1579,98966516703367),(1580,1153054010859282625),(1581,122603936096360),(1582,463926290983346229),(1583,25636356155),(1584,130857387729111),(1585,1108009218089869462),(1586,564544788650871282852725973045),(1587,123158255108150),(1588,1153045214430617760),(1589,132506252435649),(1590,118210788769887),(1591,563012082606809148),(1592,118207567093831),(1593,118203875909655),(1594,25636487227),(1595,66527366266935),(1596,981902929958592674),(1597,2271899778577775274351287710793772),(1598,9187564039927511089359),(1599,1441220604597854240),(1600,981902380337037398),(1601,544997684298965086),(1602,118211594346631),(1603,4464580475936307404829),(1604,549490835948273696),(1605,13577312604388730732561),(1606,9335169515514481582200),(1609,3800484181233130405896),(1610,68727597834343),(1611,1612345298226110519),(1612,1085494518219407496),(1614,1117025213370474616),(1615,76473782561670216627486877),(1616,139104932995287),(1618,8228216242957416915008),(1620,1135007168165814326),(1622,139104663568484),(1624,127557107327109),(1626,127008492937366),(1628,1044948926292172936),(1629,1044960471164190852),(1630,8855419053362740609158),(1632,277331515939669825596911108140),(1634,127557309087877),(1635,139103523487844),(1636,2398346975800010866710),(1637,3800322043399737966614),(1638,175926222774289),(1639,122060220588167),(1640,1085495068646211729),(1641,8412652158497523302532),(1643,66498484090639526938181777),(1644,72845898136035275568423069),(1646,4612194981814492168240),(1647,14020088513050138124341),(1648,981886983952621719),(1649,515044718053547161499015979150),(1650,106389051217826614702506001),(1651,76472859940697968619978892),(1652,1153045213557817503),(1653,549707643026093256057979797638),(1655,999917328669073543),(1657,76473782561672966145056988),(1658,15237506058024617820215),(1659,9445872513900143747292),(1660,9003051565393433100421),(1661,1108009217821393055),(1662,8892375604549394137252),(1663,1008924524165496928),(1664,563003286043926557),(1665,111225344855152483302383633),(1666,138555176222774),(1668,9003096605238333579428),(1671,1121527164602982497),(1672,9445818463007429894320),(1673,4501428928088258109457),(1674,1153054010859307168),(1675,170431214968854),(1678,68727597760606),(1679,1121530463808921815),(1681,9335137998564367016093),(1682,563012082606809141),(1684,131956831281231),(1686,136904701681879),(1687,68723839066141),(1688,1387141674270367764),(1689,170434436194354),(1690,1071984270166909094),(1692,11363487112521276694548),(1693,981889732597473426),(1697,1108003719927685270),(1698,1441205211435073565),(1699,1441205211435016221),(1703,1044962121572974728),(1705,123709487833223),(1706,122060220711095),(1713,1044960471835836614),(1715,1013430876867518624),(1716,1071984270166999255),(1717,4612231011161266708509),(1718,1044953324808372359),(1719,1387141674136125469),(1720,19932323944),(1722,139104395993245),(1724,107599010140684363212816420),(1725,140754200461543),(1727,1157564208629153856),(1728,8117414157133615906949),(1729,9335178535360133824573),(1730,87421241950353),(1733,1121523315238346888),(1735,14899929223),(1737,28411786127989469291429910),(1739,70126220951342272520568966),(1741,1108003719927611527),(1745,20871848040),(1749,197366028582950),(1751,1044962120297414791),(1758,27716984926),(1759,1720497661390233703),(1760,118209647952019),(1761,2398324456702026686484),(1762,1116979029250982008),(1763,132506654990502),(1764,61147003104702867452716371966354128924),(1765,1008926177124515961),(1767,175929444278332),(1770,12080947341),(1771,1441187618443624493),(1773,210015110439015),(1776,7748189990480797316851808225034271),(1777,549705528586604144961552375943),(1778,10921017483819506597896),(1780,60150036978055297937506438),(1781,207264250519590),(1782,1387137825308385300),(1783,1711436585125765173),(1784,1720443784716410974),(1785,13134550210374361653293),(1786,15089914069593136472110),(1788,207272907956279),(1789,127557309087889),(1790,262474420603564631530274086916),(1791,1441220607819128877),(1792,1697914241036107831),(1795,13208364209916567142455),(1799,9482765964655509372982),(1801,76473118411324069168709764),(1803,13577312604388730732609),(1804,815240053776629790),(1805,981897982156128310),(1807,1135026966690889852),(1808,1035947774888738918),(1812,14905446628856040955950),(1813,344407298648360227072717044857660658319505),(1814,1008892638194090080),(1816,123705863176220),(1818,9335047910077265846336),(1821,123705862881296),(1823,210014909112367),(1825,1157557610485874752),(1826,14094753691269427855407),(1827,13577312604388730470447),(1829,945817323322278858333910155308),(1831,1013422629388877957),(1832,1116980128896811128),(1833,9150598491985956544632),(1835,9150598490336890331256),(1838,9150598493085333971064),(1839,76473450434699699634307231),(1841,9335178533710396661980),(1850,1720545489340260374),(1852,1013431426018943123),(1854,74962182511230070920511590),(1855,132506520756388),(1857,210015110225943),(1860,9150598490336890830968),(1861,309517049787010571166598676524),(1862,1301598570319036460),(1863,1387144423049437213),(1867,614081130122143153273781026832),(1870,9335169517714511872120),(1873,136904633532470),(1875,8117288054694178029629),(1876,9335151509363719110844),(1877,1121524412534521910),(1878,6247244621162532862840329503670278),(1880,140754200477925),(1881,73753035317191151109456005),(1884,2292187139941215097370564656316460),(1885,136349240860792),(1886,1044961022799421573),(1892,1400676115739500597),(1898,9335065932723052347456),(1902,27716730931),(1903,468430992873807925),(1904,56631627276341),(1906,169881459154997),(1907,463906499438485533),(1909,3468280652822214918176),(1912,9335174033410109513908),(1914,9335151509363181977757),(1915,1071984270166769703),(1916,1044962120431427623),(1917,549700692145365843807275499662),(1919,463926290647785492),(1921,9187559474197489819701),(1925,2150098845719558045365482201071620),(1929,508963389050380341),(1931,75264081699513687138377782),(1933,1153045214430208095),(1941,1004404982089474194),(1942,3468280652822080782356),(1943,2398346975800010866708),(1944,123709958094993),(1945,1121528813467713696),(1950,140752589545631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c244879d12bd 0xf418a8e350a36 0x30e2f980610ac2 0x2ec06180ab1175) (w 0x34b441f40ab92de 0x10c2055c0ab12de 0x27ac46d811b07e6 0x25ac0ab896302ce)) (q (w 0x1be43a38335005a 0x18405586e50ac2 0x2ae03081250be6 0xc54001836917a5) (w 0x45460540bb8606 0x138403040c38556 0x1acc09c84da81af 0x1b2440e83f31b16))) (q (q (w 0x257c0b3c03d062a 0x494030421381ae 0x2c6433c8ef6824b 0x329409c88db1932) (w 0x1acc26a8d7b09b6 0x1b2440e83f30d3e 0x25bc1098061062a 0xcd401682e70116)) (q (w 0xf405585ef024a 0x49608d8c408157 0x2dba055c3370155 0xf418a881d0d3e) (w 0x75c03742138be6 0x90e5df8bdc80df 0xb405580c50079 0x95c01640c5866a)))) (q (q (q (w 0xf42d980c5066a 0x95a062c6f90156 0x1ffc40e42578df2 0xf02142c03d062a) (w 0x163435e83350116 0x1e6c70f42a18bd6 0x2c0c48e87468557 0x55c11b84690556)) (q (w 0x1af42c68d0f15ca 0x1842b0803d062a 0x17cc06280ab073e 0x37ec26884d482af) (w 0xfcc0b3879d0d66 0x22c06b8995103a 0x1b242f981571372 0x1842b0803d062a))) (q (q (w 0x3fc14240d7818a 0x14ec57987cf13ea 0x18401e8afb11ca 0x22c4da82c501ae) (w 0x331c05580c51372 0x2a320abc0c51372 0x29646c28be115d6 0x34c066853105c6)) (q (w 0x15844598ab305fa 0x364157863f0156 0x1c4c01e83150de2 0x1af46bd84250542) (w 0x22c35f82b104ce 0x35c2c683350df6 0x55c68780c50d92 0x2b3c3e640cd80c2))))) (q (q (q (q (w 0xdc1028dd5032a 0x33425983d119f2 0xa8438880d90e26 0xb417386fb0de2) (w 0x35ec11b833507ee 0xe7c00d83150d92 0x1094055803d018a 0x17ac2c686bd01ae)) (q (w 0x2b9403081571a1e 0xde01e831502ae 0x182066c52b13e5 0x72445840d38a76) (w 0x183a06bc3ab15e6 0x1a3c338859708f6 0x303c3958c5f1622 0x191c4fe882910aa))) (q (q (w 0x1f443ea86030c92 0xc1d58a8d0f9e 0x267206cc2c5062a 0x13bc75340018002) (w 0x71401a8e1f15b2 0x23c40b68d4f08c2 0x4e40b384d5198a 0x1b7c08d81370266)) (q (w 0xa14173820d0d66 0xb440e821307e6 0x1b2436a86db0df6 0xf40558061062a) (w 0x3162f98037018a 0xd3407f8ac90605 0x78403c8e2b0286 0x4de29186f105ce)))) (q (q (q (w 0x1e74000c0970001 0x22c01b80610ac2 0x17cc055803d062a 0x3c65d4157818a) (w 0x4dc00083f302ce 0x22c01b859100c2 0x1aec0ab807905be 0x2ac01e85f3018a)) (q (w 0x17341fb8de88003 0x209bc0790266 0x164400d8137041a 0x2ac1cf8157006e) (w 0x34c33a40018be6 0xb142f088b101ae 0x1f3446682850236 0x22c000820d159e))) (q (q (w 0x3140558061062a 0x41401b803d05ce 0x20ac73c83ce8003 0xf65d48cc4806f) (w 0x1864af83651181 0x2fc05c82810111 0x2ae00a8cbc8117 0x2e62938e790a42)) (q (w 0x20da055c0190155 0x1bc43cd40c58932 0x35e323861a81a7 0x4de291852b0155) (w 0x162a0abc34f15b5 0x1244055416785f6 0x2ccc05d831a82db 0x1c0a05dc2e70f82)))))) (q (q (q (q (q (w 0xd7c0b4419586ae 0x84e1b58bd682d3 0x8de472854f1329 0xa9412e863d1a21) (w 0x12746b18b1f157a 0x21cc4fe8dda8503 0x1aec39986e0850b 0x185c10889e28543)) (q (w 0x17fc20042118582 0xabe1f781248557 0x36a158c5f11a69 0xfbc57642df8d46) (w 0xbc65c3803c85c3 0x218c3e089fd1ce9 0x153463e42fb90da 0xbde24b82f685fb))) (q (q (w 0x5c207bc0f70059 0xbd4016417183ae 0x8f639c823c85eb 0xb2181c3850059) (w 0x2814016430b8626 0x3ee07d802c8627 0xb207ec2ff01f9 0x3e401640f181e2)) (q (w 0xc46188802c81f3 0x1b1a19ac6c30059 0x1b14016438585fe 0xc9e193802c8723) (w 0xb21bcc3790059 0x85c0164215842a 0xce617f8338842f 0xe3a10cc2ff0431)))) (q (q (q (w 0xc34016438f85fe 0xe261c4802c861b 0xb21d9ca130059 0x2bf4016437786ee) (w 0x3ce079802c8783 0xb21edcdc10059 0xbfc62b43f78eba 0x10c617f876e8803)) (q (w 0x384a232ce190059 0x224c016446985fe 0x122617f8ef088f7 0xb225fcebd0059) (w 0x2b0c01640918122 0x40e081802c89a3 0xb226fc2ff16bd 0xe1c01644ed94e2))) (q (q (w 0xbfe17f8682870f 0xb2277cce70059 0xd6401640d181a2 0x7e00f802c86b3) (w 0x265a016c2e71add 0x11143b88ac51dfe 0x1d0c5308909043e 0x146e195894903da)) (q (w 0x6ec19582751291 0x240388cd28ab7 0x87c222851b08ce 0x3a42ad89a11756) (w 0x313c24e81bb1212 0x87e0f6874314c2 0x8841148dc7132d 0x1bec64086e5168e))))) (q (q (q (q (w 0x87c3748d750a4e 0x1d0c5308c590a62 0x25240dd81ed189e 0x12c1f5421f8656) (w 0x19041148e070636 0x1f7c255885b03ea 0xd5c3d1879f0efe 0x116c62286190e06)) (q (w 0x2e422985750dca 0x1f044b889990a02 0x218c553886513da 0x21b459986fb17b6) (w 0x87c4ce85e50dae 0x6ec195894905ce 0x121462d857c83eb 0x186c25b819488cf))) (q (q (w 0x1904309861903e6 0xb1c33786710c8e 0x2ac23a88a109d6 0xd0c0ae857d14f2) (w 0x25c4372845b08ce 0x21944f687c110c6 0x1b5c436886b10aa 0x7d4173899d0bca)) (q (w 0x25240dd81ed0df6 0x322a0cac21f0656 0x161430888a108ea 0x1cec29481611886) (w 0x21ac42a81ed032a 0x87c4ce85e50dae 0x31a4069871e82c3 0xc5c06a89f881a7)))) (q (q (q (w 0x34c2228ce911c2 0x31c39d8bab0d82 0x26841a683550416 0x1e0c01683071bda) (w 0x2ccc0b086e901d2 0x1b5c43688650f82 0xb9c10f899d0bca 0x7b419581bb1292)) (q (w 0x33e2069c9711332 0x17b423480d58b1a 0x117440741618b1a 0x656372872913b6) (w 0x215443189fd08ad 0x3c0b541f390d6 0x25c470416b802a 0x87e47e8c1683eb))) (q (q (w 0x1d020b6c48502d9 0x1de4745877f07ae 0x57a1a1c61313da 0x3a242c2445789e6) (w 0x119e31c8e53176e 0xd1a234c3530f69 0x1d9a1a3c3f30eee 0x197c055401b8036)) (q (w 0x2f2c00a442d885a 0x309a255c3f51412 0x1b946f044b787d6 0x156e0d0896a8a37) (w 0x15d628f852518f1 0x77e24e874303bd 0x162e24485f50541 0x2e7a2e2caa718a1))))))) (q (q (q (q (q (q (w 0x25c2b745c78452 0x17ae2e58c608adf 0x1f9a2f7c6e9119d 0x41c18d45f38c8e) (w 0x81c4e3431b844e 0x10942978c688bff 0x3a742c244258836 0x17dc2d3460f9766)) (q (w 0x1072310c3dd0c52 0xdc2314c0f501de 0x1f041d389f90676 0x1f944ce46378fb2) (w 0x252231ec7330e7a 0x19ae39f8661865e 0x1cc439e89a11326 0x257c3708001132e))) (q (q (w 0x158c4ed466f866e 0x27f45a987c50a6a 0x218c21d85050fb2 0x1b5c1988b4510da) (w 0x2664335899f0bba 0x1416372835f12e2 0x14144cb80010099 0x17dc5288414809b)) (q (w 0x14d619b895e8a0b 0xd7c46086f51341 0x2c22335c34d06ba 0x1e5c41682510046) (w 0x19ac32b87b113ca 0x175c114875b0c22 0x265c063863d0cc2 0x267c1cf89950002)))) (q (q (q (w 0x267c29a899f020a 0x31e19b899e8047 0x18f63498dab04d1 0x20e41344657828e) (w 0x1904335c7bd028e 0x26742ed8675960e 0x44cb82290b16 0x19e628088688b17)) (q (w 0x1b943db8ae715ea 0xb9c2c589a106be 0xcbc4a48229020a 0x162e4af8001132e) (w 0x19840a3c229028d 0x267437285db0c82 0x162c399873d1342 0x8c0008997018e))) (q (q (w 0xcbc4cf4023933e 0x2c2401386ee818f 0x19ba013c2e708fa 0x9c4ca85f50912) (w 0x2a0441487971072 0x19d43dc87bd133a 0x31c4a48229160e 0x2f344cf8001132e)) (q (w 0x13602689a0818f 0x31e0118993018e 0x1af433784890099 0x176c2eb899d132a) (w 0x44cb80c70ba2 0x4140118993133e 0x1364cf8535133e 0x31e114866b0f09))))) (q (q (q (q (w 0x22e20d848d0115 0xc7402582ef021d 0x8a42ee8e01062e 0x1f043cf85a10ef6) (w 0x17b46d7410f90da 0x8841148e7c8913 0x1c5c32a83c08a6b 0x162e1f38b9c8783)) (q (w 0x3ab232ac90f0ce1 0x16f4599822b044a 0x1d7c381883510fe 0x16f61b586410dca) (w 0x9061208dfd060d 0xc2a0eec1dd0af9 0x14ec62f4215842a 0x19a413d83a48cc3))) (q (q (w 0x6e464442c18582 0x1f407d81968cd3 0x9c61388afe8cd7 0x31ec660845d18e9) (w 0x14fc2a284188cdf 0x1a0e5f2856e8ce3 0x126583804913f1 0xa862fc86cb0541)) (q (w 0x1a7e36b878310c9 0xeb213bc27b04ed 0xb2057c0af0162 0x100c420427b9666) (w 0x1fe426186970d22 0x147c0d6440390fa 0x1a4624c895c835b 0x34a35fc5251509)))) (q (q (q (w 0xee404b8023012e 0x1b0e2a4889e8047 0x2a52362c9251545 0x4be0978233072e) (w 0x190455389fd0211 0x8ce1a0838e8213 0x33f21a0c4e31291 0x2282363c00f07c6)) (q (w 0xf0422246c9812e 0x1321e0c9090e32 0x279457f46db8daa 0xfae1f586c48dc3) (w 0x13c2201c0e90805 0x11b42c146c590c2 0x257c4bb85d101c2 0x1cdc36d899f0046))) (q (q (w 0x1bbe222848b069a 0x320237ac73718d1 0x1ab437886f50c42 0x1cdc36086ef19ee) (w 0x1ab436086208ddf 0x228237ac73719ee 0x397c16888e10382 0x1bcc37a8c810b02)) (q (w 0x1cdc4848cf70de2 0x1bbc313802312be 0x6f479e88e08b03 0x160429484451182) (w 0x1cdc011895f0dde 0x3a45368ada8b03 0x3841e089fd0c7e 0x25dc1d385d10f9e)))))) (q (q (q (q (q (w 0x257c0c485771182 0xd3436d899f0046 0x2aba0c4c5810372 0x1ca431f89770ba2) (w 0xd341d387cf13fa 0x8c4af85810372 0x1cdc0c48cf70dc6 0x160a0c4c6db133e)) (q (w 0x1114245855103b6 0xf060c4873711fe 0x1a242e8863f1101 0x177436245778d1a) (w 0x6f42bb82b31542 0x230424583c111c2 0x111435286ad0dc6 0x62447f830f0a52))) (q (q (w 0x8c4af87370c4e 0x23020c4c6db133e 0xacc4cf8c871aea 0xf0636d802312be) (w 0x17442ea850b09e1 0x267c0c489950782 0xf06245841b0db6 0x1754345865109e1)) (q (w 0x11bc671450b8ba2 0x22840f58d151aea 0x1f6420d862f199a 0xf0428586d710da) (w 0x8c4af87370916 0x6244ca86db133e 0x333448588a088df 0x11b4011895f0e6e)))) (q (q (q (w 0x21b43ec846f0d12 0x122c1e0850b0dae 0x265436d899f0e6e 0x1cdc79e88e10312) (w 0x1b5438389768783 0x21d40dc804d0312 0xd7419a871e88df 0x157c378846f069a)) (q (w 0x111443a857b03b6 0x35d4460849d0e6e 0x17dc1f243c18782 0xb82237c2e10826) (w 0x318453a850b87ca 0x1cb44d2863f0d9e 0xf0c298800914fa 0x15de08f83f509ae))) (q (q (w 0x110e2238443081d 0x206a223c7db1229 0x26322c0c6630eb2 0x142a2eac115023e) (w 0x103a285ca750786 0x129626983c3094a 0x157a269c4c513b1 0x1b941094425884a)) (q (w 0x149c24b874a8427 0x131433d85808c5f 0x198e34a8df28b03 0xa6a158c6530561) (w 0x13d421c886114fe 0x13d62f8890d0d66 0x12de2c48c97096d 0x194e2aa85530535))))) (q (q (q (q (w 0x1a363fa8df5074d 0x1ca4362c45d0b41 0x1bd63498ab10ddf 0x22b2380c001132d) (w 0x382383c8a109c6 0x1afa070c49d0bee 0x1fc50d46bf8e6e 0x25416681b5016e)) (q (w 0xe0c5ef882100da 0x1fe15681e111f2 0x302205bc11b0672 0x1b452e81b50302) (w 0xf3c6f1805b0ab2 0x1b2c26b84d90bb2 0x16e156811b03c2 0x386c15383fb139d))) (q (q (w 0x264040806d036e 0x10f40cb882104ce 0x2dc1c480f70cd6 0x23e4156807f00b6) (w 0x16e08d8b0103c2 0x386c03fc1e11245 0x176205bcb010aaa 0x6de08d818183c2)) (q (w 0x63c0db814d1041 0x78447c80b70c52 0x2c042aa8e1b0102 0x33202dcc0500b6) (w 0x148c70d40b7883e 0x17c46cb40cd8a56 0x1a641a68320836f 0x3ac07f86e109b6)))) (q (q (q (w 0x1d6c77f8a4f0c22 0x6dc71082291d92 0xf4c40d8767062a 0xf441e78097103e) (w 0x83420e84290846 0x1e2442542a78fe6 0x2a945be816b00f2 0x6dc71085dd079a)) (q (w 0x108c1e983cf062a 0x6ec405841d0852 0x206c650898d054e 0xa9e25087fa82d7) (w 0x5ac166c4e71049 0x5ae40d8ca1131a 0x1b5c40585691049 0x17740b587390e6e))) (q (q (w 0x6dc7108ca1131a 0x10a421183d3062a 0xf34153884b083a 0x28da0b5c81b079e) (w 0x1d6422341b78d82 0x13141e682a79036 0xc845fd881e8643 0x15bc1534321879a)) (q (w 0x1e6c0b58766854f 0xa9c211841d0852 0xf4c1908811036e 0x12740b6416b9036) (w 0xa9e2aa8cee82db 0x3a8a1e6c54f0ca5 0x7f462443d18002 0x48e091839c83fb)))))))) (q (q (q (q (q (q (q (w 0x31201bc5a3006d 0x176c19640c58a4e 0x30e53d80c2865b 0x5821cec3e10a09) (w 0x180463d41618d82 0x107e0de8b2487f7 0x53a06bc64901ad 0x1774238414f872a)) (q (w 0x10f63728e44872b 0xd2a101c6d30405 0xdac201434b83a6 0x11c662d816a8807) (w 0x16f2171c4a505c5 0x17dc40d44a58bb6 0x10360b6840c8a0b 0x8621a5ca1b0695))) (q (q (w 0x1d4c2d685598512 0x15642d345698d7a 0x10346e545598b5a 0x168e2b48104881b) (w 0x141419083d3131a 0xf3c190840c8b7b 0x14142118429083a 0x28ec223440d8b7a)) (q (w 0x138c40f840d03fe 0x232c22341ff8fe6 0x138c40f83211036 0x3fc2e38822881b) (w 0x11c45fa84d70d9e 0x178c20683cf0ece 0xb340ff84e3103e 0x15a41af8c6483ff)))) (q (q (q (w 0x5ac19781051042 0x441183d30642 0x7fc4c683371016 0x7fc4c6881b0bf6) (w 0x1a5437e859682d7 0x1bd20ffc3070612 0xc6418e82ed0532 0xa6637287290c3e)) (q (w 0x26ea15cc2b91c8d 0x257a166c9c90002 0x156c19b896f1942 0x419b8964860f) (w 0xf3e5658a6e8643 0x1b0a1e9c35f1a61 0x14405e440d8a9a 0xcc10c40518182))) (q (q (w 0xce2d78451050e 0x135a198c3311341 0x3fc298868f174e 0x1f044fc8c830e52) (w 0x218c4fe8aa710da 0x108e320841d8dae 0x118c1218cc502d5 0x31842f6858d0b96)) (q (w 0x2092121c3f30d9e 0x1b3c67f80c30a16 0x10a633d824307e6 0x111e1f987cb09ad) (w 0x3fc09089f91295 0x111a238cda308c7 0x20a44fe85990d1e 0x83436b886510c6))))) (q (q (q (q (w 0x29d4230834707aa 0x17944d1847109ae 0x1b3c0cc89ab0486 0x11c2223c67b07e6) (w 0x29d41f089a30bc6 0xefc03b84870822 0x17c41f986cf0332 0x13d46054505888e)) (q (w 0x111c2828cff1482 0x243436783f30cf6 0x10e4243846e888f 0x2fcc26d8a75104a) (w 0x2692237ccff121a 0x252c298844713ee 0x6641e1846f0da6 0x111c13589a488df))) (q (q (w 0x29d421c879284d7 0x1b4c0908b8909b6 0x6642fb826b1296 0x2a4c0c8426b921a) (w 0x5aa27ac34d06be 0xdd208bc1170222 0x29545a8415382a6 0x256c0a14375960e)) (q (w 0x46c4d18a410872 0x19ec4718a250486 0x2ccc173890d088e 0x6ec2f286d710da) (w 0x258419b89ad1356 0x141421189a48a0b 0x26b44d585e50376 0x25846338961066e)))) (q (q (q (w 0x141619589608847 0x3bfa2adc46d0e15 0x11bc51288a901ba 0xcdc4d681bb1346) (w 0x14144a5842312c2 0x47c1fa84d70012 0x238c53f83cc88df 0x26b40dd826b0bee)) (q (w 0x1c42118961066e 0x15a608f83f509ae 0x32ec23785f11349 0x2403883f50ad2) (w 0x2c54528446f8846 0x238c0b58cc50236 0x19ec1f986cf0be2 0xcdc4d681bb088e))) (q (q (w 0x11be237842312c2 0xf844d180e71dbd 0x26b40dd80770822 0x14144a58961066e) (w 0x252a073c46f134a 0xcdc4d6850513ee 0x14c423789a512c2 0x39e0738cff09ae)) (q (w 0x291c3de898302e5 0x268c10683bb0f0a 0x108c2e885f70452 0x25840dd85051296) (w 0x252a0b9c46f134a 0xcdc4d6850518ee 0xf9c23789a512c2 0x862073c17301ce)))))) (q (q (q (q (q (w 0x39c4ec414b8296 0x39e4b08337135a 0x228a0b9c5e31345 0x230c54b81e1199a) (w 0x38b43e58cce8847 0x11f440686931186 0x27f44368b3301ba 0x11be07386d710c6)) (q (w 0x2032211c42301cd 0x11bc0a1842301d2 0x21b459987d90242 0x134c4c981730dae) (w 0x11be19380e71346 0x38b413585771355 0x108c451814307fa 0x230c43687d9199a))) (q (q (w 0x26942ee841f0dae 0x39c471890d088e 0x134e237832704d7 0x4a41be8565135d) (w 0x17442ee89a50792 0x373c36b88a31356 0x2a043e888650a6e 0x4a6073835d08de)) (q (w 0x17444d5852d1349 0xe42d6839d18c2 0x1a84359882507ce 0x294c22c84d70802) (w 0x81439485310c7e 0x34e418486931562 0x11bc0b2835d0252 0x39c26986d3162a)))) (q (q (q (w 0x37c44d7403981ba 0x188422089ab0c6a 0x103c29889a5025e 0x1abc35086b70d66) (w 0x32141fa8c3b0912 0x38b4153829b07ba 0x11bc48680391186 0xe636984d3162a)) (q (w 0x2d464c84930535 0x17942ee89ab134a 0xf742fb8b3a8253 0x6e44bd8a96825f) (w 0xb1419380390286 0xabc14d812f1356 0x2c54094819901ce 0xe623786d309a6))) (q (q (w 0x4a2135c26b08dd 0xa9e369846f162a 0x218c19386d704d6 0x17744d240398072) (w 0xa9c471844704d7 0x221c54d83270dae 0xe64ec81210072 0x9aa153c3f304d5)) (q (w 0x4a44ec84af1482 0x31e43c9412993b2 0x135a135c90d0536 0x252c09486d71bf2) (w 0x12bc52089a50072 0x27642fb812f04d6 0xe741f38e00873b 0x9ac2578a41134a))))) (q (q (q (q (w 0x1b5c4ec85f7025e 0x9ae01c894b0252 0x27f453e8c710a59 0xf2633d8242873b) (w 0x9ac4d5839d134a 0x276409486d710c6 0x1f0468b89a48253 0x85c36b886d01aa)) (q (w 0x33fc07f84710722 0xa9c20840d593b2 0x17444ec8cff07c2 0xe44a5812901aa) (w 0xc72094c17301ab 0x21b43e082fb1df2 0x12bc230829a82e7 0x5cc07f8a4109ae))) (q (q (w 0x5ce1f98a7f0826 0x9ae0a1833901f1 0x3fc18c86630ab9 0x373c1d581b904d6) (w 0x5cc2f889ab058a 0x1f6436a839f134e 0x2194414886d0f82 0xe44a581290dae)) (q (w 0x7407380d51346 0xa6e0808f0a82e7 0x8a424a85311bd5 0x1b5c0b989a5054f) (w 0x5ce01c894b0252 0x98414484570e45 0x75c19a830b043a 0xd941a688a3135e)))) (q (q (q (w 0x108c4bb81650a6e 0x3c417a81430372 0x2fac43687d907b6 0x218c4fe817319fe) (w 0x39c06a81290dae 0x8840318a748513 0x19cc1ff83170d66 0x12dc4d286f50d9e)) (q (w 0x1f7c16288a303ae 0xeac29b882706a2 0x108c4bb87eb0fea 0x1f6426289a70372) (w 0x27f4553886d0f82 0x252c09486d710c6 0x39c06a89a30072 0x18e01f817319fe))) (q (q (w 0x273c4d285f10851 0x14c46f582210452 0x228c53984d71976 0x50c07b88c30a6e) (w 0x2434144882500c6 0x4a436b886d0fb2 0x39c06a80391296 0xe7c19c817319fe)) (q (w 0xe607380390daa 0x1f044f689fd0531 0x18e436886510c6 0xf4a01cc03913b1) (w 0x6e4540814301ba 0x8a43c28acd0f72 0x252c00089a5020a 0x39c01c89ad065e))))))) (q (q (q (q (q (q (w 0x2a041258afe81ab 0x1e141af87b91992 0x39c06a80ff020a 0xcbc4a58001134a) (w 0x26aa06ac039135a 0x26bc2e18ca10bb6 0x26b400089a501aa 0x31c08240d58072)) (q (w 0x26ac320832f1296 0x26b2094c001134a 0x4a44d64173865e 0x170a094c0d50072) (w 0x26bc09485fb1456 0x94a094c039135a 0xe40b9424b8f22 0xe408289ac8513))) (q (q (w 0x99421d866e8533 0x223437387cf19be 0x2bd43db89e910fe 0xb9c3c28c5d04c6) (w 0x1934320829906be 0xa244a58229028e 0x25d406a81290dca 0x44d280e7134e)) (q (w 0x26aa01cc039135a 0xe206ac9af1942 0x3c4c06a412980e2 0x1364082853111e6) (w 0xb0c67f89750d96 0x269425880791146 0xe403b88250cf6 0x379206ac0e70252)))) (q (q (q (w 0x3544d685dd1ae2 0x1e445182c300ca 0x209433d89a501ce 0x356094803900ee) (w 0x1cac193835b0cd9 0x317c21783a5141a 0x1f6455389fd079a 0x6fc436886311c6)) (q (w 0xb0c4ba85dd0dae 0x269407380791146 0x12c452985310cf6 0x3544a58b8907ce) (w 0x4a401c8077104a 0x35606a894b02e6 0x4a62ed826d0495 0x252c16188f30209))) (q (q (w 0x25d403c832f1146 0x44d2803901ce 0xe606a89d9135a 0x35401c85c3135d) (w 0x39e59387808073 0x7320a3c19d12ed 0x5ce1b283531d1a 0x176c125c2290ce9)) (q (w 0x6de2c681b684db 0x7f2144c45f0b39 0xb3c2f486270d0a 0x5400c816a8533) (w 0x149428f800f801e 0xf362a68b708033 0x2a943d482a90145 0xfe4239890b0f16))))) (q (q (q (q (w 0xb6c34440a38a9a 0x5aa13fc65d04fe 0x1a2216dc8bf0692 0x2562211c4970c62) (w 0x3a214c9c30f0a 0x18bc00744419766 0x111e0f68bb3176e 0x18ac2c2844b001d)) (q (w 0x33402d444b8c72 0x33645c889911b2 0x231a22bc4b10245 0x4c0b5445f83ce) (w 0x2daa006c017001a 0x138c069401382da 0x11be0b68584802f 0x335a238c497001d))) (q (q (w 0x4dc391449383c2 0x27e414d8262896f 0x1f0418d8b070446 0x17b4581429b85ce) (w 0x2f9c18544d38b1a 0xc0c10a40fb81f6 0x46c0b842158722 0xbbc256885a82e3)) (q (w 0x12b64a985fc8607 0x2ccc17381a506cd 0xd1a0d2c6d710da 0x201c0b5436787aa) (w 0x14162c6805f0bda 0x250a28fcb51064d 0x37426f45258376 0x4841fe8dfa8a5b)))) (q (q (q (w 0x15de0dd89628ad3 0x98a2bcc4a10af1 0x20c10c459786be 0x9641fd8dee8107) (w 0x256402d889884b3 0x181c301872880b7 0x614098800e8b33 0x26408e81af0aaa)) (q (w 0x4b41bd838b072e 0x2660068b0103a2 0x26c0d485551df5 0x340e8812d091e) (w 0x158c3468bc6823b 0x1bc314412d8a72 0x3c040849b0926 0x34580811d0132))) (q (q (w 0x1bc295800e80df 0x55a037cb01023a 0x37d456d409985d2 0x4c63508722823b) (w 0xe9c0abca550735 0x1ac414141a9808e 0x6a60d48adc835f 0x476173811d178d)) (q (w 0x7463198ea91605 0x2aa141c2970b41 0xa5e0068c791972 0x2c221bdc511119d) (w 0x20a1c5c20d0f0e 0x27d43ab408399b2 0xe5e4ab80ff05ce 0x20e1ee80831cfd)))))) (q (q (q (q (q (w 0x2a0442a89bd0ca9 0x123e16287d10faa 0x20a445688511a05 0x184460a886f03c2) (w 0x2f044e885e10b22 0xe7c2f08871069a 0x7144e882c50ac2 0x14ae12189b68937)) (q (w 0x23bc0e7811b0d39 0x233c06e84c10936 0x275433d852b0a22 0x185224dc5010a1e) (w 0x18445e044c1838a 0x2b541a684c10522 0x17842b0839f038a 0x27444e0867b0a56))) (q (q (w 0x3c21c84428523 0xabc3a48a411396 0xa444778b010236 0x140433d83f30936) (w 0x143c4ea8561073e 0x344e08511119e 0x22a402f816a8523 0x290c1cb8a408937)) (q (w 0x13062f88b04872f 0x17544db83e1036d 0xd342608a41072e 0x32620dbc0470a76) (w 0x46c64e8a410872 0x19ec0db88ef1602 0x27542808291097a 0x270428888cf0a1e)))) (q (q (q (w 0x78457041b7801a 0x1a7422b83388523 0x246447781cf0236 0x1444467839f01ba) (w 0x121cbc9d1036e 0x1f5424788550c86 0x24440db448f8bb6 0x272a260c9d1058a)) (q (w 0xaf441a8611185e 0x864601452b84b6 0x1dcc1ee863304ba 0x3c320852b136e) (w 0x46c157874900be 0x13044778b01039e 0x274416285db072e 0x27542b0839f0a02))) (q (q (w 0x6dc28888cf0a1e 0xff453a4397801a 0x2f7c4ab85d50da6 0x1dfc456878508a6) (w 0x223415a82c30f82 0xd3c5c98c291226 0x664023834d06b6 0x344c589c90ac2)) (q (w 0x213451e868c88a7 0x140c3258b93178e 0x363c0b544c18a1a 0x13045468531055a) (w 0x22b40e582c30fc2 0x26dc77f895700de 0x3c02f862d0106 0x73c08d82af193a))))) (q (q (q (q (w 0x12f422988ef1602 0x27544c589c90a02 0x233c28685030a1e 0x1be1cb81b70a22) (w 0xd6c1a78d291d71 0x25f44dd80471226 0x2de408e4083937e 0x1f3c4f489fd08b6)) (q (w 0x18a208ec2c50756 0x72c4538b9b00fe 0xcbc007894f023a 0x20c4738b01055e) (w 0x144428688c7097a 0x26ec4df82c50a06 0x44be850f1386 0x270c650800d00de))) (q (q (w 0x20e03780010a1e 0x1cb45c982bb1bad 0x1f3c446812d18be 0x8a458389e90f82) (w 0x27f4532847c823b 0x1442c884f1666 0x1e9409a853308ee 0x84422a82250f46)) (q (w 0xb1432085db0fc2 0xab61368d04836f 0x123c3568d83182d 0x72c24086331606) (w 0xabc580805b001e 0xcbc4a68eab11b2 0x6dc16289110a02 0x12f4262826d0c0a)))) (q (q (q (w 0xab435d85030a1a 0x317c725405b826a 0x1f3c44689bd025a 0x1ee44f487c11502) (w 0xcbc4aa8229160e 0x140c02d8987138a 0x288202dc4bd0a1a 0x16c466826d065e)) (q (w 0x20c037850f0a22 0xcbc08e8ca880b7 0x273409a850d0a06 0x1bc041805b1942) (w 0x79c4d2405b8a1e 0x20e39e870480df 0xbf439e829d08e2 0x4b61af8f2c823b))) (q (q (w 0x15ea156c05b01a9 0x5b414e439782da 0xab414ec7330c76 0x126400744538a02) (w 0x2bec1cc4471891a 0x340f2854f154a 0x25541738a5e88ef 0x1dfc7708258891b)) (q (w 0x98c2a282bb10fe 0x23b424688f3045a 0xd7c61289c512aa 0x12e40bf42598dca) (w 0xdd41318f2f044e 0x253c69282c505ce 0x1b9423b8259137e 0x1454283835f0002))))))))) (q (q (q (q (q (q (q (q (w 0x140408e832f026a 0xab402d84530cb6 0x1974168842282ff 0x10c413f86f304de) (w 0x18b424b86bf19e6 0x1aec00082fd001e 0x966006863b0e66 0xab6466826d1171)) (q (w 0x15ec2c285310cd1 0x196c44184970dca 0x1cf40418259001e 0x3541cf850105fa) (w 0xe5c2988f2c8107 0xd747738955058a 0x18ec19782ad01d2 0xcbc15642598e66))) (q (q (w 0x140412c865b0a32 0x20c5a0808301aa 0x20e02d817f0002 0xb142ed8dc914f9) (w 0x5fe24e8b6a81ab 0x12bc63186a509fd 0x46c2be816d055b 0x22b2168c1e50a9e)) (q (w 0x125c20642fd9a26 0xdd639b860f0afe 0x4fc053825d09bd 0x2042df8051017a) (w 0xb5c296812c814f 0x204053839f0566 0x1b9417e89d5073e 0x14c42a6840d092e)))) (q (q (q (w 0x27541af82d111de 0x95a053c1e506ea 0x1f3c4ab89e90f0a 0x22b42578ccd14a6) (w 0x122c24b84a3113e 0xb4447780a70afa 0x7941ba89d50cbe 0x140402d89ad014f)) (q (w 0x12f479640bd8106 0x2f44e882c50a62 0xb74028412d8106 0x3cac6e2826104ce) (w 0xd340c981970196 0xb440f2839f025a 0x152472b80bd0a02 0x16c4d6840d0102))) (q (q (w 0x276c28e40518106 0x191c4fe872b0dd6 0xb241d58a8d0f9e 0x10bc02888ad0382) (w 0x262c4e48531081a 0x26b416888ef02ca 0x2f44e8850100b6 0x294c19c40518106)) (q (w 0xe7c040ce57095e 0xce40908cb48197 0x27f442a80d51382 0x22b466687cf0faa) (w 0xe7c3a286f90196 0xb4447781651316 0x15fc2be80bd13a2 0x20c4d681e500a2))))) (q (q (q (q (w 0x3a028c50100b6 0x1cdc17b815b079a 0x32e28c89d4817b 0x8141068565136d) (w 0xe7c161827f14b6 0x4840be40d5915a 0x3a406a412d81fe 0x15c431686bf0862)) (q (w 0x153420681b903d6 0xe7c05e83750e6e 0x23206ac8cf06ba 0x23bc0de853106ba) (w 0x76c009417d8a9e 0xc2410387a28027 0x27f454087c51c7e 0x1f3c3e886930a8a))) (q (q (w 0x25e456d808d0132 0x262c4e4801311de 0x255c3698c6306ba 0x4e4e8835d15ba) (w 0x71c2be80811159 0x145c09680130372 0x354074817d0a12 0x144467839f0a02)) (q (w 0x32c02d8083135a 0x1460418051119e 0x16e4b0850f12dd 0x8f40e98a1b05e5) (w 0x2a6462e4081801a 0xd2c04040838eb6 0x206006823d0706 0x27fa046c32b12ad)))) (q (q (q (w 0x14ec78940998c92 0xca0e9c8ef0327 0x1ab434c8559080e 0x227c1ee86330e46) (w 0xe0c2808d81055e 0x1b04028896d03c6 0x233c4ea8b010236 0x2702019c9ad0a22)) (q (w 0xcac4ab81930792 0x26b44e8803311de 0x255a019c05112da 0x1444b6832b1dbe) (w 0x110c34c81308327 0x19ec1f98a410872 0x46c6c080c31856 0x233c0f183830a02))) (q (q (w 0x34028896d0a22 0x4cc28580c28263 0xfcc36780f51b8a 0x3bd43798ce0840f) (w 0x64460a869d0e46 0x19ec0f18383040e 0x65c01a82e2847b 0x17546e28bdf00ee)) (q (w 0x1a8458584db0ce6 0x1b3c09883f3047a 0x26dc61081931382 0x233c1c181e30066) (w 0x25b428089d10a22 0xce4ea89ad00a2 0x14041e7838306f5 0x13e444f403592da)))))) (q (q (q (q (q (w 0x22b2098cd4309b2 0x17546c98bdf0386 0x6440a2813101fe 0x1b3c54186731b8a) (w 0x14ec173875b1382 0xcac30888ef12ae 0x1f1c69181e30102 0x26dc28888cf0706)) (q (w 0x27540198acb006a 0x26b4028896d0a02 0x32a019c9ad0a1e 0xcc028896d0772) (w 0x2063a18446806b 0x176c195824b12ad 0x204065c9d11382 0x25b40198035119e))) (q (q (w 0x233c04083c900a2 0x1444b68033006a 0xda404c8a4a828b 0x2dd448289fd06ae) (w 0x27443728145136e 0x275401a88cf0102 0x25b44e480330772 0x250a019c13500a2)) (q (w 0x176c320832f018e 0xcdc190803592d6 0x250c0418962818f 0x2b2c515832f0bea) (w 0xcdc280805b018e 0x16e02880330642 0xb61a68ee50059 0x20c4b186330e42)))) (q (q (q (w 0xcbc1c68943001e 0x146432d8a170c76 0xcdc28085610642 0xd2041c3371176) (w 0xc8402d8083023a 0x14040288033066e 0xd658a800e8067 0x1abc144855b09a9)) (q (w 0x29bc1878c8d0d4a 0x341c18627059e 0x83430987ac80a3 0x2824156889e80b7) (w 0x2824631800e8107 0x516006826e823b 0x31e20c9c00d06ed 0x3460541c3801a))) (q (q (w 0x40e0068102847b 0x4aa12ec00d063d 0x3421c412b801a 0x99e006876684c3) (w 0xe62137c00d07f9 0x340fd427f801a 0xa26006857483f7 0xa62167c00d14e5)) (q (w 0x342b44299801a 0x26dc610805a801b 0xd743c18ad680b7 0xfcc17842d193aa) (w 0x1bc4279872285af 0x46c0e9895685bb 0x32c4b641d38242 0x14ec5e788ee8197))))) (q (q (q (q (w 0x20b455542e38a62 0x11f43d587b113fa 0x262c195895705ce 0x26dc61082e3041a) (w 0x25b407489d10792 0x32c1f988cf135a 0x72426281a88197 0xbc646781a986ba)) (q (w 0x176c1d686670f9d 0x27040d48957058a 0x233c1ae81c913a2 0x3a3a0d4c9ad0196) (w 0x72460b87d11502 0x11d41b342f386ba 0x14c407485670986 0x28d440c8cb5094e))) (q (q (w 0x1f443eb81211486 0x6a41798c1712ae 0x26b406581c906ba 0x32e4e888cf0066) (w 0x21fc59983230119 0x27541b586e50e06 0x6a6019896d0772 0x2a0431983e30d01)) (q (w 0xeb456a87d1136e 0x1a8435988ad038e 0x3a7452980c30d22 0x2744162835d02fa) (w 0x48463182bf001e 0x23ba179c0e90da6 0xb440dc81bd165a 0x3c1cf82f30e8a)))) (q (q (q (w 0x1b4c0908c63057e 0x3a7479888ac857f 0x275450481c702fa 0x2744554812d15ba) (w 0x32c0d4835d01d2 0x275c47742d1919e 0xb444e083f3154a 0xd747478a810fa2)) (q (w 0xb4646780cb0352 0x4c477853f143d 0x22b40dc81db0592 0x5f474e86910afa) (w 0x4e217835d13a2 0x4c4ea82850425 0x6a44e080e913a2 0x48408e84911412))) (q (q (w 0xb444ab82bf0da6 0x4e46780cb0352 0xb9c06f80e5000d 0x1f0459983d3000f) (w 0x1edc0de887f045e 0xb9c1ae80250ec2 0x35674e80d48197 0x7f2051c6510145)) (q (w 0x3a477f89b7005a 0x27044b68013119e 0x9ec43f402d92ae 0xb44ea836b15be) (w 0xcac4d688cf12ae 0x1dc0a5402d92da 0x37e2fb812f1cfe 0x203454087d11a89))))))) (q (q (q (q (q (q (w 0x227c07480df136e 0xbc44ab86d3162a 0x11c477811b055e 0xb4467835d0026) (w 0x98464c402d935a 0x46c58a8a41193a 0x29d2072c67b0d9e 0xc6411080ff00a6)) (q (w 0x179c3d589e9062e 0x1ce414c80e9136e 0x255c1738d0113aa 0x39436785f1119e) (w 0x25b44d683f305c6 0x2182029c013005a 0x4845218a750d66 0x14a0a5c3f30d9e))) (q (q (w 0x26b4467814b1826 0x4c01680e511de 0x26dc77f808c805b 0x1d0c5d9889f05fe) (w 0x3a400981ed18d6 0x14e4e088cf005a 0x4b450480d50025 0x26da046c02d119e)) (q (w 0x1b4c406811d05fe 0x32c43f89571666 0x4b404689d50ec2 0x1314029896d06ba) (w 0x4c4e4898b0066 0x270401688cf01d2 0x21dc1df898c80a7 0xb424e80530cf6)))) (q (q (q (w 0x307c4ab40138026 0x2744320896d0656 0xb3c22189ca805b 0x17c646889f01de) (w 0x46c1578b010286 0x115c4c64053839e 0x22b2046c071027e 0xd7c03f821f0396)) (q (w 0x50c4ea80dd1b8a 0x17c44f808d00a6 0x1b4c0e782af162a 0x74c488895711de) (w 0xe7c3a482c504da 0x26b40098033005a 0x26da016c9c113a2 0x275439c80511dc2))) (q (q (w 0x4c4b6832b12ae 0x311c06f89b680a3 0x37407782cf1dfe 0x2c64477811b00be) (w 0xb9c4d6802d00a2 0x270419589570452 0x32e009896d03c6 0x26dc10685d7162d)) (q (w 0x1a8c35a8c2b0c42 0x1940a68c1d19d6 0x36144548143131a 0x46c157805f0196) (w 0x26b40288b1911de 0x8a417381e3005a 0x4c4b6832b12ae 0x189c77a40519382))))) (q (q (q (q (w 0x41c08087508197 0x26dc65680ca81ab 0xe7c18a83388197 0xf544178b08820f) (w 0xb3c642840f094e 0x50c06e80ef1b8a 0x227c06f808d136e 0xabc58a805f193a)) (q (w 0x4840098033039e 0x14408389570da6 0x22b2046c9c1005a 0x2c240c08831051a) (w 0x17dc1ea89b707ca 0x121c1f78413081e 0x392a096c0130836 0x27f440c8c0f19ca))) (q (q (w 0x71466687cf0fae 0x4b453a417d8a76 0x5f4456807904de 0x23bc023835b069e) (w 0x255c09086d3011a 0x4c4c58033020e 0x1444e0802d135a 0x1463a28bb0805b)) (q (w 0x46c2a7815d0105 0x9b44e8408383ca 0x25b4195808112ae 0x206009802d1382) (w 0x333445684ad0019 0x318c08e87cf02da 0x255c09086d3073a 0x794233874504da)))) (q (q (q (w 0xe7c009808311de 0x27442ed802d0102 0x48419c400d9382 0x340538e531412) (w 0x4c0168081073e 0xb629d8814801b 0x1adc35985cf02ed 0x371409383ff0472)) (q (w 0x12da040c6cf01de 0x110c02d89d50706 0xf24350826101ba 0x290434c869d113e) (w 0xcc08d82af162a 0x341f9867b0d9e 0x23600981e313a2 0x1f04414888d1555))) (q (q (w 0x83407f83190f72 0xb8c4db8c210d3a 0x19ec4c583c9040e 0x26b44e8800d07e6) (w 0x78c195895705ce 0x2902046c08d0026 0x19ec08d805304c2 0x1e543c7823080a7)) (q (w 0xd6c32487d30f3e 0x11c4898af301b2 0x275402988ef038a 0x30841068d250fc2) (w 0xf243a482e3136e 0xfcc2d980131392 0x25b44e882c5001a 0x35e2029c9ad011a)))))) (q (q (q (q (q (w 0x30845ad820d1706 0x27541e486e5136e 0xf544e880330772 0x14c5c3816d068e) (w 0x20419c408d801a 0x227c2e98449016e 0x19ec3a285291ace 0x4c0f284670106)) (q (w 0x14c5c3816d068e 0x35a2029c08d001a 0x148c69181a30cee 0x1f1c14c8d63193a) (w 0x17c41f987390706 0x1f046998a748103 0x27ac110888d1b8e 0x20e1f986cf1632))) (q (q (w 0x106c40084871ac5 0x11d41df408d8be2 0x29d407f85d5005a 0x2044b681c5011a) (w 0x255c173808313aa 0x1b3c00980330296 0x14c07288ef07e6 0x2632009c9ad001a)) (q (w 0x4c5c38877007a 0x19ec1f980530be2 0x165c0c3400d801a 0x91c6e1401386be) (w 0x4c4e181e7118e 0xa72016c2c50002 0x1bac1f5403d8a52 0x97c29981b7082e)))) (q (q (q (w 0x1dac3cf87a30fba 0x13a2029c2250456 0x32040c76b1012 0x9bc26d403d807a) (w 0x63427982968107 0x5ac03e8cb117be 0x20c08a811f0266 0x168a041c6cb03c2)) (q (w 0x12bc14b83dd1962 0x1e42fc80830d66 0x3cbc0ab83a48107 0xf140e140a7808e) (w 0x1dfc298842f09ae 0x303c5bc856701fe 0x27f440c845b13f2 0x12043e787d713d2))) (q (q (w 0x20c45381cb0856 0xd6c1a7835d118e 0xb44d280a7069a 0x26ec4df894f058a) (w 0x31c09a8001098a 0x332053c6cb065e 0x1f6460b8a070392 0x136c1f385b7107a)) (q (w 0x3c58186b30b0e 0x236408d82af15f6 0xcbc1368f171222 0x176c16286cb0bf2) (w 0x3c09b81d0816f 0x244446c82af15f6 0x2dc1a6826d0e1e 0xcbc19b85610e8e))))) (q (q (q (q (w 0x1af42fc86cb1d62 0x9b44a540b7858a 0xcbc05b865b0542 0x11c57d88ec816f) (w 0x20c4a9834d052e 0x1f3c21588ab00f2 0x23344d5831713d2 0x3b9c15082e70452)) (q (w 0xcbc05b89d312aa 0xd7c61240478bf2 0x4c4aa4083808e 0x31c05380470106) (w 0x11e019800d065e 0x10bc5bc8c0f0831 0x2bec3d7800f111a 0x4d42628199055e))) (q (q (w 0x14ec0e280d88107 0x18346fa808311ce 0xb9c01682eb134a 0x178410682c51376) (w 0xf4400089bf018e 0x1152016c0011362 0x190410887e100a6 0x18141628135129a)) (q (w 0xcbc217826d098a 0xb41578afb001e 0x244446c4053818e 0x9b41628053065e) (w 0x962029c0c7005a 0x1ccc01e821b035a 0x25344a58d2500e6 0x14c063802d04da)))) (q (q (q (w 0xcbc019800d008e 0x3c0c4da403d801a 0xcc006802d007a 0x9c4b1402d808e) (w 0x20a43cb88390bea 0x1ee43de8a2b1502 0x8a458c831712de 0xf6000896505ce)) (q (w 0x28fa023c2571385 0x2b4058883b0a66 0xb2c128897f0f46 0x31741de83bb06ae) (w 0x37c4b1820d0bae 0xabc57d800f085e 0x8a4116839311b6 0x259409a82e7007a))) (q (q (w 0xcdc37289670002 0x250c262865f060e 0x1b7a01ec32f066e 0x37ec20a826f07c2) (w 0x22bc46880790942 0x9c2158d471372 0x20a43cb88390f9e 0x1ee43de89e91502)) (q (w 0x4c4e18229160e 0xf42fd8ca10002 0x2e6c10687f6804f 0x281c06f8899129a) (w 0x2bec3ec8b33001e 0x1c0c46c887f055e 0x25643728c1b06be 0x4197803d004e)))))))) (q (q (q (q (q (w 0x3b7c4a140279942 0xcf44b1832f0bae 0xcdc000896512c2 0x3284009865a807b) (w 0x146a029c027007a 0x221446c82b7175a 0x33ec10685d70b12 0x25342e086cd085e)) (q (w 0x1cf437282810d42 0x252c4a78d1f067a 0xf41af832f00a6 0x1b2c00080270cb6) (w 0xb42fd8ca1026a 0x3972006c033001a 0x9e2c2857f087e 0xb6006803b13a9))) (q (q (w 0x1fc019ce5d03b9 0x14e006803a807b 0x147a039c00d12d1 0x15ba041c6e5145a) (w 0x29e006899f04ea 0x100a056c8cf12ae 0x11ac5aa40b18a32 0x27c0d840b78546)) (q (w 0x292a04fcdc50306 0x233a063c3a51516 0x8c4b640a7814e 0xec3a240cd93aa) (w 0x76c2bf81078656 0x49e03989ad001a 0x26b40118a0113a9 0x344cf854300e6)))) (q (q (q (w 0x4b4341896c825b 0x255c093812d91de 0x233c006899f014e 0x12440838584824f) (w 0x26b400681db1cba 0x29c4ab812d00e6 0x233c006899f024e 0x1f641e5807a814f)) (q (w 0x9d4381895710fe 0xec4ea836b0dca 0x3446780a70a02 0xec438640a7915a) (w 0x642083c0f51ca2 0x5b40a88107076e 0x41e0f2857f0afa 0x27e07a8e51013d))) (q (q (w 0x49e34e83b10e99 0xf9c1f88b9d1381 0x38c05d887e825b 0x26dc02d820d188a) (w 0x74096840f07c2 0x3fc0888e511d76 0x3cf4242809f024e 0x275408385010172)) (q (w 0x7944e889c90046 0x255c19c8073135a 0x1ff424489c0813f 0x34c44db87ab07ba) (w 0x270205dc071120a 0xf74244840f0b16 0x184c04c82bc820f 0xda408389b700b6))))) (q (q (q (q (w 0x371403880bb06ae 0x12444e4898b01ba 0xb7a02dc073135a 0x39442ac814d0d42) (w 0x163420a80771d76 0xa5409440bb8bda 0x2ec4e08229173a 0x1cc4d6849107ba)) (q (w 0x6ac34e40bb80b6 0x26dc48284f5029a 0x3974293805b0176 0x251c477809f0a62) (w 0x344cf8957005a 0x1cc4d681e513a2 0x16142488e5c80b7 0x1d1479e80b90afe))) (q (q (w 0x27e0f2832b012e 0xec4ea8a8900f5 0x29c02d809f11de 0x344cf89d1058e) (w 0x1ee4568073135a 0x862012c1c70049 0x26dc2fb8e7f05aa 0x1ecc3fc84c30b26)) (q (w 0x3a419186d902f2 0x298420485010952 0x25b462787431cba 0x267c4e482e7004a) (w 0x1b94467836b115a 0x1ec0ed803b13aa 0x960068073135a 0x71c1d687830fa1)))) (q (q (q (w 0x255c195896d0586 0xec4ea836b004a 0x9646788ad001a 0xec4b68a8913a9) (w 0x1092053c99f189e 0x25b40f68c6b0e86 0x29c02989d51512 0x1cc4d6802511de)) (q (w 0x1ec456800d133e 0xb0c1af891e804b 0x313c62a896d0a02 0x35d44ea8165093a) (w 0x2ee0cc8073135a 0x2b4a083c8f304ad 0x26dc106838b0976 0x371443b89c101be))) (q (q (w 0x25b41af86e501ba 0x2ec72e83290e86 0x35d44ea849d115a 0x1ec03989ad004a) (w 0x2140a7838e8223 0x48c0c781910d52 0x4440a18ebb029a 0x25b4161810712ae)) (q (w 0x149c1948e510e86 0x2ec72e85510812 0x197c456898b001a 0x35d44ea81e5093a) (w 0x1ec03989ad004a 0x177 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1491011),(2,13577312605488242360385),(3,6287759922768080321027694852743174),(6,14429388853),(7,14631420108),(9,563000535318716469),(10,119860593524871),(11,123709421002873),(12,139103322218702),(13,7932964723096904826934),(15,1085494519158644788),(17,16980385985),(18,1116978479159509045),(19,348490354744392735667133730609391992037496),(22,136347764326453),(23,7674732831760427630725),(25,614086269680406192556596142200),(26,9076766471448373223574),(27,8302030241950000717958),(28,1835104),(29,139104865665144),(30,5030594721221887326760552853725304),(34,9445818460258180915382),(35,76170812642454782121271349),(36,170427993726983),(38,14362280022),(39,130868802688602808906743815),(40,5111781310923557675550259050447007),(41,139104864895029),(44,113260906021007),(45,74962256073003841314267184),(46,62129320009783),(47,87971467542661),(48,7896071240446439505981),(49,933444572685569779638280314902),(53,1878034033922203674),(55,1139537160098857056),(57,136347495702581),(58,4612235513111626752032),(61,1117024658647875637),(63,923325345322639495),(64,36271685730575348786380844),(65,824227458869608513),(69,557135585493246925617446846596),(70,1108018014988132550),(71,933444573017660715312148398109),(72,626465669482802030621150445620),(73,1013430876330262687),(75,2072663),(76,309519166071403799054708588588),(78,1044960472708284614),(79,614090803336584573423266496599),(81,9445818460258180980943),(82,981897982156251301),(83,614091105568215147700113629201),(85,131956026753228),(86,1116992773615976501),(87,11806281034482084618249),(88,562987341179166749),(89,125358017388685),(90,1085494519158989007),(91,4219233946058045638341818236059781),(92,1080987620459790493),(93,1116980128426950709),(94,9335137992517187502295),(97,1080990919061856388),(98,1013431975707648145),(99,563010430923407408),(100,549501283926335543),(101,626472622171535561318816743524),(102,1117016410968490048),(103,4464621029774571315217),(104,16912449588),(105,1013427576855535702),(106,14647012062339440762884),(107,37783101327077308130410554),(108,279805884676485126220337831968),(111,1085493969403093045),(112,1139543212849668321),(114,9150670555078156607608),(115,520014601475674350428272433239550065123388),(118,25233924209),(120,10000425012),(121,968361341596360756),(123,10537312308),(124,10000310324),(125,604181237028121879175312220212),(126,702643465285042229),(129,9445872508950931685428),(130,2039860),(132,1860048775491149862),(135,4203855185200055747319909835350217431114416158),(137,100615448461398),(139,10671546500),(142,1108009217821343894),(145,7748456757111532191891),(146,118211393142943),(149,1040453574142976132),(151,132506520756360),(152,614092616356500735821654179960),(154,67),(162,12483674284),(163,36573843393987566876483607),(169,7748474770410060284051),(173,1153060607929049303),(174,1013431975707672733),(176,9335092958718191763509),(179,74357940935334443680751763),(180,4612194960923100094484),(181,9798992004),(182,15101280465),(183,1441187618107924501),(184,968361340992364677),(185,20771337607261432429258640997132517392),(189,1657386792527913008),(190,2089328377351472531559962560946193),(191,8892344074404871012511),(192,86321730297989),(196,9335137994716412035158),(197,66800826099900788803485832),(201,103915527053364),(202,7748189985644835847037650700091422),(208,16107708528),(210,2454434036764687149841103202787334),(211,4464580475936642932753),(215,1139540462862303411),(221,1581108),(223,4464580475936307404817),(225,119861197504711),(239,1085491219684401311),(244,8892267498363100954760),(247,1085491220019945617),(249,13909408043659810168880),(250,139102583504926),(251,224307217989731),(252,216060880781411),(253,633898146455071686178689769631),(255,7221300427746963705813745826824212),(256,105565331071029),(257,557139516531424126707732455557),(263,1603338648727339013),(266,8449410521610939695156),(267,125905155432500),(268,94569074032693),(269,140752589611215),(270,125355869642884),(281,9298023809294114586677),(282,170434436194357),(283,8412728730129971986462),(285,100067236438150),(286,1040453574142902404),(288,51177428028172845508226539878667591684),(289,1080990919531618450),(292,11363464594523072659465),(293,508963939410174005),(299,4612190477665108942901),(301,1032519373351505835929488498708),(302,72846082598947121181892744),(303,1787965339506745350),(304,14161166473),(305,1950094376806309941),(306,14020966716627682336813),(307,968354193227153462),(308,13208422760010325221414),(309,74960485185574416478699653),(312,11363464595622852960301),(313,980563370873363775201135149088),(315,13134550210372348387373),(316,14020912673427523215380),(318,4612194980716792700959),(319,68010268689594547740868765),(321,33854018585804027250221100),(324,1139534415615680711),(327,138554371768461),(328,86321730322577),(333,1072088112990622087681337974788),(336,1139547610292166871),(337,515045321926098099812703469702),(339,1697975265139679287),(341,569519521350397852855865434266),(342,8302021239695863947414),(343,14430101663),(344,1085494518219137190),(348,1657386792527921199),(352,111232981829720296198250541),(358,8053940326),(359,118210855846020),(361,1612350795918647351),(363,1044962122244219013),(364,4464621029774571331601),(365,1085493419378925714),(366,9335151509363181977755),(368,118211393126535),(369,9150553443339527266399),(378,12013690932),(379,1139543211977195725),(381,207265324261398),(383,8892366597351481647157),(385,1860053722890428435),(389,9002857882567748780084),(390,12684927028),(392,11074183220),(393,56825417196149820548546612),(397,1396146124410314759),(400,16710942784),(403,1499188),(406,1612350795918622767),(408,76170222387180121214337084),(409,16711688244),(410,16980549684),(412,136352328237109),(413,1396149423549374486),(414,1121528813736173783),(415,15975429839976319565850),(416,117659958976566),(417,567611759503734256304188129306130849841196),(419,1080990918592037060),(420,125909182636167),(428,963852242866847796),(438,633898146602654646518383493313),(439,68723839205405),(440,307041168527758110209454997532),(441,14905446628856040898589),(444,139100906020916),(446,8560329699923728597126),(447,633901772900421572850433499272),(448,1108009217821393103),(450,1135043461982748725),(451,9335083923479846879284),(452,139100905775156),(456,16443547700),(458,66527836299319),(461,11437368665508002643989),(462,15237978961274930528359),(468,500937686014194698329746387982416809009185),(471,5192893615759947235177922301583520),(473,134698496884788),(474,4169450606049742061616),(476,139103322169537),(480,9335137992516649533505),(481,123160269267102),(483,20871856222),(484,131956899356887),(485,1441220604597608465),(489,11363757335096324431892),(492,507587455961990950708201242668),(493,118207835955252),(498,125358017388676),(500,1720513061935964326),(502,68010157747890537482051728),(507,7748326147773932134452),(509,277331515718263861816842534956),(512,85771907293237),(516,1085491219617390725),(518,9150598493086072537208),(526,532350791068216474538045005877),(527,4464580475936642949149),(528,6247608628430823146992894694826004),(531,8117414157133750182035),(532,11438116359262071390261),(533,175928370536465),(534,8302016736099391078502),(537,968374535534575763),(538,75566055071188231870718099),(539,1711436586065436741),(542,14094753692918695297071),(544,77380144799409572540940448),(545,130305886830728),(546,9335065932723589333078),(549,9445800442560465469600),(555,7932924197848627708051),(556,122060220588179),(557,170427993727023),(559,1139537164662259740),(561,11437990250224087203893),(562,725165855293734942),(563,77380403053824951515848824),(564,15089999660526313381934),(567,1153045214430707872),(568,123709689569425),(569,72846562295392469364818062),(573,9335097462319832473652),(574,1387164214124494868),(577,8302025743298712567953),(585,8117490733720443977873),(586,13909844948899899170871),(589,7932820613957216796818),(594,20771479608898944715751784160052879380),(597,1013428127349784711),(602,14094699632680401018900),(607,1044961022799028276),(614,25994340227052891329839108),(616,9445872508950931791924),(617,139103724937421),(619,122060220711062),(622,1153045214563803169),(626,127557308653639),(630,8892375604550803234868),(631,76472859846120726573711412),(632,139103657705574),(635,623996137740767002339090776239),(637,14094924821460815765542),(638,76171403532808471092543643),(642,69823915515777297090265234),(649,1044962121102794887),(653,945823972746265076228264656927),(658,100059853537332),(666,74962182511230067832971303),(667,175926222757905),(670,14130674391454189142071),(683,15385471870511187009589),(686,11437458737499946008580),(695,1015895),(699,125351036977204),(700,1085495069049020561),(704,1040449720550473860),(711,15436906723),(716,3129451),(719,463926291654434838),(725,1062977070777794724),(728,6287809440369762425722977250328582),(732,995364245246640188),(733,549710363109187388973622886534),(738,124833028324967153003847718),(740,6247316433774291003500496737894420),(742,1044960471164297352),(745,1013422626704695429),(746,1117010915222388856),(755,1387164214258737172),(757,1080990919531618510),(759,136353804419100),(761,309519166071403799051486937092),(767,10920963441173599723528),(770,7181353014),(772,1139543212245663908),(773,1013430876867125393),(775,5192923331156999191128259740041336),(781,309519165997544756919495245870),(783,14020088513049668362285),(784,1099010815599329485),(785,13429788193594314162220),(786,37480722248663321169739820),(789,1153045214363517088),(795,71946980553112359830469520481849671702),(796,1153045214095073440),(798,4538394495273077760038),(802,115465624150917801633890374),(807,13503521126143398363182),(811,495453140528062502),(812,131957436235982),(813,138555176222816),(816,210013230948383),(818,1639378441399312433),(824,15053020597939398524959),(828,1153045206041075745),(829,15503909011),(833,47833118138397),(840,1013431976714674321),(844,138003139313814),(846,8855157817642694377618),(847,563016480854548509),(863,1139543211977056444),(866,33854018585813373099032620),(867,72846340952475784269037701),(868,139102583390224),(877,16711860310),(878,8302030215556687446044),(884,117658214146076),(887,945823066384058868116385808428),(891,138555311210682),(893,16913186940),(896,136903559790678),(899,136353804320784),(900,1711436584052072507),(922,14056927951404959326309),(935,212945636062480596847296561156),(936,1787965337157812228),(938,1751958533056086060),(944,208915598639164),(945,126458199482470),(946,188572552847382),(950,999917325514866823),(952,125358687854692),(954,13134969048988400787509),(958,8302030241949530955840),(959,262470492037476332793191841836),(960,2535600815799799992403616084795452),(961,229256563433501),(962,170431214968885),(964,544992733878804497),(966,3318049),(970,3449129),(972,3547433),(973,1139530566855147724),(975,1783483730447679532),(976,563009331411771440),(978,1842030525603495980),(979,7932955736241568268423),(980,8781690632659889864870),(989,562997785868419103),(992,3547447),(993,945862663575195233759448121438),(994,14942340130748496445506),(997,25637412986),(998,139102583488540),(1004,3547457),(1008,454899300452180016),(1009,13909390029261569319013),(1012,1085494519159070935),(1014,3318105),(1015,9445872508951535780027),(1018,175926222905376),(1020,3514709),(1025,123709488226439),(1026,3514711),(1027,1044962122311065735),(1030,11363649248705133125652),(1035,1013430876397371487),(1036,3514721),(1043,1441187617906622493),(1044,3416421),(1049,197370726719591),(1066,3481969),(1070,107605761626497342771732500),(1071,4464580475937112850464),(1072,1108018014988288207),(1083,132506655137927),(1086,15790975927630359339028),(1089,1134992872366907445),(1093,8892344075504718553248),(1098,6247244621162532862840330510303238),(1102,262474118076966323544475885574),(1108,118208238616711),(1114,563012082741321822),(1119,132506520920197),(1135,83021986971678),(1145,37782732189509659102978096),(1147,1139543212245655728),(1152,1116993323036344440),(1154,563012082606768181),(1155,9445872500153832145056),(1159,307042076661112988414421516332),(1165,1711436585125814331),(1166,1099010815733571789),(1168,126459139006569),(1181,7637744768021773295752),(1187,562997785868541983),(1193,1139536613564719249),(1211,544992733879042080),(1216,14020088513050473668653),(1217,1333122666856620037),(1224,4464580475937112711197),(1236,8892357587952733921380),(1241,123705862897680),(1246,1387144422915153940),(1261,25636610142),(1263,25636356179),(1264,16710549556),(1268,3383607),(1269,210015110307871),(1270,3416445),(1271,1071984270166614182),(1273,544759509646406076895413289100),(1274,227055459819542),(1276,170427993726998),(1277,1396163716932083743),(1278,3383679),(1281,563000536795152415),(1284,123709488226454),(1285,4612194981816908087344),(1287,136354475982934),(1290,136904499298368),(1292,1153060609405583580),(1302,21542944862),(1305,169878237888550),(1306,3416405),(1312,127008023134358),(1317,25636610158),(1318,15385134050509878386741),(1321,122060220809399),(1323,8080498149338322731155),(1326,8191070527389791600782),(1328,1153054010859290784),(1329,1387138925356941332),(1332,136901411995702),(1333,1153054010859290769),(1338,74357203016031898994720918),(1342,210014305050718),(1343,127557107761288),(1344,3416373),(1347,9445872508949925167261),(1348,562997786539450385),(1352,9445746393866841620625),(1353,88521222914112),(1355,88517128732700),(1357,3449209),(1360,544992733878943776),(1361,1612350795918647366),(1362,123709488152735),(1363,3383655),(1365,945893788581408822570730930212),(1368,25636356147),(1371,720662262109593736),(1373,4612194985665400447024),(1376,609136625549358407283098419335),(1379,11806880083053258440752),(1385,37783433282875301464145940),(1392,87970997764241),(1401,1441205211434975263),(1402,549490835277103142),(1403,66527634972710),(1404,563016481123401820),(1411,170427993727014),(1415,25637642334),(1418,1108005919286091926),(1420,4612122897831168360479),(1422,8855464076159572877366),(1424,100067437764742),(1425,4612235516959917572128),(1427,115466436739913713262796860),(1430,9445746393866707402911),(1433,3547445),(1438,10920981453923647135782),(1442,563016480854868028),(1444,563000535318757408),(1445,175934544551984),(1446,1108003719927218271),(1447,1153054010859290781),(1450,7674566190327676371077),(1456,68725986828317),(1459,262463237744594294381683556356),(1460,2398324453952576552982),(1461,8302025743298779676831),(1462,8302025743298712887456),(1465,596749969571990183642462126112),(1471,1153045213624926303),(1475,127008694296791),(1476,118210789040275),(1477,981902380337037433),(1482,208915598376989),(1483,126035017970627493184659485),(1484,2535563672459985595237813312790574),(1485,118208171507857),(1488,210015110225951),(1489,87970997764231),(1493,1153060607928934560),(1496,9445746393866908729503),(1499,9445746396066401747101),(1505,309521886228293921513503588400),(1508,9150670556171292041255),(1514,614081130122138649675026276472),(1519,990895282651799685),(1520,131951059542065),(1521,562997786203906077),(1524,15237573608719084118071),(1525,210023566991510),(1527,10920940899535627329574),(1528,1085494518890414216),(1531,115461492611737123309273182),(1532,4612194980714980540464),(1534,9297978754048064987190),(1535,9298194926832661831741),(1539,1396163716931960863),(1543,25636380763),(1544,136353804714048),(1546,594282856124500891624589729940),(1552,136354743591017),(1556,210014103674911),(1558,7932955736241568268447),(1559,886440029462144617835840471141),(1560,936845490254913676),(1561,170432557146150),(1563,7674638256169058181253),(1564,968383331761438748),(1565,122060220391559),(1570,1711436585461653596),(1573,1139543212245418148),(1574,68727597809768),(1575,132506252460225),(1577,1026940575633997924),(1578,8302034753246812422172),(1581,122603936096360),(1583,25636356155),(1584,130857387729111),(1585,1108009218089869462),(1589,132506252435649),(1590,118210788769887),(1591,563012082606809148),(1593,118203875909655),(1594,25636487227),(1599,1441220604597854240),(1600,981902380337037398),(1602,118211594346631),(1603,4464580475936307404829),(1604,549490835948273696),(1609,3800484181233130405896),(1610,68727597834343),(1615,76473782561670216627486877),(1626,127008492937366),(1634,127557309087877),(1636,2398346975800010866710),(1637,3800322043399737966614),(1638,175926222774289),(1639,122060220588167),(1640,1085495068646211729),(1646,4612194981814492168240),(1647,14020088513050138124341),(1652,1153045213557817503),(1657,76473782561672966145056988),(1658,15237506058024617820215),(1668,9003096605238333579428),(1678,68727597760606),(1687,68723839066141),(1692,11363487112521276694548),(1693,981889732597473426),(1705,123709487833223),(1706,122060220711095),(1716,1071984270166999255),(1717,4612231011161266708509),(1718,1044953324808372359),(1722,139104395993245),(1727,1157564208629153856),(1728,8117414157133615906949),(1730,87421241950353),(1741,1108003719927611527),(1758,27716984926),(1759,1720497661390233703),(1762,1116979029250982008),(1763,132506654990502),(1767,175929444278332),(1782,1387137825308385300),(1785,13134550210374361653293),(1786,15089914069593136472110),(1789,127557309087889),(1791,1441220607819128877),(1792,1697914241036107831),(1799,9482765964655509372982),(1803,13577312604388730732609),(1812,14905446628856040955950),(1816,123705863176220),(1821,123705862881296),(1823,210014909112367),(1825,1157557610485874752),(1831,1013422629388877957),(1832,1116980128896811128),(1833,9150598491985956544632),(1838,9150598493085333971064),(1841,9335178533710396661980),(1852,1013431426018943123),(1855,132506520756388),(1857,210015110225943),(1861,309517049787010571166598676524),(1867,614081130122143153273781026832),(1881,73753035317191151109456005),(1885,136349240860792),(1898,9335065932723052347456),(1902,27716730931),(1909,3468280652822214918176),(1933,1153045214430208095),(1944,123709958094993),(1945,1121528813467713696),(1950,140752589545631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc2da80451381 0x2934402888d099e 0x12a43dc87bf0f82 0x157c4ab810b13f6) (w 0x25b463587430656 0x23bc2a180a71512 0x35d44ea86e50176 0x26b4456807b004a)) (q (w 0x96006899f00e6 0xf9c2f684a51381 0x130c1ea840f082a 0x3a428c887d0ff2) (w 0xdac48289b70952 0x262c467805313aa 0x127c006899f1392 0x9403c8073135a))) (q (q (w 0x394455b404593a2 0x16c1598c3717aa 0x127c006899f013e 0x26b401281eb00f2) (w 0x25b2022c04500e6 0x251c4ab832b0106 0xb402288ef0a86 0xb6006899f13a2)) (q (w 0x7bc0f4844d1cb9 0x11603c849f189e 0x26dc1ea85f719a1 0x1404569820d0162) (w 0x4640a180dd0dca 0xcac4b68be311de 0xb401d89d506d6 0x2b4006899f119e)))) (q (q (q (w 0x26b401281eb00f2 0x1464569405380e6 0xcc09789b7041a 0x4640a180dd00a6) (w 0xdac0568be311de 0x1e424f899f119e 0xb401d89d50dca 0x1cc4d6802503d6)) (q (w 0xf46e24033801a 0x46412e81431ca6 0x1e424f80450672 0x1cc4d6802503d6) (w 0x2752016c033005a 0xb4477803b128e 0x371201ec00d133e 0x24040a180dd0b92))) (q (q (w 0x99415982b5186e 0x1f6459989ed074a 0xd7c5d0888d110a 0xf44ab832b12da) (w 0x1b94019802d11de 0x1e40f5803b13aa 0x27244c58025093e 0x1cc4d6800d133e)) (q (w 0xb6006804c804b 0xb2019c90f0571 0xf601c802d89c2 0x3432d80970db5) (w 0x25aa022c0250ac2 0x11401e4053866e 0x16e2b786da808b 0x250a039c33711b5))))) (q (q (q (q (w 0xc842ed83370496 0x17ca03dc025065e 0x38c07580c7021a 0x253c00981691992) (w 0xd7c00089bb065e 0xb141af8cdd058a 0x94006807b009a 0x28cc1e9407b808a)) (q (w 0x3cc2041c2e70452 0x2bd45f0809f8a62 0x4c11488f30a02 0x1b94197895505ce) (w 0x14c4c38001137e 0xf4012804500f6 0x11621e8894807b 0x197c0128001008d))) (q (q (w 0x37c04e4047807a 0x298431583af001e 0x3479e81db1e66 0x942fd873d0002) (w 0x1cba029c03d093a 0x201444684cf0b6a 0x1ee43df87c1149a 0x1cc2a1810b180e)) (q (w 0xcbc4a1822900a6 0xe42b784a90dca 0x340268321005a 0x20a016c025066e) (w 0x11c2b78013097a 0xb4006804d012e 0x22e42808b4e8027 0xcbc46c86831406)))) (q (q (q (w 0xb42b7835f00a6 0x13427080390e7a 0x4c01e8025001a 0x257a009c4e7001b) (w 0xcc3bf40258046 0x317c0cd833e805b 0x27f4436835705d2 0x2682019c6e510c6)) (q (w 0x139c4d24025804a 0x3a023c00d007b 0x51c1cd40538a92 0x21b43e089f90e56) (w 0x3436b886313fa 0xd6c13883a480e7 0x1b9403983d280f7 0x3184452407386be))) (q (q (w 0x231a041c8a1114e 0xc12037c9c300de 0x264a04ec2e906aa 0x89427d40a7804a) (w 0x1c9a056c5dd0c9a 0x2ee326822504d2 0x5aa04ac09502d5 0xab413f407f80fe)) (q (w 0x38e64a800c818f 0x112069c0d312bd 0x9e41fd404586be 0x12f42a28a8113da) (w 0x32243e8843b0a0e 0x1b941d38b231692 0x41e271800c81d7 0x17ac12184b10701)))))) (q (q (q (q (q (w 0xf04053410d8d9e 0x10d2053c0391342 0x12142094111806e 0x5540c8412787e2) (w 0x1c69c412981de 0xb9c5998135083e 0x1b5c43687c10092 0xee44a14007801a)) (q (w 0xabc01a404992b2 0x9943d240358236 0x4d44bb86710066 0x1f641af800d0dca) (w 0x347443289ed10da 0x337c1af87030876 0x21944f6800d0dca 0x31e2a780c68067))) (q (q (w 0x32096caa50236 0x4c01c4133883e 0x163c1c286b8826f 0x22a422b8266828f) (w 0x48418a81cf00be 0x53e15a83a48297 0x5464de8135112a 0x22920abc2010019)) (q (w 0x188c42e82370f12 0x8642d58df5108e 0x21422780bb0c8a 0xd341af819700de) (w 0x20a40f281650ac2 0x218c4fe8aa710ca 0x1b5c4368b33137a 0x14c4293842f001a)))) (q (q (q (w 0xf9c202840b096a 0x6c2988b890cf6 0xa44038805f02ba 0xc5430286d3023a) (w 0x55c0908143098a 0x21b4599813703ca 0x3436b886313fa 0x35541f3804e810b)) (q (w 0x8fc298819f033a 0x13e4bb83a50e56 0xb0c5f08d75115d 0x2ee1af830104aa) (w 0x1d1437b80df028d 0x22aa0a3c00d0daa 0x191442f88ed0382 0x51c6ba845f17c2))) (q (q (w 0x12c40a983e70176 0x14c45c4867b05f2 0x574293801b0b0a 0xa44038805f02da) (w 0x318c18a8165023a 0x1e640f2814300ca 0x218c4fe8aa710da 0x1b4c090800d0dae)) (q (w 0x6e042813702ae 0xc2443189fd009d 0xc5430287d902a2 0x2ccc1828693098a) (w 0x13e00686d710da 0x15f400784970e89 0x3436a8b6d0afe 0x6a042c54f154a))))) (q (q (q (q (w 0x11f200dc1570296 0x1a8464f89b91562 0x1a642218c850a62 0xd2425583391aaa) (w 0x3436a8071059e 0x5441a6816b023e 0x27f44de8599008a 0x21b443187d91666)) (q (w 0x37400681350dae 0x3d40b58137007e 0x327a00dc01b01de 0x321434c84430d42) (w 0x234201fc16b059e 0x220c0a781330066 0x3436b886d0fb2 0x22c43c188f0808b))) (q (q (w 0x1664432801b008a 0x3436b886313fa 0x2ee0908ae0808b 0x23342c0839d118d) (w 0x100415186bf0062 0x1b5c4318a09023a 0x1b4c6318471001a 0x38ec44780bb0242)) (q (w 0x4cc43687d9199a 0x13a0a5c00d0dae 0x52c1a683a50492 0x223c05d80dd00f2) (w 0x1f640998ccd1c76 0x3436b886d1666 0x4dc00d8157008a 0x4ce0d3800c809f)))) (q (q (q (w 0x1a444738dbf11d9 0xf740b08e7f0032 0x1a4c1028a09023a 0x203469c830911ca) (w 0x26cc44880bb01ba 0x13c458835d0266 0x1140ab86d30242 0x21b44318b3313fa)) (q (w 0x6c09b800d0dae 0x26e41f982fe808b 0x23443a280e9101a 0x14042978761165a) (w 0x55c3698c63010a 0x2a9400d86d51106 0x4dc02281db0236 0x21944f6886d1666))) (q (q (w 0x50a027c00d0dae 0x46c22c81db04c2 0x162042c54f14a6 0x34ec0da8c2d08d6) (w 0x6202cc4590b76 0x80c238818b0136 0x100407e802b00b2 0x294c63186b7010a)) (q (w 0x13c0ab86d308b2 0x76c08d8aa50036 0x6e09b80450a9e 0x1adc0b183450649) (w 0x1543be84db0322 0x318c008880300ae 0x158454981430da6 0x51c2c2402b8242))))))) (q (q (q (q (q (q (w 0x4740b6867b006e 0xbe425881531412 0x1b4c631816b1712 0xac03b80378242) (w 0x55c0908143069a 0x6c09b85611526 0x1adc11987a6808b 0xac4f984db0516)) (q (w 0x318c008805700aa 0x55c09081430da6 0x140409b85611526 0x25bc37280450e06) (w 0x6c36b886513da 0xa44f94011801a 0x4401b800b8016 0x1b9402287030a02))) (q (q (w 0x1b5c43289ed12de 0x4840a18c63001a 0x158454981570da6 0x2592008c1370036) (w 0x14c44b580378c8a 0x35d4022c67b07ce 0xac0b58b8908b2 0x1b5c43189fd154e)) (q (w 0x44294800b001a 0x4843698c630286 0x4dc2b08a9302ae 0x4845d1402b8036) (w 0x15845498157009f 0x114202ac01b026e 0x5b45d584050e2a 0x10cc5b68185001e)))) (q (q (q (w 0xac02a816b1712 0x50c00885290016 0x55c09086d318c6 0x4dc00d85611526) (w 0x8340ff84c28017 0x103c4b184a707aa 0x5b41fa8349190a 0x20a451a886d1666)) (q (w 0x3400d86d710ca 0x4dc09086d318c6 0x5ac0ab813f01ba 0x4600580f501de) (w 0xfc207855712c5 0x21940b683f50692 0x5409f800d0dae 0x4843698c631006))) (q (q (w 0x3bc0b5813702ae 0x444b7800b01ea 0x1584549812d0036 0x2e5a005c01b026e) (w 0x4042d886ed06aa 0xb9c18d8319034a 0x21b43e08865026a 0x32008c00d0dae)) (q (w 0x6c00588bb0d3e 0xde1f380368057 0x35fc2be80451711 0x5b45d5801902d6) (w 0x15845048077023a 0x1b5c43189fd154e 0x4843698c63001a 0x6c015896f026e))))) (q (q (q (q (w 0x4840a1804f007f 0x259c46d80111286 0x11600d800b1176 0x333c642857306fd) (w 0x200c00a807102da 0x25bc09086d318c6 0x5609b801b0056 0x188c210885d12c5)) (q (w 0x210c338864512d6 0x259405687550f4a 0xf7c72783e707e6 0x2a9c4328829026a) (w 0x37b404e886313fa 0x6436b886d1666 0x10bc015896f1412 0x250c09086d3023a))) (q (q (w 0x3400588bb0022 0x13e09b801b12ce 0x1bcc4b58e6312c5 0x15cc0af864504b6) (w 0x10cc4b283e70a62 0x5ac2c08b8908b2 0x21945048019009e 0x1b5c43189fd154e)) (q (w 0x3a409086d318c6 0xac4b78045002a 0x236c0088943026e 0x259c006800b1176) (w 0x5602281410036 0x11600a800b0801 0x14c44b580371711 0x15f46bf80fd0b02)))) (q (q (q (w 0x5b45d5804f0032 0x2a9c2b08a09023a 0x318c36b886313fa 0x25bc09b81210da6) (w 0x236c00889430056 0x259c006800b1176 0x5402280dd0036 0xfa01bc015027a)) (q (w 0x5402280370276 0x259c46d80111286 0x5600d800b1176 0x11c45aa809b1da9) (w 0x1adc02c80310406 0x318c200896f02d6 0x214015845914a6 0x76c2a781570da6))) (q (q (w 0x2c00a8aa50236 0xf2005c1370036 0x104c2308a750d9e 0x17742e883f509ae) (w 0x56038811f001a 0xf8400dc4e71345 0x19ec023402b8822 0x342ee807702d6)) (q (w 0x1dc33d816a8063 0xdc16b8580806f 0xfe2ee8046807b 0x118453a4045801a) (w 0x1141f98cb50826 0x562e880150062 0xc62e880711ad9 0x11649080df137d)))))) (q (q (q (q (q (w 0x174408e8031007a 0x1b4c00685dd0bca 0x179402240478242 0x29fa022c00d0bba) (w 0xc4022803707e6 0x17440238015006a 0x55c00581210da6 0x26943c2894a8017)) (q (w 0x1b5c43687c109ce 0x10740064015801a 0x31841f240318c82 0x29d41e1846d05c2) (w 0x1b3c004811f047a 0x8d453a400987e6 0x1b3c43687c1011a 0x14c4555404587e6))) (q (q (w 0x268c231820d196a 0x1140d083c90026 0x21b43e0800b026a 0x218c4fe88651052) (w 0x252a022c00d0dae 0x54022804789ce 0x316c6274045801a 0x13e0058045001a)) (q (w 0x12ac16786a50221 0x135c02f8a09023a 0x27e429880ff02ba 0x26ec00889db118e) (w 0x218c4fe803111ce 0x10a402781a103da 0x3436b886d0f82 0x4600580450772)))) (q (q (q (w 0x68400880e3129d 0x21b43e08429009e 0x1141dc800d0dae 0x1acc5fb40118016) (w 0x3fc65a8a410a62 0x1b3c58389f90442 0x27f443687c107e6 0x4400686d710c6)) (q (w 0x253458e877480ab 0x12402783c9068e 0x20a4005839f00aa 0x5b400686d710ca) (w 0xcac0228011170e 0x3401f80118016 0x5ac01b802a807f 0xfc33d83f30012))) (q (q (w 0x3400885e30ba2 0xde43b803c8057 0x12742a6844b06da 0xac0f68c4f0e86) (w 0x442e885e50342 0x7ea008c00b001a 0x5ac0ac81b30762 0x1a9c2a98eb31876)) (q (w 0x17dc01a800f0d36 0x2c0ec811b01be 0x6a015c011055e 0x344368b330bce) (w 0x2c0ec814301ba 0x29041308a7f0bda 0xd41f9867b0236 0x5402380110d9e))))) (q (q (q (q (w 0x231a00ac00d0dae 0x12200dc9c30f06 0x6c01888b90f06 0x77c1f981a1018e) (w 0x219400a83b9154a 0x76408d839f0dae 0x56006800b0022 0x17940d0802b1241)) (q (w 0x29fa00dc00b001a 0xfcc520803504c2 0x174400d86cf0cf6 0x52008c0110236) (w 0x2e00580110656 0x30a008c3f90249 0x29c4ce401580a6 0x138c015c00b0037))) (q (q (w 0xc600681370ac2 0x21b4599807301a5 0x3409b83410dae 0x3427180310016) (w 0x11fc23c802c807b 0x73437186eb0752 0x7dc14d86c10606 0x179c10585b10ee2)) (q (w 0x1e7c3c6825f14c6 0xd3c6fa8e290a52 0x89c13183ab0f9a 0x2c1c16280070df6) (w 0x34c039807b0f0a 0x1f6443181351332 0xf443588551666 0xd0409b845b0ac2)))) (q (q (q (w 0x2c36b886d0f82 0x13c2003c107001a 0x14c40778a7d0a0a 0x2c79880790286) (w 0x2f7c089852903ca 0x6fc6e786c9069a 0x27f443687d9000e 0x34c16286d710c6)) (q (w 0x14a42b0802b001a 0x2c4d081370f9a 0x11d440b87c2805b 0x19040bd80050c22) (w 0x21ac42a886313fa 0x794162800d0dae 0xfb43cd403d8a52 0x464005850509a6))) (q (q (w 0xfe29481e50126 0x11fc05785ff0c49 0xf463a8005069a 0x1d8c056864102f6) (w 0x1e643ec8007007e 0x218c4fe8aa710da 0x2c36b886b10aa 0x1b042c882c5001a)) (q (w 0x152c3cd403d8152 0x2c79889530126 0xf4364852903ca 0x34069802d03ea) (w 0x26843e685610056 0x1b22016c1370016 0x4d40df8aab013e 0x1f34294886313fa)))))))) (q (q (q (q (q (q (q (w 0xb1410688651052 0xf6006800b0dae 0x9043498e3f1139 0x50c06e89bd08fa) (w 0x2ccc18a813500d2 0x1f340f2886313fa 0x95402180650fc2 0x1e6459e82c5041a)) (q (w 0x7d408c86d710da 0xac0168771007a 0x4dc00680d30ac2 0x1c00589a11332) (w 0x3bc03f879a807f 0x3614049805f0a96 0x14a40f2800b1e62 0x7d408c803f0d92))) (q (q (w 0x1f340168771007a 0x2c06989a1000e 0x4dc2b0802b001a 0xb41ae8dce805b) (w 0x4dc2b080d30056 0x3436b886d0fb2 0xcc0ca402b8016 0x218c3ec89fd087a)) (q (w 0x1b5c283851510da 0xcac4af835f168a 0x3409a81370ac2 0xac0058999000e) (w 0xae036816a800f 0x1e00684e3000d 0x3400385e50061 0x95c27180d2805b)))) (q (q (q (w 0xb400980390682 0x1c2ee85e50016 0x3bc5704031801a 0x6f40e088c10e0e) (w 0x178c09a80eb0372 0x1b541958c1106be 0x22fc0b58113005a 0x163440385e5133a)) (q (w 0x4c01c87630062 0x174400685dd0016 0x24746404033800e 0x3bc0918a570d42) (w 0x5ac08986d110c2 0x201c2f2899d117e 0xe43b180310b1a 0x174400685dd0026))) (q (q (w 0x2c01988e1000e 0xf2c66887068067 0x1e0c05887d107aa 0x17444ce80330dd2) (w 0xe41958c11005a 0x1c2f280310026 0x138c00686d50016 0x1c2f18771001a)) (q (w 0x1252003c00d0016 0x1c082400b8a62 0xbec07f839c801b 0x1fba009c64110c6) (w 0x1712016c00706f2 0x2c64477403193d2 0x31fc37789da8067 0x16e201ec6e50fea))))) (q (q (q (q (w 0x2c68e403f97fa 0x10e2ee86d70017 0x12fc01a800902d5 0x1634367891d0cf6) (w 0x11600385f70722 0x1aac17280350065 0x1c1c88e7f0616 0x73c454816a8067)) (q (w 0x22b40be88ef01e6 0xcc10b85d50522 0x8a41a6835306c6 0x2d8446780f70a1e) (w 0x2e6c4774033800e 0x2d240e581c5115a 0x143c46780f70066 0x139c4e0895716c2))) (q (q (w 0x1c2b08003008a 0x126a019c00701a2 0x46c07b846501e6 0xf6c1674035800e) (w 0xf842ea813109b6 0x39fc62586a70d66 0x70a023c0070c12 0x2ac403282e3025e)) (q (w 0x27f43ca8317049a 0xb0c3e787d313d2 0x32c14888ad0856 0x85c2ea82050b22) (w 0xfda027c007008e 0xb3c0e184b105ba 0x1e4250812f0826 0x1c2fb86270722)))) (q (q (q (w 0x1a429d84cc80a7 0x9341778ab100ce 0x27a44fe8795062e 0xb0c3e787d316d2) (w 0x72402988ad0856 0xc342ea804f119e 0x11c10282170622 0x158402289c10452)) (q (w 0xcc2738957000e 0xb3c6cd40338006 0xcc507404582d6 0x176c06440338ac2) (w 0x8a42ed863c808f 0xf244e08641008e 0x267c4ab804f93a2 0x257a019c03309ce))) (q (q (w 0x25b2029c0070376 0x1c01984e70376 0x13b435a82148067 0x13840194055800e) (w 0x422019c007020a 0x1c19940578452 0x2e2c1a6812880b3 0x8841228dc7074a)) (q (w 0x15ac345405f83ca 0x8ec154829f08e6 0x122c43b83f11b8e 0x1c18540678ca2) (w 0x1b6003831280d3 0x3e2038c00701e1 0x1c17a4073800e 0x1ee003833480ef)))))) (q (q (q (q (q (w 0x85a03fc0070721 0x1c1c44085800e 0x27e00383b2813b 0x64a054c00713c1) (w 0x1c07940af800e 0x2ee00383708163 0xfda063c00707b5 0x1c19340cb800e)) (q (w 0x37e003847a81bb 0x242071c007097d 0x1c2684091800e 0x3ae003810281d3) (w 0x13ba077c007070d 0x1c06840f1800e 0x3ce003835881a3 0x3da00fc007003d))) (q (q (w 0x1c0dd40f5800e 0x3e6003857681ef 0x3ea07ec0070a49 0x5d41d54007800e) (w 0x3bc0a240fb874a 0xb4152807700e2 0xb647b80e105b6 0x3be01c80e18e6e)) (q (w 0x1774081c2a70dad 0x7ac251860e820b 0x29a083c737001a 0x344019856f01de) (w 0x3be00689d0814f 0x15bc053899d020a 0x4260198038814f 0x33342988dbd0f9d)))) (q (q (q (w 0x39e447788ad0afa 0x1c40f280b10522 0x3dc4b681151412 0x6e457088ac8227) (w 0xd941b78b490586 0x25b408988cf0a32 0xb6c0388115020a 0x46600680f7093a)) (q (w 0x3d40a181810055 0x2e2ee800a8057 0x1d4421b89830985 0x43c745879f0a36) (w 0xc0c34b82ed0096 0x16d418b831d04ca 0x1e6451a89ed13fa 0x193432587d90f82))) (q (q (w 0x21b443288631c02 0x304436b86e5072a 0x1b542ee8af709c6 0x284057404b8452) (w 0x3974007806d14ba 0x36c3598621010e 0x5ac03b83ed029a 0x3d402a8ba31b0a)) (q (w 0x342fb807f03ca 0xc7202ac8bf022e 0x21cc3e089fd1d06 0x14641b2876110fe) (w 0x3447780550bde 0x1b602682290f76 0x1b2018c2290061 0x46400180f70096))))) (q (q (q (q (w 0x3042036c0a70212 0x42408c806d001a 0x12a036c0a701ee 0x1b407780f7020a) (w 0x342036c003014e 0x3442b7818901c2 0xd4c1b186c48143 0x29e3c08d1d189a)) (q (w 0x229c2988a2d1999 0x39e414888e70afa 0x282403881e50162 0x2b8445340af822a) (w 0xdbc5a482c30372 0x2bc4638bff0a32 0x127416d8071022a 0x2be37286f90fd2))) (q (q (w 0x2c5409580850d8d 0x2d42f4811b0a9e 0x2bc05040db8d9e 0x2592057c06d0212) (w 0x3dc03680af0fd2 0x81403440af8212 0x88c1a68799049e 0x29c3c0886d056a)) (q (w 0x14c44fa40e18dae 0x32c2be87cf01fe 0x14840aa81e500be 0xdbc00786e90966) (w 0x304411082451b8e 0x3cc24e86d501ee 0x17e43b816b09c6 0x3fc29883c70639)))) (q (q (q (w 0x2fc409381430222 0x2dca087c1e510ee 0x371c0cb8b21069a 0x23845c581c100ce) (w 0x21c065814d02aa 0x43c03c81390e0e 0x304437286a50d52 0x3cc24e86d501ee)) (q (w 0x21e0f2887702d6 0x51425984f70af9 0x21840b3800f1cf2 0x163437c81e5010e) (w 0x1fc48e85e9003e 0x22fc0b58077093a 0x30c4450408790ee 0x2d2415982c30372))) (q (q (w 0x184044851906de 0x38402f80870dd2 0x1274079816b00ee 0x1fc43b891d117e) (w 0x3dc60880a10006 0x265c00f89990daa 0x1b408484e3015e 0x5ac2ea8ac0803f)) (q (w 0x19f42be405f8d9e 0x3424363840d176e 0x17a403f80850ba6 0x2d472981e501b6) (w 0x12c427e4085867a 0x21402f8077018e 0x34bc46781e501ea 0x17a436780db11de))))))) (q (q (q (q (q (q (w 0xcf44e0896d0b1a 0x17e07b86f900fe 0x133c03c83e717e1 0x42c5448765115a) (w 0x3402a88ef0a86 0x15600689c10952 0xa0c42481f917d1 0x276c52585410c9e)) (q (w 0xad415d887313fa 0x14641b2836f0ec2 0x12a42c880550bde 0x1b4050805f009a) (w 0x25b400f8109001a 0x7e07b801f001a 0x3d45ef84930029 0x153c6c080c2802b))) (q (q (w 0x5202ac1e50236 0x333445580158906 0x79404e805511da 0x15607b896b0a52) (w 0x267202fc0d50ab9 0x44e884e3021a 0x1b4084801f137e 0x14840e18cc4803f)) (q (w 0x354c0bf815d02d6 0x2c42a785f7093a 0x31cc700406d83aa 0x30cc4fe872b063a) (w 0x218c43687c10452 0x23c401188da80ef 0x23646668898810b 0x454038806d0522)))) (q (q (q (w 0x1b5c43687d905b6 0x255c3f4894f0bba 0xcc4a58955067a 0x383c016406d803e) (w 0xcc00f894b12aa 0x3445fe8b94805b 0x27b403688b9005a 0x253c2ee86d710ca)) (q (w 0x255419e89570fd2 0x3f4019801f1296 0x344ab402d803e 0x7c016806d8682) (w 0x317c0ce833a803f 0x129c5a689de805b 0x414643806e810f 0x2592044c5e5058a))) (q (q (w 0x179401980890206 0x4240688023003e 0x14dc30580828113 0xabc3ec82890cb2) (w 0x1bc473886d154a 0xcc2c881050dae 0x7c2f284c50cbe 0x20e044810901a2)) (q (w 0x1b5c1f38cf510c5 0x25940428641154a 0x7c2f280890106 0x20e08480d10046) (w 0x2702027c2a1009d 0x197c0274089801a 0x13e0688109003e 0x13a050c00d12d9))))) (q (q (q (q (w 0xb94003404f8106 0x45408f831902d6 0x3d4294814301fe 0xbec0ce872c8107) (w 0x1aa057c86313fa 0x30cc71f406b8292 0x27f44f48223016b 0x424086804e8197)) (q (w 0x2d2027c01f0cbe 0x17c080879f16ce 0x57421640b58aba 0x1d140868bff0c72) (w 0x14c400f865f073e 0x137470b80d709d6 0x373c1d583530372 0x21ac29887d910aa))) (q (q (w 0x31343a28d1d10da 0xc36a85e501da 0xe7c37c81090cbe 0x13c3728047058a) (w 0x1b940238089003e 0x197c086801f009e 0x2f0a044c109003e 0x15fc06b84750a02)) (q (w 0x276c298853f0b06 0x259206ac6e51496 0x7c0448c9501ee 0x197c084810d009e) (w 0x3dc050404f803e 0x259402c89c08143 0x22402780a081af 0x22607b896c809f)))) (q (q (q (w 0xee37d805b0075 0x27bc20a85a500d1 0x127c03c80f5193e 0x2bc36486e90c7e) (w 0xeac03f8789190e 0x17b41f4886d0fb2 0x16e36b886313fa 0x127c28980f31b09)) (q (w 0x24437485370d92 0x24606988e111be 0x16c05d822117dd 0x26640488c87005a) (w 0x218c4fe87990f82 0x1b5c43687d90756 0x134c071834d01a6 0x16342f686fb01be))) (q (q (w 0x21b43ec8dcf0196 0x218c02b8997058a 0x7c06985e50dae 0x16e027810909c6) (w 0xf740528ce911c1 0x169c2d4867109d6 0x1bfc30886190c36 0xd4c23487450132)) (q (w 0x313468e81f31bfe 0x17b402d86f90dca 0xeac4cb81b90b1a 0x27b402b80cb1b9e) (w 0x21b443288630fb2 0x266406986d7058a 0x1b542f284e3002e 0x7c32f800300fe)))))) (q (q (q (q (q (w 0x267a00bc04f0212 0x127c27240578e02 0x150c3838765099e 0x9a02dc10b1512) (w 0x16c4778f3d1ca6 0x16342f6807f03ca 0x197c3a289c10bde 0xb141b7839f0df2)) (q (w 0x1b9402380570952 0x42402780170076 0x304200bc00d003e 0x3400b804f01ee) (w 0x9e1a68990802f 0x5201dc1bd0755 0x1cc0b8401583d6 0x2ea027c12b008f))) (q (q (w 0x32546e782c1015a 0x19042f282c5190e 0x2dac144805080af 0x15c46c8aa503b6) (w 0x215463a800508ea 0x19043ec8aa713fa 0x253c436886310d6 0x255c2f2810d0dae)) (q (w 0x254400f865f001a 0x5c4a580fd073e 0x31d402b40058066 0x1d14548401f8c82) (w 0x253c00a80b90a52 0x21546e7834d003e 0x22643ec8aa713fa 0x218c43581b91172)))) (q (q (q (w 0x2a8464381bf10da 0xe7c4a889570dae 0x2a432f82c51296 0x11c061401581fa) (w 0x5c002806c803f 0x5e2738038800b 0x2582002c0dd0009 0x15e2019c96d09ce)) (q (w 0x3d424d40478be2 0x37ca028c11b0162 0xc5c05d87b91052 0x15e114864d1dd6) (w 0x3aec1be86b500d1 0x17c433d80091ad2 0x18fc34780571382 0x30a4330872b1562))) (q (q (w 0x23bc29d89b71392 0x27c07a8165135a 0x3fc1484009800a 0x1fd415d88ad0c6e) (w 0x22343ec8af30856 0x2724068809d0012 0x3d40b288ef135a 0xa4400e85d48013)) (q (w 0x1fd413988ad00be 0x1f643e089ed0856 0x27ac03a888d110a 0x3d400486e50a1e) (w 0x255c4d689c90006 0x2600288ef136e 0x159c57986650b29 0x20643e783d7108e))))) (q (q (q (q (w 0x27a43e287a51052 0xdcc1b087b90f7e 0x19343258eeb062e 0x1444697853b0452) (w 0x50c07f8b6880af 0x3aec29a85cd0586 0x19ec1f988ad03e2 0x15c4e085f1008e)) (q (w 0x1cac558863f0d1e 0xc6078c290cc2 0x14ec4ab89b71392 0x1446789ad11de) (w 0x27042c4820e80af 0x22b43cf804700be 0x10ac3fa882706a2 0x1f643e08829074e))) (q (q (w 0x233c02b888d110a 0x272400188ef0012 0x144d68957136e 0x15e0e780508013) (w 0x2fc13580710129 0x75c03c8b9b0942 0xeac21582b3115a 0xb8c76e406d8236)) (q (w 0x27a4018831707ce 0x2704114806d0f9e 0x26b44ab800901ca 0x233c02888ee8013) (w 0x1460dc81c9038a 0x29d43e780ff13e9 0x22b4171808d0856 0x1b3c072804707e6)))) (q (q (q (w 0x255c00485d71382 0x144d68051136e 0x27041f982e28013 0x1444db805d01b2) (w 0x308400289d1135a 0x144ab800913a2 0x283c06e8033002e 0x195a004c00d01ee)) (q (w 0x138400440178452 0x132c29e8ab08013 0x175c114831d062e 0x2401c40338b12) (w 0x1408289948013 0x11e00689b68073 0x3baa01cc0050072 0x6e4158834d0442))) (q (q (w 0x161407586bf0a62 0x28c00c8c53017a 0x258c39b815b1352 0x26c400280090046) (w 0x144ca89b50072 0x14606e894c8073 0x25c00289b90072 0x26dc02180051372)) (q (w 0xe60028995001a 0x26c401bc5f1006d 0x26544da80090072 0x138c0028051000a) (w 0x110201cc005008e 0x2a1c023c73702b6 0x14639b809d03ca 0x7ac1a68907008d))))))))) (q (q (q (q (q (q (q (w 0x1cdc22f88a71322 0x1afc013888e80db 0x28c00c800f14d6 0x1cdc0ad8ccd00da) (w 0x76c5d8402780a2 0x9c24e803711ce 0x1b5c43687d90e6e 0x30c34787ca804f)) (q (w 0x762f1801d041e 0xd4415a805f0f3d 0x1f044c88c8706c2 0x7a02fc6d710da) (w 0x7402f88ed0a9e 0x15446685371156 0x241538027137e 0x2194414886d0fb2))) (q (q (w 0x178c36b886313fa 0x218c4fe85990072 0xe409a85e30dae 0x242b0801b01a2) (w 0x7ac35f8046803f 0x6f44bb8899069a 0x1b5c43687d9199a 0x2402880dd1172)) (q (w 0x76c17b8046804f 0x9c46c80478a9e 0x2552013c00901ba 0xe42f1802701ba) (w 0x1584068801b003e 0x1043a7401b8012 0x94c12783170042 0xad400fc223033a)))) (q (q (q (w 0x276c053803d00c6 0x1f043ec81350086 0x27b430f886d0f32 0x166400d86e510ca) (w 0x178c36b886313fa 0x8ec3d440218072 0x1dfc4a7829307f2 0x1c24007861d0a36)) (q (w 0x15f4280852115f2 0x3d425180c50eda 0x14c422e853f1132 0x38ec06e88b90c7e) (w 0x33346b58c4d1a3a 0x218c4fe886d0fb2 0x1b5c43289ed0c3e 0x2401c86e50bc6))) (q (q (w 0x2dac02b803e804f 0x240ed86f9093a 0x3744aa802711b2 0x166400d81350042) (w 0x178c36b886313fa 0xe8400f40218072 0x39c053803d00c6 0xe7c09a804b13b6)) (q (w 0x21b43cc87c10fb2 0x1b9443289ed0c3e 0x218c4fe85990036 0x8401c85e30dae) (w 0x6c06e83408037 0x86c00c401b8042 0x393a00fc737017a 0x11475d803107ce))))) (q (q (q (q (w 0xe8c35780c70f9e 0xd3438d8a1902be 0x15b435f862d01d2 0x183c4e0801f081a) (w 0x56c028849d006e 0x41c45682c30e6e 0x41c45681c1001a 0x7e0cc8009001a)) (q (w 0x862eb80371381 0x3744778957003e 0x27c00689d1008e 0x7e01c800901a2) (w 0x332c15982c31d2d 0x3aec0b5814301fe 0xdc45481131382 0x79407a800d093a))) (q (q (w 0x3469788cf0012 0x2dc33f8dfa804f 0x1e42ea807d186e 0x3423388a90522) (w 0x22b425181e501ea 0x233c0cc80270382 0x9e004800d1a5e 0x3a010c00d0041)) (q (w 0x27040088e531116 0x19445682c31926 0xab405881430056 0x76c2a7800d01ea) (w 0x4655283e70236 0x21cc018804f1381 0x14641618761115a 0x44467836506de)))) (q (q (q (w 0x23bc2a78aa507ce 0x240068021004e 0x460778039003e 0x4400680dd12ad) (w 0x33ca008c01b009a 0x2f43168531161e 0x25940518019001e 0x1b5c431807713fa)) (q (w 0x3740ad80490bc6 0x3dc0688e4300f6 0xdc4b2400f8012 0x1b5c00780090016) (w 0x14c07b896b0bc6 0x250a005c0390022 0x4407b800b01ba 0x138c005c0110142))) (q (q (w 0x4607b8966801f 0x16a00cc2870439 0x2447787bb1792 0x255c04b80d1098a) (w 0x6e25480f712da 0x270200fc5f100cd 0x3154729801f0b3e 0x255c29884c70992)) (q (w 0x109a010c49d119e 0x1c1c75d82c31696 0x10247288d850286 0x3dc4b68c551cba) (w 0x233c07a81db0332 0xcc4e04027893a 0x1f040138e53003e 0x844ed888d0fb2)))))) (q (q (q (q (q (w 0x34426280390012 0x255c00d8199012e 0x7e00788cf0016 0x17c415580b3081d) (w 0xa3c297868709e6 0x3cc4060893b089a 0x1425181db00f2 0x1cac39485310c7e)) (q (w 0xb0c43988ad13fa 0x14641b787610566 0x6c00f816506ca 0x34437284c50012) (w 0x3dc4b6800b012e 0x3e00680dd001e 0x3c00584e313a1 0x64034400b801a))) (q (q (w 0x3c460a81af000e 0x2c32f80f503ca 0x24294809d00f6 0x2522007c00501a2) (w 0x2c0048561002a 0x2c3208016802b 0x9dc01680ba802f 0x32c6e783d51542)) (q (w 0x1e424f840f058a 0x1f0441489fd1872 0x218c009888f0fb2 0x1b5c16c886d10ca) (w 0x233c45c88c90bbe 0x2400788c51182 0x166a007c0050016 0x13a200cc2090c2e)))) (q (q (q (w 0x20200dc3730fda 0xf5400c801b00d6 0x2e1c75d816d081e 0x1344e08c2f0cf6) (w 0x2a6c2cc86d7136e 0x2a9c4fe80cb1052 0x5c3e787d10fa6 0x308416280150076)) (q (w 0x3c00580090ac2 0x237c5f5400f800a 0x3c460a8029193e 0x2a5c04e80f50106) (w 0x197c2b086dd1162 0x24470807b0016 0x21c2614015800a 0xd1c2ae83d501fe))) (q (q (w 0x5b407d816f06c2 0x2e1c1628dcf003a 0x1f043ec80090cbe 0x21944148a3510da) (w 0x177c36b886313fa 0x27f400a86cf0016 0x21b443188e70f82 0x23a42ef86d70026)) (q (w 0x239447088ef11b2 0x1400780d10016 0x561f98aa48027 0x1a740d78007022d) (w 0x14a407a8427182a 0x1bc00a88c1013a 0x15840ed8c21002e 0x1ec005865f0012))))) (q (q (q (q (w 0x1e00980d1000a 0x1c4a480351171 0x229a003c013001e 0xa244e0860b019e) (w 0x2c0048aa5002a 0x1bac32383d8801f 0x152c395872d0156 0x242be80930a62)) (q (w 0x22a00dc00b0cbe 0xfc404d840f005e 0x1e424f801b088a 0x14dc1b083511142) (w 0x1f644fe80cb158e 0x265c36b886d10c6 0x5c0078999009a 0xe7c0ed8c21058a))) (q (q (w 0x4c06881350016 0x14004800702ca 0x2a8c00a894e800f 0x1b5c1f38863154e) (w 0x25244ab85df154a 0x240098007129a 0x151a003c0050016 0x160c06a816d09d6)) (q (w 0x204c16283ab0372 0x27f4593835308d2 0x218c29887d913da 0x1924323886d10ca) (w 0x313436b8d1d0c06 0x3e004800b0ac2 0x4e46781e508cd 0x2400985e5001d)))) (q (q (q (w 0x2c32f86f90e8a 0x19e44bb400f873e 0x17940048d1d168a 0x31bc4db40138016) (w 0x1d1400783650026 0xe7c005865f0df2 0x140478d400f800a 0xcc457c8d1d00c2)) (q (w 0x265402686130bbe 0x1be43a28135001e 0xe7c005865f000e 0x1e06e80050012) (w 0x144a680171361 0x1e0068006801f 0x2604622891b0131 0x1f444fe89ed1496))) (q (q (w 0x2c30986e50f9e 0x26e401189628027 0xb4c07e4017800a 0x178436b8863154e) (w 0x2400380170016 0x3fc6368c5e8037 0xf5400c855d016a 0x2e1c1f9816d068e)) (q (w 0x20a443687c10cbe 0x1b5c43189fd10ca 0x74004800b0bc2 0x27f443288290cbe) (w 0x2c2f086d710c6 0x21200cc009002e 0x8c4b28019002a 0x94004800301a2))))))) (q (q (q (q (w 0x1b5c43189fd0b32 0x1c00b800b0bc2 0x1c07e801b0012 0x5400680cc802b) (w 0x3606e8009000e 0x56002800701f1 0x1d145c38e3108dd 0x2c32f800912ca)) (q (w 0x1b5400686f901ee 0x1c008808f000e 0x140430987e30006 0x21944f68015188a) (w 0x46005800d01da 0x560028a15136d 0x250c00080c901ad 0x542f086e512da))) (q (q (w 0x16404440158016 0x340038011002a 0x1e003805301ba 0x138c003400d8ade) (w 0x2c2ed800e8023 0x444db80011362 0x10dc5cc400f800a 0x22d45058735065a)) (q (w 0x19042c48833076a 0x276a00ac951129e 0x2f0c442847516fe 0x191c04c81b90686) (w 0x2aec1d583630c92 0x27243a28bf90026 0x25c1cf80030cbe 0xb1400487a10dca)))) (q (q (q (w 0x442f0856f0c26 0x5e007800b000e 0x1b9416280030029 0x2c003856f0c26) (w 0x600b8001001e 0x276c5cc847f02e5 0x9f45e183ab110a 0x191c04c80130686)) (q (w 0x2aec16683630c92 0x1e84000805d17f2 0x17842b786e50c26 0x242b082c5001e) (w 0xc00880070016 0x400880888003 0xc842f080c88007 0x34372800101f2))) (w 0xe00280030016 0x40018a6912ad 0xdd0022 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h20 h28 h31 h42 h44 h58 h59 h63 h64 h76 h92 h100 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R u65 Z873 65) 85),Z1817,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z288,Z3880,Z288,Z288⟩,(R u85 Z1105 85),Z2031,Z2904⟩,⟨⟨Z524,Z3990,Z524,Z524⟩,Z1305,Z2329,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z702,Z4091,Z702,Z702⟩,Z1541,Z2485,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R u1 Z38 1),(R u1 Z38 1)⟩,Z936,(R u101 Z1892 101),Z2776⟩,⟨⟨Z346,Z3908,Z346,Z346⟩,(R u85 Z1157 85),(R u100 Z2056 100),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z548 76),Z4011,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u92 Z1372 92),Z2359,Z3208⟩,⟨⟨(R Z747 u31 31),Z4131,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1620,Z2579,Z3522⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u20 Z992 20),(R u101 Z1933 101),(R u63 Z2811 63)⟩,⟨⟨Z405,Z3951,Z405,Z405⟩,Z1197,(R u42 Z2135 42),(R u121 Z2977 121)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4048,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R u85 Z1475 85),(R u63 Z2399 63),Z3309⟩,⟨⟨Z785,Z4151,Z785,Z785⟩,Z1656,Z2630,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1986 101),Z2863⟩,⟨⟨(R u42 Z466 42),Z3971,(R u42 Z466 42),(R u42 Z466 42)⟩,(R Z1233 u84 84),(R u44 (R u42 Z2224 42) 44),(R Z3099 u108 108)⟩,⟨⟨(R Z669 u69 69),Z4070,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1514,Z2435,Z3333⟩,⟨(R u76 Z814 76),(R u100 Z1754 100),(R u20 Z2660 20),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z896 20),(R u100 Z1851 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3884,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),(R u100 Z2044 100),Z2909⟩,⟨⟨Z530,Z3998,Z530,Z530⟩,(R (R Z1314 u28 28) u58 58),(R u42 Z2336 42),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z713,Z4096,Z713,Z713⟩,Z1545,(R u57 Z2490 57),Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z945 20),(R u101 Z1898 101),Z2791⟩,⟨⟨Z353,Z3913,Z353,Z353⟩,(R u85 Z1167 85),(R u57 (R u42 Z2067 42) 57),(R u121 Z2937 121)⟩,⟨⟨Z555,Z4034,Z555,Z555⟩,(R u92 Z1424 92),Z2371,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z754,Z4136,Z754,Z754⟩,(R (R Z1630 u31 31) u64 64),Z2589,Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3820,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u20 Z1001 20),(R u101 Z1938 101),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z434 65),Z3955,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,(R u44 Z2177 44),(R u121 Z3027 121)⟩,⟨⟨Z621,Z4055,Z621,Z621⟩,(R u85 Z1493 85),Z2409,(R Z3315 u127 127)⟩,⟨⟨Z793,Z4156,Z793,Z793⟩,(R u37 (R u1 Z1677 1) 37),Z2643,Z3598⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3861,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R Z2881 u64 64)⟩,⟨⟨(R u42 Z478 42),Z3975,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u57 Z1242 57),(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u57 Z3112 57)⟩,⟨⟨Z675,Z4074,Z675,Z675⟩,Z1518,Z2463,Z3341⟩,⟨(R u76 Z820 76),Z1782,Z2674,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R (R u100 Z1868 100) u108 108),Z2753⟩,⟨⟨Z309,Z3897,Z309,Z309⟩,Z1128,(R u100 Z2048 100),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z539 76),Z4002,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u92 Z1328 92),(R u42 Z2342 42),Z3197⟩,⟨⟨Z720,Z4100,Z720,Z720⟩,Z1582,Z2541,Z3508⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,Z962,(R u37 Z1906 37),Z2795⟩,⟨⟨Z372,Z3940,Z372,Z372⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨Z564,Z4040,Z564,Z564⟩,(R u92 (R u76 Z1432 76) 92),Z2382,Z3301⟩,⟨⟨Z772,Z4141,Z772,Z772⟩,(R u92 Z1639 92),Z2593,Z3568⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u20 Z1013 20) u28 28),Z1957,Z2838⟩,⟨⟨(R u65 Z443 65),Z3959,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,Z2207,(R u121 Z3040 121)⟩,⟨⟨Z648,Z4059,Z648,Z648⟩,Z1503,Z2417,Z3321⟩,⟨⟨Z805,Z4162,Z805,Z805⟩,(R u101 (R u65 Z1703 65) 101),Z2647,Z3615⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3868,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R Z2885 u64 64)⟩,⟨⟨(R u76 Z488 76),Z3979,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u121 Z1265 121),(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨⟨Z683,Z4083,Z683,Z683⟩,Z1525,Z2470,Z3357⟩,⟨Z827,(R u100 Z1797 100),(R u100 Z2679 100),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z930 u84 84),(R u37 (R Z1888 u5 5) 37),Z2767⟩,⟨⟨Z334,Z3902,Z334,Z334⟩,(R u21 Z1142 21),Z2052,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z544 76),Z4007,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u42 Z2348 42),Z3204⟩,⟨⟨Z724,Z4127,Z724,Z724⟩,(R Z1601 u127 127),(R Z2565 u58 58),Z3515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,(R u37 Z1911 37),Z2802⟩,⟨⟨Z401,Z3945,Z401,Z401⟩,(R u20 Z1189 20),(R u42 Z2124 42),(R u121 Z2945 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4044,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u92 (R Z1442 u84 84) 92),(R u63 Z2390 63),Z3305⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,Z1646,(R Z2616 u59 59),Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),(R u37 Z1961 37),(R Z2853 u127 127)⟩,⟨⟨(R u65 Z450 65),Z3965,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1228,(R Z2219 u108 108),(R u92 Z3085 92)⟩,⟨⟨Z657,Z4063,Z657,Z657⟩,Z1510,(R Z2431 u127 127),Z3326⟩,⟨(R u76 Z809 76),(R u42 Z1730 42),Z2652,Z3619⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3876,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u21 Z1083 21),Z2021,Z2893⟩,⟨⟨(R u76 Z499 76),Z3986,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3158⟩,⟨⟨Z694,Z4087,Z694,Z694⟩,Z1533,Z2481,Z3424⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R u100 Z2687 100),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R u65 Z875 65) 85),(R u100 Z1845 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,(R u85 Z1106 85),(R Z2033 u36 36),Z2906⟩,⟨⟨Z525,Z3991,Z525,Z525⟩,(R (R Z1310 u28 28) u58 58),(R u42 Z2330 42),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z704,Z4092,Z704,Z704⟩,Z1542,(R Z2486 u108 108),Z3449⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z941 20),(R u101 Z1894 101),Z2777⟩,⟨⟨(R Z347 u69 69),Z3909,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1158 85),Z2057,(R u121 Z2934 121)⟩,⟨⟨Z550,Z4012,Z550,Z550⟩,(R u92 Z1375 92),Z2365,Z3209⟩,⟨⟨(R Z748 u31 31),Z4133,(R Z748 u31 31),(R Z748 u31 31)⟩,(R (R Z1627 u28 28) u31 31),Z2583,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u20 Z993 20),(R u101 Z1934 101),Z2812⟩,⟨⟨Z406,Z3952,Z406,Z406⟩,(R u20 Z1199 20),(R (R u42 Z2142 42) u58 58),(R u121 Z2979 121)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4050,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u85 Z1481 85),(R u63 Z2401 63),Z3310⟩,⟨⟨Z786,Z4152,Z786,Z786⟩,Z1659,Z2636,Z3589⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,(R u85 Z1064 85),(R u101 Z1987 101),Z2866⟩,⟨⟨(R u42 Z469 42),Z3972,(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1234 u84 84),(R u44 (R u42 Z2226 42) 44),Z3105⟩,⟨⟨(R Z670 u69 69),Z4071,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1515,Z2439,Z3335⟩,⟨(R u76 Z815 76),Z1757,(R u20 Z2662 20),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z897 20),(R u100 Z1854 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,(R u85 Z1110 85),Z2045,Z2910⟩,⟨⟨Z531,Z3999,Z531,Z531⟩,(R u92 Z1317 92),Z2339,Z3186⟩,⟨⟨Z715,Z4097,Z715,Z715⟩,Z1546,Z2511,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z946 20),(R u101 Z1901 101),Z2792⟩,⟨⟨Z358,Z3914,Z358,Z358⟩,(R u85 Z1168 85),(R u57 (R u42 Z2070 42) 57),(R u121 Z2938 121)⟩,⟨⟨Z556,Z4035,Z556,Z556⟩,(R u92 (R u76 Z1426 76) 92),Z2375,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z763,Z4137,Z763,Z763⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2590,Z3563⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u20 Z1002 20),(R u101 Z1939 101),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z437 65),Z3956,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1206,(R u44 Z2179 44),(R u121 Z3028 121)⟩,⟨⟨(R Z643 u5 5),Z4056,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1496,Z2412,Z3317⟩,⟨⟨Z797,Z4157,Z797,Z797⟩,(R u37 (R u1 Z1678 1) 37),Z2644,Z3602⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3862,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1069 85),(R u101 Z1997 101),Z2882⟩,⟨⟨(R u42 Z479 42),Z3976,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u57 Z1245 57),Z2276,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z677,Z4075,Z677,Z677⟩,Z1519,Z2464,Z3349⟩,⟨(R u76 Z821 76),(R Z1787 u36 36),Z2675,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,(R (R u100 Z1869 100) u108 108),Z2764⟩,⟨⟨(R Z322 u5 5),Z3898,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1129,(R u100 Z2049 100),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z541 76),Z4003,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1339,Z2345,Z3198⟩,⟨⟨Z721,Z4124,Z721,Z721⟩,Z1587,Z2547,Z3509⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,Z979,(R u37 Z1907 37),Z2796⟩,⟨⟨Z379,Z3941,Z379,Z379⟩,Z1182,(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4041,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u92 Z1433 92),(R u63 Z2385 63),Z3302⟩,⟨⟨Z773,Z4143,Z773,Z773⟩,(R u92 Z1643 92),Z2594,Z3569⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u20 Z1014 20) u28 28),Z1958,Z2839⟩,⟨⟨(R u65 Z446 65),Z3961,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1222,Z2214,(R u121 Z3041 121)⟩,⟨⟨Z650,Z4060,Z650,Z650⟩,Z1504,Z2421,Z3322⟩,⟨⟨Z806,Z4163,Z806,Z806⟩,(R u101 (R u65 Z1704 65) 101),Z2648,Z3616⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3873,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1078 21),Z2009,Z2886⟩,⟨⟨Z491,Z3983,Z491,Z491⟩,(R u121 Z1268 121),(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨⟨Z684,Z4084,Z684,Z684⟩,Z1527,Z2471,Z3385⟩,⟨Z830,(R u100 Z1799 100),(R u100 Z2681 100),Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z931 u84 84),(R u101 Z1889 101),Z2768⟩,⟨⟨Z335,Z3903,Z335,Z335⟩,(R u21 Z1145 21),Z2053,(R u121 Z2930 121)⟩,⟨⟨(R u76 Z545 76),Z4008,(R u76 Z545 76),(R u76 Z545 76)⟩,(R (R Z1365 u28 28) u59 59),Z2349,Z3205⟩,⟨⟨Z728,Z4128,Z728,Z728⟩,(R Z1603 u127 127),(R Z2567 u58 58),Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3791,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z983 u84 84),(R u37 Z1913 37),Z2803⟩,⟨⟨Z402,Z3946,Z402,Z402⟩,(R u20 Z1193 20),(R u44 (R u42 Z2128 42) 44),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z602 76),Z4045,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u21 Z1452 21),(R u63 Z2392 63),Z3306⟩,⟨⟨Z779,Z4148,Z779,Z779⟩,(R u92 Z1649 92),(R Z2618 u59 59),Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3833,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R Z2856 u127 127)⟩,⟨⟨Z455,Z3966,Z455,Z455⟩,(R Z1229 u84 84),(R Z2220 u108 108),(R u92 Z3091 92)⟩,⟨⟨(R Z665 u69 69),Z4065,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1511,(R Z2432 u127 127),Z3327⟩,⟨(R u76 Z810 76),(R u42 Z1732 42),(R u20 Z2654 20),Z3620⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,(R u21 Z1085 21),Z2025,Z2897⟩,⟨⟨Z502,Z3987,Z502,Z502⟩,(R u121 Z1280 121),(R u101 Z2320 101),Z3167⟩,⟨⟨Z698,Z4088,Z698,Z698⟩,Z1536,(R Z2482 u108 108),Z3425⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R u100 Z2690 100),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,Z883,(R u100 Z1848 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,(R u85 Z1107 85),(R u100 Z2042 100),Z2907⟩,⟨⟨Z528,Z3992,Z528,Z528⟩,(R (R Z1311 u28 28) u58 58),Z2332,(R Z3182 u64 64)⟩,⟨⟨Z705,Z4094,Z705,Z705⟩,Z1543,(R Z2487 u108 108),Z3454⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z943 20),(R u101 Z1895 101),Z2778⟩,⟨⟨(R Z349 u69 69),Z3910,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),Z2061,(R u121 Z2935 121)⟩,⟨⟨Z551,Z4013,Z551,Z551⟩,Z1393,Z2369,Z3210⟩,⟨⟨(R Z749 u31 31),Z4134,(R Z749 u31 31),(R Z749 u31 31)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2586,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u20 Z996 20),(R u101 Z1936 101),Z2813⟩,⟨⟨(R u1 Z408 1),Z3953,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u20 Z1200 20),Z2170,(R u121 Z2981 121)⟩,⟨⟨Z618,Z4051,Z618,Z618⟩,(R u85 Z1487 85),(R u63 Z2402 63),(R Z3312 u127 127)⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,(R u37 (R u1 Z1666 1) 37),Z2641,Z3591⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,(R u85 Z1065 85),(R u101 Z1988 101),Z2875⟩,⟨⟨Z476,Z3973,Z476,Z476⟩,Z1235,(R u44 Z2229 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z671,Z4072,Z671,Z671⟩,Z1516,(R u44 Z2448 44),Z3337⟩,⟨(R u76 Z816 76),(R Z1763 u106 106),(R u20 Z2665 20),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z898 20),(R (R u100 Z1865 100) u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z305,Z3886,Z305,Z305⟩,(R u85 Z1111 85),Z2046,Z2911⟩,⟨⟨Z532,Z4000,Z532,Z532⟩,(R u92 Z1325 92),(R u42 Z2340 42),Z3195⟩,⟨⟨Z718,Z4098,Z718,Z718⟩,Z1547,(R u121 Z2516 121),Z3473⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,(R u101 (R Z1904 u69 69) 101),Z2793⟩,⟨⟨Z370,Z3915,Z370,Z370⟩,(R u85 Z1169 85),(R u57 (R u42 Z2074 42) 57),(R u121 Z2939 121)⟩,⟨⟨Z557,Z4036,Z557,Z557⟩,(R u92 Z1427 92),(R Z2376 u106 106),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z765,Z4138,Z765,Z765⟩,(R (R Z1632 u28 28) u64 64),Z2591,Z3564⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u20 Z1010 20) u28 28),(R u101 Z1940 101),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z440 65),Z3957,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1216,Z2188,(R u121 Z3029 121)⟩,⟨⟨Z645,Z4057,Z645,Z645⟩,Z1500,Z2413,Z3318⟩,⟨⟨(R Z799 u12 12),Z4158,(R Z799 u12 12),(R Z799 u12 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2645,Z3613⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3864,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1073 85),(R u101 Z1998 101),(R Z2883 u64 64)⟩,⟨⟨(R Z480 u12 12),Z3977,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u57 Z1248 57),(R u37 Z2278 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z678,Z4076,Z678,Z678⟩,Z1520,Z2465,Z3351⟩,⟨(R u76 Z822 76),(R Z1788 u36 36),(R u100 Z2676 100),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,Z927,(R (R u100 Z1870 100) u108 108),Z2765⟩,⟨⟨Z331,Z3899,Z331,Z331⟩,(R u21 Z1130 21),(R u100 Z2050 100),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z542 76),Z4004,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1341,(R u42 Z2346 42),Z3199⟩,⟨⟨Z722,Z4125,Z722,Z722⟩,Z1591,(R Z2562 u58 58),Z3510⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,Z980,(R u37 Z1908 37),Z2797⟩,⟨⟨Z384,Z3942,Z384,Z384⟩,(R u20 Z1187 20),(R Z2112 u106 106),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z596 76),Z4042,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u92 (R u76 Z1436 76) 92),(R u63 Z2388 63),Z3303⟩,⟨⟨Z775,Z4144,Z775,Z775⟩,(R u92 Z1644 92),Z2606,Z3570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u20 Z1015 20) u28 28),(R u37 Z1959 37),Z2842⟩,⟨⟨(R u65 Z447 65),Z3962,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1223,(R Z2217 u108 108),Z3052⟩,⟨⟨Z651,Z4061,Z651,Z651⟩,Z1506,Z2426,Z3323⟩,⟨⟨Z807,Z4165,Z807,Z807⟩,Z1712,Z2649,Z3617⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3874,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1080 21),Z2011,Z2887⟩,⟨⟨(R u76 Z496 76),Z3984,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u121 Z1271 121),(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨⟨Z687,Z4085,Z687,Z687⟩,Z1530,Z2475,Z3395⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1800 100),Z2684,Z3707⟩⟩⟩,⟨⟨⟨⟨Z35,Z3764,Z35,Z35⟩,(R Z932 u84 84),(R u101 Z1890 101),Z2770⟩,⟨⟨Z343,Z3904,Z343,Z343⟩,(R Z1154 u31 31),(R u100 Z2054 100),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z546 76),Z4009,(R u76 Z546 76),(R u76 Z546 76)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2353,Z3206⟩,⟨⟨Z731,Z4129,Z731,Z731⟩,(R Z1605 u127 127),Z2568,Z3519⟩⟩,⟨⟨⟨Z87,Z3792,Z87,Z87⟩,(R Z985 u84 84),Z1931,Z2804⟩,⟨⟨Z403,Z3947,Z403,Z403⟩,(R u20 Z1194 20),(R u44 (R u42 Z2130 42) 44),(R u121 Z2974 121)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4046,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u21 Z1456 21),(R u63 Z2394 63),Z3307⟩,⟨⟨Z780,Z4149,Z780,Z780⟩,(R u92 Z1650 92),(R Z2619 u59 59),Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3835,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R Z2858 u127 127)⟩,⟨⟨Z459,Z3967,Z459,Z459⟩,(R Z1230 u84 84),(R Z2221 u108 108),(R u92 Z3093 92)⟩,⟨⟨(R Z666 u69 69),Z4066,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1512,(R Z2433 u127 127),Z3328⟩,⟨Z812,(R u100 Z1750 100),(R u20 Z2656 20),Z3644⟩⟩,⟨⟨⟨Z284,Z3878,Z284,Z284⟩,(R u85 Z1103 85),Z2026,Z2899⟩,⟨⟨(R Z510 u106 106),Z3988,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1282,(R u101 Z2322 101),Z3178⟩,⟨⟨Z700,Z4089,Z700,Z700⟩,Z1537,(R Z2483 u108 108),Z3427⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R Z2695 u84 84),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3724,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z894 20),(R u100 Z1850 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3883,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1108 85),(R u100 Z2043 100),Z2908⟩,⟨⟨Z529,Z3997,Z529,Z529⟩,(R (R Z1312 u28 28) u58 58),(R u42 Z2335 42),(R Z3183 u58 58)⟩,⟨⟨Z707,Z4095,Z707,Z707⟩,Z1544,Z2488,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z944 20),(R u101 Z1896 101),Z2790⟩,⟨⟨(R Z352 u69 69),Z3911,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),Z2064,(R u121 Z2936 121)⟩,⟨⟨Z554,Z4014,Z554,Z554⟩,(R u92 (R u76 Z1423 76) 92),Z2370,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z751,Z4135,Z751,Z751⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2588,Z3540⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u20 Z999 20),(R u101 Z1937 101),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z411 1),Z3954,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u20 Z1201 20),(R u44 Z2175 44),(R Z2998 u106 106)⟩,⟨⟨Z619,Z4052,Z619,Z619⟩,(R u85 Z1490 85),Z2404,(R Z3314 u127 127)⟩,⟨⟨Z791,Z4155,Z791,Z791⟩,(R u37 (R u1 Z1672 1) 37),Z2642,Z3596⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3860,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R Z2880 u64 64)⟩,⟨⟨(R u42 Z477 42),Z3974,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u57 Z1239 57),(R u44 (R u42 Z2235 42) 44),(R u57 Z3111 57)⟩,⟨⟨Z672,Z4073,Z672,Z672⟩,Z1517,(R Z2459 u64 64),Z3339⟩,⟨Z818,Z1765,(R Z2668 u36 36),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z899 20),(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z308,Z3896,Z308,Z308⟩,(R u85 Z1112 85),Z2047,(R u57 Z2923 57)⟩,⟨⟨(R Z534 u12 12),Z4001,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u92 Z1326 92),(R u42 Z2341 42),Z3196⟩,⟨⟨Z719,Z4099,Z719,Z719⟩,Z1548,Z2537,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,Z956,Z1905,Z2794⟩,⟨⟨Z371,Z3916,Z371,Z371⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨Z558,Z4037,Z558,Z558⟩,(R u92 (R u76 Z1430 76) 92),(R Z2380 u106 106),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,(R u92 Z1637 92),Z2592,Z3566⟩⟩,⟨⟨⟨Z113,Z3826,Z113,Z113⟩,(R (R u20 Z1011 20) u28 28),(R u101 Z1941 101),Z2829⟩,⟨⟨(R u65 Z441 65),Z3958,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1217,(R Z2196 u59 59),(R u121 Z3039 121)⟩,⟨⟨Z647,Z4058,Z647,Z647⟩,Z1501,Z2415,Z3319⟩,⟨⟨(R u76 Z804 76),Z4159,(R u76 Z804 76),(R u76 Z804 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2646,Z3614⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3866,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),(R Z2884 u64 64)⟩,⟨⟨(R u76 Z486 76),Z3978,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u57 Z1251 57),(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨⟨Z681,Z4077,Z681,Z681⟩,Z1521,Z2469,Z3352⟩,⟨Z823,(R u100 Z1796 100),Z2678,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,Z929,(R u37 Z1879 37),Z2766⟩,⟨⟨Z333,Z3901,Z333,Z333⟩,(R u21 Z1133 21),Z2051,(R u57 Z2928 57)⟩,⟨⟨(R u76 Z543 76),Z4006,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u42 Z2347 42),Z3200⟩,⟨⟨Z723,Z4126,Z723,Z723⟩,Z1596,(R Z2563 u58 58),Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,Z981,(R u37 Z1910 37),Z2798⟩,⟨⟨Z400,Z3944,Z400,Z400⟩,(R u20 Z1188 20),(R u44 (R u42 Z2118 42) 44),(R u121 Z2944 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4043,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u92 (R u76 Z1439 76) 92),Z2389,Z3304⟩,⟨⟨Z776,Z4145,Z776,Z776⟩,(R u92 Z1645 92),(R Z2615 u59 59),Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),(R u37 Z1960 37),Z2851⟩,⟨⟨(R u65 Z449 65),Z3964,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1224,(R Z2218 u108 108),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z656,Z4062,Z656,Z656⟩,Z1507,(R Z2429 u127 127),Z3325⟩,⟨(R u76 Z808 76),(R u42 Z1729 42),(R u20 Z2651 20),Z3618⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3875,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u21 Z1081 21),Z2019,Z2888⟩,⟨⟨(R u76 Z497 76),Z3985,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u121 Z1274 121),(R u101 Z2316 101),(R Z3155 u127 127)⟩,⟨⟨Z690,Z4086,Z690,Z690⟩,Z1532,Z2476,Z3412⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1801 100),(R u100 Z2685 100),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z933 u84 84),(R u101 Z1891 101),Z2771⟩,⟨⟨Z344,Z3905,Z344,Z344⟩,(R u85 Z1156 85),(R u100 Z2055 100),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z547 76),Z4010,(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R Z1367 u31 31) u59 59),Z2358,Z3207⟩,⟨⟨Z733,Z4130,Z733,Z733⟩,Z1606,Z2573,Z3521⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,(R u20 Z990 20),(R u101 Z1932 101),Z2806⟩,⟨⟨Z404,Z3948,Z404,Z404⟩,(R u20 Z1195 20),(R u44 (R u42 Z2132 42) 44),(R u121 Z2976 121)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4047,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R Z1470 u31 31),(R u63 Z2398 63),Z3308⟩,⟨⟨Z781,Z4150,Z781,Z781⟩,(R u92 Z1651 92),(R Z2620 u59 59),Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1061 85),(R u101 Z1985 101),Z2859⟩,⟨⟨Z465,Z3968,Z465,Z465⟩,(R Z1231 u84 84),Z2222,(R u92 Z3096 92)⟩,⟨⟨(R Z668 u69 69),Z4069,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1513,(R Z2434 u127 127),Z3331⟩,⟨Z813,(R u100 Z1751 100),Z2658,Z3649⟩⟩,⟨⟨⟨Z287,Z3879,Z287,Z287⟩,(R u85 Z1104 85),Z2027,Z2903⟩,⟨⟨Z512,Z3989,Z512,Z512⟩,Z1288,Z2325,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z701,Z4090,Z701,Z701⟩,Z1539,(R Z2484 u108 108),Z3428⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,Z2700,Z3718⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
