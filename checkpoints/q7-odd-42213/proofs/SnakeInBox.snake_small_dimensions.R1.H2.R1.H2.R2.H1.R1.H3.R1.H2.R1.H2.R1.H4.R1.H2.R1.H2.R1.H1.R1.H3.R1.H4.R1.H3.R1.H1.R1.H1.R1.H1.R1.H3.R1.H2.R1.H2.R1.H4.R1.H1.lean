import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2610841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 57349) (lf 57349)) (lf 8486322024707362447522) (lf 7449747535) (lf 3514795)) (node (lf 110511187370119) (lf 401453) (lf 9224371956933029675162) (lf 3506497)) (node (lf 954848893111255172) (lf 33538661785629) (lf 1153045214430625952) (lf 3424633)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 7449976881) (lf 10603749406))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 6510223439) (lf 3473689)) (node (lf 112710479126669) (lf 12148170917) (lf 121510733455517) (lf 3244363)) (node (lf 118207768879251) (lf 4228309039) (lf 13208364209916567142438) (lf 98965710602256)) (node (lf 88521223381137) (lf 44535120453641) (lf 1728691) (lf 548899))) (node (node (node (lf 1543626759) (lf 15772221512) (lf 1543626759) (lf 1543626759)) (lf 11879686309) (lf 941365585509941392) (lf 3326247)) (node (lf 97317584773263) (lf 855785096552530086) (lf 53332690001951) (lf 3211615)) (node (lf 1253401) (lf 21475344432) (lf 8121032777) (lf 100065759117336)) (node (lf 29140078338053) (lf 745551) (lf 8389500989) (lf 1335403))) (node (node (node (lf 22541666164743) (lf 126458870415456) (lf 22541666164743) (lf 22541666164743)) (lf 7449600047) (lf 52232641372183) (lf 3359031)) (node (lf 10537345171) (lf 4228341787) (lf 14967070879) (lf 3309933)) (node (lf 120409073901723) (lf 13758963909) (lf 1941613) (lf 98966515908636)) (node (lf 56627600613383) (lf 7315497029) (lf 16040845503) (lf 15771959336)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 10920940892388331929636) (lf 14966989007) (lf 3178761)) (node (lf 92919001325701) (lf 401425) (lf 53332555816989) (lf 3195205)) (node (lf 47830433718291) (lf 139100906021021) (lf 15906709669) (lf 3539321)) (node (lf 88521357615255) (lf 127008023060679) (lf 7047094321) (lf 117658348077086))) (node (node (node (lf 9463472261) (lf 1925187) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 6510223433) (lf 3326235)) (node (lf 9961593105864873598982) (lf 846777897163571364) (lf 139103322218701) (lf 3375445)) (node (lf 100615582834823) (lf 105015911309471) (lf 1071984270166999238) (lf 116557896908816)) (node (lf 725166411895472272) (lf 12101424440460528091144) (lf 991285) (lf 13422362659))) (node (node (node (lf 4765048839) (lf 123159530176596) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 14295916691) (lf 3522857)) (node (lf 7674638247921714299016) (lf 855784546461073558) (lf 12913148743045081579550) (lf 3375457)) (node (lf 153933305790472) (lf 581699) (lf 15638257865) (lf 116558433779736)) (node (lf 11611218085) (lf 1794253) (lf 141304224768221) (lf 16912449571))) (node (node (node (lf 40134925950981) (lf 138553498501216) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 1540282755446259734) (lf 3522871)) (node (lf 14295474323) (lf 12819325083) (lf 14966972575) (lf 3260783)) (node (lf 1286173) (lf 13758931077) (lf 16980484269) (lf 109961632350236)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 140753462083774) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 12214796342) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 16040714439) (lf 3211535)) (node (lf 110511187435657) (lf 12282405043) (lf 68725987057741) (lf 3211591)) (node (lf 30238247673863) (lf 139100905906333) (lf 129757540286628) (lf 3416479)) (node (lf 8191210140627843104910) (lf 118211393151111) (lf 1657385143260282928) (lf 10604183582))) (node (node (node (lf 11074117765) (lf 1597560) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 123709085573321) (lf 3359007)) (node (lf 113810124972175) (lf 170428463505446) (lf 139103053717661) (lf 3424599)) (node (lf 118208171532435) (lf 12819292335) (lf 1071983720075411622) (lf 9664659472)) (node (lf 319523) (lf 114912455614661) (lf 25233924200) (lf 14362001443))) (node (node (node (lf 10134610055) (lf 14228062292) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 3260715)) (node (lf 1812127763) (lf 101716973658265) (lf 123710025162959) (lf 3490145)) (node (lf 828750302635278472) (lf 1859779) (lf 128108541313192) (lf 10201423896)) (node (lf 12148121765) (lf 1794243) (lf 141304224522429) (lf 11274838056))) (node (node (node (lf 40134926082057) (lf 138553901154406) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 122060220711062) (lf 3211583)) (node (lf 12147957893) (lf 4094124061) (lf 193520556818524) (lf 3375473)) (node (lf 1279072875734867994) (lf 47834058006599) (lf 7449927759) (lf 15771861020)) (node (lf 127005338443943) (lf 13758931085) (lf 3162371) (lf 117659824472116)))) (node (node (node (node (lf 873787397950718084) (lf 14227767363) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 8781650092566125265038) (lf 3391763)) (node (lf 42333143965709) (lf 12282388627) (lf 105181121517887267174711324) (lf 3490121)) (node (lf 47832447049751) (lf 1135011022027194524) (lf 61029808136231) (lf 86871082516496)) (node (lf 88521357631633) (lf 8486466157489704943750) (lf 2056403) (lf 12080021539))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 114912724066449) (lf 3309861)) (node (lf 1187857) (lf 105015777091735) (lf 1826911) (lf 3244381)) (node (lf 118209782210711) (lf 175926021685296) (lf 7047274537) (lf 10200834072)) (node (lf 1859747) (lf 1044945627757707400) (lf 2056411) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 14362173526) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 14295916741) (lf 3375413)) (node (lf 1728659) (lf 101716906541208) (lf 123710025097375) (lf 3408231)) (node (lf 10404369013426501156891) (lf 11953868503918762827842) (lf 1941739) (lf 86871887822876)) (node (lf 30239724216359) (lf 5436448837) (lf 1153060609606779068) (lf 117659019165736))) (node (node (node (lf 84122371432583) (lf 16913358972) (lf 84122371432583) (lf 84122371432583)) (lf 3288719401) (lf 6241869851) (lf 3375425)) (node (lf 14295474309) (lf 4094074909) (lf 1153045214564942032) (lf 3506545)) (node (lf 103914654638235) (lf 56629748359175) (lf 16040911023) (lf 10940039198)) (node (lf 100617059360903) (lf 8707854109071898083468) (lf 3252619) (lf 15772057652))))) (node (node (node (node (node (lf 155653) (lf 109963377180726) (lf 155653) (lf 155653)) (lf 8486285992611741450374) (lf 6375989319) (lf 3522821)) (node (lf 110512261111943) (lf 3288670225) (lf 1810525) (lf 3522881)) (node (lf 1237015) (lf 95509714816837451367415836) (lf 1892579) (lf 3449251)) (node (lf 10551816850382935736334) (lf 118211393167559) (lf 7449747505) (lf 13087522846))) (node (node (node (lf 2483134469) (lf 15033983072) (lf 2483134469) (lf 2483134469)) (lf 1433773) (lf 53331750395977) (lf 3490073)) (node (lf 918828892453707908) (lf 12685090997) (lf 139103053766813) (lf 3260747)) (node (lf 87421443301511) (lf 4228309023) (lf 131407277777063) (lf 100065222246416)) (node (lf 123705863938201) (lf 44535120437257) (lf 137454121795762) (lf 1597475))) (node (node (node (lf 2617368583) (lf 13422755912) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 1008921229322190992) (lf 3424553)) (node (lf 114910844690577) (lf 855785096552530070) (lf 53332689936415) (lf 3244383)) (node (lf 153933305790472) (lf 21475328048) (lf 8121032745) (lf 10201096216)) (node (lf 10773096719422698307588) (lf 12175328519692063703106) (lf 68726792364093) (lf 1925283))) (node (node (node (lf 40133852209159) (lf 15033262176) (lf 40133852209159) (lf 40133852209159)) (lf 91277957943850287122137102) (lf 188022797295686) (lf 3408183)) (node (lf 12147957907) (lf 12819341499) (lf 14967038159) (lf 3342701)) (node (lf 837756402579759250) (lf 14295834821) (lf 8389501005) (lf 100066027552796)) (node (lf 56628540203047) (lf 7315628109) (lf 140754267521246) (lf 11275272232)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (lf 10920940888539839889416) (lf 16040730831) (lf 3211529)) (node (lf 110511187370117) (lf 97318524493969) (lf 53332555767885) (lf 3227973)) (node (lf 17044108140551) (lf 103915996946589) (lf 129757943185604) (lf 3187075)) (node (lf 105014166282391) (lf 118210990497927) (lf 1657385143260479568) (lf 123155906297886))) (node (node (node (lf 1122437) (lf 1597547) (lf 1122437) (lf 1122437)) (lf 1925295) (lf 53331750363153) (lf 3391773)) (node (lf 87420906365063) (lf 1499191) (lf 139103322218653) (lf 3391829)) (node (lf 118207768879239) (lf 12819325111) (lf 1071984270166999206) (lf 117657408552976)) (node (lf 1008894837687255184) (lf 12101532526851584983048) (lf 1024085) (lf 13423108168))) (node (node (node (lf 10134560903) (lf 126458065109076) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 14698602707) (lf 3162411)) (node (lf 7674638256168252850316) (lf 101717107974313) (lf 123710025195735) (lf 3408225)) (node (lf 18790686728) (lf 1614019) (lf 15638257833) (lf 117657945423896)) (node (lf 99517145063557) (lf 1695939) (lf 139105067180221) (lf 16912769148))) (node (node (node (lf 22541666230281) (lf 15435915366) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 122060220809414) (lf 3244349)) (node (lf 14295670931) (lf 9224227824150620029082) (lf 8265145767599913156766) (lf 3285391)) (node (lf 51131384569869) (lf 14295801989) (lf 15906480301) (lf 116558702215196)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 137454927200446) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 13893165199) (lf 3293455)) (node (lf 110512261177481) (lf 12550840499) (lf 53332555702301) (lf 3293511)) (node (lf 47830433718279) (lf 851282596235411612) (lf 129757942939812) (lf 3383707)) (node (lf 8191210140627843072142) (lf 127008023044231) (lf 1657385142991847472) (lf 138549069316126))) (node (node (node (lf 13221601413) (lf 16912449603) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 114912858284177) (lf 3522847)) (node (lf 96217938911367) (lf 170428463505430) (lf 139103053652125) (lf 3490135)) (node (lf 118209782145171) (lf 12819292319) (lf 1908841) (lf 138548129792016)) (node (lf 1351843) (lf 1044949476249747652) (lf 2072827) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 138552693194836) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 1744981) (lf 3309867)) (node (lf 150634838016019) (lf 101717040857256) (lf 15101321431) (lf 3514795)) (node (lf 1269787) (lf 1613893) (lf 1925227) (lf 15771828248)) (node (lf 12148056197) (lf 1925339) (lf 139104127525053) (lf 13087604776))) (node (node (node (lf 79790579942186610048679940) (lf 983147) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452239) (lf 999917328870719638) (lf 3277119)) (node (lf 14295441541) (lf 8389107771) (lf 1585320401457348688) (lf 3441009)) (node (lf 10478164998020038606860) (lf 56630151028807) (lf 7449927727) (lf 10469965852)) (node (lf 100616656707719) (lf 15906611405) (lf 3187075) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 1712209) (lf 3375385)) (node (lf 9887797121270329483268) (lf 12550824083) (lf 123709890978005) (lf 3539273)) (node (lf 47832446984199) (lf 1564735) (lf 1612349146718330950) (lf 9663963152)) (node (lf 88521357598865) (lf 1646665) (lf 2056371) (lf 12080930868))) (node (node (node (lf 1105927) (lf 123158724870216) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 123709085556881) (lf 3211559)) (node (lf 10035389090457605750796) (lf 101717107859607) (lf 53332690034775) (lf 3277149)) (node (lf 118209782145159) (lf 175926021685296) (lf 66527500755017) (lf 10939990040)) (node (lf 1351717) (lf 1044949476249747592) (lf 2056379) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 14832804037) (lf 3391797)) (node (lf 10403111059) (lf 1531963) (lf 15101321375) (lf 3424615)) (node (lf 10404369013426501148690) (lf 11953832472922519257092) (lf 1958123) (lf 10469269532)) (node (lf 56628003282983) (lf 6241787981) (lf 1139548160517701820) (lf 123156577386536))) (node (node (node (lf 92918464454791) (lf 16912449656) (lf 92918464454791) (lf 92918464454791)) (lf 3288719401) (lf 6376087579) (lf 3408193)) (node (lf 14295670941) (lf 8389107765) (lf 1153045214564941984) (lf 3539313)) (node (lf 121506840682651) (lf 56630687948871) (lf 131407143362735) (lf 92369580261406)) (node (lf 127005875364007) (lf 1695823) (lf 3293443) (lf 12080578612))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560447045686) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 7449862223) (lf 3547567)) (node (lf 92918464454789) (lf 401449) (lf 53332555817045) (lf 3547567)) (node (lf 17044108140563) (lf 103916399665309) (lf 15906660549) (lf 3473785)) (node (lf 10551960982613777399830) (lf 127007486189767) (lf 7315726385) (lf 109961766567966))) (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 5436448841) (lf 3522841)) (node (lf 9961593097067841052678) (lf 12416622757) (lf 123709890928845) (lf 3293515)) (node (lf 100615985504407) (lf 4228243487) (lf 128108608413863) (lf 9664225296)) (node (lf 123705863938193) (lf 57729259970569) (lf 1024121) (lf 1335363))) (node (node (node (lf 2617434119) (lf 138551887888456) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 14430150867) (lf 3457321)) (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 52232909938719) (lf 3277151)) (node (lf 18790686742) (lf 1597507) (lf 7047028777) (lf 13087473688)) (node (lf 10773132750418740527108) (lf 1695949) (lf 1711436585126035516) (lf 983075))) (node (node (node (lf 22541666164741) (lf 15772418144) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 188022797295638) (lf 3473719)) (node (lf 14295441555) (lf 12685107355) (lf 122609976598687) (lf 3162479)) (node (lf 981871590655615122) (lf 13490495621) (lf 13429788191944845393964) (lf 10469531676)) (node (lf 56628540137479) (lf 6241755149) (lf 140754267521214) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 12214689846) (lf 1597573) (lf 1597573)) (lf 10920940892388331929608) (lf 14027448463) (lf 3227913)) (node (lf 110512261111941) (lf 97318390276241) (lf 68725987057749) (lf 3293509)) (node (lf 30238650343447) (lf 139100905971885) (lf 129757943185572) (lf 3219847)) (node (lf 8191075032088930599054) (lf 127007083520135) (lf 1657385143260479536) (lf 126454441230366))) (node (node (node (lf 11074084997) (lf 1925315) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 5436416017) (lf 3490077)) (node (lf 96216999387271) (lf 34638307581975) (lf 139103053717709) (lf 3539285)) (node (lf 118209782161559) (lf 12819325087) (lf 1044962122311188646) (lf 123154966773776)) (node (lf 1335331) (lf 12101532530700077023240) (lf 1024053) (lf 14227767331))) (node (node (node (lf 11208302727) (lf 14227955796) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 14430134419) (lf 3195179)) (node (lf 7674638256168252850312) (lf 101717107974297) (lf 15101321435) (lf 3440993)) (node (lf 10805780631) (lf 1630403) (lf 128108608430249) (lf 123155503644696)) (node (lf 12148088997) (lf 1794255) (lf 141304224653533) (lf 98967321215016))) (node (node (node (lf 40133852274697) (lf 15772467302) (lf 40133852274697) (lf 40133852274697)) (lf 11745419407) (lf 122060220809366) (lf 3277117)) (node (lf 12147990681) (lf 1548349) (lf 1843297) (lf 3309935)) (node (lf 1279055281468424204) (lf 7822338331541218279556) (lf 1135037413930401964) (lf 117658213859356)) (node (lf 100617059377319) (lf 14027432077) (lf 17249050849) (lf 109963242962996)))) (node (node (node (node (lf 1335443) (lf 13422362691) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 16040845519) (lf 3326223)) (node (lf 110512261243017) (lf 12148170899) (lf 68725987057693) (lf 3424585)) (node (lf 47832447000599) (lf 1135011022429913244) (lf 1892455) (lf 83572547584016)) (node (lf 8191210140077751713934) (lf 7896134315035445444742) (lf 1657384043480219696) (lf 11274616867))) (node (node (node (lf 1351813) (lf 16913031292) (lf 1351813) (lf 1351813)) (lf 4094042157) (lf 123709085573265) (lf 3178789)) (node (lf 113810124955783) (lf 170427993604118) (lf 8265136760400524181660) (lf 3539287)) (node (lf 100615985488007) (lf 12819226783) (lf 8121032807) (lf 85772107743256)) (node (lf 1368227) (lf 936859236700815496) (lf 16980599003) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 123159664394326) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 186923151433796) (lf 3326251)) (node (lf 1237139) (lf 101717040857240) (lf 123710025162911) (lf 3539297)) (node (lf 32437673631771) (lf 46734412161093) (lf 893035) (lf 10201530392)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 1153060609606910172) (lf 109962437656616))) (node (node (node (lf 79791760533807327459983364) (lf 1925240) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8781505959783715618958) (lf 1794139) (lf 3326271)) (node (lf 14295670937) (lf 33539064504349) (lf 193520556818512) (lf 3457393)) (node (lf 1279072875734867980) (lf 56630687899719) (lf 13503516619794991923246) (lf 138548935098396)) (node (lf 127005875314855) (lf 14832738445) (lf 3195139) (lf 126455917625396)))) (node (node (node (node (lf 872488965) (lf 14362001475) (lf 872488965) (lf 872488965)) (lf 8560118009301034107016) (lf 53331750412361) (lf 3408153)) (node (lf 86321394720901) (lf 1482805) (lf 139103322218715) (lf 3162443)) (node (lf 87421443301523) (lf 4228341815) (lf 1612349146718330918) (lf 10939924496)) (node (lf 123705863954585) (lf 44535120453701) (lf 1859795) (lf 12214255651))) (node (node (node (lf 1543577607) (lf 126457259802696) (lf 1543577607) (lf 1543577607)) (lf 4094009357) (lf 123709085524113) (lf 3227943)) (node (lf 10035389090457605734408) (lf 100617327796375) (lf 53332690034719) (lf 3293533)) (node (lf 6715326495144419672198) (lf 21475344444) (lf 66527500754985) (lf 92369177608216)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 16846119099) (lf 876579))) (node (node (node (lf 7305658333200028598407) (lf 14362280022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 120960574963908) (lf 3506485)) (node (lf 14161207443) (lf 4228358203) (lf 14967070935) (lf 3539303)) (node (lf 102815008792731) (lf 11953868503918561476612) (lf 1925347) (lf 10940022812)) (node (lf 30239321546759) (lf 7315529805) (lf 16846282943) (lf 126455112319016))) (node (node (lf 110510650499207) (lf 401455) (lf 14967087323) (lf 3440961)) (node (lf 14295670917) (lf 4094009373) (lf 9445746397716005126304) (lf 3252619)) (node (lf 12684894365) (lf 56630687883271) (lf 16040714415) (lf 98966650126366)) (node (lf 127005875298439) (lf 5436465223) (lf 3326211) (lf 138550545711156))))) (node (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 14027448519) (lf 3383707)) (node (lf 110510650499205) (lf 3288670225) (lf 68725987057755) (lf 3178821)) (node (lf 30238247673875) (lf 139100906021045) (lf 15906709701) (lf 3506553)) (node (lf 10551960982613777399822) (lf 113812943986823) (lf 7315529777) (lf 116558836432926))) (node (node (node (lf 9592613182895642705925) (lf 15436636262) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1925293) (lf 6510223437) (lf 3293467)) (node (lf 9961593105863934074886) (lf 12685058213) (lf 139103322218709) (lf 3342667)) (node (lf 118208171548823) (lf 11732412989545260630046) (lf 131407143297191) (lf 13087408144)) (node (lf 123705863905425) (lf 12101532530700077023300) (lf 991317) (lf 1597603))) (node (node (node (lf 4764917767) (lf 117661971955796) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 14698586323) (lf 3506473)) (node (lf 7674566190327676371080) (lf 855785096552431766) (lf 52232641437727) (lf 3318163)) (node (lf 153933305790472) (lf 565315) (lf 66527500509225) (lf 109961363914776)) (node (lf 99517413531813) (lf 1679555) (lf 141304224768237) (lf 1335416))) (node (node (node (lf 40133852209157) (lf 15033368672) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 188022327394326) (lf 3506487)) (node (lf 12147990675) (lf 16845873339) (lf 14967038111) (lf 3211631)) (node (lf 981886983818403986) (lf 14295867589) (lf 16980484301) (lf 13087506460)) (node (lf 88858040197222780681601030) (lf 14027432133) (lf 140754267390142) (lf 100067638165556)))) (node (node (node (node (lf 1204359) (lf 15772074038) (lf 1204359) (lf 1204359)) (lf 10920940892388331913224) (lf 14966972615) (lf 3178765)) (node (lf 92919001391241) (lf 97318457409704) (lf 53332555767837) (lf 3342661)) (node (lf 47830836387863) (lf 139100905971869) (lf 127558517031076) (lf 3391869)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 13577299093589848621104) (lf 15771877406))) (node (node (node (lf 1155205) (lf 983107) (lf 1155205) (lf 1155205)) (lf 1053944579064430754) (lf 6510223377) (lf 3522845)) (node (lf 96217938927759) (lf 1396149973036613654) (lf 121510330736797) (lf 3359063)) (node (lf 100615985488019) (lf 105015642808479) (lf 1071984270166769830) (lf 15771762704)) (node (lf 303139) (lf 12101532530700077006856) (lf 696373) (lf 14228414548))) (node (node (node (lf 13355786375) (lf 15772319828) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 14698569875) (lf 3244331)) (node (lf 7674638256168252833928) (lf 101717107875993) (lf 123710025195679) (lf 3473761)) (node (lf 10805780617) (lf 1728707) (lf 15638012073) (lf 126454038577176)) (node (lf 11342749829) (lf 1925327) (lf 141304224653501) (lf 100066832859176))) (node (node (node (lf 40134926016521) (lf 15436021862) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 118211594469526) (lf 3326269)) (node (lf 14295474329) (lf 4094124085) (lf 53332690051153) (lf 3342703)) (node (lf 1279072873654468620) (lf 1630279) (lf 1957999) (lf 123155772080156)) (node (lf 96218610196615) (lf 15906480325) (lf 17249042656) (lf 116560312827956)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 16040714383) (lf 3457297)) (node (lf 24740957921293) (lf 12550856883) (lf 68725718556701) (lf 3457353)) (node (lf 47832446984211) (lf 1135011022429847708) (lf 57731273252903) (lf 85771570872336)) (node (lf 88521357631641) (lf 8486430125394151096454) (lf 2056419) (lf 11275624488))) (node (node (node (lf 1613957) (lf 116561655005256) (lf 1613957) (lf 1613957)) (lf 7315267629) (lf 123709085556937) (lf 3227941)) (node (lf 927837190414786694) (lf 1396149973036613654) (lf 9298167940976811278492) (lf 3178845)) (node (lf 118208171532423) (lf 860289795624386718) (lf 7047274569) (lf 86871619387416)) (node (lf 1466531) (lf 8560226109437932765320) (lf 16980598971) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 14832804051) (lf 3522863)) (node (lf 1269907) (lf 101717040758936) (lf 15101321423) (lf 3359079)) (node (lf 50029859676187) (lf 46734143692805) (lf 909419) (lf 138548666662936)) (node (lf 1368103) (lf 1679437) (lf 1153060609606910140) (lf 116559507521576))) (node (node (node (lf 79791760605864921497911300) (lf 16912449643) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 6376104027) (lf 3350935)) (node (lf 12147990661) (lf 4094074925) (lf 193520556802128) (lf 3482023)) (node (lf 10805813403) (lf 47833655336967) (lf 16040911055) (lf 10603487262)) (node (lf 127004935774343) (lf 15906480269) (lf 3227907) (lf 12080472116)))) (node (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 5436465225) (lf 3424537)) (node (lf 95118293082253) (lf 169328817643556) (lf 139103053766869) (lf 3195211)) (node (lf 100615582834835) (lf 4228341791) (lf 1612345848116068390) (lf 92368640737296)) (node (lf 123705863954577) (lf 40136939708425) (lf 1859763) (lf 12215148598))) (node (node (node (lf 4764803079) (lf 13422649416) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 1008921229322191048) (lf 3309863)) (node (lf 88520417992845) (lf 105015642742935) (lf 53332690001999) (lf 3342685)) (node (lf 7895918115861830975622) (lf 175926021685296) (lf 57731273269289) (lf 98966247473176)) (node (lf 29139809902597) (lf 647245) (lf 2072701) (lf 1925155))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 4228243471) (lf 1761367) (lf 3522869)) (node (lf 14161240211) (lf 4094124059) (lf 122610245099679) (lf 3178861)) (node (lf 120407194837147) (lf 117111747322053) (lf 2056427) (lf 92369446043676)) (node (lf 56628540153895) (lf 6241755205) (lf 16846151871) (lf 11275165736))) (node (node (lf 92919001325703) (lf 3288703017) (lf 14698569883) (lf 3473729)) (node (lf 810733705035399300) (lf 8389107741) (lf 1153045214564843680) (lf 3375481)) (node (lf 14832345229) (lf 98530627489893313900199942) (lf 1076488969238724782) (lf 100066161770526)) (node (lf 6715398561535624495238) (lf 6376005711) (lf 3350935) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x118a43ec3230679 0x12fc231487f86ea 0x14d4405488186f6 0x176c25887729107) (w 0x1b32442c2ed05f2 0xb0a443c61f0e06 0x1abc23448898522 0x524445c61b0c0e)) (q (w 0x223e271846a911b 0x1982448c7130d5d 0x225630d88938e26 0x22660a288978566) (w 0x51244dc7110e1d 0x16642f1489d822a 0x5dc06b8162913f 0x228e448861a9143))) (q (q (w 0x46415948a588ca 0x22a62d985d4914f 0x62455c12708d9 0x119a456c11d0246) (w 0xe0c23848af8232 0xa5c0b348b189a2 0x6740a848b38532 0x18ae388862a916b)) (q (w 0x1c4433d48b78d96 0x22ee386869e9173 0x1b2245ec5b30bb1 0xb443f148bf8e26) (w 0x16cc18685d89183 0xe2c02e48c38bda 0x231e19982c6918b 0x1aaa464c3330585)))) (q (q (q (w 0xd8c1dc46ab8e22 0x23362a7850a9197 0x118c467c8bf0d5d 0x234e0fa852c91a3) (w 0xe2429648d58712 0x236636986d091af 0x237627a88db8d02 0x11b246fc38908dd)) (q (w 0xd7c22e44d589aa 0x230646087fa91c3 0x11c2471c5b30bad 0x17b445e48e58716) (w 0x23a62db82ea91cf 0xac4475c8930cf1 0x3d43b548ed8682 0x15842ed48ef8ec2))) (q (q (w 0x3d43e648f18906 0x1fb247ac7d711e7 0x201247bc83701ea 0x214247cc7e701ea) (w 0x18b247dc7fb01ea 0x1b2427a462d8c02 0x194c36386a491fb 0x6247fc2210786)) (q (w 0x17fc32a49018716 0x7cc16346558442 0x241618785d89207 0x22aa483c31b0681) (w 0x3bc3f748ab89ce 0x1f9a477c8ef01da 0x1f3a484c7cd059e 0x242648482d1059a))))) (q (q (q (q (w 0x242e1dc83e70775 0x196a120c241045d 0x20c400c490d8e22 0x7b416348318f8e) (w 0xcae195822e921f 0x862480c34d1201 0x1c02488c1b3036a 0x244e33e87018e06)) (q (w 0x1b5a48ac4db0325 0x168416246d78e26 0x24662da8480922f 0xa7c32e862d02d9) (w 0x194e32982209237 0x241248ec4a711cd 0x1e0c00c491f8956 0x4ac09087798ef2))) (q (q (w 0x22b43c44783824e 0x1e0e3c187b3103e 0x6d40db82c50f3d 0x24861428342915b) (w 0x1172157c8eb055d 0x1584286492386ce 0x1c3e45c870e924b 0x22e632187030cf9)) (q (w 0x1b9a493c3630a1d 0xd0a494c3c31176 0x1c0c358492b85fe 0x181c35784628d63) (w 0x24be3818694925b 0x13d4498c3ad0d9a 0x24d62d985e29267 0x1432786fd0bed)))) (q (q (q (w 0x143c126856c926f 0x93410e49398a16 0x8ba49dc56d048e 0x1c0c321493d861a) (w 0x24f6183893c8c87 0x64c0ca81991165 0x22fc330493f8586 0x181c33082b4917f)) (q (w 0x1abc30388fc8cc3 0x57c25184809283 0x25162b3850a9287 0x168a4a3c5670a19) (w 0x8ba14dc29b0b6e 0x17f2184c3090622 0x16e42d145fd8bfe 0x252614b85a28bff))) (q (q (w 0x1aca2dec44b0b7a 0xa5c117494b8da6 0x253e2da85a2929b 0x13c24a8c8db0679) (w 0x10a427b48d191a2 0x1804359846692a7 0xd02300c2b70cce 0x16ec11746b3850a)) (q (w 0x1c940cc876492ab 0x1a66369869892af 0x52c312c6050c49 0x256e081814892b3) (w 0x13da4aec42f09e9 0x17dc002495f8836 0x5740c745f78bf2 0x258608181448bf3)))))) (q (q (q (q (q (w 0x6d40fd894d0585 0x258e14882a8929b 0x19a2324c6050c91 0x7c411746698c0a) (w 0x10a42a283ac92cb 0x197e302865e92cf 0x258a49bc9370441 0x10a41d3496983a2)) (q (w 0x193e327822092d7 0xeaa4b6c31b0bd5 0x1a841e1496f80e2 0xc2c182822e8d43) (w 0xc2e37b86f4860b 0x13dc2ca86f58d9e 0x25ce0af848092e3 0x8ba4bac5b909c2))) (q (q (w 0x1c4430e4977851a 0x181437d465b8cb6 0x1a5a302c6830b2a 0x25e631086978dee) (w 0x19f41a0497b8296 0x1c44bd896692fb 0x25fe44384f692f7 0x15a428649818296)) (q (w 0x2616355861c9307 0x17c62f985f10009 0x1884322c6f70c89 0x22744518466930f) (w 0x123c27848a3822a 0x25562af89549313 0x187a4c5c4e10bd5 0x263633e861f8e06)))) (q (q (q (w 0x26461a0898f828a 0xd6a4c9c323056d 0xf0c34e85f30d0e 0x26562d985e48be7) (w 0x52a4cbc10f0efd 0x186c0a2499980ce 0x2676222846c9337 0x143a4cfc41b0779)) (q (w 0x1abc23349a186d6 0x268e4c681488d5f 0xc5a4d2c10308cd 0x266a173c24f05ce) (w 0x17aa18bc6af0c0e 0x40c15a46078666 0x250423446af88da 0x25e64bc81489283))) (q (q (w 0x269e22482990b45 0x25024acc9590da9 0xfb421f49a98852 0x23b24d5c0cd018a) (w 0x22ec36048ed8646 0x2da360c4c90786 0xa2419f40b784da 0x1b4c340834284db)) (q (w 0xc62368c4f70da2 0xd0218ac315044a 0xfbc28642af855e 0x15842c643198a1e) (w 0x26b64c783429177 0x151410689870295 0x1c410649af80e2 0x4fa4d9c5451363))))) (q (q (q (q (w 0xeb209fc0150022 0x2bc06649b5885a 0x5540ab88fe936f 0x55e281852c82ab) (w 0x11aa4dcc579045d 0x132c23549bb89a2 0x113423749bd8896 0x20c24e0c133137f)) (q (w 0x136c2f349c38266 0x1a263868688938b 0x271e02c805b0589 0x1bca4e4c5030a55) (w 0x1b6c2c686f38e06 0x15bc29046db8a3a 0x12a421b85008e07 0x273615385109397))) (q (q (w 0x165434ac6f30d29 0x75c1b7852c8de7 0x119444886fe939f 0x5760ae82ea93a3) (w 0x16944e9c5a710a5 0xafc02b81fe93ab 0x99c12049d784d6 0x2766027852c8483)) (q (w 0x124edc59f0551 0x25c0aa45fd8bfa 0x11c204bc17102ea 0x1bc1d7415589a6) (w 0x277e0fe82c493bb 0x3324f0c0af0325 0xcc419549e38156 0x179413782c08657)))) (q (q (q (w 0xb124f2c5b30662 0x279e148888904d6 0x1a0a4f4c56f0bd5 0xcac44446838d0a) (w 0xa444f2893c9113 0x3c003810093cb 0x1c56216871493d7 0xd02319c6850c65)) (q (w 0x49446449ed9226 0x165c28849ef8522 0x8bc19685e693e3 0x14c05b49f392aa) (w 0x2de0da89d680a7 0xe62100c1b50401 0x156c2bf4399869a 0xe5e1a683968aff))) (q (q (w 0x11421cac34d0729 0xd2c1b64451869e 0x7fe0da81fe86db 0x80a102c1b50409) (w 0x15642b64203836a 0x7560d981d48adb 0x27ba173c5cb05cd 0x6cc12045cb859a)) (q (w 0x15962aa85648483 0x7aa0f3c1b103cd 0x6c40f441eb8362 0xd661a3835883d3) (w 0xd6a1aec34706b9 0xd241bf435b868e 0xe061a4838086ff 0x70a2bac5570ae9))))))) (q (q (q (q (q (q (w 0x6bc0e241c3835e 0x264e08c8992838b 0x1249dc5591275 0x17d400245fb8bf6) (w 0x9e3018026800b 0x882069c61901a5 0x193411045f58c96 0x88632882208c07)) (q (w 0xf0a131c65704c5 0x1a7c1e146198d3a 0x193635183c28c97 0xf0a328c6a50785) (w 0x1c4c31843c38d4e 0x34e38880d28c63 0x188a30bc6f70c2d 0x1a1431746238da6))) (q (q (w 0x9e34280268c5f 0x1b92131c68504c5 0x1c2c2fa46578e16 0x186638586188beb) (w 0x180a002c70d0009 0x1c3432546038e1a 0x183637e860c8c97 0x18f231bc6fd0c6d)) (q (w 0x1bf4345463d8dfa 0x1a2e37586e88d0b 0x1932110c6eb0441 0x1b1c309464d8dd6) (w 0x189e36386268c27 0x1a4a346c6c70d19 0x1b1c35e46938d8e 0x17ee36385fa8d3b)))) (q (q (q (w 0x19d2328c6c70ca1 0x19dc30a46758cee 0x18a633b86288c2b 0x19ba320c6770c81) (w 0x20b400c466f8cee 0xf2e1e580188cef 0x621a7c34f0031 0x1e8c00c434b8696)) (q (w 0x1a8e41580188d3f 0x621a2c3450031 0xd4400c434d869a 0xf1e1e3801886a3) (w 0x621e8c3d10031 0x205c00c46a58fa6 0x1af640d80188d4f 0x62363c8350031))) (q (q (w 0x200400c46d3903e 0x1ba641380188dcb 0x62375c7450031 0x1fac00c46f79046) (w 0x1c2e39380188dfb 0xf5200cc7670031 0x1e9c1ea4017802e 0x3600683d48e1b)) (q (w 0x1c32009c01307a9 0x1f0c33b43d58f86 0x1a7e0d6869e8cef 0xd12351c7c10d45) (w 0x6e41a843458f4a 0x1a963cb86a486a3 0x1af2353c7ab0d4d 0x1f2c36346bd8f5e))))) (q (q (q (q (w 0x1b4e3d986d28d8f 0x1ba2372c79f0dc9 0x1cec37546e98f76 0x1bde3db86f68dd7) (w 0x1c2a37ec79b0df9 0x1d7400c470b8e3a 0x1c364a682c68033 0x3400980171061)) (q (w 0x47c418471190ea 0xc8c45347138252 0x133426b80128e3b 0x1d1619582c28e4f) (w 0xcda3aec9130679 0x16cc49a85e704e2 0x131c26286508ecf 0x245c0f9834e8f47))) (q (q (w 0x1ece0fa852a8f4f 0xd0a3e9c4e70f21 0xd415447eb85da 0x205e4c284549003) (w 0x24da40dc48f0296 0x179a40fc1db03c2 0x41c2fb48238b66 0x108421383c2904f)) (q (w 0x13dc47885949057 0x20d625e84f0905b 0x832453c29302b9 0x1632478c149055a) (w 0x82249bc5550aae 0x250a0d7c1b1035e 0x250e2da84df0896 0x23c6324862511e1)))) (q (q (q (w 0x253632886e10ac9 0x20d24c2c1070565 0x4140a24835890a 0x27be26e871093af) (w 0x17624fac05f041d 0x88433649f78b6e 0x77c28f466d8606 0x3ac07e834493f3)) (q (w 0x27f61c383b493f7 0x23824ffc383111d 0x137c38848e1895a 0x1a0c1a14a0189ca) (w 0x28162d887091407 0x33a503c1dd0569 0x278a067c09d010e 0x109c27b49e380fa))) (q (q (w 0x18408581489413 0x15542ab858a9417 0x209e0888826941b 0x1abe22281b10d5d) (w 0x13da472c13711c9 0x278c4184a0f8b0e 0x4dc4184a11819e 0x4ec4e141318262)) (q (w 0x284e1c4846a9387 0x24f250ac3331045 0x285e0da855b04de 0x147250cc0470a3d) (w 0x52a12cc25904aa 0x101428d4a1b80ca 0x11450c4a1d8806 0x16c43128708808b)))))) (q (q (q (q (q (w 0x287e1c485289433 0xd2a510c0710759 0x1c40a540398072 0x289622288de9447) (w 0x83a513c0fd0d8d 0x1c1a514c14b130e 0x6cc01c4a2b8d32 0x244e48985b08073)) (q (w 0xd02516c2ed1409 0x12c43994a2f864a 0x5c1a647338e2e 0x28ce44381489463) (w 0x28d613c827f0ca5 0x5c00680130da5 0x6645084a3790b6 0x19ce33983269423))) (q (q (w 0x22e61a088b90419 0x28e61c5813b08dd 0x13da51dc44508e5 0x256427a49319262) (w 0x187c33e833c947b 0x26364c6814a947f 0x128e25984a30e21 0xeba520c5b70bb5)) (q (w 0xaca521c6210d2e 0x19141074a459126 0x284e2228a12948f 0x282c4eb8a1b0bed) (w 0x292618787709417 0xada525c0130071 0x11dc26442b7912a 0x225627387868993)))) (q (q (q (w 0x13c2526c4e70f09 0x261c0a44a4f91b6 0x23c41a04987841a 0xa1427a86d50d06) (w 0x294624a84f091e3 0x294e0db81b30551 0x40c52ac36f08e5 0x29661c9846e94af)) (q (w 0x28c61c1838b1461 0x19e252dc82b09ed 0x3ac1a64a45948a 0x297e36a84f694bb) (w 0x22e24bec61f12f9 0x9c42bf48b983be 0x298e411893514c3 0xaba532c04b0769))) (q (q (w 0x11341a74a678646 0x29ae05580c494d3 0xd02536c0630291 0x1f4c2f5425984b2) (w 0xaca3e9c31b0646 0x29c60868a6f8646 0x13d2539c36f08d5 0x1241bf4a1d943a)) (q (w 0xc840f182b086ff 0x29de0f282b494eb 0x287420083fd0a35 0x287619882c08803) (w 0x11aa53cc4c309e9 0x3742284a7b89ba 0x29f646c870681bb 0x28a53fc42b09e9))))) (q (q (q (q (w 0xa606580cd0052 0x13fa065c103058d 0x2a0e26c8a818862 0xbc1fa817f0145) (w 0x28e06380cd048a 0x27620bfc24d11c5 0x233c2324245809a 0x29f427a49d989e2)) (q (w 0x9bc2938202950b 0x224443f452780b6 0x2a262178594950f 0x25c2545c081069d) (w 0xe5a546c289085e 0x48c0a84a8f881e 0x146a548c0790336 0x13da1b9c57106e6))) (q (q (w 0x2a562c98a938dea 0xd6a54bc41b076d 0x176a1adc5f10d0e 0x16a43e64a998ad2) (w 0x2a6e26084f48f9b 0x163254ec44508dd 0x18dc3504a9f84ee 0x2a8e222845c9543)) (q (w 0x1172552c15302e1 0x22442334aa786c6 0x2aae13485e89553 0x4c2188a651161) (w 0xe2c24d845b094a 0x29960d882b09163 0x1172556c11508cd 0x205c0a24aaf806e)))) (q (q (q (w 0x2272558c48f102f 0xd244514ab38c4a 0x2ade3128144956b 0x2ab255cc3230681) (w 0x9cc0c94abb8692 0x13044ec4abd8bd2 0x25aa560c119157f 0x2b0e1a383490a82)) (q (w 0x1fa2562c5a71031 0x2a9c40a4ac78b52 0x16c42d385411032 0x2b2e2d985ea9593) (w 0x2b362bb83850a51 0x22aa2c4c5890b61 0x28ac1d548ab888a 0x5c0068344959f))) (q (q (w 0x2b461b283b4868b 0x169c41984a71031 0x151c1d54ad38b4a 0x75256ac3470692) (w 0x28ac2d84ad7849a 0x1c42a38ad51457 0x2b6626d85e895ab 0x2ab256dc4b10bb5)) (q (w 0x70a56ec6ff1122 0x1bfc5644adf8c6e 0xd245568ad31122 0x2b2426a881c9593) (w 0x2b26281892689ab 0xd8c2894ad3839a 0x11b4207846e95c3 0x2b961c7888e95c7)))))))) (q (q (q (q (q (q (q (w 0xd02573ca450679 0x19e443e42838506 0x11ac02c846c95d3 0x4dc1c8847095d7) (w 0x2bbe2228aea95db 0x143a578c13708e5 0x29842f34af386da 0xd8c2854a618bc6)) (q (w 0x1ad4334871c95eb 0x2be638385b095ef 0x28ae56185411455 0x20ba561c44511c1) (w 0xe442394afb8b4e 0x16a407a87e88723 0x20bc57d881915fb 0x14cc1c588ca95f7))) (q (q (w 0x1c0455d85b1103a 0x232e36486cd1122 0xee255dcaa31039 0x4c1a24aff871a) (w 0x3d440c43459052 0x140c2874b018b4e 0x1114458845c9607 0x22c4451881c9163)) (q (w 0xd8c414834913f6 0x2c043a185a71032 0x132c48c48b18ffe 0x43426a87809233) (w 0x207422281450206 0x1bfc3128891155a 0x3d43a185b10e12 0x2b1440a85410692)))) (q (q (q (w 0x120226ac7ff1162 0x17a2458c4cd0b72 0x2b1a580c4090816 0x16642ea44d589aa) (w 0xf9e1f383eb08ba 0x2b1e144842d0b25 0x19f2582c24f0ad9 0x13544174b07925e)) (q (w 0x2c26142859289ab 0x237a585c30b0b21 0x40c15948df889a 0x2c3e2d2882e961b) (w 0xed2588c5330b61 0x120c1b188cb12be 0x16a43f489fb070e 0x20cc256849f068a))) (q (q (w 0x20542d38819161e 0x135441087ff1456 0x150c57c4345905e 0x20c0a587d10c46) (w 0x20544fd834500be 0x20642d487e91456 0x1354410882f0b4e 0xd1455a8aba868b)) (q (w 0x20542d3881906c6 0x135441087ff1456 0x2bf44174345905e 0xed21a2c3450e86) (w 0x11c404084d58812 0x130427847ff8256 0x20bc1a28ac49197 0x27ee1b18aa2868b))))) (q (q (q (q (w 0x142a515c44b08d9 0x2ad62ce850f15ae 0x54255dc2f90679 0xa145014ac58102) (w 0x2b5e48382c89407 0x22a257cc4a708b9 0x2c3e2538afd8bda 0x118a589c1f50589)) (q (w 0x269258ac3490982 0x134c2f14b179122 0x92e12581d48bc7 0x1d0a58cc3330591) (w 0x1af256acafb15aa 0x213c009800d002e 0x229e19688a69637 0x2c7607180f10d79))) (q (q (w 0x11c4236839314d1 0x73414982a894d3 0x147c12e81e6963f 0x140c4694b218a36) (w 0xdce29b83729647 0x290611783091481 0x2462592c5410b61 0x59a48cc49d0896)) (q (w 0x17b44e242e985d2 0x4a593c599138b 0x176a594c431086e 0x27362ce8599139a) (w 0x8ba595c1150565 0x17642ea824f05c6 0x29ee2258a7a965b 0x14420c6c2e90319)))) (q (q (q (w 0x152c59142e98ad6 0x46c50381c28ad7 0x194c32785fb0c6e 0x9cc20b857e940f) (w 0xff61fe838084e7 0x3220d7c285035d 0x28fc0a24b238836 0x2cbe2148930947f)) (q (w 0x1f12598c12d08dd 0x1ec38d4b338b4a 0x7bc13b82890426 0xbb449e869f140a) (w 0x3f40e682a901d6 0x1f1414887bf035a 0xb2c59987c90a66 0x2cde2d387ac966b))) (q (q (w 0x1f1259ac7c5166a 0x19240d74b398b4e 0x14cc59dc5b10e12 0x2cd63e28b350f2a) (w 0x2cda59ec0f5166d 0x1eb259fc7c501d6 0x2cfc34f80fd1672 0xb2c14882c503e6)) (q (w 0x72c01582189673 0x8640e3832a8397 0xafc0e5869f0096 0xb2c59a87bf035a) (w 0x3f459b4b3581aa 0x2cd416080570d3e 0x1f141488b3901aa 0x99c10a4b358596)))))) (q (q (q (q (q (w 0x27260fd89c89673 0x1e5259fca190289 0x2cec3e28b350a86 0x2cd63e28b350f2a) (w 0x52a59dc51d0f71 0x150c0d74b4180d6 0xc6c2698822835f 0x2cf43e24b4394ca)) (q (w 0x7344938b36967b 0x1ec259bc7b90a06 0x6c45a182b5022a 0x1e5456987b89687) (w 0x169c3d685430a6a 0x15043d44ad38a66 0x224c37f85b115a6 0x2cf439c85ed1686))) (q (q (w 0x2b4e3e28b350f3a 0xb5a59ec1d11305 0x150c2d84b43840e 0x2d1e20d84f4968b) (w 0x14d43d48b370f29 0x176a3d4c5410a86 0x120c2b08b3785da 0x10bc27b8595140a)) (q (w 0x16c43e24b498512 0x287a5a5c8930dfe 0x16c1094a1f8a06 0x1ec402f84e708e6) (w 0x168408a814b0d3e 0xaa439c80fd01d6 0x1e543bb81cd0336 0x6bc38d83230206)))) (q (q (q (w 0xc2c5a48a65056a 0x19a4312864911b2 0x1c2438387050b66 0x6c42d385b10f5a) (w 0x2b4c3da8b350f3a 0xa2c4bb4b4d8f8a 0x2d243ca871b163e 0x192446c830b035e)) (q (w 0x16c438487070e0a 0x1efc0d685b30f8a 0x25de5a68ad30f6a 0x2ac3d884e70325) (w 0x3ac39c869f022a 0x1c6c3bb80f501fa 0x2d2418d83230206 0x23641858a65056a))) (q (q (w 0x1c2438387050cd2 0x1f142d385b10f5a 0x1e740d889770b66 0x1a7e56987b5166a) (w 0x6c42b785791675 0x11dc24986c092ef 0x160c27a84f708c2 0x1ee428e851f0802)) (q (w 0x2bc4bb827503e2 0xcf415a87770636 0x23643ca871b10fa 0xa2434186690dae) (w 0x1bfc3838277050a 0x1f142d88a050e12 0x1d6c3de87a10362 0x1a7c176893d061e))))) (q (q (q (q (w 0x2cd43ce87bf035a 0x1aba0d6cad30f6a 0x1ce408a87b109ce 0x19240d7879505a2) (w 0x16c43bb87ad0e12 0xad43e283230b4e 0x6c40d68b4b14ca 0x1f120d6cb350f3a)) (q (w 0x6b60d685330f52 0x6be2b784b90bd1 0x11ca0d8c3ef06d9 0x1f2213ac5eb0b32) (w 0xe520d6c1ad1666 0x234c34fc52b0822 0x1c6e1b789a48d5f 0xe0239cc2970581))) (q (q (w 0x122c50446918d22 0x1dde14589b68eb7 0x12623cac4090a01 0xa5c0ae479d87b6) (w 0x1e862d487c482bb 0x237a3d4c50311a9 0x1e843cc47ad8242 0x2bec3a141ad835a)) (q (w 0x1e6607a8b1c8e87 0x1ea21f3c3e907cd 0x15544a647a18a96 0x1f8c04987308f53) (w 0x1f8c04188308f63 0x1ee606a89be8f6b 0x1ef6242848b0785 0x82a3dfc0171495)))) (q (q (q (w 0xd6a3e2c1e100c2 0x17b449a435b835a 0xdd408484668f93 0x2296452814491a7) (w 0x51a46ac2dd0561 0x16cc2d148df822a 0x25de0848464929b 0x29724d2c37508cd)) (q (w 0x65c0b349b781fa 0xad20b3c193032a 0x9742ba49bf822e 0x18d631a81c49413) (w 0x26e2525c5790bd5 0x13ea4dcc5310ab6 0x9742c947958f2a 0x8dc3d4425584aa))) (q (q (w 0x11c252ec58b0b26 0x11c202bc05700b6 0x1192532c04b009e 0x2852262c10f098a) (w 0x15a42ea4ad38bda 0x2c76087814895f7 0x2cce27a83db09e1 0x207a04bc1ad012d)) (q (w 0x6b42f8481f835a 0x160d680048be3 0x17da2fec1ad0bf9 0x6b42fd45f7835a) (w 0x194e0d686528bf7 0x193a32ac1ad0ca9 0x6b42fa464f835a 0x180e0d686028beb))))))) (q (q (q (q (q (q (w 0x23fa110c1ad0441 0x6b451a48ff835a 0x19b60d6866c946b 0x209a505c1ad1415) (w 0x6b45034827835a 0x17ec31f81e8835b 0x193632686ba940f 0x1040c346bb8f3a)) (q (w 0x2b2442b4041830a 0x152450f41859072 0x7d42a5852a8f3b 0x17c43044a1f8a06) (w 0x10a42c94ac980ee 0x2cee08a88a4966b 0x5c00680130ded 0x17f41e14b4b90ca))) (q (q (w 0xd0c18e8a34969b 0xfa41da4a35867a 0xd7c557802b169f 0x1c5638a874696a3) (w 0x14bc4b2c1b512c9 0x2d5616689e696a7 0x4ac02b8a651189 0x2d5e096899c918b)) (q (w 0x22925acc39708e1 0x8a41894b5b821e 0xb2c4b14b5d8446 0x12fc25d86a096bf) (w 0x2d8e19585ea96c3 0xc8c15988eb10f9 0x2d961aa8b4c91d7 0x2d9e2ac855f0bad)))) (q (q (q (w 0x2bc25b4c1d70a61 0x4643004b6b8726 0x2db606a81508c03 0x2dbe08f81290ced) (w 0x2bd62ae855915e9 0x22a25b8c5a7109d 0x77c10648a9894e 0x2a5e1b78a9696e7)) (q (w 0xe9a57ac54f15e9 0x11142d14b7586ea 0x2dde148855d0abe 0x11925bcc5a710e9) (w 0x3c433b4b7b822e 0x169443c467781c6 0x17ac199878e96fb 0x156c2af84b90982))) (q (q (w 0x2e062d487f896ff 0x21d24f6c9ed0b61 0x27b443a4b838b62 0x15640e6850c93db) (w 0x156c3d94b858aba 0x2e143fc47b38aba 0x157c4b64b858b52 0x111457c496d8ab6)) (q (w 0x129c2228aae970f 0xb3c09282c69713 0x1e3c27385ea9717 0x156c2af831b0646) (w 0x156c2af85e2971b 0x2e3e5c288748bc7 0x2e4617782f70ca9 0x2e4e1be811b08cd))))) (q (q (q (q (w 0x8ac1138b8f051d 0x2e562a7828e971f 0x2e3c299827713d9 0x1b343808b8293db) (w 0x2e5e299842909ea 0x89e11582271729 0x21045cb84b90bd5 0xc6c2ad855f044e)) (q (w 0x17aa113cb8f13da 0x2df443a49ed89b6 0x89e11388650bda 0x2df413b87eb16cd) (w 0x14cc2d887090d06 0x89e43a8227171e 0x8225b3c071041d 0xc6c065481f903e))) (q (q (w 0x2e3e32a86ee8197 0x26925cac57311fd 0x17ec31f4b979122 0x293c1a14b999642) (w 0x120c3f585da949f 0x3b43b84b9b89e2 0x26364c683428ee3 0xe5a4acc95912a5)) (q (w 0x169443a4b9d80aa 0x17f4347835c973f 0xebc1ef84f69743 0x22a45b84ba38846) (w 0x176c2538b709153 0xbb443a85590abe 0x1c2434188650686 0xa1443a85430b62)))) (q (q (q (w 0x2dc643a8b7d0fc2 0x2e960a580650bf5 0x16525d3c071075d 0x17b44544ba9850a) (w 0x27b2454c8750ab2 0x43c407878f0666 0x156c2af8465022a 0x2cde2418b3693db)) (q (w 0x1a0c2ac855f1735 0x16c438388d90e12 0x21d45b887e10a86 0x157c2f785e49737) (w 0xc6c5b884ed0ab6 0x121c4154b719736 0x17f2243c4f109ea 0xd025cdc1090226))) (q (q (w 0x16c4384868316e2 0x2dc643a87e10a86 0x2dc44b6c4b912d9 0x16c438486830682) (w 0xa1443a87e10a86 0x16a443a4b718fc2 0x21b25d6c7f91757 0x1ece29985350f66)) (q (w 0x21d2436c3dd0ac9 0x2e123d9cb710f66 0xdbc2314b119622 0x1bfc44889ec975f) (w 0x21d43a98b711622 0x216c2f685e293db 0x2e7c43c886513da 0x27b65c6885a8bc7)))))) (q (q (q (q (q (w 0x162a588c2810675 0x213a11bc593046e 0x21045b88b7915ea 0x1c1c46c84f50852) (w 0x1ecc43a85e30b62 0x21d44e885b08f67 0x2e12420c753022a 0x21d44e8cb710a66)) (q (w 0x1836306864e95eb 0x203c57a884113d9 0x2cdc19e47b38f66 0x178c2ac855f09e2) (w 0x1c2434187b310f2 0x21d42d8870711b2 0x178e43a85a515ea 0x1ece43288a910f1))) (q (q (w 0x176a420c48b09ed 0x13dc24184931492 0x21e62ac855f084e 0x178c5bf889d101d) (w 0x21d42d887090c4a 0x26723a9c7b30ea6 0x178c25c8b8d161a 0x1d4c42d8b77101e)) (q (w 0x21d42d887090cd2 0x27445d68b79109e 0xc6c19e45e390ea 0x21d42d285e28ea7) (w 0x21944548b7c8bc7 0x244c19d47b390ea 0x13ac2e58b8090cb 0x156c2af831b0bd6)))) (q (q (q (w 0x21d42f183d3079e 0xf3e3d984ed08be 0x16c438486830d65 0xf3e1e787e110ea) (w 0x2dbc2d180e30f4d 0x15743e1855f01e2 0xf3c14885e3059e 0x13c21e7c8751702)) (q (w 0xbb42ed848312da 0x23642ac855f140a 0x1ecc43a85b10e0e 0x1a0c1428341050a) (w 0xf4e43a85b10e12 0x23fc2ed84891491 0x13d427884210906 0x20a42ac85530abe))) (q (q (w 0x23fa275c7b310f2 0xc7427584bf0976 0x281419e82570502 0x1c2434188290aa6) (w 0x16c438388d910f2 0x1ecc43a83cf101e 0x334055867689d7 0x176c24184f70836)) (q (w 0x66c04784eb05da 0xf4c5a487e10e5e 0x178c11385590abe 0xc2c38388d90ff2) (w 0x19a438e878f0e0a 0xf3c40785b10e12 0x21d45be87b310ea 0xf3e21087bc844f))))) (q (q (q (q (w 0x89a1e9c11b0bed 0x1472113c8750b52 0x16c2275c25b04c2 0x26243b845538eba) (w 0x1ecc2f180f5109e 0x2e0c3fc870711b2 0x8fc2ca45599756 0x156c2af85ea8abb)) (q (w 0x213a2adc5590972 0x89c42d8b79133a 0x156a2acc5590972 0x4b4116822b066e) (w 0x89c42d8559024e 0x164a113caf50bc6 0x2b4a115c40507fe 0x17b4411422d89b6))) (q (q (w 0x156611c865287ff 0x2c622adc06b041d 0x157e40987930522 0xd6e010839f06b5) (w 0x1fca1cfc2890b29 0x1f9c3be87fd045a 0x200c11687848bc7 0x200c2e587848cef)) (q (w 0x1d7616682c48e5f 0x14b23b8c285126d 0xa443ae478f83fa 0x6f417b829e8ebb) (w 0x1ece2b485108f4f 0x163a3e1c0ab00b9 0x97613d820d04ba 0x163e18f83250c9d)))) (q (q (q (w 0xdd41e1864103d5 0x97c05441eb86e2 0x97e2be87c88153 0x92a3f0c3e10b29) (w 0xf0a018c5110062 0xb02125c82b0fc2 0xa7a3f0c1b7036a 0x119a3fcc1bd0602)) (q (w 0x1a3431c480f822e 0x213e176882c9053 0x82a42dc5790f91 0x26fc2fe80250042) (w 0x21d62b481d48417 0x1c32117c227045d 0x89c184470d844e 0xc1611383048613))) (q (q (w 0x90243cc2271271 0x89c1954241844e 0x22a6113893c8657 0x2792489c22713e5) (w 0x89c4444939844e 0x1d1611387449113 0x4a006c2270019 0x89c00b4013844e)) (q (w 0x1c9e1138726802f 0x2cb249ec2271461 0x89c594496d844e 0x26fe1138a409313) (w 0x2d8a3dfc2270f7d 0x89c5a949d1844e 0x89e113896493cb 0x16524b2c23b0389))))))))) (q (q (q (q (q (q (q (q (w 0x27b62c5857504f6 0x194a4f9c00d0df9 0x4c3744a318642 0xed2520c00d002e) (w 0xdbc2334a498126 0x2bd60eb851c95a7 0x27ce00b801313e5 0x2ca600680170d49)) (q (w 0x1d9a596c335045d 0x6340c94b378526 0x2c820c6c123016a 0x152c5814b21808a) (w 0xbbc17b86529607 0x2d8e0f7821896a7 0x2af25b7c2730325 0x15a42eb4abd866a))) (q (q (w 0x2af4454891316e3 0x2dde2f685b3033a 0x244a525c3351495 0x66c38b4abd957a) (w 0x68438c4197832e 0x2c0a0cbc1970eb2 0x2bc06241a1839a 0x17b418488bc8e33)) (q (w 0x240e0948902917b 0x59a581c10f0289 0x2de6139857f079a 0x1f943e7822d0ef5) (w 0x2d7e0e68b5e96fb 0xca61978329045d 0x3400b80130031 0x292c2cb89b896ff)))) (q (q (q (w 0xac25c0c22f044e 0x2e0e2ba8a090642 0x164a594c0131651 0xa4458945938ae6) (w 0x2e1612d81e89627 0x258a5c6c2eb045d 0xd5c5b24b9f9152 0x22a4133821296cb)) (q (w 0x7dc2a582189757 0x2ec648788a8975b 0x2ece19485f9045d 0x21aa5dac3db074d) (w 0x155c0eb81f50a3a 0x4d40978830976f 0x1a7e34f852c9773 0x17ac22883cd0afd))) (q (q (w 0x13043c84bbb8b46 0xa9e1538baa977b 0x6425d5c1c70655 0x354163419184e6) (w 0x85410c82670f6a 0x734103854f0396 0x7b450e41cb83da 0x21ec5af8a1d9152)) (q (w 0x169c2d582910f8e 0x2d7c0e588a8977f 0x72e3e3887b1086 0x1fea5e0c1c91305) (w 0x1fea5dfc5a7177e 0x2efe2d38bbf0596 0x47608e81231061 0x48e21a843b0e21))))) (q (q (q (q (w 0x10ee1178955114d 0x1c42453cac10f21 0xa243984bc389c2 0x84c1538aaa978b) (w 0x22a42b381ef0e4e 0x16cc0e688e70baa 0x1fc45a42a78bda 0x22d607180f11062)) (q (w 0x22d2555c983045d 0xc1c3b348b5823a 0x1c9c45a8b370552 0x20c403f82a70952) (w 0x38c0e685ed01e2 0x276c55542a78f8e 0x87413288a9163e 0x2542a787278432))) (q (q (w 0x45c5b24767839a 0x1aac448845508ce 0x12ec25f86cb0d92 0xdd421588d109ee) (w 0x2eb4548886f0e62 0x3c4418803b00fe 0x1f1c3b3884301c6 0x7340768773091e)) (q (w 0xa9c433848f114e 0x20441a280ed0ee6 0x21bc1ba88a2854f 0x1f1c4548a4b114f) (w 0x15a459648b58b66 0x22d458f88e31046 0x1f1c40885ed09b6 0x210c3aa85ab10f6)))) (q (q (q (w 0xbb447548b58b4e 0x8bc26b825e9557 0x127425485690e22 0x2aac58f88e711c6) (w 0x1f1c45a87910bda 0x1d5408a85ab10f6 0x2d8a12fc5a71022 0xdc1a5822f0f6a)) (q (w 0xaa42878983052a 0x1f1c1038b1f13b6 0x17a245ac54f039a 0x85418d84b9142e) (w 0x17b459d89ad04ee 0x153c45a82ed147e 0x7342d5887b04be 0x169c4088755022a))) (q (q (w 0xdd45c0886e84bf 0x1e444c1c4b906de 0xc1c5558b3b1146 0x28fe08a87c7061a) (w 0x21bc2a582451759 0x73441888a306ea 0x233c4d24aab8eaa 0x152c247886f12a6)) (q (w 0xdc07b850f0ee6 0xa5455581cd13b6 0x73451f89db0552 0x233e2d38755022a) (w 0xdbc36a895f0765 0x228c4afc62506a6 0x1dcc0a2848f1562 0x210c2a788b5061e)))))) (q (q (q (q (q (w 0x45412f8867119e 0x21ec40882a70eaa 0x97e5df85a70b56 0xa9e28781b10a19) (w 0x165245ac6830df5 0x244439348cf8502 0xdc0d84727839a 0x22720d8c50f0a1a)) (q (w 0xdec4a0491192fa 0xd0251fc4bf0842 0x169c3fd4aab916a 0x52212fc25f1563) (w 0x25f6036828912fa 0x271258fc4ab11cd 0xc6c19187910b66 0x2cde13e8340938b))) (q (q (w 0x169c3aa81151131 0x21ec43389c516c7 0x22fc4a949c58b4e 0x15f42f548bf8566) (w 0x25d438884e91703 0x260c59d4bad8b42 0x15a421d82291146 0x123c3b9830f0bb6)) (q (w 0x260e2d987c70906 0x205c312839d14bd 0x4544c181451146 0x23fa1cec5a70eaa) (w 0x100c277830b119e 0x5144518b3b0c42 0x1dcc18785db0ac2 0x120c247848b090a)))) (q (q (q (w 0x122e2d981150b4e 0x514451895f102d 0xe74421854f0916 0xc7419183210f22) (w 0x16ac43d89c516c6 0xd144088755022a 0x169c12f88c1177e 0x290c0a4425f840e)) (q (w 0x122e34b83ac873b 0x97e2d3825f0ff5 0x1f2240bcb970c35 0x135c38848c18aee) (w 0x13a45e148cf899a 0x97e2d7825e92bf 0x17aa4c1cb9b0785 0xd324e2c19304e6))) (q (q (w 0x9941024a43938e 0x297e0eb82b4840b 0x2d8e09781350d8d 0x17e25dfc42f09ed) (w 0x17dc2c745f9865a 0xcbe19782c89787 0xb125e3c4cd0e21 0x2bdc4574bc9823e)) (q (w 0x2bde2608b5a915f 0x2c86590863d16c1 0x162a5e5c2890681 0xa041a14bcd8d2a) (w 0x12742548710979f 0x2a0c24e871097a3 0x2f4e42189cb09f6 0x272e43389cb1085))))) (q (q (q (q (w 0x2a0e54184cf0e21 0x28c2544c2891511 0x12ac45e4a31863a 0x1d540ce8bd2917b) (w 0x272c5414bd390ce 0x1d540ce884317a6 0x15a44714a8390ce 0x162c37a84f497a7)) (q (w 0x179420a88228deb 0xc2c59a4bd58b66 0x2d961a38b6497af 0x244a5ecc433076d) (w 0x208c19a88a917a6 0x75612481d49227 0x92628588750a1d 0x21d61b281d30a1d))) (q (q (w 0x14aa5edc5430fa9 0x150c3ee4bdd8af2 0x2f86541879097bf 0x25e0ba8099012d) (w 0x26638884331421 0x5c00680130d4d 0x196e32d829e9423 0x89e117822717b9)) (q (w 0x1fea4a2c3611289 0x5741174bdd8b5e 0x2cb61968b2c82bb 0x26525f1c433018d) (w 0xca438649958afe 0x15a4194815c97cb 0x2e6c1e7415d8bb6 0x51450d84f109ea)))) (q (q (q (w 0x19f4340861f11b2 0x1860308148879f 0x26525f3c0711479 0xb8c189499597aa) (w 0x2fae2148be697d3 0xcba5f6c5611751 0x1c44c6432f83f6 0x2fbe13e8b52931b)) (q (w 0x2e525f8c5791391 0x2dbc3034b958ae2 0xfe25b7c333024a 0xd8425984390142) (w 0x2f1c27d44b38ace 0x237646e8342978f 0x176c39882ed085e 0x257c25185670966))) (q (q (w 0x128e2d984b909d2 0x25ec5f384611359 0x11425f9c429050a 0x2ea206fc0df08fe) (w 0x37c175447f8616 0x240a5fac2971292 0xb2c5894903859e 0x1dc62a187709627)) (q (w 0xd6a5b9c53d16e5 0xc1421d435b8692 0x1d9e16887668877 0x6322f9c3470be5) (w 0xb2c0e5418d801e 0x2e562ab8b948397 0x2dda0f5c37703d5 0x166c5d64b7789b6))))))) (q (q (q (q (q (q (w 0x92e1a3824a975b 0x63201fc03f06b5 0xd240f5418d879a 0xd1e19a8bac83d7) (w 0x92a0aec30902b9 0x216c4b6424b926e 0x1c446f435b9046 0x24de330861a91bf)) (q (w 0x1802489c4db1225 0x158436d46018646 0x25a645489688db7 0x2d3621280691699) (w 0x52a5d6c387076d 0x15f43884bf780da 0x57c2ed815d0ace 0x1f1c0c9819502f6))) (q (q (w 0x2fe62d986070666 0x2f125fdc59b0591 0x128e4af84a30966 0x2fd25e2ca230fc5) (w 0x22a4194822f0b6e 0xa44281832f167a 0x27845d9432f8a92 0x75c56b45b78652)) (q (w 0xe9c5a683aa93c3 0x4545f04b4d8a8a 0x29bc3c84bb38232 0x128c137860694df) (w 0x120c247877302ba 0x8b443385b30f8e 0x13ac2fd85588947 0x192436b8a1b0412)))) (q (q (q (w 0x13c436a86c90c4a 0xcbc43785390946 0xf3c1a0834305ba 0x20bc439845308be) (w 0x2c640eb82850f8e 0x2f742e587550522 0xf3e408822d10ce 0xed45dd85050bb5)) (q (w 0x2fe4007804d096a 0x80c1e283cd0816 0x149c197857f04e6 0x12e4303826f142e) (w 0x1d540848113079e 0x172c199822d1632 0x16cc3e3845308be 0x2f7414881030fc6))) (q (q (w 0x744154432f9022 0xb345aa88891152 0xcbc3c8810f0eaa 0x2f743e388110522) (w 0x17b45d9432f8206 0xcd40b343cf90ce 0x123c076877282cf 0x5860b082ea8947)) (q (w 0x8bc196c32d0526 0x257c3888a4b1152 0x140c5668b3d128a 0x1f1c299853910de) (w 0xfc10644b58b66 0x1aac1a08455055a 0x1b5436586830c92 0x257c1eb88d109e2))))) (q (q (q (q (w 0x12d42518117050a 0x4643c881150eaa 0xcb4388403f97ba 0x2cf44a288a9045e) (w 0x15242818a4b159a 0x6b2196c5b30f8e 0x82418e82fd003e 0xd041a18a75041a)) (q (w 0x1b5434186690c92 0x19b20d6c1df09e2 0x29d4104831d0472 0x19a432483410686) (w 0x77c27886d50d06 0xfc196886f035a 0x21cc2df84a3096a 0xa145ee829d105e))) (q (q (w 0x4643c881170fc6 0xcbc1e781150eaa 0xc6c141403f9086 0x82c12541ad8bd6) (w 0x192435586f108aa 0x1b7436c86d70cd2 0xcb443781df0a3e 0x12fc25d84a3096a)) (q (w 0xf3c01f84b908c2 0x45408d87910eaa 0x2f74417832f0232 0xfe3f182851086) (w 0x19bc193821f0605 0x123c242882b0cea 0x82e16e84f109ea 0x87c2b284b50b19)))) (q (q (q (w 0x15bc33a86df064e 0x12ec30383c30c32 0xb7410584b9097e 0x1a0436a83410eb6) (w 0x188c31289ad0616 0x1d5443381450c42 0x16fc0c085cb045a 0x2f7414e882f10e6)) (q (w 0x82e40882850b66 0x2afa197caf70ea9 0xcbc0768773091e 0xfc105879117ba) (w 0x1d52197c8430fc6 0x74444443cf96b6 0x3c449c87130552 0xa443e383cf059a))) (q (q (w 0x2f4a1e7c5ed17ba 0x179c198832b1152 0x17b41e7c3cf0972 0x82c3c8832f10ce) (w 0x16cc5ee87c71022 0x82e01f87e31086 0x77c197c32d10dd 0x2f7425189d8890b)) (q (w 0x822282cb3b0eaa 0x21bc0ef85598a72 0x8e43b9843b1496 0x1d6c47f823105fa) (w 0xc7419086450daa 0x24444d686210c4a 0x1f1c4178873028a 0x1d6c2f9466f850a)))))) (q (q (q (q (q (w 0x11541068209003e 0x199c355864511b2 0x77c15a86630cca 0x12d4251832d10de) (w 0x12ec3c8866f0eaa 0x141425c84c1097e 0x210c2d98bdd10e6 0x82c01f87e3050a)) (q (w 0x5145418a6e896b 0x119435a86690c4a 0x219c2f6820b007e 0x121415a4505896a) (w 0x2a0c0a2861b1126 0x82c01f87e31086 0x2f7425a88670bda 0x2c0a242c5050972))) (q (q (w 0xc8c2f9c755112e 0x76430186908cc7 0xbc417e81dd03be 0x224419c899308ce) (w 0x1ab435486830cd2 0x53c27f46658646 0x1c441a98431076a 0x120c24e84a908aa)) (q (w 0xce41b782ed11ce 0x224c4a5867908ce 0x198c33282b30cce 0x12143c88323098e) (w 0x247c3b985050972 0x82c25a88670bda 0x21cc3f18285007e 0xfe42185b317ba)))) (q (q (q (w 0x53e45481c712c5 0x1d520e5c5bf0395 0x1f1c08a820b8ece 0x2f740e588111086) (w 0x1f1c59d820a890b 0x2f740e588111086 0x145c49b420b807e 0x1d5443781451146)) (q (w 0x13043c88767065a 0x210c3e3820b0972 0x21cc12f81cb1022 0xcb601f848517ba) (w 0x224c15a8517065d 0x2a0c0a288a30c36 0x97c0e588111086 0x17b401f848510e6))) (q (q (w 0x12e45ee832d10ce 0x1f1c3b3420b8416 0x82c3c883230be6 0xfc0e58811090a) (w 0x222201fcbdd1086 0x1f1c1668b5512d2 0x2f9c230897a8397 0x2f7421481cb0eaa)) (q (w 0x258a105c103007e 0xb34444893902fe 0x17b43c8810f0eaa 0x1f1c1058867045a) (w 0x15d20bfc10317ba 0xc841b8820b971e 0x2cd45d4823f063a 0xd0c1a0887f08c6))))) (q (q (q (q (w 0x1b3c34188910616 0x151427a86d50d92 0xd0a196c429050a 0x1a0c37c86cf109e) (w 0x2d3434d86990d2e 0x118425f84bb16ca 0x20bc4398429065a 0x45c14285450b66)) (q (w 0x2ddc433432f8236 0x4543c88755065e 0x40c0bf88110232 0x5fe01f8bdd0f8e) (w 0xc2c0f587a904b9 0x18841aa82390c8a 0x12fc25d839d1452 0x1c40a2897b135e))) (q (q (w 0xa142a28be717e6 0x3c4389425d8852 0x16fc12e87550396 0xfc5ee882f10e6) (w 0x1e420e5c81102fe 0x219c11685ed079e 0x2f743e388110396 0x1e420e5c7e30b66)) (q (w 0x12e425f84bb0cde 0x9762148be715ee 0x1952196c8730659 0x92c11f831d0642) (w 0xc2c1a1834108aa 0x1b2c36786830d56 0x128c27b89710daa 0x1d5419684bf0976)))) (q (q (q (w 0x2f74439842904ba 0xa1401f85450b66 0x9760e587e302fe 0x1ad4334891314dd) (w 0x1f8c0bf87c708ca 0x97443385ed0396 0x1f1c489432d97ba 0x77c300432f8bda)) (q (w 0x1c44460886f06ea 0xbb4473849d0952 0x1e441918a450672 0x219c19684b9065e) (w 0xa140bf81cb04ba 0x5fe01f8bdd0fc6 0x21bc0e685030361 0x5fc12f85330a6e))) (q (q (w 0x21cc229803f0736 0x1e545e3403f97ba 0x2f4426b8a8082ff 0x17b442189cb02fe) (w 0xcd45c0417f90ce 0x2c45f141cb89d2 0x10d427e425d813e 0x2654171833684bf)) (q (w 0x99c2f4432d96ba 0xce62a187da865f 0x1e5a1aac54117b5 0x150c3ef439d8a86) (w 0xfe2d3803e879f 0xd3221ac59f0585 0xb3c21a4485871a 0x27dc11744a3824a)))))))) (q (q (q (q (q (q (q (w 0xa5c11344b59152 0x16a429a87f4898f 0x7b459c82c08a0b 0x6e42e785d3096a) (w 0xa440e6850f0a26 0x145e5af830d0596 0x22922e9c5351079 0x222c0a245f38212)) (q (w 0xbe458f87728c03 0xd4124466385da 0x1c4201ac363124e 0x2b341178949088e) (w 0x142c12685b317e2 0x15244a28363124e 0xfc42887c70a06 0x95423b81ea849b))) (q (q (w 0x26bc4a98ba317ce 0xa142a2897b0852 0x189434b830b0daa 0x210c038814b0c42) (w 0x7ae4088873049a 0xd628185490069 0x188c34086630685 0xd44218285178a)) (q (w 0xfc42881eb10ce 0x127c2568b2883d7 0x1fec0f587e2849b 0x221c0a241eb8eaa) (w 0x130408784f504ab 0x199650c814a8cc7 0x2dc2337c0710a8e 0x40c38682c30b36)))) (q (q (q (w 0x18941a081450636 0x281438482ed0d06 0x1a462a182850b62 0x1a44354c5a90fcd) (w 0x1ab62d98afa8d23 0x7ac16c86910f99 0x1ad62d487ee8d23 0x22cc0c746d9807e)) (q (w 0x13c408184b90586 0x1c1c31288d9028a 0x148c124418f8e12 0x94400687bf0bd6) (w 0x24fc05f80c10162 0x63c21a82c70356 0x18940a2810309da 0x236427884b90e12))) (q (q (w 0x127c199870d0e0e 0x173436c84ad0962 0xb6424185d10b92 0x1c2431281450206) (w 0x6d416240bf968a 0xbb449040c1836e 0xb0c2cd85690bb6 0x1a4405f8be50666)) (q (w 0x51408180c10d06 0xb645a287090c4a 0x16a43be40bf83d6 0x1f340f58af7017e) (w 0x2fe0f586a903d6 0x2fc060c5a90e7d 0x2fbc1a040bf83d6 0x16a40f5418f867a))))) (q (q (q (q (w 0x2fc2df810f0bc6 0x6ae5a287cc817f 0x1c2431280bf0289 0x2c6a05fc1eb0356) (w 0x249a291c49d0952 0x14422cdc5030a92 0x3022e6c56706ce 0x19ca05fc1eb017e)) (q (w 0x12b438841eb8442 0x131c1644221893e 0x40c08787910652 0xdbc18b87c703ea) (w 0x140c2a5856b1782 0x99c1174317817e 0xc5e18b881084cf 0x1882263c1f50d5d))) (q (q (w 0x12b45bf448b8916 0x73c4d045d1893e 0x4bc37e86738a06 0x2f041134691826a) (w 0x1a4458c859f052e 0x1e6c3f98af70efa 0x7d401f85a90fde 0x1daa348c0bf062e)) (q (w 0x15aa357c4a70956 0x2c0c30d889115a6 0x16a4116877d021e 0x1a4634880bf062e) (w 0x1b6617882fd0ca5 0x2fe348854b017d 0x16cc2f684db06b5 0xc5c05f86a886b7)))) (q (q (q (w 0x2fc3aa80c1017f 0x188c3838b24817f 0x140c4e740c1913a 0x224c44882b508ce) (w 0x1fb444e854d0c36 0x2fc08a80c10b52 0xc5e55987088183 0x30605f80c10356)) (q (w 0x1e420d5c0e91061 0xd0a348c7c706b6 0x8ce17b829f0466 0x2ab2354c89d017d) (w 0x193c31e81e90092 0x81c28a88730466 0x1a04448861d121a 0x2cac190831d0c46))) (q (q (w 0x1aa430d8893056a 0x1fec05f80c1022a 0xd442146a98182 0x2144333862311be) (w 0x1a4201ac7e3007e 0xfc42884a70e3a 0x92c1d74035806a 0x151421484030976)) (q (w 0xa14038897b17d6 0x2e0c41585908497 0xaac1a284bf0976 0xff423443af8dde) (w 0x158412583af09ea 0x16cc1428343110a 0x28c40ee86550d26 0x2cac15a831d0642)))))) (q (q (q (q (q (w 0xc2c34086d50f4e 0x243444988910d2e 0x186c31086230c4a 0xd443381450c3a) (w 0xfc43988510fc6 0x1aa405f81150a2a 0x3043fd40358182 0x16a43aa4035806a)) (q (w 0xd2a01ac0350e7e 0xd9c1ea8013002e 0xd2423140bf86d6 0x7760eb89b08183) (w 0x92e59284291509 0x25ca030c11300c1 0xebe25885b5088e 0x265a1fec2611175))) (q (q (w 0x129c1ad4667822a 0x1aa62b786068d23 0x1b765928a7d12a5 0x2512377c4ad13e5) (w 0x127c377470d8b3a 0x1c4e17283128ddf 0x23723d3c49311fd 0x1aca3dfc429050a)) (q (w 0xd2c57c46b38636 0x1172427c3d5069e 0x70a445c49f088e 0x59417548978046) (w 0x22ee449871c9167 0x1b6398806d1085 0xf5446fc4470b45 0xcda488c1b70372)))) (q (q (q (w 0x25b219bc223044a 0x52a48fc5b3066a 0x196c0a5448b8916 0x24fe4bc83ac8cb7) (w 0x11724a4ca5f0a59 0x1c458e494b8b32 0x16a43f949699086 0x3d4077871292e7)) (q (w 0x129c47384471162 0x2c0407a8be88e27 0x135c3ca84f90346 0x174e2a085d29163) (w 0x3fa4bcc2cb1271 0xf541a7499381aa 0x135e26b88c087ab 0x23062ea85671635))) (q (q (w 0x28d205ac0b50831 0x124c27b44198db2 0xd024e5c423132f 0x9e620c832104f2) (w 0x106650284eb0db1 0x2e924e7c8bb15d1 0x9842c649f78be6 0x28663d488ff142f)) (q (w 0x23ca4a5c94b0bb1 0xc5c2d848f38b52 0x1794135852a946b 0x14d45ef85030af2) (w 0xa8c49c426b8a66 0x22a41358a350f9e 0x1cf42d987970f9a 0x150c502426b91e6))))) (q (q (q (q (w 0xbb413587cd850a 0xa3c134832e84d7 0x66c44e873c865f 0x106c3e7832f0052) (w 0x13a405884f7142a 0x93438f88cb0ef6 0x15a42b384830962 0x16cc47185d91692)) (q (w 0x1c1c46c87090c4a 0xa62d887050616 0x120c2c681af09e1 0x16cc47185d90ac2) (w 0x1c2434183410636 0xc2c142870711b2 0x9ac01485b10e0a 0x140c566824c8053))) (q (q (w 0xd542d98bdf0bb2 0xa429985430a6a 0xa14516402984d6 0xa419c87db035f) (w 0x18dc00f81c484d7 0x77c5b9864f0412 0x241c2f2432f8ae6 0x1a0c185858d0ade)) (q (w 0xa142d987090e0a 0x28561c383b88bcb 0xce43ed85e50b61 0xa413588e30ac2) (w 0xcf41408a308053 0xff42ed426b8686 0x28141a082ed0db2 0x52c00e816c87fb)))) (q (q (q (w 0x20b22f2c62f0c4a 0xff41768651084e 0x179404d4a2d940a 0x265a04dc2e102e6) (w 0x278c3524173884e 0x1f0a067c199019e 0x1a94147807d03f2 0xbb456d80f9048e)) (q (w 0x3a40678277140a 0xdbc08181150f9e 0x131423184650ef6 0x1f5420d84210d76) (w 0x92c59984f109ea 0x1f7c3e8803f0b7e 0x1262067c5b30ebe 0x2e6c23341f98c9a))) (q (q (w 0xbf413f8342851f 0x120c2448a2c84ff 0x1c1c46c87090d06 0x19362d887050616) (w 0xd8c07a80f30491 0xe9c034835c8493 0x1ea2034c42912ce 0xdd44f68575043e)) (q (w 0x192c34386e700d2 0x10a452e85570c32 0xc2c383869915aa 0x512034c5b10e0a) (w 0x259e50d87c39736 0xeda4cbc7090c4a 0x166c2a481bb13ea 0x2adc38449e386c6))))))) (q (q (q (q (q (q (w 0x27d6281824893db 0x28b6299835517be 0x144428985030aa1 0x83c1a985610376) (w 0xa1c03789dd0b2a 0x10cc594406f8736 0x16a447a44398872 0xfc2df8069007e)) (q (w 0x16c438388d91396 0x154612584bb097e 0x23d625d848909e1 0x19544eec7a9142d) (w 0x10841a082fd05e2 0x1a0c14287cd1056 0x13d4382830b0e12 0x16c438388d91666))) (q (q (w 0x236447a85bf142f 0x291641f85b10e0e 0x19443f682790e5d 0x12fc26081730b52) (w 0x15443ea883f148a 0x5043a187090d06 0x16c438388d911ea 0x204217870a84f3)) (q (w 0x118c1b783b50122 0x224427a841b01e6 0xd8c38388d90dfe 0x78c131455181ca) (w 0x1b645188b9504fa 0x9ac05282fd05e2 0x2dbc3ee87cf1726 0x10e430883bd0a92)))) (q (q (q (w 0x194432580910336 0x1a0c3ef877b0e3e 0x1b62052c1410e86 0x78e1a082fd13ba) (w 0x1dc414287cd0ca2 0x16cc0b98b49014a 0x154425c84bf0982 0x23d413c83631116)) (q (w 0x224438486830b7e 0xc2c38388d90dfe 0x5043a185b10e0a 0x98e0778768814b) (w 0x1d7a13cc0a50496 0x10e61f18ba901de 0x10e40fc855714b9 0xfc2df842909ee))) (q (q (w 0x12ec13181410e86 0x1c1c46c8279097e 0x2942d887050616 0x2dbc1698a9084f3) (w 0x15243ac87170032 0x2a9c07a8ab501de 0x65c072836301e6 0x2c404880a285a7)) (q (w 0x174439987590866 0x2d240cb82d30962 0x154425c84c10b66 0x23642df80a504f2) (w 0x16c4382830b0e0e 0x28e148894c8123 0x154c17085e50f85 0x9f414086d911fe))))) (q (q (q (q (w 0x1cf4415865107fa 0x1c2431286830fbe 0x5cc47a87050616 0x120c37f88910182) (w 0x236427a842109e2 0x285a052c5b10e0e 0x16fc06080a50ee2 0x1c1418586ff1122)) (q (w 0x16c438388d911ea 0x1b6413587ce814b 0x19342b7827d0c0e 0x1a0c2df84f714ba) (w 0x16cc382830b0e12 0x5cc3e887df0ca2 0x65e2d8870711b2 0x1b6447f809b0aa5))) (q (q (w 0x1c24317827d0502 0x5cc30c860f0ca2 0x26e2d8870711b2 0x13bc04d81e31409) (w 0x1cf43bd8651032e 0x1a0c2df87d10fbe 0x16cc5a481730e12 0x1c14185870711b2)) (q (w 0x20920cbc4b90b62 0x2c6428d852713c6 0x181c14881030ade 0x20543f4878108ce) (w 0x106c50c8349068a 0xbb417e82f1105a 0x1f342d480690682 0x13040cb8771050a)))) (q (q (q (w 0x16cc05284b9097e 0xfc2df88f502e6 0x224438486490d06 0x1c1c46c86ff0dae) (w 0x2442d887050616 0x1cf4067871e80d3 0x1a404886ff1122 0x1c1c46c84f5085e)) (q (w 0x183403a40a58b62 0x834104801f0472 0x1d1c4f1874f0a32 0x194013407586de) (w 0x141ac823d0472 0xc9c33886890c06 0x1d42628109022a 0x1584023858d04c2))) (q (q (w 0xb742ed846508c6 0x1f341a086bb05da 0x16cc05282850ee2 0x106c125842f0842) (w 0x13d459980c10906 0x1a0c01f85bf09e2 0x1bfc44887090c92 0x1c14185870711b2)) (q (w 0x9e03480910b62 0x4540c983330f9d 0x2ca405889ed0206 0x12e41d785b10966) (w 0x11840a240478332 0x10a40fc83df074e 0x1c7c02387d50dba 0x1d7c3bd85b31692)))))) (q (q (q (q (q (w 0x16fc3e887df0e7a 0x1a643848625007e 0x1c14185870711b2 0x12fc03480910b62) (w 0x11e01384c10976 0x8242c681df1411 0x8fc33a86ed064e 0x20ac328821f0472)) (q (w 0x1d621382dd1432 0x2b6c08185690b6d 0x1e04392895708ce 0xd241a287a50eca) (w 0x16cc4168b4900ea 0x1dc43e6834105da 0x12ec2608047050a 0x1a401384b9097e))) (q (q (w 0x1c2432486830b7e 0x1c1c46c86ff1122 0x9e2d887050616 0x11e01385351459) (w 0xd3a034c2a10b45 0x1a422484470026 0xd44a28acd10ea 0x2f7c2d985030b36)) (q (w 0x14cc023853506aa 0x20aa013c027073a 0x11e27a84f10912 0x2cda03ac0f50ef9) (w 0x24613586d90642 0x3d43fb80a58ca2 0x23d40a087430842 0xef2058cb3309ea)))) (q (q (q (w 0x33e1b180950a9e 0x1c2434185a90161 0x2c62d8870711b2 0x65e20d80cf04c5) (w 0x2364058802709ea 0x2c612585b10e0e 0x1a9c17c87531205 0xfc07980e511ee)) (q (w 0x33c40187090d06 0x236427a80b10836 0x9c2d8824b0e0e 0x236401384f5032e) (w 0x2c612585b10e0e 0x9aa08bc11707a5 0x247c2f441978db2 0xe9c010835c83c7))) (q (q (w 0x29f42d8421f875a 0x13042d48074847b 0xa5c5bc40758162 0xb0c48781f5134e) (w 0x4943038b8b0946 0x16a448488f90666 0x81c01f85b300ea 0x1d605884b9004e)) (q (w 0x1cc305880f0009 0xdbc230894880e7 0xeb4010807284c7 0x1d0c1ba8b93074e) (w 0x19445a9826a80e7 0xb4e07a87f684f3 0x23bc193c1730149 0x5043a1803f05a6))))) (q (q (q (q (w 0x1a0c05884bb097e 0x16c438388d90e12 0x2b7203ac0750b52 0xf8c0fc40b186ea) (w 0x23d419342d38b16 0xe76155834506b3 0xe761ce80fb0e69 0x1c2434184f50842)) (q (w 0x16c43a8870711b2 0xe9e2d480750e7e 0x1cfc1d384bf0739 0x236438486830ea2) (w 0x16a403a85b10e0e 0xe9e2148a0c873b 0x1c1c46c82d309ed 0xe72169c7050616))) (q (q (w 0x16c43848625113a 0xe04349863e873b 0xd8c1db41e983d2 0x153c39343818a9e) (w 0xa441658a1c876f 0x1cec1fecb5f07a7 0xe7403a8741004e 0x10e603a85a90e7e)) (q (w 0x24c251cbaf0701 0x2d2412587210fda 0xc2c01385b30b52 0x106c37f88910e0a) (w 0x16c438388d909ea 0x15462d487f48a4f 0xccc28d85b313d1 0x17461a483450f02)))) (q (q (q (w 0x12fc169817314b9 0xc2c38388d90976 0xd02169c5b10e0a 0x1c24341809b0832) (w 0x19442d886ff0dae 0x6643bb815c8137 0x24c04d87610962 0x13bc21384290fda)) (q (w 0x2d2439082d30836 0xccc2d985eb0ade 0x1f9c3fb879b0efa 0x236418585d10b52) (w 0x1bfc38387050dae 0x9c01f85bf0b62 0x12fc25c8439073a 0x154429384c10976))) (q (q (w 0x148203ac075006a 0x9f41c081e706de 0x11c32686410b06 0x13c437f86d7040e) (w 0x24c27a84210836 0x1c141858b490e46 0x200c2d8870711b2 0x3ec3b1409b8496)) (q (w 0x119408985b30136 0xe742d886ff1122 0x26e21c802700ea 0x279c456814f1111) (w 0x1194081809b0596 0x1d42d886ff1122 0x258a04dc027073a 0xb2c14882c11756)))))))))) (q (q (w 0x1f044068bb707a6 0x16c437f86d70136 0x26e03a839d004e 0x2c820a7c54f124d) (w 0x5143b1846102e6 0x1894103880d01f6 0x236437f86d70e12 0x1d404d85b10e0e)) (w 0x26e21c8027073a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,9335011860384760733783),(20,77380587516760990008942679),(24,8707881124070914588813),(26,1139537711398584407),(28,108312969494662),(31,16979255381),(32,10551960982613777399815),(34,1612345848115683335),(35,123323420585954960468361245),(41,113260906021007),(43,122060220457095),(48,1261055727171215367),(52,1126024165750907045),(54,900799098364567561),(55,7464738912276295151382594247270417),(57,465560778405296640293640415946263891214352),(58,76472417214315155929440343),(72,1819630178432114717),(75,47189744013587044282383003897085272081),(76,4422070433887108993280383627960440),(77,5131977047191197562218219368538178),(81,1139534964633034933),(82,792313664997628419433094897693),(84,9961593115210722435078),(88,13909308950172276285465),(90,71939277558301698171330695),(91,105014636109975),(95,119861063303365),(96,188022797295683),(101,828762947890700311),(103,959381083329470617),(105,229249919402003),(110,981902380739747991),(111,117661972979867),(139,14647106643980540108804),(142,716156463525953656),(145,1013429776952729720),(152,968361341193584760),(159,963859941059395735),(167,1017930627264356516),(170,123709488152726),(171,127558852591782),(174,626473225859519980254772060317),(176,75565944255605904046964895),(179,4503234730089306948578664229519502),(185,193520556679197),(191,1139498674708807752),(194,70125593703468927250251848),(198,67103020661321796974485639),(199,1819630178432172085),(200,72241804224151581202047130),(203,14906410421715883900957),(208,127006747828393),(213,959353041286365304),(214,11807042237937737867281),(215,103911969849385),(216,1044959372592611492),(225,1315075283132653572),(226,1315079681447600132),(229,137452846440607),(234,851279296895164548),(238,89466672332417674561003545),(241,77380587579816336084451487),(243,10846928735012546469894),(244,252563344724350988827498962950),(245,32038858770779428822024222),(252,2515281262251981731506388558430236),(255,819750800968704134),(256,1035927981531660455),(257,1035923583082487942),(258,1035927981732978822),(261,33551602663459632861003820),(271,812186592599899358982828531782),(272,1139532216055480440),(275,70126220951326327857029282),(277,1657381843852976176),(278,139103321907359),(279,102266259734690),(281,175942530408493),(283,1657385142991847469),(286,23690420328),(288,105015844151461),(290,1044962122310688903),(292,76473118397806123796463769),(293,66526963810377),(294,9335047913926496157736),(298,23689633814),(300,13209309965838314881071),(302,512567931169877181789862240392),(303,77379554490089513927573649),(305,767592950577887046731829927991),(307,860289795288826018),(309,1819630178432155703),(310,175926021685265),(313,16040902799),(314,8781650096413811916950),(316,6490633543660572011995913402097710),(319,175924880678941),(321,175926021529617),(327,123625283020393905364606980),(333,1139534964633067667),(339,8560307180278673342596),(343,279253416688271382),(347,1265545583842869270),(371,138004615635100),(372,1017926228882333860),(386,851279847053607069),(388,1139514621251829917),(389,3481969),(394,138551150149788),(395,207263780757529),(396,127558517104804),(403,7140200494150643926110192521371677),(404,860288145685758111),(405,105015642783906),(406,633901773158558880347257553052),(407,3300675004493310593619957542551428849329340457),(411,105015575683230),(412,1008898683628757088),(418,1491011),(419,66498447156627229344243832),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(426,109962438058089),(428,7140200494150643912599393639260189),(429,9335092956520779104415),(430,1459212463857246212),(438,954875284611965060),(441,196819494232137),(447,12027664488512367419431),(448,7859249834636969582728),(456,8191322758109539254407),(458,963883583378350214),(459,1035941177416278150),(460,1035945575865442438),(462,76472416948593431595900983),(463,1657384043480219665),(467,1657383493724545097),(471,9335052420825128099997),(475,9334957825989352431752),(481,15053020595190753755202),(483,923326993851793540),(485,932334193106534532),(487,92367097782377),(488,986377388634980484),(489,9334903782244068171938),(490,65894242622850078675615876),(499,1153060607123661005),(510,1139511323186765986),(511,139103322226878),(512,13209454081026391023695),(538,1022421581367271574),(540,76472416948593431595900952),(541,6678505075586893078685),(552,981902380739747986),(575,1914089222240337961),(578,8523301094991194112132),(579,123323420671528301392281666),(581,3837283095438648614920),(593,846815369845845438140689137751),(601,1139523419156750481),(602,77380587498728999716487330),(610,1540281106178498585),(611,574474002033391393988452622470),(612,12913148744694349021214),(618,8228180212511533465736),(619,139103724904655),(629,1612345848116011055),(642,126455917781097),(651,9335097444175004999849),(657,9335065932723455115348),(680,126455917781094),(681,66527433310268),(684,10920936388788704559140),(685,89464347790445215033270289),(686,13577272056596035665965),(687,76169005104756330701701150),(690,1639378441399271468),(693,127006882062505),(694,138554371571884),(698,1648378493358686254),(703,131407076245678),(708,206716306858033),(711,1783483730783207455),(713,13577272069241694453807),(717,127007888842916),(731,4503148070054836992469201363058833),(734,1017933926738911415),(741,100617461948569),(742,1139534964834541732),(744,108208195907866906962976798),(745,126457259958377),(753,6641386365669414961182),(760,1751936540138848260),(761,51682885181459),(762,1751958533056086060),(763,1787965337157812228),(764,8191196629828961018006),(765,1823994134176776196),(766,1842008532686258180),(767,124259512500402),(768,423386198426460182),(770,1445714860993806384),(771,1126030763625996447),(777,3318031),(778,3350799),(779,3481873),(780,14352044320389790793794),(783,3449113),(785,3514649),(786,3547417),(787,3318043),(788,3350811),(789,3416349),(790,3514653),(791,3547421),(792,3383583),(793,3547423),(794,1747425245675167748),(795,3252517),(798,3252519),(801,3449129),(802,3481897),(804,3547433),(805,14499618272979467206722),(807,1783483730447679532),(808,14942340130748496445506),(809,1819512527466643500),(810,1842030525603495980),(811,3187055),(813,270245117116489736),(815,3547445),(816,227052842434582),(817,436896997979709465),(818,66527433007112),(819,819741999438700567),(820,3547447),(822,307041168527758110209454997532),(823,66525352763417),(825,1044962121438535813),(827,9335065921169186537502),(833,3547457),(834,3252549),(837,3285359),(838,3318085),(840,9335092956520309342367),(841,3318087),(842,3023177),(843,3481929),(844,3514697),(846,3318109),(847,70126220951341722898841734),(848,14610298737421724516418),(849,80273342496875),(850,756685010740740136),(852,1126021964915531887),(853,3416405),(854,140754468700333),(855,1139534415614607388),(856,3449175),(857,21476401193),(858,116560313131092),(861,20605184100368234344513846969725632540),(862,954843394345042004),(864,262472003637517751443241058334),(867,1134987379439861884),(872,436899746759016496),(873,963850593599782998),(875,3383655),(876,1819512527667970077),(877,8744252144078855471142),(878,66526963793993),(882,819735405523927094),(884,1035908187637710950),(885,684627416702812184),(887,9335047913926496256052),(889,1481743658012770352),(890,4058770142156972343376),(891,1008886589873487968),(894,810728206269186100),(896,3449209),(897,13208945174268497936422),(901,657604719426961424),(902,1139538263235207369),(903,3121473),(904,119860593524856),(905,9335065931624010317977),(906,900803498022150168),(908,53199193144132843315757192),(909,188029844250711),(910,170430141227039),(924,855786745887121574),(929,548888),(930,6789226075725002719382),(937,21476401212),(941,193520556744781),(942,824258248752439446),(947,9334957824339279626393),(952,202318260559913),(956,711649014467035166),(961,689133764974657566),(967,8560329705973257527431),(970,1153045214430617760),(972,99516071067732),(974,130857387614409),(976,1040449724912951465),(977,122407650373614628820762655),(979,17614238568165740544017971682778382365),(980,37480722203628425615786028),(982,1040449724912705683),(984,905298849701363728),(985,1139534963693428900),(986,7416248718502241697832),(988,14430027923),(990,123314344747336099095494722),(991,436900845800882217),(994,89464348038143194538647559),(996,139104194666718),(998,8120664105),(1001,9224444011771643551799),(1008,104465954168995),(1013,21476384816),(1020,1387137825308483613),(1023,64987400661665223802036359),(1024,846777897163571333),(1035,1265568125979009046),(1037,3579051193653321211912),(1039,3300654586388159899674493626128887334977028100),(1041,140754468716734),(1043,14647012062339038109700),(1044,2662693),(1045,15053020599039849799746),(1046,7464798320405253933122178593194032),(1048,80273342496888),(1050,1585320401255964703),(1056,1585320400853270605),(1063,5132006768635867448208732695085188),(1069,1139537714419056815),(1074,544992733677715504),(1078,1639378441399312428),(1082,1044959371854258309),(1084,1135034664614461636),(1086,175925887426591),(1087,1540287703718486089),(1088,1540287703919812687),(1089,1035927977974374454),(1090,76473782525628768177332277),(1091,2892057),(1092,6789226077374270161046),(1093,139102919499972),(1094,3468379737509561810952),(1095,118211594543302),(1096,3383639),(1097,3383607),(1098,1004420928631373854),(1099,1315075283132653581),(1100,34088551653398),(1101,3416445),(1102,153937466810393),(1103,140753462083795),(1104,102265387204763),(1105,47833453879321),(1106,51682885181462),(1107,8486042753695333408793),(1108,1139514621721690274),(1109,118211795476633),(1111,47833453879327),(1112,633893310308994796604399911065),(1113,5071142200200959281524266887250066),(1114,3023169),(1115,2892061),(1116,31435871618512959398289416),(1117,227054990057503),(1118,1139534412461129885),(1119,3579082721601706713110),(1120,633901773896568274677445279828),(1121,1139534415548293293),(1122,8191322753158112985223),(1123,828762947891486870),(1124,828762948696793238),(1125,1585320401323089951),(1126,1062973770363863209),(1127,123710025072760),(1128,436900847076171846),(1129,12618036865012607426579),(1130,1396149423549374502),(1131,8560329705974398525606),(1132,3514721),(1133,2892097),(1134,436900846270644272),(1135,1126024166355148978),(1136,1139527817807634633),(1137,140754468831420),(1138,999917328266420359),(1139,139103322210492),(1140,9334908288592877338778),(1141,32989040074774),(1142,30239791300639),(1143,84118277095452),(1144,257520848090832956003411238920),(1145,959359089875296296),(1146,1585320401255981085),(1149,84120693276724),(1150,226505905651792),(1151,262470492037476332793191841836),(1152,7933005284632488460420),(1153,855784545856987271),(1154,9445872513898734067869),(1155,21476401200),(1157,1044947826982305928),(1158,3416373),(1160,1126017018657079459),(1161,9445872500152221319327),(1162,8301890605070100381838),(1163,950360688727212182),(1164,1139534415481462938),(1165,2213847999418552500236),(1166,139103322153148),(1167,9445872497404113338527),(1168,21475328041),(1169,120960574963917),(1170,127558516768877),(1171,1044959372659728548),(1172,13540387581146570522690),(1173,175930249445405),(1174,227055460081734),(1175,3449161),(1176,31435650392705809278091272),(1177,31435650401713008532832264),(1178,140754468847838),(1179,154485075001366),(1180,77380587359119061139497122),(1181,76171071437359852419358856),(1182,65894390187793823386845316),(1183,31435023117833409453539336),(1184,3579091736498750930966),(1185,1139531116677685405),(1186,1139538264241840329),(1187,1139538264241840292),(1189,9445872497405590012092),(1190,139103389237426),(1191,1139534965237235890),(1192,23689936956),(1193,193520556802121),(1194,138000387637410),(1196,436899746288967688),(1197,153941761531912),(1198,193520556818449),(1199,122609238007928),(1200,18791718937),(1201,846777897297813668),(1202,1315111018065862660),(1203,15090697708023262289945),(1204,84632186611133312842063897),(1205,12101532540045925859396),(1206,77380587633858430155210914),(1207,99135754459968184181399577),(1208,3984965147614998298672),(1209,123157382897760),(1210,990912328638914717),(1211,1540282755445891091),(1212,77380587359118511249367202),(1213,436889300727308313),(1214,328796859336409105),(1215,154487894016080),(1216,436899746758729736),(1217,2150158273491163044391430960373764),(1218,1396149973036507155),(1219,31433842382079911780335624),(1220,1013429776953188487),(1221,1126030763424727199),(1222,328795761368440857),(1223,21542150166),(1224,34088081891350),(1225,810733705035440260),(1226,1153060608264356014),(1227,15091134557187117228057),(1228,153936527040517),(1229,27649056790),(1230,122060220833942),(1231,1044945627622998097),(1232,1044959372659425413),(1233,176473294159880),(1234,1540287703248609302),(1236,3579091736498281168918),(1237,554659404659050867546205044872),(1238,32988570263574),(1239,328789163828887577),(1240,89464347903039054343880729),(1241,10920801280799883444249),(1242,12101532526851584565256),(1243,959376134184910982),(1244,69823804902881143901438114),(1245,1013428127752904902),(1246,123709756727494),(1247,76473265944715673285705885),(1248,118210789040275),(1249,968374535333118072),(1250,75566350228091811432489110),(1251,896317493198864519),(1252,1071984270166646959),(1253,1585320400316342301),(1254,9335115471769533186229),(1255,47832782790687),(1256,9224444015624163000482),(1257,138552693194873),(1258,16913170553),(1259,153933708468243),(1260,436900847076171798),(1261,1022420481855627428),(1263,8523224525002509566087),(1264,11806740463772523429927),(1266,71939646596761015184359593),(1267,828762948898250902),(1268,137453853196399),(1269,116558702772359),(1271,1004420928229703800),(1272,138004548583588),(1273,981897982156111924),(1274,76473118420324121933316249),(1275,1002816060096910782022132375558),(1276,13208337187766832390185),(1277,120960709206217),(1278,7674777890300112208007),(1279,118211594543305),(1280,1004420928095117432),(1281,29058629673),(1282,66527433293872),(1283,252559716987521837668862312452),(1284,1648378493358686247),(1285,14647975838707683155993),(1287,1585326998728441905),(1288,981897982156275784),(1289,1040453574143418569),(1290,8560221605838170685575),(1293,153934379556869),(1295,130857387352233),(1296,99135754491495030974652441),(1297,153936527171609),(1298,1040449725718405270),(1299,9298118379385845235836),(1300,3837138962656105013256),(1301,122060489285782),(1303,175925082054687),(1304,1819512527802261548),(1305,194065480204296),(1306,544992735355396121),(1307,981902380337037398),(1308,968389382095954055),(1309,999917329072046230),(1310,436900846270357512),(1311,463924093772226582),(1312,1035947774888738918),(1313,60150848751903525773131908),(1315,15680200863405396230152),(1316,7674750867053080813713),(1317,1126026915335233695),(1318,1004420927825969182),(1319,436900847075950640),(1320,1585335794821480477),(1321,103366442524835),(1322,999917328870326343),(1323,999917328869679127),(1324,1040449725516660871),(1325,123323420585954960334340162),(1328,1153058958997176526),(1329,1153060608264618190),(1330,122060220211335),(1331,247724370334834710),(1332,8523395679379461947524),(1333,53198639737299335484866695),(1334,1261048029516054535),(1336,170427993546777),(1337,122060220809287),(1338,170431214968879),(1339,1396172513024851975),(1340,1585320400517718047),(1341,14698602694),(1343,1585320401457192977),(1347,1860043277261791305),(1348,1657384043480358929),(1349,63778253305456582278062212),(1350,486445940870971409),(1351,1035950523265114246),(1353,202866405638224),(1354,4058752123909836505136),(1355,8560194581487600410695),(1356,1139548159443697837),(1357,1585320400987488287),(1358,118211795796118),(1359,1657421977034260584),(1360,10810269458237556883522),(1361,120960709206212),(1362,1279107512498880541),(1363,120960574963913),(1364,227054990180374),(1365,24763678768),(1367,120960574963845),(1368,12080291892),(1370,8560239617486827618436),(1372,175925551824927),(1373,175926021627933),(1374,77379443584413201310408854),(1376,436899747228737567),(1377,1139528917520589001),(1378,7416419867933875028103),(1379,1657385142991790097),(1380,178283314408939000453610389508),(1381,139104194642110),(1382,1044962122311262409),(1383,13909313446075121041416),(1384,936859236700323973),(1385,188029843726358),(1386,66525352976425),(1387,11806740463773598007344),(1388,1153052361591603359),(1389,9335178530960543547549),(1390,1697904892972556313),(1391,1787953244006555652),(1392,1062977069704093860),(1393,118211594543254),(1394,127008023134415),(1395,34088887443478),(1397,122060220809351),(1398,999917328669073543),(1399,122060220833927),(1400,8191322758108935348359),(1401,70126036420845093461983364),(1402,1612380483202383975),(1404,1139534415078768836),(1405,1153060609606779053),(1406,139104060448988),(1407,8560329692229227577479),(1408,140751515803838),(1409,153937466613785),(1410,138554371571901),(1411,2695489),(1412,1657385142991847465),(1413,1914090322020401200),(1414,170434436251703),(1415,139104060448981),(1416,175926021685293),(1417,1040432131384615062),(1418,1540284404713676831),(1419,227059285286982),(1420,824256599485046934),(1421,981901280825409620),(1425,6493907013966452818001),(1426,25233924169),(1427,1139534414944387231),(1428,981897982156013608),(1430,105014904504479),(1431,3837359667077876072456),(1432,968389381894627481),(1433,193520556818509),(1434,13577299091390355546160),(1435,21475344431),(1437,51682885427225),(1438,1139538264241643693),(1439,66527433007126),(1440,153934379556881),(1441,101717040627753),(1443,193528073035870),(1444,911230263721344437424438910993),(1445,1008926177124515936),(1447,8154384229017440518280),(1448,7859258844035449143429),(1449,1819512527668027438),(1450,824258249356419222),(1451,999917329071923353),(1452,69521425950597087591841926),(1454,103915929854108),(1455,103366375415977),(1456,119687567288493311217205314),(1457,9297983259302731743356),(1459,89464347903039054343864345),(1460,1071983720075411495),(1461,8523395679382683246727),(1462,828750302635253896),(1464,1153060609606516909),(1466,99135754595085519656919108),(1469,1540282755446136851),(1470,8301791506080041599006),(1472,1126021966526398639),(1473,13504412838869617721399),(1474,10847144917140509089798),(1475,1139534415213011140),(1476,1139534415213011077),(1478,619027450555899340452879679642),(1480,1842030525804879918),(1482,33551491928950896100589612),(1483,1860043276791914518),(1484,59485062437010571816014483202435497988),(1485,15089828501747556081668),(1486,1035941177416278159),(1487,76471347316702669704560802),(1488,25390246427791075900964868),(1491,99135754491495030840434713),(1494,70125372315538792245166215),(1496,5131920104067335264631718816268438),(1498,99135754550044025355288644),(1500,824246153117728888),(1502,711634718332543063),(1503,193520556802065),(1504,1139538264241578153),(1505,262463237929012188374643032068),(1508,6789226075724599992467),(1509,21475344401),(1510,1481744757793030224),(1511,21475328045),(1514,140754468593854),(1515,15680227915793244430384),(1516,70125335395027397794472072),(1519,1035920281392980070),(1524,860291444757594268),(1525,436900845800726553),(1526,1657454961980211241),(1528,127558852468911),(1531,153936527040529),(1533,1130507972356915350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610841,get4 s2610841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4c2a9831b0fc1 0x1d12169c2cb05da 0x258c52981c712c2 0xb4e165829105a6) (w 0x16c438486250136 0x26e21c802700ea 0x30458a84b90ba1 0x16c437f88910dae)) (q (w 0x7342cd409b8136 0x9c12580c19006 0x26c1ce880b00ea 0x15d40b9892887a7) (w 0x158407d858b0ec6 0x20b4241827d0bb6 0x12fc40684290dba 0x1dfc52588a90976))) (q (q (w 0x1d43cf85b30972 0x1c14185870711b2 0x26c40584c10b62 0x202c060839d07a6) (w 0x26c03a839d004e 0x1c2431282d28183 0x1d406084390b62 0x2c5c37f40c1804e)) (q (w 0xd1441285b11626 0x1d404d80c10692 0xd43a74075804e 0xd8c24283b88137) (w 0x306339809501ca 0x302169c53500e9 0x1fb21a4c59b0366 0x16a43cd80c10a82)))) (q (q (q (w 0x9c169809b0aa2 0x141204dc0750a66 0x1d404d8141006a 0xc8402481e88137) (w 0x224c15982b508ce 0x14d43a740499122 0x514024861a8183 0x4541698b3b097e)) (q (w 0x53c0dc87670182 0x1d410385d30a82 0x168a024c027039a 0x16cc113829308b2) (w 0x2cf42a087ab03d3 0x1240d085030b36 0x1d42998027039a 0x15041b188028093))) (q (q (w 0x26c02488830342 0x2382024c075004e 0x101c1cc80130e1a 0x254067888b0772) (w 0x174c060809b86c6 0x341a740c18a66 0xd8c28b8504844f 0x1d429980270ba6)) (q (w 0x73401a42d38092 0x240a1ccc59b0692 0x2c4c00880350656 0x2f041cc839500b2) (w 0x287c2b585030822 0x1d4299804905a6 0x25ba013c45f004e 0x9c4b9404986ea))))) (q (q (q (q (w 0x9c07a874c80eb 0x1f6c41d80750cde 0x67c27e42d3804e 0x22c43898b28873b) (w 0x2c3c47386ad0ace 0x1fac47343d3894e 0x1a0c25382850833 0x11862d884398e12)) (q (w 0x2b745be810f1551 0x12161ba86ff0b7e 0x16c421c83d30e79 0xd745cd868e87a7) (w 0x28841ec8a1b0292 0x121456a80710092 0x1c1c312869907a6 0xfc1ba85b10e12))) (q (q (w 0x1c24341841887a7 0xf4c3ea82850b62 0xf4e16984a706aa 0x10940f080251741) (w 0x78651089b3041e 0xf4a107c0f31569 0x1f721e9c2d30bda 0xd5416983d308c2)) (q (w 0x17b448f8b2687a7 0x18945538b030ef6 0x23cc39e85b10e12 0x9c3ed8797094e) (w 0x25ca20cc53507a6 0x9c3a6802701ea 0x1216223897488c3 0x13f625c87c513ed)))) (q (q (q (w 0x202431b89d1038a 0x15cc19786d90c9e 0x15842b4858d0ade 0xbb417882fd0bb6) (w 0x218c4108a1b0686 0x192431286830f6e 0x16c4382830b0e12 0x1dba197c5b3050a)) (q (w 0x16a43f9832f01f6 0x1b8a197c535004e 0x16341ee8565132e 0xbf4382830b1612) (w 0x1c2434182850686 0x71427e85ea87bb 0x15cc36c864f0c6e 0xbf418d83dd0ade))) (q (q (w 0x286c1a1834105e2 0x17243b782850b52 0x1894324832f0962 0x11842d887090d06) (w 0x16fc41088630052 0xcbe20c8535004e 0xd8c29a81af1295 0xf4c20c832f094e)) (q (w 0x17340ea85da835f 0xed41c380130ace 0x3d437e80811312 0x16641b1888b01e6) (w 0x129c55384490b3a 0x106609a82c887bb 0x15bc1c384d90169 0xcbc2f681ae816b)))))) (q (q (q (q (q (w 0xcbe2d483dc835f 0x163452089890169 0x3f42b08567069e 0x1e342d487f5139a) (w 0x1c14312830b1606 0xcbc3a785b10e12 0x2a9c4458449050a 0x1f743dd84a706c6)) (q (w 0xf4c0d7886117be 0x45c53b40b5804e 0xc74518864f0bf6 0xcbe07e86ea835f) (w 0x1e7c164822d027d 0x11a209fc1b7036a 0x2e621bec11306fa 0x213a1e9c37511a6))) (q (q (w 0x1c4c07280f30026 0x129c47385ed1162 0xf7658785690ace 0x1b5c55482ad0a41) (w 0x14161ee846089fb 0x162c20d839d0e29 0xcd426d85e90ade 0x1a0c185887d0e6e)) (q (w 0xe6c59287090e0a 0x2a9c2ce814e873b 0x12d4176839c829f 0x17b447388c30ac2) (w 0x1cfc39d84a7161e 0xe741fe8740873b 0x1cfc0e6814f0e8e 0x118425385050e76)))) (q (q (q (w 0x2d422f80c10b52 0xff444e88088183 0x16c438486250f6e 0x14d401385a90fe6) (w 0xff60e6814e873b 0x118644881151349 0x1225ac10f1349 0xd02002c63b1332)) (q (w 0x140f3827d04b6 0x2ec2002c6250d06 0xbb419e831b027e 0x4fe22f8b5f0596) (w 0x17b426d870303c5 0xd143cf8667000a 0x2e5c0818113027e 0x234c23084b50bc6))) (q (q (w 0x81c01385bf06ea 0x1a0c1ce84a70282 0x1bfc36b88910e12 0xff433b40058b62) (w 0x1451a8b030bc6 0xe7425380270b7e 0x16a42d887090c4a 0xef2002c0c1016a)) (q (w 0x14d4002413f9312 0x25e444e880a800b 0x17b447385a90fea 0x9c43084a70f76) (w 0x16c43848625016a 0x4fa060c0c1000a 0x11240e786e90106 0xd8c553814f1116))))) (q (q (q (q (w 0x129c06085330ba6 0x9c05a800510c2 0x2d6143855a800b 0x17ea060c6910ef5) (w 0x10e439e413f9332 0x3063cb80c0829f 0x30444e866f0ced 0x1894002814f1606)) (q (w 0x1062060c5b10e12 0x7a40d0414f83fa 0xb4c2a58bc100ea 0x1428180270f6e) (w 0x141ee803480eb 0xf741aa80c083c7 0x78c03a40c180ea 0x6845e081e883c7))) (q (q (w 0x3040f1854b0a06 0x135c48841e7800a 0x7342e681e70b66 0x1d406081e30a06) (w 0x92401a4075800a 0x142a483990a06 0xe644fa40c180ea 0x78e03a80050a92)) (q (w 0x9145a5838d17b1 0x1a42248447069e 0x1c2432480b50e5a 0xce43a685c70b62) (w 0x6cc01380290fb6 0x142c4a283990376 0x74c281854906c6 0x1403a859b0182)))) (q (q (q (w 0xe341d9402783c6 0x222c075834f1312 0x74c01384a7154e 0xd8c2a481b30182) (w 0x1600280750b36 0x9e44886d707a5 0x26ca014c6810149 0x188c322868113c2)) (q (w 0x20fa034c2850c42 0x1d61e785410f42 0x2d61c4854d0a59 0x1a8c07e85a71099) (w 0x258a060c1330276 0x16940e88877061a 0x21643e080c10e8a 0x19bc3ef40c18522))) (q (q (w 0x30416682cb0ea2 0x1c1418587708183 0x1e843ef81e38b62 0x21ac03a80c1107e) (w 0x16a43fb407590b2 0x1d6406887300ea 0x16a442680fd0fed 0x4cc09d86a30b4e)) (q (w 0x276a060c859101a 0x22240e885a3061a 0x1fdc2d984450522 0x169c2d48877109a) (w 0x203406087c10b4a 0x78a060c87310b2 0x1fdc16587df0a7a 0x1d406088730b52))))))) (q (q (q (q (q (q (w 0x11142354075901a 0x78e107845c8183 0xb120f3c5451669 0x2a1c47e41e98522) (w 0x9262f68a62841f 0x36c172817902c5 0x110206dc5d90312 0x127455383c9079a)) (q (w 0x246406d8a2a82c7 0x36e24e84fb0b6a 0x21440b1c44702c5 0xfc06d885c82f3) (w 0x67c27c817905a7 0x164219cc49d09f6 0xec40d04399916a 0x15bc42587d713ca))) (q (q (w 0x164429985350a86 0x1c0418583070b62 0x16a433e867f0fde 0x176457d82ed0686) (w 0xa242ea85610836 0xfc00287290882 0x12742da83c9079a 0x24640c48a2a8343)) (q (w 0x67c19c81a1108e 0x62624e84f909f6 0x58c0c485a70671 0x127427d84f9033e) (w 0x6862d382d28313 0x1fc424083071141 0x12742da8005088e 0x154c18d882285a7)))) (q (q (q (w 0xbb416988370a82 0x13ec0c485b50bb2 0x16a40d080db093a 0x120417288a081b7) (w 0x214424e85b5088e 0x13ec2da80db0bb2 0x36e0d08189093a 0x1f5c33f854308fd)) (q (w 0x1ad2169c7670686 0x1ad20d4c1a9120a 0x5e40d4828905a6 0x17642ea82ed0ac2) (w 0x1ca420d84fb0b6a 0x10f40b187af0312 0x68424e84f901b6 0x52452b83ac81b7))) (q (q (w 0x1c2438386250d32 0x6dc0dc85a282c7 0x62602d82c882f3 0x6863f7803f0fe1) (w 0x6a6002803f0d79 0x6de268838308d5 0xb4e51b803f1635 0xb96235859d0a61)) (q (w 0x1ad2183c4cb01b5 0x1c451943398b4e 0x52c0108454873b 0x1b2c35586d50c4a) (w 0xec625084848043 0x14a21e7c53716e9 0x21ea1e9c577071e 0x134c1ff43dd8b5a))))) (q (q (q (q (w 0xffe2d985da87fb 0x106605f84a508b9 0x10e61a6834f08d5 0x125435e80fb0031) (w 0x16943634019891a 0x201c01f8804887b 0x1be216806e88c3 0x159223fc4cf01b5)) (q (w 0x1b22240c6550dc6 0xdd44d44485950e 0x12d640b8144891b 0x141601f80051091) (w 0x145e0da81b90a59 0x149e27184dd13e5 0x6863f880050341 0x5e229ec5ad0df9))) (q (q (w 0x169c3d74179888a 0x156e1ef8bb48aa3 0x1f2a2b5c587043d 0x16cc0bc45878b4a) (w 0x16d626987c882f3 0x11ba2e3c2ff0aa5 0x11140968b57151e 0x17362b385108b93)) (q (w 0x64c209841704e9 0x7941bc852084eb 0x174625c8a7286f3 0xc621cbc39708e5) (w 0x2cd20dcc1b90366 0x2b2c2f743199556 0x5e436945d58bd2 0x4400a800b0352)))) (q (q (q (w 0x4400a800b1062 0x14741bf851a82f3 0x20c40bc855086ff 0x161c00880150016) (w 0xa1451441799062 0x161e269899c8aa3 0x13ea2f1c5b914c1 0x4e458c44fb8936)) (q (w 0x180e14483428bcb 0x54005801102f1 0x5e62d388308023 0x10e2305c0110871) (w 0x139c239460d89a6 0x1832307c7790f06 0xd2c22e460d8022 0x2922308c011069e))) (q (q (w 0x254c27b8a110836 0xd341a586110906 0x2d2c2d8870711b2 0xf441e383cb0c1a) (w 0x5e435e87110022 0xa143528bcb0e16 0xf441e383cb0682 0x24c1dc46118022)) (q (w 0xf4441885411422 0xf1c1e5834d0696 0x1a9430885330022 0x2f2c1a0870b050a) (w 0x2d410883b88c23 0x284435286e9124e 0x2c9429985430a6a 0xd2c1e883510b62)))))) (q (q (q (q (q (w 0x441e383cb069a 0x1c040bc87110d7a 0xf2c1e886110cfa 0x2cc205ac011078e) (w 0x5e6008834f069a 0x1c042d8853310f1 0x139c21c42118d9a 0x2d400883230ef2)) (q (w 0x18ee41a8a5a8c23 0x12e4418821109e1 0x28c363801908d6 0xd2c1a886110dca) (w 0x18345a5834f069a 0x441e883c70796 0x14b437440198a7a 0xd341a885330a6a))) (q (q (w 0xaf44188b3f0022 0x182c273813d0b46 0x441a783510206 0x50400c86c70b66) (w 0x441a7834d08de 0x1b94191860e8033 0x117c1a7834d02f2 0x1baa051c0b50022)) (q (w 0x1b1200cc0a30032 0x42456440a38d16 0x20c40d4843c816b 0x108425d898282f3) (w 0x640bc8a368353 0x441e883cb078e 0x8462688aea82f3 0x144215ec4cb15d5)))) (q (q (q (w 0x16ac43d42e785ce 0x291a1e8c03f06a3 0x25a40388621050a 0x10f629985491086) (w 0xdb429ec5b911bd 0x182e3888395000e 0x21d41a6844f0bfd 0xfbc388860b071a)) (q (w 0xb5c148850f0a1a 0x50428187c705b2 0x182e1e88850889f 0x9dc4d6460d8b36) (w 0x7d417d804f042e 0xd416a887b098e 0x43c0a085030ff6 0x22bc42e42fb90ba))) (q (q (w 0xbec165881106de 0xeaa17dc85d0c1a 0x1c431086970a8a 0x143c421896906a6) (w 0xbec3f1844f070a 0xbee1b7885d0a06 0x9450489650b19 0x26c41d586390dda)) (q (w 0x191434b830b0f46 0xa14212888d083e 0xa74038893f0c42 0xb644218969087a) (w 0x14cc2a585490fc6 0x1454417887305f6 0xdbc42e810f0282 0xe162f680da85f7))))) (q (q (q (q (w 0x962227c5a50ead 0x1c3c490425989d6 0xd62263c2ff0b8a 0x188c31286810daa) (w 0x65a1acca3f028a 0x9a275c107027e 0x13da013c06700c6 0xa142ac460d8922)) (q (w 0x183e26f8a2a8ab3 0x2502308c4c10919 0x52231fc4bf083a 0x18c0f28641926e) (w 0x135626a847083cb 0x1056208841508e1 0x2d9a326c38f1375 0xf641ae46678a8e))) (q (q (w 0x19c62658a2a87b3 0x1ff226fc4df017d 0x19d60d086738b4a 0xf3425b467788be) (w 0x10242214689878a 0x24f41c1800c8887 0xd8c235888b0d17 0x13d2348c4451586)) (q (w 0x125447746a3873a 0x178e1e685e28d4f 0x2fda0c5c18b09fd 0x235235ac42b12fe) (w 0x125c26346c5940e 0x18ee32a863a892f 0x11ca12ac25509ed 0x18c2fb46cd8272)))) (q (q (q (w 0x8f427b46d380ce 0x6460c885ea847b 0x102c203889f111d 0x1160228a768db3) (w 0x11144fd89ff0ddd 0x1fec19c87fb0342 0x92626982488343 0x154a045c08b1515)) (q (w 0x4cc16243398646 0x68433946e38532 0x12e449941a18fda 0x1b96237846d06de) (w 0x2bbc4ce80d50699 0x8d41a040c18182 0x120c49185268dd3 0x9c449a4527888a))) (q (q (w 0x1bae2d985e712da 0x149c2228aaf0181 0x29e2060c79b0906 0xfc41b64527883a) (w 0x12c35e40338066 0x1af2377c0d50056 0x99a35ec129023e 0x214a121c2e30486)) (q (w 0x113409e42678b4a 0x4f6269846b02aa 0x2da20aac5470b61 0xa14584820d0ade) (w 0xc601883f88dfb 0x1c06082810b1785 0x42e082810b0bed 0x1c0e192831f0be9)))))))) (q (q (q (q (q (q (q (w 0x1b1a385c38d0f1d 0x140c385887501d6 0x214c2d3887a8d8f 0x74415385490d8e) (w 0x9c416442a78a06 0x168a363c1fb1392 0x140c14880d912aa 0x8961128229002a)) (q (w 0x1f8a386c2ff0ed5 0x125e4288773092e 0x39c07582a70b4a 0x74459e850d0ac2) (w 0x140c0fa81fb045e 0x2611280150012 0x36416485dd0b45 0x24295829101aa))) (q (q (w 0x21d40d840098a06 0x6d40fe834d03a6 0x24281852b0a52 0x37c4548b8c802b) (w 0x25342d985790656 0x541488503167a 0xe4385836c81b3 0x15b443c850d03a6)) (q (w 0x25542d184510792 0x36400482910a06 0x6c4385834a8073 0x140c0e8850f006e) (w 0xe5201cc0390012 0x14b402c834d10ea 0xe40fd857b0d8e 0x5400482910a06)))) (q (q (q (w 0x26841a540158022 0xd340e980398a1e 0x140c295852903fa 0x36600a80110012) (w 0xe601c81d302f1 0x168c0e884590a1d 0x16416485dd0656 0x140c01c81fd0a5a)) (q (w 0x5400880090522 0x2401c401581b2 0x2b3c0aa40d98a06 0x36206fc0710a8e) (w 0xe4c3c740d98022 0x6d601b834a82ab 0x6d428781d30031 0x540aa80090a2e))) (q (q (w 0x74c0d841b58a06 0x55406c8009069a 0x540da83890a06 0x6cc0dc8af28013) (w 0x6d41c480090016 0x140c00a815501b2 0x2e225894e8013 0x74c00683690b99)) (q (w 0x64226894c802b 0xa44281800b002a 0xd3206cc38f0726 0xe4c00880e701ee) (w 0x6ce24b887a82ab 0x6e62b081b58b4e 0xd340e983690a22 0xa4428182c90266))))) (q (q (q (q (w 0x2429280110a96 0x89606c81550726 0x554004854b0371 0xda4288415581b2) (w 0xae453441b983a6 0x168c2ef86e30022 0x5540dc8019089a 0x2429282910a06)) (q (w 0x14420aac2250726 0x74c4008037160a 0xa4428186e31486 0x6e600485250022) (w 0x2482112c2851319 0x17fa153c0711346 0xa44281800d0896 0x14421a5c155071e))) (q (q (w 0x140c1a5836d054a 0x5540dc80090a92 0x39c0da415581b2 0xd3407b81b48373) (w 0x152c0aa85610372 0x3641c980090022 0xb34371801881b3 0x20a41ec415581e2)) (q (w 0x28840128239038a 0x192434c833b0cce 0x16c438487070d06 0xb2418d828501be) (w 0x6d6148829d0266 0x186423a801504cd 0xf64212841f0d0e 0x16c438386991442)))) (q (q (q (w 0x6c40c850301be 0x1d2442881b5069a 0x55406c87d7106e 0x117c1c9838f00ea) (w 0x152c2a485330556 0x24292836f0022 0xf64147868e81b3 0x1a643338a21004a)) (q (w 0x1bfc38386491122 0xa1406f85b10e12 0x211c40c836f0e92 0xb3435e82c482ab) (w 0x20dc428815501e2 0x152429982910fae 0x36400485250a96 0xb345e48a4282ab))) (q (q (w 0xb9a0dac29101e2 0x74c07b8801006e 0x3742d180d5069a 0x271c1628395079a) (w 0x14942a482910a06 0x37606c80090022 0x169c42e803f0365 0x3dc01b85110ac2)) (q (w 0x164008834d03a6 0x1f8c21e87908367 0x6e62a5885d0eaa 0x3540d9428f8b4e) (w 0x364004854b0a06 0x37c41c41b382aa 0x37e3ec874b10ba 0x1d5417d8b190f21)))))) (q (q (q (q (q (w 0x55406e81b30b4e 0x4429281b501b2 0x1e4206ec2910012 0xa3a173c75505f6) (w 0x3740dd81d10652 0xa440aa81b30592 0x240088525036a 0x4bc1a640d981b2)) (q (w 0x74419482c900b2 0xcaa06ec29103a6 0xa8c160412f8446 0x1494148812f02ab) (w 0x552097c0090022 0x55600485250522 0x1c419d8b070755 0x21943aa87e31086))) (q (q (w 0x1f942e3875e8367 0xd4c0d982850fc6 0x8bc0e8824f0a22 0x22a40aa831b05c6) (w 0x140c176812f060a 0xdbc2a585490a66 0x240088525036a 0x5562d287e4825f)) (q (w 0x152c14287e3000a 0x1c6a0d9c0d90012 0x14cc2d886ff1122 0x1c243418ad70012) (w 0x149429982910b62 0x6e20d9c1b30012 0x14940da81bb01ba 0x52a06ec0090022)))) (q (q (q (w 0x3f45dc806980d2 0x1c406e896305ce 0x6cc3aa87e31086 0x152c2a48291025e) (w 0x4429281b501b2 0x28242c640dd8012 0x144434385610cae 0x6ec012841f07b2)) (q (w 0xc2c4d98b671442 0x1c1c38286490d32 0xa141a985b10e12 0x1d2c42e883901be) (w 0x140c28a80dd0fb2 0xdbc2a585490a66 0x14940da80d908a6 0x26da06ec0090022))) (q (q (w 0x4406c80dd0726 0x37625685da81b3 0x22ca06fc1d105d1 0xcac160814f0546) (w 0x7f400882910b76 0x3ec1e381fd1372 0x3ac06c801101fa 0x140c1b380df0792)) (q (w 0x15dc29e8012825f 0x4bc06c81fd0a62 0x277a097c5030522 0x3f40bc414f8252) (w 0x5e2097c0eb025e 0xa4407882cd029e 0x6ce09789d4829f 0xc6c2c685c10675))))) (q (q (q (q (w 0x6d629882c90ade 0x1f5a0dcc5a51089 0x40c59f42238b4e 0x39c07b8178849f) (w 0xb8e071814e851f 0x31c2b080330a21 0x69402580510b1a 0x14c4433828f0ade)) (q (w 0x106c21481bb0ee6 0x2d9c495873103ae 0x1a0403789b10dfa 0x188c32286970616) (w 0x140c08181470c42 0x210c3f18071050a 0x26c40eb81b48067 0x188c322830b0d02))) (q (q (w 0x52c14282910c42 0xb8c3aa80710066 0x6cc3f1884310f6 0x152c2a485330a06) (w 0xce09780d90012 0x1f8c148807100d1 0xb8c3aa88430a96 0x14c2028c0090a92)) (q (w 0x18842bb864503ba 0x4ec0bc80150292 0x2c02881030266 0xa143aa885d00e2) (w 0x1f8c42182e3007e 0x14cc148850310a2 0x364004854b0a92 0x2e7a028c033025e)))) (q (q (q (w 0x8ba034c1fb0576 0x594288856911d2 0xaa414780370572 0x1a4298857b1152) (w 0x4e40bc81d3002a 0xa44281800b0276 0xde01980d90022 0x1a63a4803f0e95)) (q (w 0x1a2037ca23106d 0xfc3ec40c7849e 0xdc06341478fae 0x4bc0048533029e) (w 0x31a01bc0510066 0x14cc01b8133023e 0x144019812f0012 0x1a42d3806e806f))) (q (q (w 0x51c2d887090c4a 0x14417189c100df 0x15242a580d9025e 0x31e01980090a66) (w 0xb220a3c1d10f65 0x5e40fe85310bc2 0x1bc00584e3002a 0x4bc028803705c6)) (q (w 0x14cc2a4854b01b2 0x140c14880330012 0xb8c0378471018e 0x4bc0198051006e) (w 0x14cc2a4854b01b2 0x2fc28540098012 0x1f8c2a288428017 0xfc42e401586aa))))))) (q (q (q (q (q (q (w 0xfb4018403390a2 0xde1fa83f707e2 0x14607280f30795 0x1be24d84a51651) (w 0xcba063c2970481 0x1842fb40d981d6 0x2e1415a412f9436 0x17b4375414f8566)) (q (w 0x126c252871082cb 0x6ce2d383d0834b 0xe120dac4a70a45 0x3d406c41dd899a) (w 0x7ee2a7834881b3 0x1b620fec44b0579 0x13a413a42b989c6 0xaee2aa848084eb))) (q (q (w 0x2af2024c53f0091 0x6642db42bd8022 0x26e0fd809a85c7 0x1aea0fdc3710c7d) (w 0x4440f242e787b6 0x9e038802683cb 0x15aa174c32d0629 0x14d443842fb8b0a)) (q (w 0xca61958738862b 0x2112196c0110655 0x340bc432f8a82 0xd2621188408677) (w 0xd2e0078133072d 0xd362a483650a1d 0xda6281854911ad 0xdb601f80051095)))) (q (q (q (w 0x2b6a1b8c6d30c9d 0xe744a943098612 0x1f9400287d6870b 0xe5626784fa871f) (w 0x2a9a1cbc2b909fd 0x98a1cec4470936 0xdb4131c54b0a06 0xeac13188708757)) (q (w 0x119423389a5071e 0x6ba131c1150b4a 0x57c0c841af94ea 0x13842f3415f8b72) (w 0x108435041918b72 0xf1e5b080468757 0x2b121e4c0f513a5 0xf2443d43d18256))) (q (q (w 0xf661c383ba8793 0x12ec1e1882b0c19 0x14721f8c487097e 0x2d820edc57303b6) (w 0xb449343f5825e 0x1b42016c59d156a 0x23421fbc2ff092a 0x9c36444238976)) (q (w 0x282c35040279262 0x10f624a84f6884b 0x275c35086d30295 0x107620e84f488a3) (w 0x20d41a4852708a1 0x6860d087fa8693 0x6843f880c10db9 0x2ac43f787f30ff6))))) (q (q (q (q (w 0x592060c7fb0cee 0x1e6c2698673094e 0x1fec0608ab10fde 0x17d2060c7fb0cea) (w 0x75c1b441658642 0x4460888a6c8343 0x632209c4131739 0x3141f6843f0812)) (q (w 0x1e60558079019a 0xee2062c4cd01b5 0x3ac51340cd80b6 0x7f4108801281b7) (w 0x8462dc85e6831b 0x254a1f6c4c10d45 0x274064443f92a2 0x120627189ee88b3))) (q (q (w 0x2962243ca5902f1 0x6cc42944978256 0x13742f144cd90be 0x3e40748178899f) (w 0x13fe26e8a2a89f7 0x3c407183d102f1 0x16c02683b487a3 0x4ec09981788a17)) (q (w 0x13402582c68a2f 0x148e1e487568a3b 0x215a292c5a71091 0x141442a436d86da) (w 0xe661cc83428a0b 0x121a294c977025d 0x259c1f844878a2e 0x1a8c2e8893e87e3)))) (q (q (q (w 0x14ae03886e50206 0x131a1f6c10f07d9 0x28c459b452d892a 0x14c62fd826b16a6) (w 0x2fa29ec4bb08c9 0xbfc15345478996 0x125417f843e854f 0x155614488dc887f)) (q (w 0x46e08d837708d1 0x4c00b801905a5 0x6625484a7001a 0x89a169c10315c5) (w 0x89e21b84311312 0x9161c682450771 0x24aa1bbc00d07a9 0x4c19d43d5850a))) (q (q (w 0xe1608a83848677 0x52200bc0170675 0x138c49a433b821a 0x4c1bb44698aee) (w 0x12ec24489d886ef 0x127c25680168ad7 0x10de21b80168af7 0x16165a08887177d)) (q (w 0x16d415c818b0829 0x89a0c5c4d30492 0xe7455383bd0892 0x26241ec422786c6) (w 0x77c2ac43d9802e 0x59618e81648ab3 0x1bc2dbc0bf08b9 0x223c208893480df)))))) (q (q (q (q (q (w 0x169c1c745b989c6 0x200406045c18b4a 0x17361c187fe8b8f 0x11422e8c5a90181) (w 0x1a642ad87090c4a 0x26dc2e844518e0e 0x88c1c987e30f2e 0x3ec06042238fc6)) (q (w 0x1d7c2e8c5a90727 0x169c1c787d7092a 0x88e3f182230fb2 0x17763ec85a5071d) (w 0x88e3f182230db9 0x236429384510db9 0xdbc3e887df0e0e 0x114612584bd0b62))) (q (q (w 0x1d7a2efc9cb0d81 0x1f5c1c785df01f6 0x16a42d384010182 0x1bfc36b87df0fa2) (w 0x11dc2d8870711b2 0x88c3ee83a309ee 0x16c438388d908a2 0x3ec21483ac81f7)) (q (w 0x16c4383869906de 0x16c4383869912d6 0x3ee2d2824b06de 0x1a920f1c36303c5) (w 0x88e2228b510f72 0x88c22e804b169d 0x27fc5948a9d06be 0x552111ca7b088a)))) (q (q (q (w 0xe0c1114155849a 0x114c2ee89fb02aa 0x88e25f841c82ab 0x64a076c0ed0181) (w 0x302126c19502ee 0x283c2e24295852a 0x1874312889b0daa 0x21321c7c9ad028a)) (q (w 0x86a1d1c877000a 0x17ea1d6c217054a 0x71c060441d803a 0xaa615480c0838f) (w 0x3fa07ac0f50181 0x3dc06040ff853a 0x38e07180c081ef 0x302075c0eb0181))) (q (q (w 0xa8c06040f181e2 0x3f607e80c08547 0x302152c2a50181 0xb2c06042d185a2) (w 0xb3616680c08597 0xc4a148c2910181 0xa840604313853a 0xa4e14980c08543)) (q (w 0x3020e6c1cd0181 0x74c06041d183a2 0xb6614e82d883a7 0x30216ac29d05a9) (w 0xc34060430f861e 0x11464b180c0861b 0x302182c3050181 0x22a406045c58b96))))) (q (q (q (q (w 0x177649c80c08b97 0x3022efc8890181 0x276c06045e193ce 0x39e07380c08bc7) (w 0x2ad22fac7990181 0x26dc06045ff853a 0x18665aa80c08c1b 0x30231fc29d16b9)) (q (w 0x1d74060455f8abe 0x10ee21d80c08c8b 0x30232bcb5f0181 0x2cf406046679226) (w 0x19d643a80c08ce7 0xd2174c29d05d1 0xa745f44035853a 0xede1db80c08cef))) (q (q (w 0x752343c29d1325 0xe406041d5853a 0xde14e80368073 0xc206fc0df0181) (w 0x3640604031853a 0xa3e14780c081b3 0x3020a3c1470181 0x7a406040098012)) (q (w 0xf261e480c083d3 0x302016c29d0059 0xf4406045238a46 0x36e06d80c087a3) (w 0x3020f1c29d03c5 0x140c1a640c1875a 0x12842578016853b 0x1e1c01f8788869b)))) (q (q (q (w 0x238c17485ca875b 0x29941ec83b50a0e 0x62c18384d3027a 0x9242088431078a) (w 0x9c400885ed117a 0x274209ec3fd0b6a 0xa4c2d1418b8ade 0x10c421b42e98b76)) (q (w 0xecc1c68038860f 0xe3607585030a92 0xecc1de804f0c19 0x3ac07e88308767) (w 0x10c6149822e87b3 0x51408485f10c69 0x20bc43785390412 0x2414286490c4a))) (q (q (w 0x7ac12d80611436 0x9fc1a082f105f2 0x60443982851242 0x18631286831022) (w 0x2e2406a8aeb0871 0x96e2c384d3088a 0x153417280b70bd5 0x16642388acd0aee)) (q (w 0x2de1c4846b0b3a 0xed4172c04b1539 0x3f4418838b086f 0xfa443d85ad01d6) (w 0x116c42e88431586 0x6aa21cc85d0902 0x11144ff41ab81f2 0x3cc0ea851088b7))))))))) (q (q (q (q (q (q (q (q (w 0x2c020eac45d0b3a 0x1ab42b387110cee 0x247458781dd09f2 0x78c00a446b8bda) (w 0x187c29440158a66 0x78e33c867d1122 0x163429c800910dd 0x176c32a856104c2)) (q (w 0xbb417c82f11022 0x11c21080a50682 0x120c24482851242 0x9fc27884f51666) (w 0x1b54528887b0b66 0x4bc31086250616 0x17cc417887303c6 0x2ccc24483aa83c7))) (q (q (w 0x18436a84f109ea 0x163c32787910642 0xa14490834105e2 0x78c13f882f10e6) (w 0x78e557868680c3 0xf72130c5a501b5 0x6dc00b44a18b52 0x27ec252849b088a)) (q (w 0x1274254868a836f 0x58614981608937 0x2e1c5718671017d 0x134c1cb44a9888a) (w 0x12be17c8ae6872f 0x141e2a781cd0a25 0x23b2294c2890631 0x211a2ddc28503be)))) (q (q (q (w 0x217407a85f38b4e 0x19262e087d88c6b 0x22c1da838700a1 0x1461b180e50022) (w 0x115c01885670941 0x33c028837701ea 0x394223859d06c6 0x33e1f484b680a3)) (q (w 0x164a006c4070019 0x12243d343e984f6 0xfac2038376896f 0xd8c2a788cd0772) (w 0x4404584470b3a 0x322c9c05101ca 0x16741dc85ff128a 0xfac0ea80dc801b))) (q (q (w 0x111c2cc83770af6 0x115c0ea85da81bb 0x1a0c0d641d58b32 0x1cc414385950df6) (w 0x7542b085a90fc6 0x37420584330812 0xd8c250800d0a66 0x14420d808b0b32)) (q (w 0x164c07284470022 0x27f400b400d81ea 0xd8c1ce84a51312 0x3940bc8081154e) (w 0x27f2028c00d01e6 0x152457f40dd8866 0x15ec23e80ce835b 0xe2c2e68471076a))))) (q (q (q (q (w 0x3d20eac0810256 0x26c1ee43eb8b52 0x1440ea80f50a9e 0x2a9c07980e502f2) (w 0xfac1b1800d01de 0x11f62bd83dc8137 0x2a9c1f580f5080e 0x8a40b34407801a)) (q (w 0x25a0b3c6070402 0x18bc18583e905f2 0x130427986d50d9e 0x59c02e409790e6) (w 0x16cc04b8791023a 0x1a24205840d0e62 0xf341fd84330812 0x21bc3b987e308fa))) (q (q (w 0x101c1dc853310ce 0x3d40a087430836 0x217404081ad0906 0x5e402881d507d6) (w 0x3bc55380f301ca 0x17604d8363001a 0x1741da838708f9 0x3940bc808107d6)) (q (w 0x2a9c079836301ea 0x129c282400d801a 0x2062d2886880bb 0x25e224844706ed) (w 0x26e1e580831759 0x21c208ec0590311 0x3ac41841678b4a 0x7561c987728313)))) (q (q (q (w 0x1902100c4b107b9 0x2044437811503be 0xb6401682c50a92 0x12c041804d0f6a) (w 0x13ec07c885d0b42 0x3a410089fb08ba 0x343aa805f06c6 0x180c3d8402d8726)) (q (w 0x188c34082f91242 0xb43b9805f0296 0x1ed2100c00d0eaa 0x8a63f1808d01d6) (w 0xdde33e861f1681 0x18840b586170179 0xddc301814b0b0a 0x62205ec285085e))) (q (q (w 0x2f4398808700fa 0xb43b9805f0452 0x21e100800d0eaa 0x2f608a81df130d) (w 0x50c08783330f21 0xc6c141867d0c3e 0x2f440882910592 0x21bc2998731050e)) (q (w 0xecc03e804b009a 0x3fc3da8179071a 0x1d541b180110056 0xc1c016805f001a) (w 0x219c0db885d073a 0x2be41ee402d810e 0xd8c01680eb0892 0x2272016c08710ce)))))) (q (q (q (q (q (w 0x3ac0bc404b8c36 0xe1c1ec404d81fa 0xe7418383b5034a 0x245203ec02d06c6) (w 0xc6c1918791033e 0x77c03582af0e62 0xa1440880bd022a 0x1f8c521805900aa)) (q (w 0x153c43785a1069e 0xe3455380fd0a66 0x3ac42e83b3076a 0xe740db830700fa) (w 0x343aa83630022 0x228c4084055805a 0xc9a035c45d122e 0x1aa043c6810daa))) (q (q (w 0x21741b1805900b6 0xdbc006875513f6 0x6a2035c0110c1a 0xfdc1c78a4f0ac6) (w 0x21ec24a82ff0a5a 0x14242a883ff00ca 0x219c439882f0376 0x12a05ec2850a66)) (q (w 0x204408a81df0cc2 0xf1a025c0bd08a2 0x178440840bd82e6 0x172c4d68103022a) (w 0x12c1fb82ed10f6 0x1dcc43787e3050a 0xe4c2a4854f0836 0x217403583b9076a)))) (q (q (q (w 0x1d541b1801113f6 0x154433802d001a 0xfd2035c4570097 0x19f42b181090c3e) (w 0x24ac2968a4f135a 0x3742bd887b05fe 0x16143b988310e62 0xd8c1c980fd01d6)) (q (w 0x219c0168873105e 0x1d54025848300aa 0x1e4202ac285001a 0x11c4472810314ce) (w 0x21bc408843903be 0x1341c581ad1472 0xe6c142805510ba 0x1ac025802d06c6))) (q (q (w 0xedc1f9893a80ab 0x1543f1854f0a0e 0x12e01683630096 0x30407e80cd1061) (w 0xfcc2b6824701d6 0x3f450a883080ab 0x154035c22101d6 0xb41b1854f0a0e)) (q (w 0xe4c263877280ab 0xb41b1806b10f6 0x158402a87e30906 0x1ac152851280d7) (w 0x20c2035c04b06c6 0xa9402540c181ba 0x3ac07e80c0819b 0x14b40ea40c18442))))) (q (q (q (q (w 0x2a3439880c110f6 0x293a060c4830ac2 0x1a2417f8a610972 0x21ec43384830ee6) (w 0x1f8c14285ef0726 0x20c406e873081ff 0x88407e80eb0b0a 0xd8c06089f101fe)) (q (w 0x1543f18483005a 0x33403585490a66 0x1f4433800d0eaa 0x188c312808680ab) (w 0x204408a835880d7 0x1f63aa8873105e 0x15cc5ca84c503d5 0xbc41ff85610b1a))) (q (q (w 0x9fc490817310f6 0x1a0436a892b0682 0x188c31288910616 0x21cc417861b0c42) (w 0x207a043c2850a72 0x9fc49081c505e2 0xa1429c86810c8e 0x30446c80bc8183)) (q (w 0x42409785fb0c72 0x21c50d814512ce 0x1f415582cb0fc6 0x20c42cd803b10de) (w 0x3ac15282a30ee6 0x21cc417839301fa 0x217400687550096 0xf1a01dc05513f6)))) (q (q (q (w 0x286c0848b9b025e 0x119203ec14502e6 0xcac08e4087977a 0xe1c04b80df05ae) (w 0x16842ce854f0c1a 0xc1c5538227076a 0x15401d8867073a 0x341b180110096)) (q (w 0x159c1ee403b805a 0x11ac1ee40318062 0x25c1c3840f0356 0xec553859d0062) (w 0xc1c1de854f076a 0xd8c0168867073a 0xc425383dc8063 0xea018c03b10ce))) (q (q (w 0xdec496404b87ba 0x25141a34055897e 0x16cc58c815d0b3e 0x43c408879103e6) (w 0x1d540088103022a 0x153c02584b1001a 0x1b545a38380817b 0x514300862506de)) (q (w 0x343aa802d017a 0x6c07488310062 0x1940df8550817b 0x21bc05e87e30a72) (w 0x1d54025803b006a 0x195402340bd801a 0xbd413d86d50183 0x196c51486250602))))))) (q (q (q (q (q (q (w 0x14e403281bf1436 0x1d54439882f0fc6 0x13d420d84a2819b 0x186c31288910daa) (w 0xcf206ec031005a 0x11e4314815b05c2 0x19ec0b68175008e 0x1974486862d11b2)) (q (w 0x7c00e82f9053e 0x20bc06e8b030296 0x1dcc066800310e6 0x12c01a886f017a) (w 0x3401d80310eaa 0x2f645b81708007 0x1ac44e40cd89e2 0x5b4011829e80d7))) (q (q (w 0x246a06ec62b121a 0x18740a5801f003a 0x9cc0ca815301ba 0x20445dc86070666) (w 0x21cc41782f900d6 0x1d5401d80350036 0x12ec25f84b9001a 0xc2d984c10f22)) (q (w 0x1cc200ec04b0062 0xf9413b84330176 0x13dc2a7821b0136 0x109c3f180a9002e) (w 0x75c0ef861307ae 0xc8415a8a3104f2 0x204416a81151132 0x21cc41783630022)))) (q (q (q (w 0x21bc000801b005a 0x3a425d84bf006a 0x13043c884b9075e 0x188430b861b1126) (w 0x243411986250daa 0x1dcc31186810c3a 0xc40258003003a 0x601d800d0eaa)) (q (w 0x181c19982730499 0x26e02585b31772 0x26c40880011139 0x13043c8801d0ee6) (w 0xc401a80030972 0x343aa801b0096 0x1a1c26a40018076 0x27ec11084b10706))) (q (q (w 0xd8c00d800110ba 0x12c01d802d001a 0x27ec22d82208003 0x189c0ac40038096) (w 0xc740d78a3101a6 0x28fc44c806b0e3a 0x186c448853d1126 0x243431186810466)) (q (w 0x2ee200dc1450c3a 0xb9c465401d81f2 0x1dcc00e87910cc6 0x1b5451f85bf08a6) (w 0x186c448853d0c4a 0x40c00d8811028a 0x2174025803510de 0xec01880010006))))) (q (q (q (q (w 0x20bc006875510e6 0xa7c4908ade803b 0x740b982f90d42 0x4439882f0466) (w 0x1874486886f147e 0x189436a86230d02 0x51430d88910a7a 0xec01a81030062)) (q (w 0x217400687550096 0x159c04c401d8006 0x2f2c44282770e62 0x3a401d833d0682) (w 0x266c3aa406b8096 0x180c3984099801a 0x2714129819916a6 0x4542fd881102ba))) (q (q (w 0xc6c04c81130212 0x20bc00885b300d6 0x217401a800110e6 0xec33c801d0006) (w 0xebc258800d0eaa 0x2c0c3c8406b8096 0xc42e806b0133 0x1ae00687550c36)) (q (w 0x248430181130169 0x1dcc17c81450296 0xec417839b00d6 0x217400687550002) (w 0x1ae30d86790006 0xa7c0b98aa10385 0xa14140890d0daa 0x5144d6861d0c4a)))) (q (q (q (w 0x3e404d40a985f2 0x224429e80a90ee6 0xd44378a3f00d6 0x4001885d0096) (w 0x1d54439803b0062 0x2044043882f001a 0x4439882f0036 0x12c01a886f0062)) (q (w 0x1ac448800310ba 0x6e00687550076 0x21e24980bd02e5 0x33424480550785) (w 0x1dcc17c808716c2 0x54c439882f02ee 0xccc13989c5032a 0x21bc01885b30c0e))) (q (q (w 0x74025803b006a 0x20442fb8b9b00d6 0x4240878791022a 0x6c089882f0002) (w 0x343aa800310ba 0xf5c44083c28037 0x17f4087879112be 0x21bc1be800112ee)) (q (w 0x20bc025803b006a 0x2174006875510e6 0x6c25c80310006 0x217400d84b908ca) (w 0x280c03b401d8006 0x13d42aa8a3d0daa 0xb6421a803680d7 0x1ac20d83f90702)))))) (q (q (q (q (q (w 0xccc2568567110a 0x1e441b7881112be 0x13142318103022a 0xe6c2d9801d0a7a) (w 0x17c4304802d06c6 0xdf4417800112ee 0xec01a886f1122 0x217400d84b90096)) (q (w 0x343aa80310006 0x12cc4af8098803b 0x257439880610ee6 0x11d400b40378972) (w 0x114c0b484b303f2 0x2e6c02340618b7e 0x103c0308773028a 0x20bc01b87e30702))) (q (q (w 0x12c000802d10e6 0x2ccc278861b0cf2 0x108420d895d0e62 0x1d5400e86c909ea) (w 0x12e4001885d001a 0xd52000c0310036 0xfac39e824f036e 0x132c0374003933a)) (q (w 0x1924222800309a2 0x12e412784728007 0x11141aa824b01f6 0xc3ed87d50037) (w 0x17043ec80ef0e7a 0xb625c824a803b 0x1f542e0801b0fb1 0x1f3a00dc0030fb6)))) (q (q (q (w 0x12e425e80a516ae 0x22ac3bd824b0986 0x1c1c34188d91396 0x1f443ef85b10e12) (w 0x1cf43ea85c10fb2 0x1d7c00187db0036 0xe0aa8355003a 0x12ba00dc30709f1)) (q (w 0x1f8a00ec3230232 0x169c3f140038006 0xde20f858a8063 0x11ca025c6e90aa5) (w 0x1f5a030c44d0266 0x6a001c0030062 0x6e26985ed03ba 0x97a00cc49d0031))) (q (q (w 0x6d4473403189b2 0x15a415e406b89ae 0x1be2f684db11c6 0x13f42b785ed15b1) (w 0x6d446040778636 0x142d980c509ae 0x1bfa043c5ed007e 0x1ba03bc5b100ee)) (q (w 0xbb40818069033a 0x1dc19e89a515ba 0xdb41ba871d075a 0x1a0c3348891010e) (w 0x15042d887090dfe 0x233c3754069800a 0x129c2f68b0f0ace 0x1de01987c700df))))) (q (q (q (q (w 0x7c0ba84ef0751 0x2d8408b80250046 0x236443f829f1396 0x2244315890d125e) (w 0x19e433d867d0d02 0xdd417c8ae7067a 0x23fc0e08116803f 0x119c43f84bb16c2)) (q (w 0x236414f89cb0446 0x19ec3408891121a 0xc841ba82f90cf2 0x147a011c01f063a) (w 0xdd423382ad0a6e 0x21cc00f86d71122 0x12242114087905e 0x8cc4e5822311fe))) (q (q (w 0x8c04386590d92 0xdd400f8321063a 0x13d200fc873105e 0x1b2411183270976) (w 0x1e2011c4290cf2 0xa2439880798336 0x8ec2b2408784ee 0x1b843768b830732)) (q (w 0x88c27b84890ca2 0x243446c829f1396 0x21c1a1867b0d02 0x7c21480231126) (w 0x21cc417839b0b7e 0x3cc072883105f2 0xfc47d801d0f22 0x219c01980ef0ee6)))) (q (q (q (w 0xa00fc45f00ee 0xd0c18d8903050a 0x5459a4023867a 0xccc30389030ade) (w 0x1e4424184b9010e 0x10a454d84f709ea 0x1a0418588d90b66 0xfc47d839b0cfe)) (q (w 0x2044072883101de 0x117c01980f3003e 0x394418802310ce 0x23ec077877305f2) (w 0x3cc00f8811007e 0x1f1c037845f0066 0x176200ac45f0066 0x7e2d989950c7e))) (q (q (w 0x56093801510b9 0xa011c5a70e91 0x169c402403f8cae 0x1de2d7885080df) (w 0x52c28c8bd70c41 0x14e4038897b135e 0x158437a4087850a 0x26e216839e8133)) (q (w 0x262c2f584e9146d 0x2d62f9885c8153 0xa05dc21d0005 0x4b430c40bd839a) (w 0x336480846e818b 0x34e090812b1061 0x37e42484c10f0d 0x1c4203fc07f0005)))))))) (q (q (q (q (q (q (w 0x86400140fb8832 0x12b424f801281ff 0x45e3d681788027 0x46609682cd0bbd) (w 0x48629b854110dd 0x4ae403800508c1 0x4be26e84e3002d 0xe8a099c5a71021)) (q (w 0x50401a41438366 0x54e2728aec806b 0xc205bc4e3016d 0x11341a54031833e) (w 0x56629c81da82ab 0x199a0b5c5570415 0x4401c416d8bda 0x57e270815e8073))) (q (q (w 0xa0bbc56305f5 0x71c0014189851a 0x6962a58002833f 0xa0d4c54f0005) (w 0xa2c00141ab8a9a 0x23e0478002835b 0xa049c0930005 0x2240014095812a)) (q (w 0x21604280028113 0xa03dc07b0005 0xb3c00140838106 0x6d61658002835f) (w 0xa0dbc1ed0005 0x7c400141bf83de 0x70e0fb80028383 0xa0e3c1f50005)))) (q (q (q (w 0x73c00141c98392 0x2360468002839b 0xa0e7c1f30005 0x85400141db85a2) (w 0x7be109800283db 0xa0f8c21b0005 0x81c0ff4003842e 0x7d6103820283e7)) (q (w 0x143a0fbc4e71475 0x2541dc41ff817a 0x80e0e781788403 0x81e19a85790ba9) (w 0x219c1ff842917d9 0x84e07c88508417 0x26d2021c043014d 0x856421873100da))) (q (q (w 0x78210bc0ab03e9 0xdd4358864311a6 0x126497804900e2 0x180a0f0c5610135) (w 0x8663988215160e 0xb0201bc571006d 0xd41ee421b839e 0x4a40bc40358eaa)) (q (w 0x5e2094cb6d02a2 0x20da10ec12900fe 0xbdc5884221800a 0x251c0e489be8447) (w 0x3ac37b42278ace 0xa1445c422981fa 0x27e211dc53700e2 0x1684066425f8dae))))) (q (q (q (q (w 0x38c15480f1029a 0x117406783b4819b 0x29ec5a58ac306be 0x13213cc45b088a) (w 0xb9213cc2790716 0x8a613c82290716 0x3fa094c0f30251 0x7c2102c0bb040a)) (q (w 0x31e16382c5018e 0xa5c16381b7045d 0x80a0f8c7450656 0x9e646488c70532) (w 0x1fc04480e302f1 0xa0e03d8a6a84f7 0xb8c0bc8189013e 0x3fa074c19901d2))) (q (q (w 0x90c0f640c7818e 0x2b440bc42878582 0x22e22688c50116 0x11a4145c0190dd5) (w 0x16e415c808a851b 0x134c2da8019082e 0x6e008801b0936 0x942045c0af042d)) (q (w 0x27e0e4809f0312 0x7262b481c90a19 0x1fe03f808902f1 0x8720cfc19f08a1) (w 0x80a10bc1db01e2 0x80e071864501e2 0x8760e7807b03dd 0x94627383331389)))) (q (q (q (w 0xa5e38085fb031d 0x20fa151c36f0ab5 0x4ec0f442a5874e 0x67a09dc1b5039e) (w 0x5e20cfc1b5061a 0x172c0e785c701aa 0x7c419682c1036e 0x16a40da8291033e)) (q (w 0x35600885ef00de 0x6d400885dd007d 0x1bc2d489d503d3 0x8d42ae406f81aa) (w 0x7c605e81ee81ab 0x23fc24984910cd9 0x23c0f881d711aa 0x9f414484770e52))) (q (q (w 0x92c27b82770502 0xd1455c83390a4e 0x19a434181db0556 0xa9438388d90e12) (w 0x174c2d887050616 0x1e2047c8370852 0x3b42fa8b2d0312 0x2d24394819b138a)) (q (w 0x236400888530b66 0x16c4382830b0e0e 0x1a9c27b41f18ba6 0x10a42d8870711b2) (w 0x174c44a812703e2 0x169c0478787106e 0x2e52047c06f0b52 0x281425d823f063a)))))) (q (q (q (q (q (w 0x26c5638bcb07c2 0x1cc1e7828914fe 0x212c214808f108e 0x236418585a7106e) (w 0x1c1434188910d32 0x16c438486ff0e0e 0x1bc15583450ba6 0x146a039c5250282)) (q (w 0x8dc1f188ff0806 0xc842f5856f0b16 0xaac1a2831b063a 0x1b02047c4770972) (w 0x15841b780370ab6 0xbb408185db08e2 0x117c04785530566 0x1bfc36b82ab068a))) (q (q (w 0x1c1418587070d32 0x11dc25c84830852 0x1c243348a710496 0x211a0f8c5b30b62) (w 0x19a442981f104c6 0x16c437f88910e12 0x170c346826a83e3 0x8ac201803702ee)) (q (w 0x7c424880b10d82 0x1b74125847714e2 0x169c41b87491096 0x19a434c830b054a) (w 0x1c2438387050d06 0xaac1a285d30b62 0x1be292807300de 0x80c071814d042d)))) (q (q (q (w 0xe5c0a6841480e7 0xf242f682490b6a 0x27543a983fc8163 0x174c2d887090d06) (w 0x3b4386414d80de 0x9f40cb40b18162 0x26141bc858d027e 0x15bc3578561100a)) (q (w 0x239c2eb81e90636 0x17b42d983fd0b6a 0x169440c884d10a6 0x19a431286d70616) (w 0x1c2437f87050d06 0xbb405887490b62 0x174c03785a9029a 0x2c62d3884b106e))) (q (q (w 0x17b403481e91009 0x2c42d489d5108e 0x1a603785a7106e 0x7ba037c42114f1) (w 0x2cb4158818903ae 0x6a058c0110636 0x15a404f401b8bda 0x37c18f80c0813f)) (q (w 0x212440c884d0f0e 0x1c243128b028183 0x3fc13285ca81bf 0x6a405e80bb019a) (w 0x172a066c1db012a 0x145c16085c7036e 0x6d40cf8745065a 0x72c00b413f8522))))) (q (q (q (q (w 0x12cc04f89430876 0x2bc20a6c5b3061e 0xaa42d0828f0716 0x298412e8b2c82ef) (w 0x7c60cc80110bce 0x19d4236813702f1 0x39c0f885970b32 0x7c604984e70352)) (q (w 0x3360ed80cd07a1 0x1a400d813f0279 0xc1200dc5a90022 0x2f401f8287036e) (w 0x4f60da82910352 0x16cc5a4814d0e51 0xc2c38388d90f5e 0x180a0a6c5b10e0a))) (q (q (w 0x1ca45448bbf0b86 0x53442985ef03e2 0x23641858a710f0e 0x1c1c38286830cd2) (w 0x3b43a485b10e12 0x212c29a85a900d2 0x5362d388051092 0x16a40a6813f13a9)) (q (w 0x5ba0a6c5a70f5e 0x5140838665083a 0x11ec53a8045032e 0x1004052848909e2) (w 0x18bc36b88d902e6 0x1c1c34186690c4a 0x1d242d887090dfe 0x206442687af019a)))) (q (q (w 0x1a409f88050a6a 0x1dac42587af0b52 0x27542d38849029a 0x11400d89d4808b) (w 0x1162d480ec8037 0x2012066c5351469 0x1d243d780cd027a 0x211c2d48069008a)) (w 0x1162d3884b0036 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14295834744),(1,8560081975006121230376),(2,139102516093015),(4,15503646772),(5,8707908162163903733966),(6,14295834777),(8,163),(9,1139532216055480455),(10,9334768657760558973001),(11,14631420108),(12,139103322218702),(13,1035946126023270440),(14,391843407708020765),(15,77380587543786437540544565),(16,1589821251701121029),(17,116558434082840),(19,3936223102121072162151465431521208025517309977),(20,1059708713483270558811305730077),(22,122603667464265),(24,9445746396615620681873),(25,139102583947384),(26,1040415084860071989),(27,13577290084191503507529),(28,8560307180824805031988),(29,117111478222900),(31,103366374359080),(32,10551960982613777399815),(33,9961593105865477586959),(34,1035944473064841256),(35,123323420585954960468361245),(36,69952732903821922914033695318264324121),(37,1441218408191868973),(38,14295285812),(40,123709353959577),(41,113260906021007),(42,1860043277463117903),(43,122060220457095),(46,9335047914476721348704),(48,999917328065290387),(52,1035944475950522408),(53,1139537714418778196),(54,900799098364567561),(55,193520556695583),(57,100615582023720),(58,7181353014),(59,14228062261),(60,554657590384801166672232849543),(61,79723788034088),(62,7140101458947501082170802961621017),(63,84122438541352),(64,138553498476640),(65,110510113611816),(66,79723788017704),(67,463924092832391193),(68,84121834528808),(69,8486254462465070981161),(70,110510113595432),(71,500955132131297668840517741263241758629943),(72,1819630178432114717),(73,110510650499112),(74,110511187370024),(75,117112150016204),(76,8744252144078453194832),(77,1657384043480162321),(79,9334899273145271853096),(81,3006815),(82,792313664997628419433094897693),(84,75566645339975892361011286),(88,6288019925843663797169842605711400),(90,14363033686),(91,127008023109833),(93,8560118009300698333224),(94,11073388584),(95,119861063303365),(96,58490575599221848818930295078117539869),(98,968374536943902772),(99,70124486763717618589302824),(101,828762947890700311),(102,544992185599582233),(103,9298167940976811319452),(105,968358042658701432),(106,1657381842846195757),(108,117106981371928),(109,1135024213079326772),(110,15384854802590412783621),(111,207263780560921),(113,10268860468),(115,10537295924),(116,36890397489412015019796282836197081128),(117,14295392308),(118,10537345076),(120,10268745780),(122,14295441460),(123,10537181236),(125,8302016735000147902584),(126,14295277620),(127,8560118003803140194344),(133,14647012049144898576388),(136,1261048031529345031),(139,8523364146484884848772),(140,7932924204995788873780),(141,12617996332615961337863),(142,896320791733747847),(144,15435898953),(145,1013429776952729720),(148,7859141738347757772936),(149,1139528365683712054),(151,14967038156),(152,968361341193584760),(153,12214509622),(157,968374534258720808),(159,9335020875833103777832),(161,68177841971287),(163,1139534963693428788),(167,93702598165046503502168070),(169,118211392823431),(170,69521425950597087592112275),(171,127558852591782),(172,196819493969961),(174,626473225859519980254772060317),(175,8486488666689131241629),(176,75565944255605904046809140),(177,7647018130941633363885791708913672),(178,1751958533391704108),(179,138553901129830),(181,4095636594410358423596),(182,1139534411655798836),(185,193520556679197),(187,4503227306983022787793829290549300),(188,9798992004),(191,1139498674708807752),(194,70125593703468927250251848),(196,97318390079528),(197,9224371936588910051439),(198,1013428127752880263),(199,1819630178432172085),(200,140752186753183),(203,14906410421715883900957),(207,1139511322648936488),(208,127008023060519),(210,15638257704),(212,15638011944),(213,128108608430120),(214,97318524297256),(215,101717107744808),(216,1044959372592611492),(217,712789),(218,101717106917416),(219,100617059360808),(220,138551887863880),(223,96218475716648),(224,127005338427432),(225,127004801294376),(226,1315079681447600132),(227,127005875298344),(228,1139538264241578024),(229,137452846440607),(230,11074052136),(231,100616522227752),(232,11611185204),(233,11074052148),(234,117106041847836),(237,101715093651496),(238,16980386011),(240,1657454961980153873),(241,66498779337621698734383157),(242,463910897484767239),(243,13577299087540454031401),(244,1153060605109108776),(245,32038858770779428822024222),(246,8560118009300832780328),(247,6789194543930004275240),(249,819750800901324841),(250,1035923583015108649),(251,968391031161872534),(252,2515281262251981731506388558430236),(253,436896997912944662),(254,123709756727431),(255,1044959371517657128),(256,8560194582591139160104),(258,574473698252265853157117050920),(259,1040454674124497055),(261,7464553199511656430986061039607849),(263,3800466180030908203081),(264,140752388317374),(265,86320589242452),(266,99139296554613400165466137),(268,60451604183513821673390105),(269,7010591510958326210600),(270,55617340003327623834951720),(271,812186592599899358982828531782),(272,9334953287748799856712),(273,175926021627949),(274,40136201281561),(275,5132024102214527332658780338102312),(276,67707778957748160909017140),(277,1657381843852976176),(278,139103321907359),(279,102266259734690),(281,175942530408493),(283,1657385142991847469),(285,3800358076045517463577),(286,544992736026787920),(288,105015844151461),(289,105016045478050),(290,8560329705973458960519),(293,66526963810377),(294,8191210140077953040526),(295,83021248921625),(296,75566350196562765750198422),(298,436899746758729750),(300,1612464595439247407),(301,1139534415213011106),(303,15237479035874883067945),(304,1135024213079302196),(305,6937351643846444375914259958530073),(307,138552693170260),(309,1819630178432155703),(310,175926021685265),(313,16040902799),(314,7933032301282316247190),(316,6789226065278165614632),(317,84121833865256),(319,175924880678941),(321,53198639737299335484858408),(323,4705987024999377424435598043922472),(325,9445872500154973143202),(326,77380587548292788094951586),(327,10537189428),(328,12282388532),(329,12550823988),(330,12013690932),(331,435579043268515652152937797741997107232772),(333,1139534964633067667),(334,127007083233413),(336,12013838388),(337,12101960385860158988361),(338,1657434621216620641),(339,4612014803742120681494),(340,846777896962129972),(343,279253416688271382),(347,1265545583842869270),(349,4575283464424686731308),(358,101717107744820),(361,118211594543127),(362,101717040627765),(372,124258908332084),(387,123709689569481),(388,76473782525628771802038429),(389,3481969),(390,139100905906228),(391,139100905775156),(393,851282595698409525),(394,1135033558257049705),(395,207263780757529),(396,4058752123908561289264),(403,7140200494150643926110192521371677),(404,6899911046515666501794),(406,12819292332),(407,1135017065582633065),(411,105015575683230),(413,1261038134314082312),(418,1491011),(420,7140101458947501073167453675315225),(422,121510330744989),(423,950348591616016516),(424,16912416853),(429,9335092956520779104415),(430,1459212463857246212),(436,127008023060646),(438,1139537163924217958),(440,2150116177182228783602249391816713),(441,196819494232137),(447,886463599641382996313480216648),(450,29319845718417623491092505),(456,8191322758109539254407),(457,14295474228),(458,9445746396066267529375),(462,123709756711113),(469,119687567288490562035482690),(472,120410818732189),(483,8276203673190378826876190141726749),(485,932334193106534532),(487,12101528030949210136644),(488,7933005276386017091636),(489,1044962122311327951),(490,175930249388061),(494,16912416821),(499,1153060607123661005),(501,14295441529),(502,29319661219451688064376857),(504,7140101464690230811781161137020953),(507,563003285104361501),(510,139103322169534),(511,139104060407996),(521,126457260597391),(522,131406069620886),(530,5679337159514505195038022410952729),(536,806240002354987060),(539,64987622054120955110260871),(541,6420241645857945133108),(542,1585335794821365789),(543,563003284634714141),(545,1008928926104912016),(551,138548666638360),(552,846777897297674292),(556,62870636581019528467644549),(557,118211795869897),(575,1153060607929049247),(576,122609976574072),(578,1589827299619561545),(579,8523364151434700537988),(581,3837283095438648614920),(582,3800466180030908145686),(587,1040449725516685447),(596,1139534415213011094),(601,1139523419156750481),(602,463918595274121238),(603,2150175606465101724096830399414301),(612,12913148744694349021214),(614,138552828133500),(615,140752925188311),(619,139103724904655),(623,8228216247906159075487),(629,435607954788769882470789233889333920063494),(637,14295474310),(639,14698602646),(645,936859236566360199),(651,118209782145156),(654,855785096552194183),(657,138546787024920),(659,1585320400450560031),(660,4058752123908561289233),(661,532377689335602946719101558809),(664,6490633536406168440485859173646340),(675,8302039254097997709509),(680,468396903651024904),(681,66527433310268),(684,1333122118241820708),(685,12101532537847171063878),(687,76168451630362227028426782),(693,436899197472710678),(694,138554371571884),(698,1648378493358686254),(701,139103053717710),(703,131407076245678),(706,436899744141484049),(707,123709488275606),(708,206716306858033),(711,1783483730783207455),(717,127007888842916),(730,139104194666711),(731,990911779084845262),(733,56628540153887),(734,1017933926738911415),(738,100615985504308),(740,69521167687169556727668870),(741,1139514621251829812),(744,14295474297),(745,126457259958377),(746,130856917909694),(752,828762948495392820),(753,1022420481855488052),(754,968374537145335967),(763,1787965337157812228),(764,8191196629828961018006),(765,1823994134176776196),(769,21475328017),(770,1445714860993806384),(771,1126030763625996447),(773,14228062295),(774,959376132909613108),(775,120410952949910),(776,3800466176181677580310),(777,3318031),(778,3350799),(783,3449113),(785,3514649),(786,3547417),(787,3318043),(789,3416349),(791,3547421),(792,3383583),(793,3547423),(794,117658012532788),(795,3252517),(797,58488181990142461536291120857374621727),(798,3252519),(801,3449129),(805,14499618272979467206722),(806,1040455223410835663),(807,1783483730447679532),(809,1819512527466643500),(815,3547445),(818,66527433007112),(820,3547447),(822,307041168527758110209454997532),(823,66525352763417),(825,1139538264241578036),(826,1044959371853865012),(833,3547457),(834,3252549),(835,702645114888028213),(838,3318085),(840,9335052418626105188514),(841,3318087),(842,3023177),(844,3514697),(846,3318109),(847,70126220951341722898841734),(848,14610298737421724516418),(852,1126021964915531887),(853,3416405),(854,140754468700333),(857,21476401193),(858,436899746288967697),(864,262472003637517751443241058334),(866,421967083977700032731452289480930111832068),(870,8191322758108935544991),(873,14647043593583743614985),(875,3383655),(877,8744252144078855471142),(878,66526963793993),(881,968375087236694163),(885,1153060607727730850),(887,116558367105108),(889,1481743658012770352),(896,262463237929012188375112933380),(897,1751958533391613983),(904,119860593524856),(908,53199193144132843315757192),(941,193520556744781),(970,1153045214430617760),(974,130857387614409),(980,37480722203628425615786028),(984,905298849701363728),(990,123314344747336099095494722),(991,436900845800882217),(998,8120664105),(1001,9224444011771643551799),(1020,1387137825308483613),(1037,3579051193653321211912),(1041,140754468716734),(1043,14647012062339038109700),(1046,7464798320405253933122178593194032),(1048,80273342496888),(1050,1585320401255964703),(1069,1139537714419056815),(1078,1639378441399312428),(1086,175925887426591),(1087,1540287703718486089),(1090,76473782525628768177332277),(1096,3383639),(1097,3383607),(1098,1004420928631373854),(1099,1315075283132653581),(1100,34088551653398),(1102,153937466810393),(1106,51682885181462),(1107,8486042753695333408793),(1109,118211795476633),(1117,227054990057503),(1119,3579082721601706713110),(1124,828762948696793238),(1127,123710025072760),(1130,1396149423549374502),(1132,3514721),(1133,2892097),(1137,140754468831420),(1139,139103322210492),(1141,32989040074774),(1143,84118277095452),(1144,257520848090832956003411238920),(1146,1585320401255981085),(1152,7933005284632488460420),(1155,21476401200),(1157,1044947826982305928),(1158,3416373),(1166,139103322153148),(1168,21475328041),(1170,127558516768877),(1171,1044959372659728548),(1175,3449161),(1178,140754468847838),(1185,1139531116677685405),(1186,1139538264241840329),(1187,1139538264241840292),(1193,193520556802121),(1196,436899746288967688),(1197,153941761531912),(1208,3984965147614998298672),(1213,436889300727308313),(1214,328796859336409105),(1216,436899746758729736),(1218,1396149973036507155),(1223,21542150166),(1224,34088081891350),(1231,1044945627622998097),(1237,554659404659050867546205044872),(1238,32988570263574),(1239,328789163828887577),(1246,123709756727494),(1249,968374535333118072),(1250,75566350228091811432489110),(1253,1585320400316342301),(1255,47832782790687),(1258,16913170553),(1268,137453853196399),(1269,116558702772359),(1280,1004420928095117432),(1282,66527433293872),(1289,1040453574143418569),(1293,153934379556869),(1298,1040449725718405270),(1303,175925082054687),(1304,1819512527802261548),(1309,999917329072046230),(1310,436900846270357512),(1317,1126026915335233695),(1318,1004420927825969182),(1322,999917328870326343),(1329,1153060608264618190),(1336,170427993546777),(1341,14698602694),(1348,1657384043480358929),(1353,202866405638224),(1354,4058752123909836505136),(1355,8560194581487600410695),(1356,1139548159443697837),(1357,1585320400987488287),(1359,1657421977034260584),(1361,120960709206212),(1362,1279107512498880541),(1367,120960574963845),(1372,175925551824927),(1373,175926021627933),(1376,436899747228737567),(1377,1139528917520589001),(1379,1657385142991790097),(1382,1044962122311262409),(1385,188029843726358),(1392,1062977069704093860),(1393,118211594543254),(1394,127008023134415),(1397,122060220809351),(1400,8191322758108935348359),(1402,1612380483202383975),(1404,1139534415078768836),(1406,139104060448988),(1409,153937466613785),(1412,1657385142991847465),(1413,1914090322020401200),(1414,170434436251703),(1415,139104060448981),(1425,6493907013966452818001),(1426,25233924169),(1430,105014904504479),(1431,3837359667077876072456),(1439,66527433007126),(1441,101717040627753),(1444,911230263721344437424438910993),(1452,69521425950597087591841926),(1456,119687567288493311217205314),(1457,9297983259302731743356),(1461,8523395679382683246727),(1464,1153060609606516909),(1469,1540282755446136851),(1472,1126021966526398639),(1473,13504412838869617721399),(1475,1139534415213011140),(1476,1139534415213011077),(1480,1842030525804879918),(1485,15089828501747556081668),(1491,99135754491495030840434713),(1510,1481744757793030224),(1511,21475328045),(1514,140754468593854),(1525,436900845800726553),(1528,127558852468911),(1533,1130507972356915350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610841 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa442986730861 0x281417682ff0bc6 0x3fc1028277037e 0x6a405e80730176) (w 0x25442585350f5e 0x1dac2d481db00d2 0x7a2034c5a7008a 0x90c0f740738bda)) (q (w 0x93c464413d857e 0x2944028291036a 0x37c02a88f50f0e 0x1dac40c884d02e6) (w 0x236437f87090d06 0x15629a85b10e0e 0x2274402807313a9 0x1c2431280551092))) (q (q (w 0x11403487490b62 0x211c42585a90a6a 0x81200dc5a70036 0x1e1a022c0ff00b6) (w 0xd9408b40559606 0x70c1c481ab0402 0x73414e405b86d2 0x8bc225829b02f2)) (q (w 0x6ac4a281c9002e 0xda40e081c30a06 0x1ce4f4858a80d3 0x1a208bc0bd0361) (w 0x1a60d58503159a 0x45e28181a5022d 0x71c0cf832d0581 0xa2a0a6c291036a)))) (q (q (q (w 0xa320b7c4d30bda 0x13d20cfc4d30bda 0x5cc0528421097e 0x16406341c191ea) (w 0x6940ab869f009e 0x6a02cc1c70a06 0x45a063c5a90012 0x45e00d805b0b52)) (q (w 0x10142ba80a30991 0xffc13e85610b16 0x1e1c10385cb105a 0x19a446c830b14e2) (w 0x1c1c38284830972 0x2c9436e824b0e12 0x145400884290a82 0x31c402845f0036))) (q (q (w 0x169c42481170e92 0x20da051c5a90b66 0x6c00880a300d2 0x2a6a034c9d50b4e) (w 0x1b2437f8ab90b12 0x53440288bb0cf2 0x28e2d3801b0b52 0x70447782630e91)) (q (w 0x1a0c334889111b2 0x2c9438486ff0e0e 0x212440c884d106e 0x5841174117908e) (w 0x13840c88a4b0b9e 0x14343398017165a 0x140c05e8945159a 0x16cc00881170356))))) (q (q (q (q (w 0x6c2d4814d100a 0x1a442380a30f0e 0x1a64ea85a71092 0x28e32788270289) (w 0x1a4008819f13a9 0x273c3c341178036 0x64035835b05da 0x1a400d801109ae)) (q (w 0x45c42380c7100a 0x162a00dc9d50b4e 0x16cc2b085690316 0x2fec045805280d3) (w 0x4e412882750326 0x11c41b7825e80a7 0x14e199805280d7 0x17ac164826f03e9))) (q (q (w 0x21b42c6408b823a 0x31e2b786df1612 0x2bf208bc4b3002d 0x241c161411d8ace) (w 0x53614882cd025a 0xc6c0b280c70bd5 0x31e142834104fe 0x8fc0abc2590cd9)) (q (w 0xb742f5856f0b1a 0x150c49083410636 0x20d42124161850a 0x2bc20b2c75b00de) (w 0x5e20c5c1791202 0x4bc0b0419195d6 0x5862d981690966 0x1a0c1a08701167d)))) (q (q (q (w 0x7d20d5c5b10e12 0x7ac2f2825313d6 0x286c13f81ab0f0e 0x10a441b81610ed6) (w 0x24394882d1096 0x1d245a482ed05ba 0xa440a687cd0682 0x1b5c46c830b0b52)) (q (w 0x1c1c38286830c4a 0x21342d887090dfe 0x212440285431032 0x214c2d9801b050a) (w 0x5ba0a6c5a50b4e 0xff20b0c5b5082a 0x1c2434189d50d66 0x6c0a685430b62))) (q (q (w 0x8fc21382ba829b 0x17ac2b7858d1612 0x225418d831d0642 0x1a0c1858ab90682) (w 0x28142d887090e0a 0x5342a188530b66 0x6c2d382851092 0x15e40f9416f8b4a)) (q (w 0xda42a48503048a 0x238a0e6c3610f3a 0x212c2e581df0db6 0x67c142856f04e2) (w 0x214c2f685b507fa 0x5342d385430022 0x16942d4816f0036 0xbf419280c0829b)))))) (q (q (q (q (q (w 0x1f341a087870ed6 0xa1442385c501da 0x1c1c46c87090d06 0x150c0a685a90b62) (w 0x23ba060c01b0b4e 0x213406088050382 0x1a0c42488471032 0x16c438388d90e12)) (q (w 0x169c2a1814d0b52 0xb740ab40c18036 0x10ec0e5811682af 0x6640af81570462) (w 0x1b5c008851500aa 0x1a0c1a0831b0dfe 0x1f43b58b490e52 0x1894423884d1032))) (q (q (w 0x20b421488370e12 0x16cc2d48a0505da 0xc2c38388d910a6 0x150c0a685b10e0a) (w 0x6c14280c10e92 0x212a02ac5a71092 0x169c2d480550012 0x15418b880480ab)) (q (w 0x150c06087490b62 0x169c0a688470036 0x1c2431283f080ab 0x150c2d8870711b2) (w 0x2124060874900aa 0x211c00d8819109a 0x6202ac5a7029a 0xbb418d88e717aa)))) (q (q (q (w 0x1c2434189210682 0xa142f685430b62 0x6c2d3805510a6 0x2cb43bf40198b4a) (w 0xfac00c401b865a 0x2b0c097869080ab 0x4dc1c8407d8022 0x1a82060c44509f6)) (q (w 0x40c08584730546 0xd143bf8527028a 0x189423b845f00ea 0x1c1c46c86990e12) (w 0x92c25c816300ce 0x10a45928019088a 0xdcc36041179012 0x55e2b7858b07c6))) (q (q (w 0x11dc21485d3068a 0x6c1868a9882bf 0x45c0c0815f0bd6 0x120c25c86d70616) (w 0x1b7412586ff0e0a 0x202c4018741164a 0x4422f880900ea 0x16a42d985d300aa)) (q (w 0x156c28c88d48037 0x162c19381f90cda 0x9f41ff8561006e 0x154c025834105da) (w 0x8f42418477011e 0x16cc2df84530496 0x1c2433486830032 0x236434c86ff0dae))))) (q (q (q (q (w 0x16c4382830b0e0e 0x45e3a780378852 0x193c31e8827029d 0xc842f5856f046e) (w 0x194a0a7c31b063a 0x12c2fd827d0d8a 0x53c4c285530682 0xdc0b1806300ce)) (q (w 0x16cc00c84450852 0xc2c38486690d06 0x28ea0a7c5b10e0a 0x57e1b783a112b6) (w 0x16a41a2814f022d 0xc2c15285ef0036 0x174c02a85b10e0a 0x13d4047823c822f))) (q (q (w 0x1c1c46c86ff0dae 0x23e2d887050616 0x1a4c047842106fd 0x15bc1c98769032e) (w 0x117c18d83210bd6 0x642d986ff0dae 0x1a0c382830b054a 0x2cb2047c5b10e12)) (q (w 0x162c2b785eb1532 0x8f424183ff0ac2 0x1c1418585b30022 0x146a0b7c7850b62) (w 0xdbc0b7819f8b06 0xbb4159810308e6 0x29c404785530682 0x111408b883d0e8e)))) (q (q (q (w 0x17bc00d85a90032 0x1b5c38486690d06 0x174c02a85b10dfe 0x29345388746822f) (w 0x45c25c84f50852 0x1c2433485ef0036 0x1542d8870711b2 0x8dc05141178ba6)) (q (w 0xc7419085eb0ade 0x139c43185b30636 0x65c1c9876e82df 0x26141a085fb04fa) (w 0x58c031806702de 0x18943348683088a 0x218c382830b0e12 0xab40a2416f89ce))) (q (q (w 0xc6c2f5856f0a42 0xd020e0c4e70b66 0x5bc0af81c1033e 0x1bfc36b86250032) (w 0x19a4538878b09ce 0x57e2d887090d06 0x45c430883b0e9a 0x16a42e98055068a)) (q (w 0xda08bc5ef0036 0xc2c15283450b52 0x1d3c2e985b10e0a 0x5e201bc0550e82) (w 0x113a042c07b010a 0x1d8a01bc055006e 0x6c40984950ba2 0x17a200dc0190dba))))))) (q (q (q (q (q (q (w 0x12e423b831b02ae 0xbcc1df849882af 0x1b0c32781970992 0x1b4c2fd827d0d72) (w 0x26142a983410096 0x92c23b801908a6 0x1a0c538806700c6 0x12e2d887090cd2)) (q (w 0x53c025815702cd 0x58c00d8a710b52 0x1b74214824b0972 0xd1400c844508be) (w 0x1b5c3848669022e 0x1c1418582a50dfe 0x6e01b85d30b62 0x23c2088b0d1475))) (q (q (w 0x20f400c8a63126a 0x19a44018a71149a 0x6e42e985b10e12 0x45c00d87470b52) (w 0x57c040401b80aa 0x20ec43083450b52 0x174c02a874d1012 0x20c1da401b8036)) (q (w 0xd34067890102f2 0x111407e845d01d6 0x16a400b835f0022 0x116c03e85ef099e) (w 0x156a00dc0190036 0x3e40fc851714aa 0x1d4222845302d2 0x4fa01bc45f0556)))) (q (q (q (w 0x1162025c0110b52 0x21428b8561153e 0x15f403084730612 0x16cc00884450822) (w 0x9a406440818ade 0x5c2bf80850142 0x206139808102aa 0x982025c04b0035)) (q (w 0x12c00c85a90276 0x41414b401b8036 0x5e405082828097 0x20e0cc80f9002e) (w 0x2a047c0110c19 0x5e2005c0170ace 0x13ac0a240c981fa 0x4ec37180c8820b))) (q (q (w 0x36a064c1c7036a 0x2bac02641178276 0x53e2d48019088a 0x20220aac01104b5) (w 0x53c26984b90496 0x57e079817882af 0x22620b1c24b0e99 0x1e2a0b3c10d0646)) (q (w 0x134c25c81670496 0x55c0b1814f09ce 0x53c26984b901ea 0x4fa0abc5a90032) (w 0x16a40ab81170022 0x6a08bc5a50032 0x53c26980190192 0xb6016814e8037))))) (q (q (q (q (w 0x134c01680550e99 0xb608b866f029e 0x36448080cf086d 0xd7c075845d0726) (w 0x3d43a380fd1586 0x134c00c84450b52 0x53c27184dd002e 0x200a02ac011005a)) (q (w 0x1542d4801b02ce 0x6e0a7802d149a 0x286c244810b0755 0x13d41c98769167e) (w 0x1c1c31288d909e2 0xf5c25c85b10e12 0x20fc40a8a4d002e 0xb402a85a90036))) (q (q (w 0x53c271801909ba 0x5e200dc01b0a86 0xe4c0678901086e 0x2b0c1af845d01d6) (w 0x11142d4801b01fa 0x137400b84d30032 0x6e008814f09c6 0x20ec2d483930451)) (q (w 0x53c269802d0036 0x23641a4401b8032 0xb633e86810c3e 0x156341865f0465) (w 0x250c52582270e21 0x140c1e985b309ce 0x16f400b40c98022 0x7245f88227045e)))) (q (q (q (w 0x33e008850307a6 0x28f206cc2b70289 0x210c398806d0856 0xc8c4c7818e8217) (w 0x20a08bc69d021a 0x14a418c873104ee 0xc6c12640839086 0x2d64209800f0106)) (q (w 0xec410981311476 0x15c408b879109ce 0x1d5403e887310de 0x3e1fd885101de) (w 0xc8c03788db031d 0x5c2b383088107 0x1e4427383b1040e 0x21cc276800f0106))) (q (q (w 0x1a741fd88510b66 0x2e445e7400f8022 0x1a0c0c783250e06 0x2b1a041c06f0daa) (w 0x3a439882150d2a 0x4e4366856f06de 0x111400788110c0e 0x84c27388430b66)) (q (w 0x1afc34e80830f22 0x3bc3aa807d0d6e 0x3e008885110e6 0x3c29980c90241) (w 0x1afc34e80830f22 0x120c0fc84990d6e 0x20bc43981690b7e 0x16bc428807d1086)))))) (q (q (q (q (q (w 0x20e0868898801f 0x1e441d880c1002d 0x1204077875502ce 0xde1df80368193) (w 0x1be419e80691109 0xdc34d86990d06 0x210c2d9882f0b7e 0x441eb848100fa)) (q (w 0xc6c37c807280d3 0x16fc01b80690d32 0x1f442185b3105e 0x20441eb848107c6) (w 0x10a400783d70192 0x16bc428807d1086 0x14cc0678120806f 0xf5c0648811006e))) (q (q (w 0x1f44218483001e 0x2c2007c5af10a2 0x17e403d82830482 0x4c40508b59138a) (w 0x3040cc80f9002e 0xb54538879109ce 0x16cc07787551022 0x1ec4d5403780fa)) (q (w 0x13ec0be81ad015a 0xf142b383ff0612 0x214403e85b309da 0x102c04040698022) (w 0x9f4053407380fa 0xd0402081870c26 0x1cc2f5831b031e 0x120400b80c10f22)))) (q (q (q (w 0x16cc439803700d2 0x1b5431986690d06 0x10a427a86cf0616 0x1f408580b91086) (w 0xde42880ef0eaa 0x221413e816b0131 0xcf41a0822305de 0x13d436a86830b66)) (q (w 0x1a65b584fa8083 0x121a039c44509ce 0x71c28b82c90532 0x1e4419188110426) (w 0x1454020831b00e6 0x210c2148445006e 0x2a01bc85100fa 0x14cc090850307a6))) (q (q (w 0x11d423b8479006e 0x1f4421800f0782 0x2e2d788510906 0x512007cae3017d) (w 0x189402a8abb0e02 0x1e4436a80670d06 0x12e427384f5147a 0x3a01bc82f10e6)) (q (w 0x117455780d309fe 0xdc236400f888a 0x2abc00787550d0e 0x1dcc03e88430852) (w 0x210a01bc851088a 0x5e2020c1210002 0x1ce22280e5092e 0x120c3b9848f006d))))) (q (q (q (q (w 0x694286400b8016 0x2e00583dc806f 0x210a03dc4e509bd 0x12e403ec07d17d6) (w 0x20600585ad10f6 0xf7c1f186f3174d 0x130c2a2828503f2 0x2c03e84ef097a)) (q (w 0x16b443d882f10e6 0x204509884308a6 0x1a43c8407d90de 0x1114437808100fa) (w 0x21c00540698ee6 0x1a600080691086 0x1f617c82251085 0x50403e81e31449))) (q (q (w 0x210a03ec169088a 0x2064378001010e 0x2c241806900fa 0x15c43d4406980ee) (w 0xc2c3fc85951612 0x248433d867f121a 0x14fc17c82850852 0x1dcc0008843105e)) (q (w 0x124c244886f01de 0x3bc557877300e6 0x2c2418851088a 0x2e03487550b5a) (w 0x2e005845300ed 0xbb4367830b0415 0x151427687bf09ea 0xc4404f40698852)))) (q (q (q (w 0x14e273805280e7 0x1f655184d10a8d 0x2c433815510a1 0x1c62005c5af07ba) (w 0x23640b24099835a 0x96012835c813f 0x2861ab80671035 0x1cc4036842b1301)) (q (w 0x19c298406d9086 0x1540a58111020e 0x1894341842904aa 0x219c42189530daa) (w 0x29e0058873105e 0x29c056c00100ed 0x3441b840a78eaa 0x9540a5825705c2))) (q (q (w 0xcf411981710686 0x84c07440b185f2 0x2e6008845309ce 0x19c05c804b0f21) (w 0x1540a58103007a 0x2c43b9806d04aa 0x1a0c312865f0c5e 0x210c21489530daa)) (q (w 0x2c439882f10ce 0x29c05680771022 0x1c44ac403d8eaa 0x219c01e80011086) (w 0x2e03b800b0eaa 0x172a01ec011045d 0x441a7404b8022 0x1b600883ca80ab)))))))) (q (q (q (q (q (q (q (w 0x5b2053c0110875 0x440ae40b18022 0x3060088b2c8173 0x90a064c0110dd5) (w 0x4408c40cf8022 0x3a6008813c81a3 0xca207cc011050d 0x440c5410b8022)) (q (w 0x460088160822f 0x1dc5c486870951 0x13ea08cc3dd0016 0x2144222807d15d6) (w 0x4642d7800b0956 0x15ec2db400b87ba 0x1f62228ae30c1e 0x23aa08cc0e500fd))) (q (q (w 0x3c3c8857b05a6 0x2c42884451156 0x4a09ec5af05f2 0x11142e4800f15c6) (w 0x16bc005812d10a2 0x1dcc1ee813d1022 0x3c572857a8027 0xf740058851088a)) (q (w 0x1da007c0130b5e 0x36005800f001a 0x1fa007c8eb0f21 0x2142009c15101c2) (w 0x16bc006800b01de 0x360a9806c8017 0x156a02ac44d00a9 0x1b61f183db179a)))) (q (q (q (w 0x386005803510b9 0x45443784b51085 0x21743aa8811025b 0x38600080e10016) (w 0x16b4005887b0066 0xde2818036827b 0x2c42e803510dd 0x2d842428046806b)) (q (w 0x122c03386d31736 0x10a425a84930212 0x15bc036404786ea 0x12ec033c60703f2) (w 0x184424687910972 0x114c439882f03f6 0x16cc1ba85150082 0x12fc033406d90f6))) (q (q (w 0x1e4410784b90976 0x20bc023806d021e 0x1454020845310e6 0x2c42e83750852) (w 0x254a023c87b0b66 0xaac4178047004e 0xdd421485150082 0x16b4421800b10ba)) (q (w 0x4f401a860b0002 0x9e3aa800b10ba 0x12e400588a510b9 0x129c3c880c9021e) (w 0x2c42e85ed045a 0x38401388670eaa 0x18141a1402787ba 0x2174013860a806b))))) (q (q (q (q (w 0x3940af40278016 0x140c49285908083 0xf3c4378b83034a 0x192c34286e7004a) (w 0xa7c4e581bb16c2 0x2434497830b11b2 0x19f433f86811126 0xa241a186790cf6)) (q (w 0x204417c8873105e 0x2c42e84bf0976 0x9622988430856 0x1e40c981890181) (w 0x13b4020819b0156 0x9c00a84b902d2 0x6cc42880250e62 0xf74005885d1086))) (q (q (w 0x56c2448174802b 0x37431b829f112e 0xc7414085fb0c9e 0x2dec08d86270642) (w 0x2244135833d0686 0x1b24341865f0c5e 0x10a427a86d50d96 0x21cc417801505f2)) (q (w 0x217442188110302 0x15645c140158016 0x192c3d486e7037a 0xc2c46c81e71396) (w 0xfdc01a88930c86 0x19e433e867f0d02 0x10a449082850a8a 0x20bc25d84bf05f2)))) (q (q (q (w 0x2174421881110e6 0x543df80150016 0x214200ac2f91086 0x6bc13c81b301e6) (w 0x16cc3544025824a 0xfdc185887b03ce 0x10a449082850cfe 0x9c17c8015004a)) (q (w 0xd6005885d1086 0x9401a84b90f7d 0x21744218027002a 0x48200ac2f90016) (w 0x21fa012c84300b2 0x2244421885d0982 0xd402c886e806b 0x210c2148a9b0d92))) (q (q (w 0x1e4400e8811035e 0x9c005885d002a 0x543c884c10f7e 0x2c42e884305f2) (w 0x2c0778032802b 0xf7401380150ee6 0x1102000c0770002 0x14043ca83e70246)) (q (w 0xe541ee8015894e 0x214400e8791033a 0x219c005885d0366 0xf7201ac0270002) (w 0x20443b980350bda 0xf7201ac00110ce 0x67401a839b02fe 0x21743b9801d0f22)))))) (q (q (q (q (q (w 0x20440008867004e 0x1dc01380ef0016 0x940f08b0e803b 0x210c0d7867f0616) (w 0x4433801d0016 0x71c085400b804e 0x247400f86ad0626 0x2c136831b0bda)) (q (w 0x1dcc17c81af094e 0x219c00e802710a2 0x69c39883dd0002 0x9c42881af0252) (w 0x4640008867003a 0x1fa005c02710a2 0x68c0098129023e 0x443388510016))) (q (q (w 0x16bc013801d035e 0x9c000886700a2 0x2c3c1ee400b80ee 0xc2c2a2809b0ac2) (w 0x443389210cfe 0x52005c2f90016 0x4e1ee85ed03ba 0x1dcc0058731034e)) (q (w 0x443380271086 0x68c009400b90a2 0x219c01388510016 0x605685af0002) (w 0x4245cd85f7078d 0x83a005c1730226 0x4d40bc40138852 0x2bc01e401584f2)))) (q (q (q (w 0x62d48000803b 0x1db200fc36d10e1 0x5e2012c775000a 0x6c42f402796d6) (w 0x10600d8854806b 0x2162023c12b1025 0x88441c40518286 0x19e0d48ae080b3)) (q (w 0x25a036c00101e9 0xf42ea82e90aee 0xffc54c85670182 0x1a425c82070096) (w 0x428185b309da 0x232407e8b6280d3 0xd203bc0010522 0x1e60368757019a))) (q (q (w 0x7c2cd832f167d 0x45422f80bd00f2 0x40368757006a 0x1e42a18b3e80f3) (w 0xd40368757022a 0x94032800a80f3 0x6d41c98b3f0cca 0x37c46c879300ee)) (q (w 0x2418a85b10e0e 0xd422f8079008e 0x1b443b88330eae 0x73c065400b8002) (w 0xbb406d833d167e 0x1c2434181b5007e 0x11c00483150b62 0x1d5c01a845f00f2))))) (q (q (q (q (w 0x36a012c00100da 0x40c087855f0a16 0x41b1806d0eae 0x17c56983b480ef) (w 0xe7418380770292 0x94337884506c6 0x1c2437f86251122 0x11c00483150b62)) (q (w 0x21a401a845f00f2 0x403687570016 0x1400d874a8017 0x3aa012c06d0016) (w 0x1a340cb40358002 0x8ac201827d043e 0x13203bc173014a 0x162a026c0010276))) (q (q (w 0x2a42b7851b152e 0x1e2439580c10126 0x1c243348a711512 0x1c1418586ff0dae) (w 0x215400285350b62 0x159c2cb859d15f2 0x61449385610ad2 0x1641b181a900ce)) (q (w 0x6c01280bd08a6 0x19e000800b000a 0x1db203cc0010725 0x13d423b807900ee) (w 0x207422984290dba 0x1c243418541000a 0xc2c38388d90d32 0x1caa03bcb250e0a)))) (q (q (q (w 0x11fc30180170062 0x24742f6811d05da 0x1e2403b885500ba 0x1c24334868314e2) (w 0x2c0338005164a 0xc600d8051004a 0xa4405e81a901f1 0x176000803f036a)) (q (w 0x14ec2a980cb167d 0x12c0db805d00b2 0x6d401f801f05da 0x6c01880470012) (w 0x40058453004a 0xdac03d8026804b 0x286c0514027888a 0x1db416e82fd0642))) (q (q (w 0xa141c987cd0682 0x1c243128683103a 0x143a585430b62 0x1b401280510002) (w 0x7aa018c01b0016 0x9fc50d81ab02b2 0xd0416e80790eda 0x1a0c40e82850f9a)) (q (w 0x1bfc36b87090c4a 0x7c00285430b62 0x9401880470012 0x1b400580050e96) (w 0x16000801b00a2 0x1b43aa400b90f6 0x3f4098401f800a 0x59c3c8800100fa))))))) (q (q (q (q (q (q (w 0x2c00f804d1022 0xd9c0c64025800a 0x2e245c380eb1062 0x76425b403190ce) (w 0x260417882fd0806 0xa14112897b135e 0x1514214807111e2 0x2040048811008f)) (q (w 0x20bc43980790ee6 0x94002803b1086 0x140188001003e 0x2e000800b088a) (w 0x95431184930051 0x5200fc115113a 0x3f400f8811036a 0x12ec260879101d6))) (q (q (w 0x20bc4398013097e 0x210c21480790ee6 0x7a009c0010076 0x204408a81fb0ad6) (w 0x10a4009886f0012 0x20bc43980790ee6 0x1b43aa803b1086 0x4002800b10ba)) (q (w 0x204442d88a68027 0x47402581e9119e 0x219c253891d0bda 0x1d5401d88430026) (w 0x21ec005885d00da 0xe12009c001000a 0x2403488110906 0xfb43c8808710de)))) (q (q (q (w 0x1d5401d88430852 0x21ec005885d00da 0x560008013000a 0x216c33e804910dd) (w 0xbb402588cf1242 0xa142a2891d023a 0x4c00a8867094e 0xec421882f08a6)) (q (w 0x2c42e806d0eaa 0x16000800510f6 0x2e00086350e95 0x1d54009c5a50009) (w 0x407e401580da 0x400981d4803f 0x9c19b8210804b 0x3ac05f812f0ada))) (q (q (w 0xdc1e981ff07de 0x142df8503034a 0x412013c001017a 0x1b54341862503ca) (w 0x9421f843d0642 0x16fc2f7802710de 0x5443982ab068a 0xec4218429000a)) (q (w 0x9e000801310ce 0x161c0818131001d 0x1dcc00f800505fe 0x4c42e80270726) (w 0xec096400f8002 0x400a800f0026 0xa242b78b0a804f 0x1cc42978621085a))))) (q (q (q (q (w 0x17c042804f0292 0x91c01c81c30006 0x15841f7856d01d6 0x140c0d2803703fe) (w 0x2f400285bf004e 0x5401d81151086 0x3e0008013001e 0xcec08181f70f21)) (q (w 0x1b541b786250292 0x12542a28953165e 0xec4218071000a 0x21740128015001e) (w 0x8ea012c0010026 0x161c09887910646 0xec421800f002a 0x21740128867003e))) (q (q (w 0x26f2013c0010026 0x193407d81fd011e 0x94433802710de 0x4009885d088a) (w 0x1e41538772804b 0xec4218025022a 0x54002800f0026 0x33c28e400f8002)) (q (w 0x73c0da81ed01fe 0x7c28b40258002 0x33c10e401f8b0e 0x9429982190436) (w 0x2174176883106ea 0x13401f803501fa 0xec42180bd036a 0x2044004886f0522)))) (q (q (q (w 0x400a8013001e 0x21bc4218087004b 0x217400f88670012 0xec00a800f1022) (w 0x75200fc0010026 0xa14024867d07aa 0x14fc417800508a6 0x244378843004a)) (q (w 0xec00f800f1022 0x1600080150026 0x76c007c0230ea9 0x812009c001000a) (w 0x110a00ac1790112 0x15c1dd890b0186 0x5405d80ff008a 0x16c0d4809507a2))) (q (q (w 0x5600080bd01c6 0x7e42885ab0a45 0x8e0008005029a 0x7bc0df80f102f1) (w 0x2f4071859504ee 0x2bd40f740258002 0x405e82770b02 0xcfc2b787d2804f)) (q (w 0x12c0128027152a 0x1b5434185b305da 0x1b3c18586c90dae 0x9ec408886f09ee) (w 0x21440768773091e 0x92013c001000a 0x51c288803d0ac2 0x178c149845506a6)))))) (q (q (q (q (q (w 0x48413d80270552 0x1b3c18586cb0d56 0x3b43b9848f09ee 0x10a40028851017a) (w 0x6940d840258002 0x210c01180250a06 0x13b40028015029a 0x40058013017a)) (q (w 0x3b2005c005001e 0x1400c400f8002 0xe2453d87108027 0x5643780b7039a) (w 0x7e0008005003d 0x1dcc33c86f1018d 0x139c093800f00d6 0x16cc29c85bb0f22))) (q (q (w 0x2c00f85bf002a 0x21743aa881110e6 0x3c3b940158026 0x10a43aa852307ee) (w 0x31a00fc0011086 0x3c3b9848f1526 0x21cc55c879109ce 0x21442a2828510ba)) (q (w 0x16fc4218429000a 0xc3c3b9400f8b66 0x427b882d091e 0x19fc340830b11b2) (w 0x10a400f85b3001e 0xa1400a88430a8a 0x4c42888110eaa 0x182a005c0050016)))) (q (q (q (w 0x2c007c0050026 0x56059824c8017 0x39c2ce80f70321 0x1ec4001401f8002) (w 0x36413b828903ae 0xe08683231322 0x3040538b81002d 0x5e00085b31286)) (q (w 0x139c00f89470392 0x21440d9887b10ba 0x16ac00080bd000a 0x1442880030f22) (w 0x204400081a9017a 0x11b200fc0130016 0x1542d140238b42 0x11b2012c0010cea))) (q (q (w 0x6a401180250b3a 0x2174273887b0b66 0x8e00288510366 0x9540468365133d) (w 0x960d481030262 0x217401289eb0045 0x1dcc24781410366 0x1e442d5800510a2)) (q (w 0x2f40d4801f0006 0x204400288510016 0x642001c0010026 0x143c33a83611402) (w 0x684437401f8002 0x43419185bb055e 0x29a011c28510ba 0x5dc0e880c1002a))))) (q (q (q (q (w 0x8c3c884e7026e 0x21741878b43051e 0x1442881b310f6 0x2c0a080031022) (w 0x8a00ac0010026 0x188c04f40239582 0x21442d58014804b 0x2c8a00ac013000a)) (q (w 0x17ac057897104d2 0x1444060803d0ac2 0xac0178533028e 0xa4c08b801f06ca) (w 0x178c15485a1052a 0x2174273887b0b66 0x400288510366 0xbac00e8194803f))) (q (q (w 0x4c4150810101ae 0x7c0e881d30182 0x21ec2d98773091e 0x21440d9885d09ce) (w 0x2a9200ec001000a 0x19ec08181950c56 0x24844d680c1015e 0x74176830d0096)) (q (w 0x1cc45a1828509ce 0x123c01187910b0a 0xc0a080150ee6 0x217443d800b1022) (w 0x4c00288510366 0x1442885ab0002 0x18543de40038026 0x1b540c1806f0086)))) (q (q (q (w 0x36430d86250c62 0x25f4191810d028a 0x2ae413e8323021a 0x1e444398345005a) (w 0x2c00188431022 0x22fc009800510a2 0xa0413e866d05be 0xb4191887d1572)) (q (w 0x21441a28791021a 0x210c4088873000a 0x4c0b4800b0006 0x139c00b40158002) (w 0x120c1ff85690ace 0x1442881b310ba 0x5e000887b061e 0x2644d5809d0019))) (q (q (w 0xb6c13b803d015e 0x35451883030682 0x1cc0cc866b04d6 0xe9408388270bf6) (w 0x44422a873100be 0x21cc35a8981028a 0x5a443d842909da 0x840d9885d01ce)) (q (w 0x1894341800510a2 0xc2c36586ab0daa 0x442189530d9e 0x20441a28015002e) (w 0x36009800b0006 0x1b542fd86830121 0x9544a98063020e 0x1dcc24780a11302))))))))) (q (q (q (q (q (w 0x21440058345001a 0x10a44088873000a 0x3600980031086 0x168415481bb0aa1) (w 0x21ec214830f0a56 0x1442881b310ba 0xc421854500e2 0x4c0a0800d1686)) (q (w 0x1dca00ac0010016 0x21cc1a28015008e 0x3400188431022 0x21442d580130016) (w 0x3c2001c0050026 0x4148400b8002 0x5600081c4801b 0x114200bc00103a1))) (q (q (w 0x4025401d8002 0x8600085e0803f 0x22011c0010161 0x429140098002) (w 0xa600082cc804f 0x2f2016c00101ed 0x4068402f8002 0xd600081b48063)) (q (w 0xfa01bc0010189 0xcc26640018002 0xe600280b48067 0x219a01dc01910a1) (w 0x2c069403d8082 0x16ac013400b8022 0x1401d87550016 0x4c42e8003007a)))) (q (q (q (w 0xc6c04187908017 0xd442f688230046 0x134c00580050076 0xc01e801310ba) (w 0xe002803b0366 0x2012005c01910cd 0xe00180050266 0x3a2008c5a70065)) (q (w 0x8416089c30056 0x169c43d801f036e 0xd4000802f001a 0x3a2009c5ab0006) (w 0x6dc01082c10dde 0x4017800d000a 0x99a00cc003006a 0x144288019003e))) (q (q (w 0x4c000c0030002 0x4c00280108027 0x600085ab0002 0x72008c0050075) (w 0xdc018801f002e 0x18ea009c0030052 0x1894247827f0daa 0x145c01681450ee6)) (q (w 0xd0416e8a2f0206 0x943408921050a 0xaac22f8075105e 0x4c3aa80030022) (w 0x5e000801b10f6 0x8e400a86370b1d 0x75c106820900ca 0x248418d80170592))))) (q (q (q (w 0x9434086470682 0xaac22f8075001a 0x14e441782850022 0x4001800910de) (w 0x6c43d80130eaa 0xc0bd80b8802b 0x6540fa80070202 0x22c139826f00c2)) (q (w 0x179427380530c0e 0x543c881390666 0x2400680050016 0x4c2d980030002) (w 0x2dc2000c01b10f6 0xff4198832d003e 0x21ec2d980010bda 0x442d580030036))) (w 0xf0072 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h44 h56 h58 h64 h74 h108 h114 h123 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4052,(R u1 Z3 1),(R u1 Z3 1)⟩,Z984,(R u37 Z1961 37),Z3337⟩,⟨Z176,(R u56 (R u32 Z1197 32) 56),Z2325,Z3618⟩,⟨(R u74 Z507 74),Z1517,(R Z2487 u108 108),Z3860⟩,⟨Z724,Z1788,(R u56 Z2863 56),Z3967⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2019 56),Z3436⟩,⟨Z288,(R u74 Z1322 74),Z2362,Z3665⟩,⟨Z542,(R u32 Z1558 32),(R Z2619 u59 59),Z3901⟩,⟨Z814,Z1825,(R u121 Z2944 121),Z3989⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4109,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1103 85),(R Z2060 u120 120),Z3506⟩,⟨Z387,(R Z1389 u123 123),Z2389,Z3752⟩,⟨Z565,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u56 Z2664 56),Z3924⟩,⟨Z900,(R u37 Z1879 37),(R u58 Z3176 58),Z4007⟩⟩,⟨⟨⟨Z149,Z4134,Z149,Z149⟩,(R u21 Z1144 21),Z2188,Z3572⟩,⟨(R u74 Z486 74),(R u21 Z1461 21),(R u127 Z2424 127),Z3816⟩,⟨Z660,(R u114 Z1750 114),Z2753,Z3944⟩,⟨Z946,(R u37 Z1911 37),(R u127 Z3257 127),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1011 u28 28),(R u101 Z1986 101),Z3351⟩,⟨Z181,(R u56 (R u32 Z1202 32) 56),Z2333,Z3633⟩,⟨Z516,Z1536,(R u114 Z2580 114),Z3864⟩,⟨Z751,Z1799,(R u56 Z2878 56),Z3971⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u56 Z2028 56),Z3449⟩,⟨(R Z326 u5 5),(R Z1336 u122 122),Z2369,Z3707⟩,⟨Z546,Z1591,(R Z2641 u123 123),Z3907⟩,⟨(R Z824 u96 96),(R Z1840 u44 44),(R u58 (R u57 Z2950 57) 58),Z3993⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),(R u121 Z2100 121),Z3515⟩,⟨Z402,(R Z1393 u123 123),(R Z2408 u63 63),Z3758⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u114 Z2676 114),Z3929⟩,⟨(R u114 Z922 114),(R u101 Z1891 101),Z3187,Z4013⟩⟩,⟨⟨⟨Z157,Z4139,Z157,Z157⟩,(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3579⟩,⟨(R u74 Z492 74),(R u85 Z1487 85),(R u127 Z2428 127),Z3822⟩,⟨Z671,(R u114 Z1757 114),(R u114 Z2797 114),Z3949⟩,⟨Z959,(R u101 Z1933 101),(R u127 (R Z3262 u123 123) 127),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4062 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,(R u101 Z1996 101),Z3384⟩,⟨Z185,(R u121 Z1265 121),Z2343,Z3644⟩,⟨Z520,Z1546,(R (R u114 Z2592 114) u122 122),Z3875⟩,⟨Z774,Z1809,(R (R u56 Z2883 56) u64 64),(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4098 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,Z2042,Z3460⟩,⟨Z335,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2374,Z3719⟩,⟨Z551,(R u127 Z1597 127),(R Z2646 u123 123),(R Z3915 u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1845,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4121 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1128,Z2112,Z3522⟩,⟨(R u1 Z417 1),Z1434,Z2413,Z3762⟩,⟨(R Z616 u108 108),(R u101 (R u65 Z1704 65) 101),(R (R Z2698 u120 120) u124 124),Z3934⟩,⟨(R u114 Z927 114),(R u101 Z1898 101),Z3200,Z4020⟩⟩,⟨⟨⟨Z161,Z4152,Z161,Z161⟩,(R u85 Z1170 85),(R (R Z2221 u108 108) u123 123),Z3608⟩,⟨(R u74 Z499 74),(R u32 Z1503 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3826⟩,⟨(R (R Z694 u10 10) u16 16),Z1770,(R u56 Z2812 56),Z3956⟩,⟨Z969,(R u101 Z1938 101),Z3317,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4081,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1039,Z2009,Z3403⟩,⟨Z262,(R u121 Z1277 121),Z2354,Z3658⟩,⟨Z531,(R Z1552 u96 96),Z2613,Z3897⟩,⟨Z805,Z1817,(R u121 Z2940 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),Z2050,Z3495⟩,⟨Z353,Z1373,Z2382,Z3745⟩,⟨Z557,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u56 Z2654 56),Z3920⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1868 u108 108),(R u127 (R u121 Z3143 121) 127),Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u74 Z2152 74),Z3563⟩,⟨(R u74 (R u65 Z441 65) 74),(R (R Z1446 u96 96) u124 124),Z2417,Z3786⟩,⟨(R Z642 u5 5),(R Z1733 u50 50),(R u101 (R u85 Z2736 85) 101),Z3940⟩,⟨Z941,(R u37 Z1906 37),(R Z3207 u122 122),Z4024⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,(R u32 Z1187 32),(R u37 Z2285 37),Z3614⟩,⟨(R u74 Z503 74),(R u32 Z1512 32),(R Z2482 u108 108),Z3831⟩,⟨Z700,Z1775,(R u127 Z2850 127),Z3962⟩,⟨Z979,Z1957,Z3322,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4053,(R u1 Z5 1),(R u1 Z5 1)⟩,Z985,(R u37 Z1969 37),Z3338⟩,⟨Z177,(R u32 Z1199 32),Z2329,Z3619⟩,⟨Z512,Z1525,(R u121 (R u114 Z2516 114) 121),Z3861⟩,⟨(R Z745 u16 16),Z1796,(R u56 Z2869 56),Z3968⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1060 85),Z2022,Z3437⟩,⟨(R Z298 u69 69),(R u74 Z1326 74),Z2365,Z3666⟩,⟨Z543,(R u32 Z1559 32),Z2627,Z3902⟩,⟨Z816,Z1831,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3990⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4111 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1104 85),(R Z2061 u120 120),Z3510⟩,⟨Z399,(R Z1390 u123 123),Z2391,Z3753⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u56 Z2665 56),Z3926⟩,⟨(R Z906 u50 50),(R u37 (R Z1888 u5 5) 37),Z3178,Z4008⟩⟩,⟨⟨⟨Z150,Z4135,Z150,Z150⟩,Z1154,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3574⟩,⟨(R u74 Z488 74),(R u85 Z1475 85),(R u127 Z2425 127),Z3817⟩,⟨(R Z665 u69 69),(R u114 Z1752 114),(R u56 Z2767 56),Z3945⟩,⟨Z954,(R u37 Z1913 37),(R u127 (R Z3258 u123 123) 127),(R Z4031 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1013 u28 28),(R u101 Z1987 101),Z3352⟩,⟨Z182,Z1214,Z2340,Z3635⟩,⟨Z517,Z1543,(R (R u114 Z2588 114) u122 122),Z3866⟩,⟨Z756,Z1800,(R (R u56 Z2880 56) u64 64),Z3972⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4093,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1068 85),Z2029,Z3452⟩,⟨Z331,Z1341,Z2371,Z3708⟩,⟨Z547,(R u127 Z1592 127),(R Z2642 u123 123),Z3908⟩,⟨(R Z829 u96 96),(R Z1842 u44 44),(R u58 (R u57 Z2952 57) 58),Z3994⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4117,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),(R u121 Z2102 121),Z3517⟩,⟨Z403,Z1422,Z2409,Z3759⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u114 Z2677 114),Z3930⟩,⟨Z923,(R u101 Z1894 101),Z3193,Z4014⟩⟩,⟨⟨⟨Z158,Z4148,Z158,Z158⟩,(R u85 Z1166 85),(R (R Z2217 u108 108) u123 123),Z3601⟩,⟨(R u74 Z495 74),Z1496,Z2430,Z3823⟩,⟨Z691,(R u114 Z1758 114),(R u114 Z2798 114),Z3950⟩,⟨Z962,(R u101 Z1934 101),(R u127 (R Z3263 u123 123) 127),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1036,(R u101 Z1997 101),Z3388⟩,⟨Z186,(R u121 Z1268 121),Z2344,Z3649⟩,⟨Z521,(R Z1547 u96 96),(R (R u114 Z2593 114) u122 122),Z3881⟩,⟨Z775,Z1811,(R (R u56 Z2884 56) u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),Z2044,Z3467⟩,⟨Z343,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2375,Z3722⟩,⟨Z554,(R u127 Z1598 127),Z2647,Z3916⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1865 u108 108),(R u127 (R u121 Z3132 121) 127),Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4122,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z2117,Z3524⟩,⟨(R (R (R Z429 u10 10) u25 25) u41 41),(R (R Z1442 u96 96) u124 124),(R u127 Z2414 127),Z3763⟩,⟨Z618,Z1712,Z2700,Z3935⟩,⟨(R u114 Z929 114),(R u101 Z1901 101),Z3204,Z4021⟩⟩,⟨⟨⟨Z162,(R Z4156 u124 124),Z162,Z162⟩,(R u85 Z1171 85),(R Z2222 u123 123),Z3610⟩,⟨(R u74 Z500 74),(R u32 Z1504 32),(R (R Z2459 u16 16) u64 64),Z3828⟩,⟨(R Z695 u16 16),Z1771,(R u56 Z2813 56),(R Z3958 u124 124)⟩,⟨Z970,(R u101 Z1939 101),Z3318,Z4041⟩⟩⟩,⟨⟨⟨⟨Z35,Z4082,Z35,Z35⟩,Z1040,Z2011,Z3432⟩,⟨(R Z270 u5 5),(R u121 Z1280 121),Z2356,Z3660⟩,⟨Z532,Z1553,(R (R Z2615 u49 49) u59 59),Z3898⟩,⟨Z808,Z1818,(R u121 Z2941 121),Z3984⟩⟩,⟨⟨⟨Z88,Z4105,Z88,Z88⟩,(R u21 Z1083 21),Z2052,Z3500⟩,⟨(R Z377 u16 16),Z1375,Z2383,Z3746⟩,⟨Z558,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2655,Z3921⟩,⟨Z883,(R Z1869 u108 108),(R u127 (R u121 Z3144 121) 127),Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R u74 Z2161 74),Z3564⟩,⟨(R u65 Z443 65),Z1447,(R u127 Z2418 127),Z3787⟩,⟨(R Z644 u5 5),(R Z1735 u50 50),(R u101 (R u85 Z2742 85) 101),Z3941⟩,⟨Z943,(R u37 Z1907 37),(R Z3209 u122 122),Z4025⟩⟩,⟨⟨⟨Z173,(R Z4165 u124 124),Z173,Z173⟩,(R u56 Z1189 56),(R u37 Z2291 37),Z3615⟩,⟨(R u74 Z504 74),(R u32 Z1513 32),(R Z2484 u108 108),Z3832⟩,⟨Z701,Z1782,Z2851,Z3963⟩,⟨Z980,Z1958,Z3325,(R Z4047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z988,(R u37 Z1972 37),Z3339⟩,⟨Z179,(R u56 (R u32 Z1200 32) 56),Z2330,Z3620⟩,⟨Z513,Z1532,(R u114 Z2573 114),Z3862⟩,⟨(R Z747 u16 16),Z1797,(R u56 Z2872 56),Z3969⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u56 Z2023 56),Z3439⟩,⟨(R Z322 u5 5),(R u74 Z1328 74),Z2366,Z3668⟩,⟨Z544,(R u32 Z1561 32),Z2630,Z3904⟩,⟨Z818,Z1834,(R u58 (R u57 Z2947 57) 58),Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4112,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1105 85),(R u121 Z2093 121),Z3512⟩,⟨Z400,(R Z1391 u123 123),Z2395,Z3754⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),Z1659,(R u56 Z2666 56),Z3927⟩,⟨(R Z908 u50 50),(R u101 Z1889 101),(R (R Z3182 u61 61) u64 64),(R Z4011 u124 124)⟩⟩,⟨⟨⟨Z155,Z4136,Z155,Z155⟩,(R u85 Z1156 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3577⟩,⟨(R u74 Z489 74),(R u85 Z1481 85),Z2426,Z3818⟩,⟨(R Z666 u69 69),(R u114 Z1754 114),(R Z2778 u50 50),Z3947⟩,⟨Z956,(R u37 Z1914 37),(R u127 (R Z3259 u123 123) 127),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1014 u28 28),(R u101 Z1988 101),Z3353⟩,⟨Z183,Z1220,Z2341,Z3639⟩,⟨Z518,Z1544,(R (R u114 Z2589 114) u122 122),Z3868⟩,⟨Z772,Z1801,(R (R u56 Z2881 56) u64 64),Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u56 Z2030 56),Z3456⟩,⟨Z332,Z1358,Z2372,Z3715⟩,⟨Z548,(R u127 Z1595 127),(R Z2644 u123 123),Z3909⟩,⟨Z830,(R Z1843 u44 44),(R u58 (R u57 Z2953 57) 58),Z3995⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4118,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u121 Z2106 121),Z3519⟩,⟨Z404,Z1423,(R u127 Z2411 127),Z3760⟩,⟨(R u74 Z592 74),(R u101 (R u65 Z1698 65) 101),Z2683,Z3931⟩,⟨(R u114 Z924 114),(R u101 Z1895 101),Z3198,Z4017⟩⟩,⟨⟨⟨Z159,Z4149,Z159,Z159⟩,(R u85 Z1167 85),(R (R Z2219 u108 108) u123 123),Z3602⟩,⟨(R u74 Z497 74),Z1500,Z2435,Z3824⟩,⟨(R (R Z692 u10 10) u16 16),Z1760,(R Z2803 u120 120),Z3951⟩,⟨Z967,(R u101 Z1935 101),(R u127 Z3293 127),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,(R u101 Z1998 101),Z3390⟩,⟨Z187,(R u121 Z1271 121),Z2345,Z3654⟩,⟨Z522,(R Z1549 u96 96),Z2594,Z3895⟩,⟨Z776,Z1813,(R (R u56 Z2885 56) u64 64),Z3981⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4100,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u21 Z1078 21),Z2046,Z3488⟩,⟨Z344,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2377,Z3724⟩,⟨Z555,(R u127 Z1599 127),(R u56 Z2652 56),Z3918⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1866 u108 108),(R u121 Z3137 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),(R (R (R Z2139 u10 10) u41 41) u44 44),Z3525⟩,⟨(R u74 (R u65 Z434 65) 74),(R (R Z1443 u96 96) u124 124),Z2415,Z3764⟩,⟨Z621,Z1723,(R u37 (R u21 Z2710 21) 37),(R Z3937 u124 124)⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R Z3205 u122 122),Z4022⟩⟩,⟨⟨⟨Z163,(R Z4157 u124 124),Z163,Z163⟩,Z1180,Z2276,Z3612⟩,⟨(R u74 Z501 74),Z1506,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3829⟩,⟨(R (R Z697 u10 10) u16 16),Z1773,(R Z2832 u63 63),Z3959⟩,⟨Z971,(R u101 Z1940 101),Z3319,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4083,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1041,Z2016,Z3433⟩,⟨Z284,Z1288,Z2358,Z3661⟩,⟨Z539,(R u32 Z1554 32),(R (R Z2616 u49 49) u59 59),Z3899⟩,⟨Z810,Z1819,(R u121 Z2942 121),Z3985⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4107,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1084 21),Z2055,Z3501⟩,⟨(R Z379 u16 16),Z1381,Z2386,Z3747⟩,⟨Z559,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2656,Z3922⟩,⟨Z894,(R Z1870 u108 108),(R u121 Z3150 121),Z4005⟩⟩,⟨⟨⟨Z139,(R Z4130 u124 124),Z139,Z139⟩,(R u21 Z1142 21),(R (R Z2164 u108 108) u122 122),Z3569⟩,⟨(R u65 Z447 65),(R u21 Z1449 21),(R u127 Z2420 127),Z3792⟩,⟨Z647,(R Z1737 u50 50),(R u101 (R u85 Z2745 85) 101),Z3942⟩,⟨Z944,(R u37 Z1908 37),(R u127 Z3252 127),Z4027⟩⟩,⟨⟨Z174,(R u56 (R u32 Z1191 32) 56),(R u101 Z2304 101),Z3616⟩,⟨(R u74 Z505 74),(R u32 Z1514 32),Z2485,Z3854⟩,⟨(R u74 Z709 74),Z1785,(R u127 Z2852 127),Z3964⟩,⟨Z982,(R u37 Z1959 37),Z3327,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,(R u101 Z1985 101),Z3341⟩,⟨Z180,(R u56 Z1201 56),Z2332,Z3632⟩,⟨Z515,Z1533,(R u114 Z2579 114),Z3863⟩,⟨(R Z748 u16 16),Z1798,(R u56 Z2875 56),Z3970⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4090,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1064 85),(R u56 Z2025 56),Z3447⟩,⟨(R Z323 u5 5),(R u74 Z1331 74),Z2367,Z3670⟩,⟨Z545,(R Z1579 u63 63),Z2639,Z3905⟩,⟨Z821,(R Z1839 u44 44),(R u58 (R u57 Z2949 57) 58),Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R u121 Z2096 121),Z3514⟩,⟨Z401,(R Z1392 u123 123),Z2400,Z3756⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2667,Z3928⟩,⟨Z920,(R u101 Z1890 101),Z3186,(R Z4012 u124 124)⟩⟩,⟨⟨⟨Z156,(R Z4138 u124 124),Z156,Z156⟩,(R u85 Z1157 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3578⟩,⟨(R u74 Z491 74),(R u85 Z1482 85),(R u127 Z2427 127),Z3820⟩,⟨(R Z669 u69 69),(R u114 Z1755 114),(R u114 Z2796 114),Z3948⟩,⟨Z957,(R u101 Z1932 101),(R u127 (R Z3260 u123 123) 127),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1015 u28 28),(R u101 Z1995 101),Z3372⟩,⟨Z184,(R (R Z1230 u96 96) u120 120),Z2342,Z3641⟩,⟨Z519,Z1545,(R (R u114 Z2591 114) u122 122),Z3874⟩,⟨Z773,Z1808,(R u56 Z2882 56),Z3976⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4097 u124 124),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 (R Z1075 u69 69) 85),(R u56 Z2031 56),Z3458⟩,⟨Z334,(R (R Z1362 u25 25) u28 28),Z2373,Z3716⟩,⟨Z550,Z1596,(R Z2645 u123 123),Z3913⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1844 u44 44),(R u58 (R u57 Z2956 57) 58),Z3996⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4119,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u121 Z2109 121),Z3521⟩,⟨Z405,Z1428,Z2412,Z3761⟩,⟨(R u74 Z602 74),(R u101 (R u65 Z1703 65) 101),(R u114 Z2689 114),Z3933⟩,⟨(R u114 Z925 114),(R u101 Z1896 101),Z3199,Z4018⟩⟩,⟨⟨⟨Z160,(R Z4151 u124 124),Z160,Z160⟩,(R u85 Z1168 85),(R (R Z2220 u108 108) u123 123),Z3604⟩,⟨(R u74 Z498 74),(R u32 Z1501 32),Z2437,Z3825⟩,⟨(R (R Z693 u10 10) u16 16),Z1765,Z2806,Z3952⟩,⟨Z968,(R u101 Z1937 101),(R (R (R Z3316 u96 96) u120 120) u124 124),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R u101 Z2000 101),Z3395⟩,⟨Z261,(R u121 Z1274 121),Z2348,Z3656⟩,⟨Z528,(R Z1550 u96 96),Z2604,Z3896⟩,⟨Z804,Z1814,(R u121 Z2939 121),Z3982⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4103,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u21 Z1080 21),Z2048,Z3491⟩,⟨(R Z349 u69 69),(R (R Z1366 u28 28) u59 59),Z2379,Z3742⟩,⟨Z556,(R Z1600 u96 96),(R u56 Z2653 56),Z3919⟩,⟨(R u85 (R u65 Z873 65) 85),Z1867,(R u121 Z3138 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),(R u74 Z2150 74),Z3543⟩,⟨(R u74 (R u65 Z437 65) 74),(R (R Z1445 u96 96) u124 124),(R u127 Z2416 127),Z3784⟩,⟨Z622,Z1727,(R u37 (R u21 Z2716 21) 37),Z3938⟩,⟨Z936,Z1905,(R Z3206 u122 122),Z4023⟩⟩,⟨⟨⟨Z164,Z4158,Z164,Z164⟩,Z1182,(R u37 Z2278 37),Z3613⟩,⟨(R u74 Z502 74),(R u32 Z1511 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3830⟩,⟨(R u74 Z698 74),Z1774,(R u127 Z2849 127),Z3961⟩,⟨Z972,(R u101 Z1941 101),Z3321,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),(R u56 Z2017 56),Z3434⟩,⟨Z287,(R (R (R Z1309 u10 10) u25 25) u28 28),Z2361,Z3663⟩,⟨Z541,(R u32 Z1556 32),(R (R Z2618 u49 49) u59 59),Z3900⟩,⟨Z812,Z1822,(R u121 Z2943 121),Z3986⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R Z2058 u120 120),Z3505⟩,⟨Z381,Z1384,Z2387,Z3749⟩,⟨Z560,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2657,Z3923⟩,⟨Z897,(R u37 Z1873 37),Z3158,Z4006⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,(R u21 Z1143 21),Z2170,Z3570⟩,⟨(R u65 Z450 65),(R u21 Z1455 21),Z2421,Z3810⟩,⟨Z648,Z1749,(R u101 (R u85 Z2746 85) 101),Z3943⟩,⟨Z945,(R u37 Z1910 37),(R u127 Z3253 127),Z4028⟩⟩,⟨⟨Z175,(R u32 Z1193 32),(R u101 Z2320 101),Z3617⟩,⟨(R u74 Z506 74),(R u32 Z1516 32),(R Z2486 u108 108),Z3858⟩,⟨(R u74 Z715 74),Z1787,(R Z2855 u120 120),Z3965⟩,⟨Z983,(R u37 Z1960 37),Z3328,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
