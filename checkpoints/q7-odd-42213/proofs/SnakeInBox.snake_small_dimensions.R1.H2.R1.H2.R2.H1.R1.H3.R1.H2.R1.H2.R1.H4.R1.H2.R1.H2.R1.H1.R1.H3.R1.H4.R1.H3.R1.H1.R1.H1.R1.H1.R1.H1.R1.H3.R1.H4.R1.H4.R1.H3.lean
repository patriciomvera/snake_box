import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030833297) (lf 925797) (lf 125355600674856)) (node (lf 44533509398537) (lf 127008023109831) (lf 2089087) (lf 139654620758136)) (node (lf 18143619751945) (lf 1008921229322190992) (lf 3440961) (lf 18143619751945)) (node (lf 125906229469349) (lf 69825498701915) (lf 3359103) (lf 125906229469349))) (node (node (lf 9463472261) (lf 101167352037526) (lf 7584194661) (lf 16107602032)) (node (lf 1812111379) (lf 1925327) (lf 141304291786976) (lf 1812111379)) (node (lf 120409073885339) (lf 1540278906820018198) (lf 3391829) (lf 120409073885339)) (node (lf 8486285992611741450374) (lf 17114603743) (lf 136349106503696) (lf 8486285992611741450374))) (node (node (lf 11208417415) (lf 4228309039) (lf 132507192058031) (lf 16644595832)) (node (lf 117108525703317) (lf 6376005711) (lf 3293453) (lf 117108525703317)) (node (lf 12819030159) (lf 136903762026649) (lf 3440993) (lf 12819030159)) (node (lf 11879686309) (lf 123709890961617) (lf 1278019) (lf 11879686309))) (node (node (lf 92918464454789) (lf 1614019) (lf 679987) (lf 136354475212896)) (node (lf 118207768879251) (lf 53331750412305) (lf 3522857) (lf 118207768879251)) (node (lf 15100813465) (lf 6510321755) (lf 3506547) (lf 15100813465)) (node (lf 11745419407) (lf 61029808365639) (lf 14228414548) (lf 11745419407)))) (node (node (node (lf 1335429) (lf 101167217803412) (lf 827433) (lf 136350717116456)) (node (lf 114909770817679) (lf 963883583311200390) (lf 1720444884026638398) (lf 114909770817679)) (node (lf 1261025489527668744) (lf 6107619411) (lf 3178821) (lf 1261025489527668744)) (node (lf 30239724199943) (lf 69825364451415) (lf 3506559) (lf 30239724199943))) (node (node (lf 13221601413) (lf 136901614297269) (lf 132507057823949) (lf 125356540198966)) (node (lf 84672462880915) (lf 5436448837) (lf 3227907) (lf 84672462880915)) (node (lf 121506572230797) (lf 122060287959238) (lf 3359063) (lf 121506572230797)) (node (lf 97318121808009) (lf 140202699579599) (lf 12080840728) (lf 97318121808009))) (node (node (lf 1122313) (lf 12819325111) (lf 9372022478413690945710) (lf 123159530176596)) (node (lf 117110136348821) (lf 14027448519) (lf 3277077) (lf 117110136348821)) (node (lf 999903581619568782) (lf 1117012018962530456) (lf 3539297) (lf 999903581619568782)) (node (lf 3288719399) (lf 9445746397716005191840) (lf 15033663584) (lf 3288719399))) (node (node (lf 147335631970308) (lf 6778691653) (lf 2039989) (lf 131956697071716)) (node (lf 100615582834823) (lf 7584096337) (lf 3326251) (lf 100615582834823)) (node (lf 123705863938193) (lf 6510321741) (lf 3424633) (lf 123705863938193)) (node (lf 16040452239) (lf 15973802182) (lf 15302156388) (lf 16040452239)))) (node (node (node (lf 1335443) (lf 1396149973036711958) (lf 991273) (lf 1597620)) (node (lf 114910844559501) (lf 581641) (lf 1153061708313116862) (lf 114910844559501)) (node (lf 7969822190145161576596) (lf 1531274456545771540) (lf 3162443) (lf 7969822190145161576596)) (node (lf 88859811120685952352403462) (lf 123710025195735) (lf 10939924496) (lf 88859811120685952352403462))) (node (node (lf 2617434119) (lf 101716973658265) (lf 69826572574823) (lf 14228676692)) (node (lf 1243006692703223812) (lf 100344827939109294114897932) (lf 3326211) (lf 1243006692703223812)) (node (lf 990879889489084556) (lf 122060220711062) (lf 3490135) (lf 990879889489084556)) (node (lf 828759099802173576) (lf 9371954918371161194702) (lf 125354526933016) (lf 828759099802173576))) (node (node (lf 1677795333) (lf 17114325167) (lf 1153054011731837136) (lf 136353669906516)) (node (lf 30238247673863) (lf 16040714439) (lf 3408153) (lf 30238247673863)) (node (lf 2214797329) (lf 6376087635) (lf 3457383) (lf 2214797329)) (node (lf 7449468967) (lf 106993846205060452603936802) (lf 16107405424) (lf 7449468967))) (node (node (lf 95118293049477) (lf 97926681115943859833552900) (lf 2039929) (lf 131956831289446)) (node (lf 14429642899) (lf 132506252353743) (lf 3359031) (lf 14429642899)) (node (lf 811043) (lf 123709890928797) (lf 3187075) (lf 811043)) (node (lf 3288719377) (lf 8121016421) (lf 16643981347) (lf 3288719377)))) (node (node (node (lf 1409359877) (lf 105015777091735) (lf 1007723) (lf 15302295652)) (node (lf 7674638256168252850316) (lf 1679555) (lf 141304358904033) (lf 7674638256168252850316)) (node (lf 10537361555) (lf 1761367) (lf 3342667) (lf 10537361555)) (node (lf 127004935774343) (lf 140202833862871) (lf 117657408552976) (lf 127004935774343))) (node (node (lf 11208302727) (lf 1116994424628641944) (lf 69826438291503) (lf 15301640259)) (node (lf 99516339626131) (lf 15906611405) (lf 3514795) (lf 99516339626131)) (node (lf 10403111055) (lf 136904298930391) (lf 3211615) (lf 10403111055)) (node (lf 1417379) (lf 1585320401457348640) (lf 1335452) (lf 1417379))) (node (node (lf 84122371432583) (lf 565315) (lf 1153054011597390000) (lf 136353804124246)) (node (lf 47832446984199) (lf 8781650092566125265038) (lf 3293467) (lf 47832446984199)) (node (lf 10805813401) (lf 14967070875) (lf 3342703) (lf 10805813401)) (node (lf 12819243183) (lf 6913024039) (lf 1474595) (lf 12819243183))) (node (node (lf 11745239183) (lf 5839118407) (lf 1040507) (lf 17046683755)) (node (lf 14429905047) (lf 123709085556881) (lf 3522871) (lf 14429905047)) (node (lf 99517413531813) (lf 1008927827197264028) (lf 3416479) (lf 99517413531813)) (node (lf 132503030849705) (lf 991335) (lf 100066832859176) (lf 132503030849705))))) (node (node (node (node (lf 155655) (lf 132503030800529) (lf 7584129065) (lf 126455112319016)) (node (lf 82209907429036952849072136) (lf 118211393151111) (lf 1720444884832075870) (lf 82209907429036952849072136)) (node (lf 1261025489527685140) (lf 5839167571) (lf 3506497) (lf 1261025489527685140)) (node (lf 99517413499013) (lf 53332690001999) (lf 3383707) (lf 99517413499013))) (node (node (lf 10000343173) (lf 104465886920854) (lf 7584194637) (lf 16644472952)) (node (lf 3422740499) (lf 1794243) (lf 141303889133792) (lf 3422740499)) (node (lf 12550627475) (lf 1540282755446259734) (lf 3424597) (lf 12550627475)) (node (lf 8486322024707295297670) (lf 140202699612375) (lf 10470227992) (lf 8486322024707295297670))) (node (node (lf 13355901063) (lf 8523341879) (lf 140203907735759) (lf 17046683715)) (node (lf 99516071190661) (lf 7449747535) (lf 3522833) (lf 99516071190661)) (node (lf 855771900466610318) (lf 136904298930329) (lf 3473761) (lf 855771900466610318)) (node (lf 15906250925) (lf 141302345474265) (lf 1597596) (lf 15906250925))) (node (node (lf 92919001325701) (lf 1630403) (lf 1666398938913718322) (lf 126459138850916)) (node (lf 10268893319) (lf 6510223437) (lf 3162411) (lf 10268893319)) (node (lf 15100813457) (lf 6241869909) (lf 3252619) (lf 15100813457)) (node (lf 16040452263) (lf 61029808136231) (lf 14362632278) (lf 16040452263)))) (node (node (node (lf 1597573) (lf 1499191) (lf 991345) (lf 139649252048936)) (node (lf 114910844559503) (lf 1035941177349128326) (lf 140754603065566) (lf 114910844559503)) (node (lf 119307280490633) (lf 5839151123) (lf 3375433) (lf 119307280490633)) (node (lf 56628540203047) (lf 69825364418639) (lf 3539327) (lf 56628540203047))) (node (node (lf 1105927) (lf 101717107875993) (lf 132507057823917) (lf 12214689846)) (node (lf 1220629) (lf 6241787981) (lf 3252619) (lf 1220629)) (node (lf 121506572181645) (lf 999917878962077846) (lf 3408215) (lf 121506572181645)) (node (lf 828759099802173604) (lf 14967038159) (lf 100065759117336) (lf 828759099802173604))) (node (node (lf 22541666164743) (lf 17114325179) (lf 1974385) (lf 125358553464916)) (node (lf 1237015) (lf 14966989007) (lf 3326229) (lf 1237015)) (node (lf 999903581619536014) (lf 1117015867454554264) (lf 3228003) (lf 999903581619536014)) (node (lf 4228259887) (lf 9445746397716005126304) (lf 15302099044) (lf 4228259887))) (node (node (lf 86321394720901) (lf 5704818693) (lf 1876181) (lf 136354743648356)) (node (lf 118207768879239) (lf 6510223377) (lf 3178801) (lf 118207768879239)) (node (lf 303139) (lf 6241820749) (lf 3449251) (lf 303139)) (node (lf 8781505959783715618958) (lf 15973802150) (lf 15436374118) (lf 8781505959783715618958)))) (node (node (node (lf 1597587) (lf 1396146124410372118) (lf 893035) (lf 14228553812)) (node (lf 114909770817673) (lf 1477224662940811272) (lf 140203706269886) (lf 114909770817673)) (node (lf 7969822190145161576584) (lf 1531270608053633044) (lf 3195211) (lf 7969822190145161576584)) (node (lf 127005338443943) (lf 140202833862875) (lf 12080775184) (lf 127005338443943))) (node (node (lf 4764917767) (lf 136901614280873) (lf 69826572574799) (lf 14362894422)) (node (lf 1243039678052057092) (lf 14832771277) (lf 3350935) (lf 1243039678052057092)) (node (lf 990879889489035404) (lf 123709622509781) (lf 3539287) (lf 990879889489035404)) (node (lf 828759099802157192) (lf 1843297) (lf 126454038577176) (lf 828759099802157192))) (node (node (lf 1677860873) (lf 1144019321196298414) (lf 1153054011731837104) (lf 123159664394326)) (node (lf 47830433718279) (lf 13893165199) (lf 3424537) (lf 47830433718279)) (node (lf 53328528744465) (lf 104576584825608357357961242) (lf 3178861) (lf 53328528744465)) (node (lf 4228243471) (lf 1876069) (lf 16644276344) (lf 4228243471))) (node (node (lf 112710479093893) (lf 954875284410613892) (lf 3080313) (lf 136354877866086)) (node (lf 118209782145171) (lf 123709085573265) (lf 3408183) (lf 118209782145171)) (node (lf 1351843) (lf 123709890863261) (lf 3219847) (lf 1351843)) (node (lf 7583703087) (lf 843877) (lf 16644333688) (lf 7583703087)))) (node (node (node (lf 4630585349) (lf 855785096552431766) (lf 1941739) (lf 15436513382)) (node (lf 7674638256168252850312) (lf 1794253) (lf 141303956250849) (lf 7674638256168252850312)) (node (lf 12550643867) (lf 52232641372183) (lf 3457357) (lf 12550643867)) (node (lf 127005875364007) (lf 15101321431) (lf 123154966773776) (lf 127005875364007))) (node (node (lf 13355786375) (lf 12819325083) (lf 110620845065368920025317422) (lf 15302418532)) (node (lf 117108525670547) (lf 15906480269) (lf 3547567) (lf 117108525670547)) (node (lf 12819062935) (lf 123709622509721) (lf 3318163) (lf 12819062935)) (node (lf 1532079) (lf 12986944728738600452128) (lf 11275567144) (lf 1532079))) (node (node (lf 92918464454791) (lf 581699) (lf 1007699) (lf 125359358771296)) (node (lf 10256777027746147745798) (lf 1712209) (lf 3309861) (lf 10256777027746147745798)) (node (lf 10805813393) (lf 122060556427418) (lf 3482023) (lf 10805813393)) (node (lf 11879702671) (lf 7449927751) (lf 1474723) (lf 11879702671))) (node (node (lf 13892722831) (lf 6912925767) (lf 1007707) (lf 17047576702)) (node (lf 118209782145159) (lf 132505178579089) (lf 3350935) (lf 118209782145159)) (node (lf 95119098552453) (lf 1008927826794610844) (lf 3441021) (lf 95119098552453)) (node (lf 132503030849681) (lf 8121016361) (lf 13087604776) (lf 132503030849681))))) (node (node (node (node (lf 9518817198302440767492) (lf 3691405331) (lf 991333) (lf 11275165736)) (node (lf 114908697059469) (lf 127007486173319) (lf 1720444884832075838) (lf 114908697059469)) (node (lf 1261021641035644936) (lf 6107603027) (lf 3522881) (lf 1261021641035644936)) (node (lf 8412526040113556504708) (lf 69825498701911) (lf 3408255) (lf 8412526040113556504708))) (node (node (lf 11074084997) (lf 101717107974313) (lf 7315693645) (lf 17047126142)) (node (lf 10134659219) (lf 1053962173398220994) (lf 3162371) (lf 10134659219)) (node (lf 14698111123) (lf 119311441649815) (lf 3490133) (lf 14698111123)) (node (lf 1384489) (lf 14967070935) (lf 10939990040) (lf 1384489))) (node (node (lf 13356032135) (lf 8523341871) (lf 140203773255855) (lf 17047249022)) (node (lf 117110136316053) (lf 7449731143) (lf 3178773) (lf 117110136316053)) (node (lf 999887088542466190) (lf 1117015867454570708) (lf 3490145) (lf 999887088542466190)) (node (lf 11611185293) (lf 9445746397716005191888) (lf 14228357204) (lf 11611185293))) (node (node (lf 92919001391241) (lf 1613893) (lf 2040037) (lf 15301697636)) (node (lf 12282175639) (lf 62128917192781) (lf 3244331) (lf 12282175639)) (node (lf 88521223381137) (lf 53332555767885) (lf 3375481) (lf 88521223381137)) (node (lf 12819226767) (lf 13208364209366475784230) (lf 15033720928) (lf 12819226767)))) (node (node (node (lf 1335431) (lf 34638307680279) (lf 8121098281) (lf 12215287862)) (node (lf 97316510998665) (lf 581701) (lf 140754603065534) (lf 97316510998665)) (node (lf 6789122479188201341064) (lf 1744981) (lf 3424585) (lf 6789122479188201341064)) (node (lf 56628540137479) (lf 12913153249393756520526) (lf 83572547584016) (lf 56628540137479))) (node (node (lf 1543577607) (lf 136901614297257) (lf 1067481769849749676) (lf 136351656640566)) (node (lf 46730922074131) (lf 7315529805) (lf 3260675) (lf 46730922074131)) (node (lf 720662262378037388) (lf 122060287959190) (lf 3424599) (lf 720662262378037388)) (node (lf 792726454291169416) (lf 17114587351) (lf 13087473688) (lf 792726454291169416))) (node (node (lf 1677795335) (lf 12819292335) (lf 141303419363537) (lf 126458065109076)) (node (lf 30238247673875) (lf 16040730831) (lf 3326231) (lf 30238247673875)) (node (lf 999903581216882830) (lf 1794139) (lf 3309923) (lf 999903581216882830)) (node (lf 7449485359) (lf 9445746397715736690848) (lf 15436316774) (lf 7449485359))) (node (node (lf 95118293082253) (lf 55531042086981) (lf 1876149) (lf 139653278580836)) (node (lf 118209782161559) (lf 62128917192721) (lf 3309873) (lf 118209782161559)) (node (lf 319523) (lf 123709890977949) (lf 3506553) (lf 319523)) (node (lf 1450033) (lf 130857387475110) (lf 1925283) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 1396149973036613654) (lf 909419) (lf 14362771542)) (node (lf 6493974569610265067656) (lf 12175328519692063703106) (lf 141304358969585) (lf 6493974569610265067656)) (node (lf 7969822190145161560200) (lf 1531274456545656852) (lf 3244363) (lf 7969822190145161560200)) (node (lf 100616656707719) (lf 15101321435) (lf 13087408144) (lf 100616656707719))) (node (node (lf 79187223900077411688054791) (lf 136901614280857) (lf 69826572574767) (lf 15033172035)) (node (lf 86321931657363) (lf 15906513101) (lf 3416479) (lf 86321931657363)) (node (lf 10805797015) (lf 136903762043093) (lf 3391835) (lf 10805797015)) (node (lf 163834346455074) (lf 53332690051153) (lf 131951596797976) (lf 163834346455074))) (node (node (lf 2751602697) (lf 516129) (lf 1085498367919390896) (lf 125358687682646)) (node (lf 47832447000599) (lf 16040845519) (lf 3490073) (lf 47832447000599)) (node (lf 6509830169) (lf 14967087323) (lf 3211631) (lf 6509830169)) (node (lf 7449600047) (lf 129757741613220) (lf 17046929534) (lf 7449600047))) (node (node (lf 1171471) (lf 1026932878448541828) (lf 17249018041) (lf 16643981419)) (node (lf 12282159239) (lf 132505178595473) (lf 3424567) (lf 12282159239)) (node (lf 1368227) (lf 1008927827197329612) (lf 3375485) (lf 1368227)) (node (lf 3288670225) (lf 6913040425) (lf 17046986878) (lf 3288670225)))) (node (node (node (lf 2483200005) (lf 104465954168998) (lf 1958123) (lf 1474667)) (node (lf 7674638256168252833928) (lf 1695939) (lf 141304291852528) (lf 7674638256168252833928)) (node (lf 14698127515) (lf 1540282755446358086) (lf 3178833) (lf 14698127515)) (node (lf 127005875298439) (lf 140202833862863) (lf 125353990062096) (lf 127005875298439))) (node (node (lf 11208351879) (lf 12752216218) (lf 140203907735783) (lf 16107724912)) (node (lf 86321931657349) (lf 1695823) (lf 3358983) (lf 86321931657349)) (node (lf 12819062927) (lf 136903762043033) (lf 3375457) (lf 12819062927)) (node (lf 1925295) (lf 1585320401457250336) (lf 1474716) (lf 1925295))) (node (node (lf 92919001325703) (lf 680003) (lf 1007667) (lf 126458870415456)) (node (lf 10268893331) (lf 6510223439) (lf 3227943) (lf 10268893331)) (node (lf 15100813469) (lf 1810525) (lf 3359091) (lf 15100813469)) (node (lf 16040468655) (lf 7449927719) (lf 12215148598) (lf 16040468655))) (node (node (lf 13892968591) (lf 5839052807) (lf 8523833435) (lf 136355548954736)) (node (lf 1253401) (lf 132506252353681) (lf 3375425) (lf 1253401)) (node (lf 125905692598437) (lf 1826911) (lf 3506557) (lf 125905692598437)) (node (lf 97318390276241) (lf 843817) (lf 116559507521576) (lf 97318390276241))))) (node (node (node (node (lf 1106053) (lf 1378131176212152338) (lf 8120999977) (lf 131952670539816)) (node (lf 114908697059465) (lf 127008023044231) (lf 1720444884831944766) (lf 114908697059465)) (node (lf 1261025489527685128) (lf 5704933395) (lf 3547567) (lf 1261025489527685128)) (node (lf 1368103) (lf 69825498701903) (lf 3441023) (lf 1368103))) (node (node (lf 13221568645) (lf 101717107974297) (lf 13429734148749317144652) (lf 13087719478)) (node (lf 10403094675) (lf 1679437) (lf 3187075) (lf 10403094675)) (node (lf 121506572230805) (lf 122609976533143) (lf 3539285) (lf 121506572230805)) (node (lf 10920688686960707141640) (lf 17114587355) (lf 92369177608216) (lf 10920688686960707141640))) (node (node (lf 7305658333200028598407) (lf 69823216672815) (lf 8855513644349823500462) (lf 117661971955796)) (node (lf 99516339626117) (lf 7449862223) (lf 3227925) (lf 99516339626117)) (node (lf 999903581619568790) (lf 1008925627905638552) (lf 3514795) (lf 999903581619568790)) (node (lf 15906218125) (lf 8302034753247350751392) (lf 14362574934) (lf 15906218125))) (node (node (lf 756688309476966532) (lf 5704884293) (lf 2040021) (lf 15772450916)) (node (lf 14429659287) (lf 53331750395921) (lf 3309867) (lf 14429659287)) (node (lf 123705863938201) (lf 6510321749) (lf 3408249) (lf 123705863938201)) (node (lf 16040583343) (lf 131407143297191) (lf 15301640227) (lf 16040583343)))) (node (node (node (lf 1597575) (lf 1396149973036711974) (lf 925737) (lf 1474627)) (node (lf 114908697043081) (lf 4765294601) (lf 140754602934462) (lf 114908697043081)) (node (lf 7969714099905612644488) (lf 1531274456545771588) (lf 3490121) (lf 7969714099905612644488)) (node (lf 88859811084653856798556166) (lf 12913288357382577635406) (lf 10470162448) (lf 88859811084653856798556166))) (node (node (lf 2617319431) (lf 136901614297241) (lf 1957999) (lf 139650191573046)) (node (lf 46730922074117) (lf 7315497029) (lf 3293443) (lf 46730922074117)) (node (lf 990879889489084564) (lf 118761685827734) (lf 3473751) (lf 990879889489084564)) (node (lf 828755251310133384) (lf 17114587343) (lf 123155503644696) (lf 828755251310133384))) (node (node (lf 22541666164741) (lf 17114325175) (lf 141303419117745) (lf 131955623329876)) (node (lf 47830433718291) (lf 14966972615) (lf 3375385) (lf 47830433718291)) (node (lf 1318945) (lf 6376104027) (lf 3342691) (lf 1318945)) (node (lf 4228243495) (lf 9445746396616225063072) (lf 1278059) (lf 4228243495))) (node (node (lf 112710479126669) (lf 55531042021381) (lf 1745077) (lf 15435915366)) (node (lf 12282159251) (lf 101553901350691461298487312) (lf 3227955) (lf 12282159251)) (node (lf 417827) (lf 121510733455517) (lf 3539321) (lf 417827)) (node (lf 3288719401) (lf 15503769766) (lf 16107462768) (lf 3288719401)))) (node (node (node (lf 1089541) (lf 105015777091751) (lf 876643) (lf 15033860192)) (node (lf 7674566190327676371080) (lf 1695949) (lf 141304358969569) (lf 7674566190327676371080)) (node (lf 18924920850) (lf 990910679573102740) (lf 3293515) (lf 18924920850)) (node (lf 127005875314855) (lf 123710025162959) (lf 116557896908816) (lf 127005875314855))) (node (node (lf 10134560903) (lf 136901614182553) (lf 69826438291535) (lf 15033983072)) (node (lf 99516071190675) (lf 13758931085) (lf 3449251) (lf 99516071190675)) (node (lf 12819112087) (lf 119311441764505) (lf 3440987) (lf 12819112087)) (node (lf 1433773) (lf 1585320401457348688) (lf 136349643374616) (lf 1433773))) (node (node (lf 2751668233) (lf 175926021586976) (lf 1153054011731607728) (lf 14362173526)) (node (lf 47832446984211) (lf 16040714383) (lf 3522841) (lf 47832446984211)) (node (lf 6509830161) (lf 14832853147) (lf 3285391) (lf 6509830161)) (node (lf 11879702695) (lf 1892455) (lf 11275624488) (lf 11879702695))) (node (node (lf 9731956871) (lf 1630279) (lf 140754200232120) (lf 16644923512)) (node (lf 14429642887) (lf 132506252353741) (lf 3506487) (lf 14429642887)) (node (lf 1315106069256880132) (lf 1008927827197329564) (lf 3391869) (lf 1315106069256880132)) (node (lf 11216124826914795094032) (lf 925799) (lf 12080971816) (lf 11216124826914795094032)))) (node (node (node (lf 4630683653) (lf 104465954168982) (lf 1941613) (lf 1925300)) (node (lf 1543675923) (lf 1794255) (lf 141304291852512) (lf 1543675923)) (node (lf 102814874558611) (lf 1540282755446358038) (lf 3375445) (lf 102814874558611)) (node (lf 6715398561535624495238) (lf 15101321423) (lf 131951059927056) (lf 6715398561535624495238))) (node (node (lf 13355835527) (lf 1564735) (lf 132507192058063) (lf 16643981379)) (node (lf 99516339658901) (lf 5436465223) (lf 3383707) (lf 99516339658901)) (node (lf 14966546575) (lf 123709622493337) (lf 3408225) (lf 14966546575)) (node (lf 1053944579064430754) (lf 1585320401323032608) (lf 12215091254) (lf 1053944579064430754))) (node (node (lf 84122371432581) (lf 811075) (lf 811059) (lf 15033262176)) (node (lf 100615582834835) (lf 62128917192783) (lf 3326247) (lf 100615582834835)) (node (lf 10805780625) (lf 53332555817045) (lf 3391859) (lf 10805780625)) (node (lf 12819226791) (lf 6912794663) (lf 1597603) (lf 12819226791))) (node (node (lf 927837190414786694) (lf 56630687883271) (lf 208915397443676) (lf 139654083887216)) (node (lf 18143619768341) (lf 1080987069898670284) (lf 3408193) (lf 18143619768341)) (node (lf 99517145063557) (lf 53332690034775) (lf 3539325) (lf 99517145063557)) (node (lf 132503030833321) (lf 8121098341) (lf 123156577386536) (lf 132503030833321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0e269856b0a81 0x60e06381830411 0x1a16063817f0411 0xc7a343c479090d) (w 0x116c18746898606 0x116c243468b88fe 0x52c02182d88d1b 0x7760ec81dd073e)) (q (w 0x13c2347c5830a51 0x15e42bb46918b06 0x1a5606a81028d27 0x84234bc4310909) (w 0x13dc34cc48708ba 0x14c425b84b90b0e 0xe54152469b8a5a 0x118418f469d873e))) (q (q (w 0x1a8618183108d3f 0x1602351c0e70659 0x2e409646a58b06 0x38c00a46a78232) (w 0x85c0d146a981ba 0x160c2b241a383be 0x147a10bc4730b02 0x144a355c5290b06)) (q (w 0x160c29e45138ae6 0x118a356c5810ae7 0x18222aec4bf0aba 0x87a357c231046a) (w 0x15e429046b1849e 0x14a235ac53f0d67 0x1ade18e85738ae6 0xcb235cc5470a89)))) (q (q (q (w 0x116c24146bb8736 0x17dc11b86228d7b 0x90c24346af8d5e 0x1b062c184fc8d7f) (w 0x13f2361c3f10cb5 0x5640a146c58d22 0x16f406285c48d8f 0x1b2e0ac81448d93)) (q (w 0x151423984b90ad9 0x139c29d85168a8b 0x882366c1b5052a 0x12cc27446cf832a) (w 0x1a3418e44e9836a 0x1b4e11f82568da3 0x184a36ac3ad0d45 0x30636480bf0182))) (q (q (w 0x1b262fb822b0c19 0x1b2411882270bf1 0x133625984cc8bf3 0x19062f986410029) (w 0xffe2da83ff0b61 0x14922c0c6c10b01 0x15ac2b445258a8e 0x159a2dac5010ad3)) (q (w 0xc0c23983130d66 0x1b2623e84868d83 0x512273c4e70369 0x1a3418f46d7823a) (w 0x16a411485aa8d1b 0x8bc11a860c8b57 0x90c10745ab8b56 0x2f405a80148db3))))) (q (q (q (q (w 0xd661ac83b08db7 0xec60a58143059e 0x10ec14a85130aa9 0x161c29886d08aab) (w 0x13d427b84b70972 0x1b461218385041e 0x161c36ec56b0a59 0x117423086bf063a)) (q (w 0x13d2368c3850da2 0x158c25444f58ad6 0x1b7e14a80050a2a 0x16a2370c3850639) (w 0x90c12b46e388d2 0x1b9e35684868dcb 0x52c0a2823b04a5 0x12c625984b08dd3))) (q (q (w 0x12ce1878461041d 0x13dc375c5470a61 0xee412a86868ddb 0x12fc25b853d0b0e) (w 0xc0c18e85290a5a 0x11e423f452d86ce 0x1bc61d6848a8ddf 0x85235bc6b70771)) (q (w 0xc7429884b909ee 0x9dc30a830301aa 0x18341d6823f06fa 0xc7225cc18708d2) (w 0x12e424645318606 0xefa25cc6e307ce 0x1bd60aa86f385d2 0x1bde2bb84b50a7e)))) (q (q (q (w 0x12e61f384b90915 0x70e22b81c308a1 0xf9c25c824f0919 0x1bc423386468973) (w 0x11440e1842c8c8f 0x122c16782888de3 0xf9c18c804504c6 0x12e61f384b90c8e)) (q (w 0x135a287c5470a1d 0x11a430944d78976 0x554372464788ce 0x15dc25a84ff0df3) (w 0x9a414946fb83da 0x80c16d859300a6 0x107c210862108a2 0xd9c13b86fb08fe))) (q (q (w 0x114c31046fb88f2 0x188237ec41f0842 0xefc37b82db08ae 0x15dc25a853f02aa) (w 0xf9c37d86fd08fe 0x11a40cb860d06ce 0x9a4187457788f2 0x143628685768def)) (q (w 0x11fc37e81ed0df1 0x15de23c85010af6 0x18942bb84b70a19 0xd9c1f384690c1a) (w 0x119430c450d832e 0x12286c50d0aef 0x1432254c4ab0952 0x1aac37044ab88d2)))))) (q (q (q (q (q (w 0x1862286c3030622 0x10b237cc5f70812 0x1bee2298457056a 0x51a37ec40f0cd1) (w 0x119437c46ff8236 0x191c25584690e03 0x14b2255c6e30972 0x148c25944b9870a)) (q (w 0x15ec25f84b709e2 0x9a430c44b38aea 0x191e27485588a5b 0x11fc16d841f08a9) (w 0x14fc2bd8703877e 0x148429184b5096e 0x15d438144b786ce 0x11fa291c3670a7a))) (q (q (w 0x11a4296457b855e 0x148c0f682568e07 0x1194381452389fa 0x138625d84e08e07) (w 0x95a25dc4bb09f1 0x12dc25a81ed09fe 0x83c230830f0a42 0x90c29184bf09e2)) (q (w 0x61c38081970c1a 0x1204250815507ce 0x11e41b387030766 0x64c0df44a188d2) (w 0x12ac25086e2896b 0x12de20786208943 0x12fe33f84010cd9 0xa52272c4e50369)))) (q (q (q (w 0x100431044f18a2a 0x189430c849509f3 0x12ac23284a108d2 0xe9c08e835a8943) (w 0x13fe20086188957 0x87a11ec11b0479 0x117424345158452 0x134635984d08a43)) (q (w 0x12291c365061d 0x124a252c4a7094a 0xd9c35b44a7849e 0x103c2fb46b78606) (w 0x40a381c6210dc7 0x134a382c31109a2 0x98c14444d38ad6 0x754323843a8ad7))) (q (q (w 0x84a323c483090e 0x1184190470788c2 0x11a425086128e13 0x1c2e08c812e8943) (w 0x1c3619185730779 0x1952387c2010131 0x46405447118812 0x124a38ac0bb0e27)) (q (w 0x119c25047178496 0x1c6602f80968943 0x1c6e32584030c9d 0x4ba38ec0650135) (w 0x564088471f823a 0x29c0a247218db6 0xa542898538814f 0x1c621c7c38f0a27))))) (q (q (q (q (w 0x18c00a453980d6 0x51238cc10d0232 0x14e400a86a90232 0x98c16782c905a6) (w 0x1bb419045398512 0x1b6e36d87188d53 0x11413182d30511 0x1c6607286b08ddb)) (q (w 0x11d407387210b79 0x11a4022826302ea 0x119c3094475867a 0x11d623a84a08e43) (w 0x1b443128495096d 0x16ac11a86af0c2a 0x3f413b8471030e 0x1b8a11ac4750942))) (q (q (w 0x189424a86210326 0x185423386130972 0x164a25bc27708ea 0x53c0ab85bd0a72) (w 0x14e6022826302ea 0xdf425c84930c49 0x119c30985390d6e 0x1b6a368c61504ee)) (q (w 0x32c2de86cb02b2 0x14f42c185290642 0x252176c2ed077e 0x7f403281b3038a) (w 0x1bb4176859302be 0x1c5c12781bf033e 0x14e435b837d0da2 0x189424a8621096e)))) (q (q (q (w 0x98c13b81750972 0xd9c30f83e7008a 0x8d423386130606 0x71623a86150942) (w 0x71211ac2030e39 0x12e430a41c588d2 0x1bc430984bf04ee 0xa5c16782c90916)) (q (w 0x119419e82890542 0x8dc234846708ee 0x1141318175033e 0x67e0e284a107ce) (w 0x1c0a176c0e5043d 0xa8414b82c90de2 0x1194234833d0512 0x98c0cb822f08ee))) (q (q (w 0x71425083e7008a 0x11d623c86be8513 0x1bec38d44a1870a 0x119c2fe846708ca) (w 0x1084259847e896f 0x188430c852d0486 0x1bec23c83670c1a 0x12dc0c3846908ca)) (q (w 0x6dc0de81d70326 0xf9c0e28289033e 0x19b4201867e8967 0x12cc30584650df6) (w 0x75c0ef8193091a 0xa240cf81b7037a 0x8520cfc3e7038a 0x122a0dbc2570d8a))))))) (q (q (q (q (q (q (w 0x11a430b83e70742 0x11a431241bd833e 0x185a0dec1bd038b 0x6f40e2849708d2) (w 0x8bc17641bd833e 0x115c15a8452838b 0xad619486148513 0x26a03ec07d0291)) (q (w 0x10c424142ed80f2 0x10c6079832e87cf 0x88222bc3a1091d 0x1b3224bc043008a) (w 0x1a7221bc4370872 0x154221cc6110c3e 0x8c08844b38ab6 0x1e40f544b78226))) (q (q (w 0x14a63478564897f 0x822199c3330659 0xfba29cc023004a 0x12c400245518076) (w 0x17f601c82208963 0x87233fc19d0441 0x141c28241e383c6 0x1a7617e809c8a0b)) (q (w 0x95a35bc4790909 0x11222dac4730b6a 0x10742234449883a 0xa2e131828a883b) (w 0x9d2139c26104e5 0x5d40d0426184c2 0x9d620d842c8343 0x68a0b9c1730309)))) (q (q (q (w 0x89c38c418582ea 0x106e20984268347 0x63a0c8c16d0321 0x5bc103416d82da) (w 0x63e12c827082df 0xf42103c4150875 0x5ac0bb4271882e 0x5de20a843682d7)) (q (w 0x120edc1db03b9 0x12b400241dd895e 0xd625e8034800b 0x5ba0dac4e30369) (w 0x144414a416f89de 0x109e28b829487a3 0xac214ac5190529 0x14d41a942b18a36))) (q (q (w 0xd4e29b8352885b 0x9c221bc54b04e1 0x1534138443b8a9e 0x111e2af846284e3) (w 0xd2231c56108c5 0x15e421640358b06 0x111e2bc8446885b 0x1352158c55b0561)) (q (w 0x141c26144ad8a8e 0x6d62b881b4895f 0x131a1e8c57107a1 0x158c26e44bd8ac6) (w 0x5be2b1816e8987 0x1221bc563086d 0x14ec26040058aae 0x131e29d84d88983))))) (q (q (q (q (w 0x109a0eec53b03b9 0x13ec26f44278a76 0x132e27d84ca89ab 0x5214ec29d0029) (w 0xa6400a426384c6 0xa8e15180148533 0x5226cc5fb0029 0x18c400a44dd8c76)) (q (w 0x138e322801489bf 0x52277c63d0029 0x189c00a44fb8c66 0x14462d680148a0f) (w 0x5228bc6370029 0x165400a45198c22 0x562e180148a37 0xa92009c0130549))) (q (q (w 0x2c15245358bbe 0x3e00782a48017 0x10ea152c5ed0a69 0x5c4138443b82e2) (w 0x5c60b8843684e3 0x137221bc5d709b1 0x178426f44d98bd2 0x137e2fa84e289bb)) (q (w 0x13ea271c5ef09dd 0x177428344ef8bc6 0x141e2d2851089f7 0x1462288c5e50a2d) (w 0x164428d45178bb6 0x562dc80148a33 0x2c00780130c81 0x37c320451b8cee)))) (q (q (q (w 0x65c1f7453581d2 0x162c25d82108a6f 0x151e13d861a8a77 0xc8c185827d0951) (w 0x1014336454b863e 0x153e20286288a9b 0x18622abc4050c95 0x65c1f5455b880a)) (q (w 0x1b7a2b0c43d0abf 0xc522b1c307060a 0x15c608484d189a2 0x1b222bcc0cd0951) (w 0xb9414a45838702 0x2e426e42df85be 0x165607880a88b23 0xee22d6c0b90232))) (q (q (w 0xe042c185c38d5a 0x81410845d786be 0x19aa2efc0cd0bbb 0xee2201c40d0806) (w 0x8421afc35f0702 0x1426445ed88c2 0x1326035809c800b 0x137a2fdc45d041d)) (q (w 0x137e33d800b001e 0x25603b806d0129 0x15e2172c2e5077d 0x1a94267457981a2) (w 0x189e35286988c23 0x982318c367077d 0x11fa014c2b70052 0x73424242618832)))))) (q (q (q (q (q (w 0x7242fd82b78396 0xf4428e45fb8396 0x12fe12684be8a3b 0x1392319c24f091d) (w 0x72410a416f82de 0x104c13041c98396 0x1600280b28397 0x2ce02780af0211)) (q (w 0x120a01ac035099d 0x120a130c419082a 0xb0e1c383bd0586 0x2c009800f09b1) (w 0x124c21e84a28c6f 0x3e411144a3891e 0x18f61c384868c77 0x191603d82f50131))) (q (q (w 0x1a2a34cc0f709b1 0x81a362c2a9055a 0x1a0c08346c98ab2 0x1b2e0f784e68d07) (w 0x1044368c4090cd5 0x1b7e182830e8db7 0x189a059c4d70165 0x189e12b84fd0d22)) (q (w 0x1a1a376c24709cd 0x11a436d45c38b86 0x122e21e848a8db7 0x4c26f46fb892a) (w 0xd9c1dc44df8cf6 0x189e12186268cf7 0xc42381c6910429 0x120a38cc3b90d6a)))) (q (q (q (w 0x120a356c3b90d5a 0x110c378471b88f2 0x180411286288e3b 0x1c962a283b88e47) (w 0xb6c2a2c545077d 0x7fc0fc81be8e4f 0x1ca621e84550e2e 0x1acc212826d0d15)) (q (w 0x1014300426d8d26 0x26c01080988d17 0x1cae1d183288043 0xfaa396c0f109b1) (w 0x6f624083e9037a 0xdde1bd829b06ed 0x1fa1bdc6b90ad9 0x1fe0a3814503ca))) (q (q (w 0x79637585890909 0x1cbe19d80e70d75 0xc7a2a8c0390aa1 0xef22b9c3b90ae6) (w 0x17c08a437b86f6 0x1cce076832e8e63 0xa2a23bc49508ed 0x1cd6197832d059e)) (q (w 0x1640af80e30225 0x1ce61fc86028e6f 0x181a39dc06d0139 0x67c1f5473d8816) (w 0x17c086419f87d2 0x79c0f1473f817a 0x1d060ce83ee83c7 0xee23a1c0410341))))) (q (q (q (q (w 0x34c25846e78dce 0x13c414a854b019e 0xdfc18485728a97 0x85c242430986c2) (w 0xd44188474588f2 0x354190434f869e 0x14a6294847286a3 0x11cc3a3c6910ac9)) (q (w 0x11a430747498422 0x134626881028e97 0x40a351c33d0d45 0x90c34d474d82aa) (w 0x10bc0cf474f870a 0x1d4e2b284728ea3 0xf2a3aac4050c71 0x14a4190475785fa))) (q (q (w 0x8c40c082088a53 0x110c1ce84908303 0x1d661d08490873b 0x1d563aa846d0c1d) (w 0x43235dc3390d75 0xefa3adc15f00ca 0x1d2c31f475d82aa 0x90c242474b8eaa)) (q (w 0xca4021832c8eab 0x1d86141832a8ebf 0x41a3b1c19907dd 0x1d40a5476580a6) (w 0x11743a44075847e 0x76e0ed809a8e93 0x1afa3b1c2870ec5 0x11ca3b3c479042e)))) (q (q (q (w 0x3ac3b047698ada 0x1dae037809c8ec3 0xdec239476d85f6 0x1dbe0cb822086f7) (w 0x88a3b8c197035d 0x5840884773849e 0x1dde0b3810c8eeb 0x126414b82f10e39)) (q (w 0x1de6125823c8e3b 0x1dee10081fb037e 0x1df605b80c309b9 0x1b32294c3030a51) (w 0x11e4356477f848e 0x294053478186ce 0x29e1a28110814b 0x7a60f482d70839))) (q (q (w 0x107612183850d19 0x1b3a346c23f0389 0x12b43b446cf81f6 0x11b420285e68ed3) (w 0xc7a2f3c4690be2 0x10f424645f18d7a 0x11e41c284828d7b 0x1e161b386a08f07)) (q (w 0xefa3c3c499091d 0xb442b5478985d6 0x174086478b87d6 0x179c2ec478d81d2) (w 0x179e3c585368bb3 0x115a0dec43d0379 0x65c2f34457847e 0xb961b282e48bcf)))))))) (q (q (q (q (q (q (q (w 0x4cc18b846b0051 0xc5e20f84508053 0x5c2138c25f04e1 0x97c21d417184be) (w 0x10ee062877c84bf 0x9b23bec22b0f19 0xa8438e426d86d6 0x1b161b586c48543)) (q (w 0x1c761fd84070cc5 0x5c239cc4110e71 0x120c0ea84e502ee 0x10b42c481cb0d0e) (w 0x14ac3758693088e 0x81406b80a10d12 0x2862ec83030e96 0x1a1c24181d509c9))) (q (q (w 0x1bac34985890396 0x9f406c83210a56 0x1d2c26284bd094a 0x1bb434341718bb2) (w 0x1bac34985890396 0x2c20bbc5d90a56 0xd4a0b8c17101aa 0x106c2198427022e)) (q (w 0x120c12381b50aa6 0x131c0e5847f0d0e 0x1b740bb86930b12 0x5c4344852b0dd6) (w 0x9a4181874b0142 0x2862ec826704d6 0x834258825f0ab9 0x1a1c13e827b01ae)))) (q (q (q (w 0x1a3c352831d063e 0xc4208bc5d90e96 0x9ac08b851f0142 0x81a050c30304d2) (w 0x13a42ac825f0842 0x9ec106824708c6 0x120c130847f04f2 0x15f418e831f0d0e)) (q (w 0x147c292868f0d4a 0x176418180a1061e 0x45e24c87568143 0x5c618580cf0641) (w 0xc7a0bbc6670c6d 0x9ec190420d819e 0x35c1028212848f 0xdac2bd830e84bf))) (q (q (w 0x2c21a9c6930d66 0x106e2ec84a5098a 0x442210c0c30e61 0x19a2216c0e1016e) (w 0x7aa219c40b080a 0x36420d44a5885e 0xf2a25ec0d501ae 0x1f21e5c2f706e6)) (q (w 0xc406d407d84a2 0xcaa018c211041e 0x121206dc0370076 0xe2c366420f8e92) (w 0x2a262c5d90712 0xee2263c2f905e6 0x191a155c3bd0556 0x17642b145538bb2))))) (q (q (q (q (w 0x12c62ec84b08ac7 0x772254c5d90951 0x176427341dd8bb2 0x13a62ec84e889cf) (w 0x6d2272c5d909c9 0x176436641b58bb2 0x5be2ec816e8af7 0x122bec5d90d95)) (q (w 0x17642bc40058bb2 0x152e2ec854a8af3 0x139a2ecc5d90efd 0x194089463783ba) (w 0x19a625882948c8f 0x6aa365c0f30659 0x12d20d5c1b1004a 0x9e418e44b582ea))) (q (q (w 0x27c20d46cd8716 0xe0c1bf84f08837 0x1cc60e682068ddb 0x19a23a4c22d043d) (w 0x3b4110466984ce 0x11e41c280a08eaf 0x1a5e23c86968143 0x1d0e10e8743043d)) (q (w 0x4323bfc27707d9 0x35c18f478d817a 0x1e46234861e8f1f 0x1e4e021803f0dd1) (w 0xe140aa80d50c4d 0x3542f683508c4f 0x1594347856f0976 0x199e23686668bdb)))) (q (q (q (w 0x1e5611f80cb0445 0x11fa3cbc15504ad 0xcc223dc47b06c6 0x13a42ac479981f2) (w 0x1a7c29d84888f37 0xe1406a82430e9e 0x1e76181830e8913 0x11d434d869f0a75)) (q (w 0xc4a29dc24301aa 0x334081469b84d2 0x1a7e1b186de819b 0x147417746df84d2) (w 0x1476077871485df 0x11fa38ac1d109d1 0xd8416f479f86d6 0x12c23d0c3b9077a))) (q (q (w 0x87a067c0cf01a6 0x1dbc14547a3844a 0xd961b283be8f4b 0xd4a199c0f90665) (w 0x61c10a47a78606 0x19dc20286668f53 0x1e3230fc61f0f22 0x364254466780c6)) (q (w 0x12c413f83208cef 0x7840d0427f819e 0x1dcc127814b007a 0x1dcc2ea41e182ba) (w 0xe840f0478d8b7e 0xc74162871a83c3 0xc0c34d42c58716 0x45e1d081168d37)))))) (q (q (q (q (q (w 0x124612784990921 0xc4c190828f0209 0xf8c10a47918606 0x105c2ae47ab841e) (w 0x11f414a44178832 0x157603b804688fb 0x9c21f4c43d07d1 0xd8c2784271884e)) (q (w 0xf40d047ad86d6 0x52c16b8492807b 0xb5e21e83ea8343 0x6fa2eec0d70bb9) (w 0x187c37841bf8c3e 0x2e30f800a8de3 0x4a007c61f001d 0x187c39440138c3e))) (q (q (w 0x1dee30f877a8e53 0x12d2263c61f098d 0xb5c2f544b58c3e 0x187e0ba85f50bde) (w 0x86a3d7c00b0a2d 0x904273421b81ea 0x1ece35986f68f63 0x1eba355c6ab048d)) (q (w 0xf523d7c013001e 0x6fa1eac17d0856 0x5442c747b584a2 0x36413e83208f6f) (w 0x5640b085c881b3 0x7e40ff81be8f73 0x1ef606a87908f77 0x9261268249037d)))) (q (q (q (w 0x1b4a3dfc4990915 0x46428b46d383da 0x434097806300ba 0x1f0e3d6830e8f83) (w 0x1f1612081f30b69 0x97c2ee81cf02d9 0x33c15f829482db 0x2bc1de835f0556)) (q (w 0x97e12d838501fe 0x135c359868f0f79 0xaae2b785670aca 0x1ef602e80e30219) (w 0x12c2334c26b0cd1 0x19a23e3c0ad015e 0x1f26189866984b2 0x1f2e12486ff037d))) (q (q (w 0x17ca3bac0e50ee9 0x19023e6c5db08d2 0xfba3e7c0f501de 0xd0c088478b8f16) (w 0x97c18e416782ce 0xc0c37586b90d12 0x186c0de862084bf 0x7a60f481488fa3)) (q (w 0x16a23e9c0710259 0x1d4430d47d582aa 0x16821f3c3e70906 0x38c320405380a6) (w 0x11041f547d781ba 0x1f6e1b6851a8fb3 0x1e223bcc779037d 0x2e4389478982ae))))) (q (q (q (q (w 0x1f7e1cf851a8fbb 0x1f861c2874f0d11 0x1aae18186ab0ded 0x2523c8c6eb0f21) (w 0xd9c050409580b6 0x1f8e06e84d88143 0x8423f2c0bf0411 0xd9c355445788ae)) (q (w 0x1f9e12286868d57 0x1c1204ac1fd0129 0x3543f0470586ce 0x108e211857a8fd3) (w 0x5ca3f5c0dd0a2d 0x6c40e0878b000e 0xdcc0094173835e 0x62438141c186da))) (q (q (w 0x41400d83128e07 0x1fb60f98256820b 0x1f6a3f7c4450925 0x12d43ec47db86e6) (w 0x1f5c08944b5837e 0x1fce21783ec8fe3 0x1fd6254801709b1 0x1d223fbc1190c81)) (q (w 0x125c13147498492 0x1fee0ac86668ff3 0x88a37fc24b0dfd 0x15440b9424d849a) (w 0x119411681970bce 0x130e26186ec82e7 0x1dba2a8c2770fe5 0xd0c1e646ed845a)))) (q (q (q (w 0x19ac200867c8fe7 0x17fc203865a8ffb 0x16ec20685d08fff 0x200620385b0881b) (w 0x1542176c1fb05d9 0x92c3da4803830e 0x1ed61fe861a8497 0x87a402c3fd0ce5)) (q (w 0x39408948078492 0x12c083422f845e 0xff61fe86709013 0xff2338c3f70c05) (w 0x66c12643fd881e 0x71612481c48337 0x93633e840f0c11 0x1f2405c2250edd))) (q (q (w 0x58c08b407d875e 0x158e12e8562822f 0x108a20dc74b0835 0x56409744138826) (w 0xe001816c8847 0x1f020b6c2610aa5 0x56c04a426182b2 0x154e05a870a812b)) (q (w 0x1f7a38cc3030e31 0x1a415847c1872a 0xac61f9866a80d3 0x168a3efc11d028d) (w 0x15f40d345a382aa 0xebc12887ee901b 0x1fbe1f9861884a3 0x180a407c3f30cb5))))))) (q (q (q (q (q (q (w 0xfc638e860107e2 0x17fe2ff83fb0cb9 0x1a2a301c8010b4d 0x104439e468b8822) (w 0x1cf61fc86628e3b 0xc72361c6c30cb9 0xfe430d480187b6 0x204e202865a9023)) (q (w 0x17d239ec4050e79 0x16c22fac17505ae 0x102c3104815880a 0x1fae07187ea902f) (w 0x17da40cc1750441 0x131c04b481b8822 0x52a09cc11d0272 0x26a263c39f00f6))) (q (q (w 0x207603d814b0596 0x1dc240fc2630a6d 0x207c10c824902f6 0x4e20bdc0f501de) (w 0x17c209cc06b02ba 0x1a3c35283230aa2 0x10bc3bf85ec8433 0x354352820f08e6)) (q (w 0x83e06a86910f52 0x174a05dc0bb0e15 0x10442e9440d881a 0x102c2e845f18b76) (w 0x1dc640b86228e17 0x1b823bfc0d31011 0x1d9212dc25b04ba 0x5d43c5425d82a2)))) (q (q (q (w 0xc2c3c746e1801a 0x8ac06f876e8f17 0x1ea603b80968f1f 0x52a364c4e90d91) (w 0x1e440e814306b2 0x20261c9848a86b3 0x181a40ec7ff0cc1 0x95a1fec3fd0ce2)) (q (w 0x6fa0f7c24503de 0x16408641fb83f6 0x13e02780ce8c0f 0x81a338c2dd0779) (w 0xa520eac48303aa 0x3943ad420785c6 0x19da241c5bf0b1e 0xfcc33740d781ae))) (q (q (w 0x36401787068b7f 0x19de1eb873c8cdf 0x1c1e202846d0c51 0x88a2d9c3f90b65) (w 0x1eac2f6475b81ea 0x836185820c8bdb 0x1d6a107c243041d 0x89410e419d833a)) (q (w 0x6d4275475b832e 0xfd430441b583ee 0x55c2c743f58cd6 0xf041ab837489d7) (w 0x274099812d0566 0x3e43b785be8783 0x199436d8605044a 0x18ac30e846d0cae))))) (q (q (q (q (w 0x16fe07682228b1f 0x10fc19284970ad5 0x125e1f583ef0442 0x12b625685250f21) (w 0x94a292c4050ca9 0x15c341425383ce 0xb3422682fe8caf 0xc52166c493091e)) (q (w 0x135c05781090036 0x1a0e29f86b30a92 0xc723c8c36f0955 0x40a2a8c71b0aa2) (w 0x12c400cc1070032 0x140434884d30bbe 0x11416b44fd89fa 0x6c2b1404587d2))) (q (q (w 0x42418a8311005a 0x1d1c0e4401b8206 0x18da0e4c5b508e6 0x64083802f805e) (w 0x177c26b81c9042a 0x726239856f0976 0xca210bc2170bf5 0x11a40b9456384c6)) (q (w 0x17ee3a8871a82e7 0xe8e1d483a30f5d 0x17a2152c36d0549 0x17ba1d4c40108ca) (w 0x90c2f7c5f50816 0x4411f85bf09f6 0x16fe0ba800d0012 0x17ba152c3730549)))) (q (q (q (w 0x5d41f5842f0e8a 0x17ac37085eb0b7e 0xe36289838c8b7f 0xfe42df45138dbe) (w 0x5122dfc7cd0b4a 0x1fe195807f05a6 0x1902195c2c90515 0x241d485eb8816)) (q (w 0x18da1d4c00d0022 0x41c00c85df009a 0x7722f7c4d309ea 0x5da2fac0ad015e) (w 0xa6414e840108ca 0x17ae2f583a90546 0x18de05b80c309dd 0x13ba370c0bf0eed))) (q (q (w 0x1e2a3a3c05d00c6 0xefa261c0030986 0xb74386475186d2 0x5642a9470d8706) (w 0x1dde1c8832c8aa7 0x157205ac0b50151 0x1dc1d8835903ae 0xd9c362854486b3)) (q (w 0x151623986228763 0x15da2aec5410ad2 0x15762ae86c58812 0xd5416582b30f5d) (w 0x121c346860c86ab 0x10e2346c4790d7e 0x1afe1e483cf05ee 0x1ebc3c5c36d0b79)))))) (q (q (q (q (q (w 0x1afc3d5c2f705e2 0x16f23e6c34302c2 0x1fcc21c882186e6 0x5841a186bf0f9a) (w 0x1afe21787588873 0x10e227fc46509fd 0x10e627f86210936 0x145a3acc39b0c29)) (q (w 0x186a3e6c0eb01c2 0xfcc30d47f387ee 0x209607c876e9047 0xcb407b80f10ac5) (w 0xbc417b87ae8ac7 0xf241e78391104f 0x20a627f8620879f 0x1a941f3482b837a))) (q (q (w 0x11e41b383b70a7a 0xd9c38c43e785d2 0x13fc1f987d08e33 0xad23e8c4650c32) (w 0x184a15ac37d070a 0xbec3d743e787ce 0x11ae235855a85f7 0xcb23b4c769020d)) (q (w 0x3c428b482d8746 0x14402684a8905f 0x49408c83789063 0x16428b87eb028a) (w 0xd54043805f0126 0xd7439340878566 0x24e30b87d50c2e 0x204420885610bed)))) (q (q (q (w 0x106a092c2b305fe 0x1a2400f80338066 0x1a3c188830f063a 0xedc29f853d0d66) (w 0x207a1bcc303070a 0x17dc2fc86670f1e 0x2044143841102ca 0x185407683310602)) (q (w 0x82c092862506f2 0xd541ae82db0bb6 0x3b615980fd0c2e 0xf02092c0b50a2d) (w 0x1dc1968125017a 0xc0404380850116 0x39c1aa8357028a 0x56407e83790c2a))) (q (q (w 0xa7c30b835d05b6 0x24c30982b306ea 0x1ac1e0408586ee 0x32c4168125017a) (w 0x11cc2b784bb042a 0x11411f844f030e 0xb340b2848b05ae 0xc0417f8811010e)) (q (w 0x3b4306835706aa 0xacc1ba829f0126 0x214312861306ee 0xfa4022856a810f) (w 0x21c17f88110117 0xdd414f80850c4a 0x1eac31040858566 0x21623580850816))))) (q (q (q (q (w 0x20a2043c1e90925 0x1e2c0428623104e 0x2f641585468127 0xbfa049c0930c2d) (w 0xecc1598823037a 0x214311829f0126 0x21431184650c32 0x11240cb849681db)) (q (w 0x1d54306822d03c6 0x11e41018453085e 0x15742fb41258c4a 0x1a9423f841f024a) (w 0xc0429f853d0d26 0xd7416d83bf05fe 0x11e414f83b30566 0x24c0aa80ed0c4a))) (q (q (w 0xba092c0850c46 0x8540838485039a 0x135c35282570bbe 0x152429e85050976) (w 0x16f41b786130c62 0x18341518243002e 0xcb406580f901e2 0x187430781250ebe)) (q (w 0x11e41aa82db0bb6 0x24c0aa80ed0c4a 0x184c1b785bc805f 0xc02092c3850d12) (w 0x32c0a3814d0112 0x1a94343823f024a 0xe141dd853d0d1e 0xb6c0aa802f0c2a)))) (q (q (q (w 0xecc159835506ba 0x18941ab829f0126 0xde430a402f81da 0x16f41b786130d46) (w 0x3b4312802f0b52 0x24c1aa835d05b6 0xdd2017c0850c46 0xacc017808988ce)) (q (w 0x21431180930766 0x3b63f7861a805f 0x11340cf812588ca 0x214311802f0126) (w 0xbfc14f8088805f 0x24c1d982b3005e 0x95a017c0850c46 0x90c3aa85ef039a))) (q (q (w 0x1a8c07c85a90c1a 0x11e430e860f0196 0x1a942a485050a82 0x16a2042c3bf0a7a) (w 0x1eba044c1550d46 0x74189409380f6 0x148a0a6c16b04d6 0x754243416b84ce)) (q (w 0xe1c16e83b6839b 0x7a603084c883ab 0x99e1e6802f0791 0x1d7a159c0f30441) (w 0x119c31142cd8746 0x20ba180c46b05ff 0x48c2ca431381ee 0xe441cb87ae8247))))))))) (q (q (q (q (q (q (q (q (w 0x54e0a9876486ab 0x7a21abc1550779 0x138a1bac20302b6 0xa1c3a043778bd6) (w 0xde607d867e850f 0xe4605c80c706ed 0x19ba126c71d0499 0x1594347856f0976)) (q (w 0xe8e0718606872f 0xea61d483f90c3d 0x1b3c07987a50861 0x1cc410b879a81e7) (w 0x5841a1822e8777 0x3543548214845f 0x46c0a443c18606 0xcce1cd8332879b))) (q (q (w 0x6820b1c163098d 0x105436441a1875e 0x113613c870c8893 0x1cf2227c1cb09c9) (w 0x14dc243c61b08da 0x1c1c306449387f2 0x14a2249c493092f 0xfa2263c7450f2a)) (q (w 0x4c007800b04c6 0x126440443e989be 0x137e25487c28993 0x1efa271c8010e35) (w 0xbdc1f445238742 0x10f426481c305e2 0x6e60dc84990902 0x6b40d98185091d)))) (q (q (q (w 0x1c00580270726 0x116417882f704e6 0x7fc21583d502fa 0x12640dc87390e7a) (w 0x12041d4824a804f 0x1264247830d004e 0x11b440b40278742 0x9e013817d8866)) (q (w 0x15ac007803f0dad 0x6160058376807f 0x6b620b8271088d 0x157c13b842f098d) (w 0xa1401f41b98a6e 0x1eec22a83ed0852 0x47408d842f104e 0x16a407184230eaa))) (q (q (w 0x1f1c1ae85bd02ba 0x19a4360830f0156 0xa540dc860d040a 0x1b341be8389035a) (w 0x1e9c34786a50aa2 0x11cc2b385650d66 0x1874312860f08f2 0xc0c18c819908da)) (q (w 0x341eb802702fa 0x19a201fc3d30056 0x11b42fb41b98c0a 0xfe01f82718822) (w 0x1a2c07a880b0ab5 0x57411887bc84e7 0x2bc05585cb0b62 0x156c33484a90d82))))) (q (q (q (q (w 0x6b4139854f040a 0x1014332863909e2 0x159c3d3802b07ae 0x15441c482c508f2) (w 0x11cc2b286a50d1e 0x153434581990606 0x154a01fc03f004e 0x9ce187819986ba)) (q (w 0xe24333866909b2 0x14a418e80cb013e 0x27e20286650606 0x1eb42ee85530fe9) (w 0x124c187824306ba 0x8c404f8277051a 0x15bc25d868b0ab6 0x1a9416285670d66))) (q (q (w 0x153423985650d1e 0x18e43328303004e 0xecc2e587b9080a 0x27e20285b1007e) (w 0x14a40d680a30cd1 0x1b04188828d06c6 0x10143d386b30606 0xa541c481cc8147)) (q (w 0x1f1c04f41ad8ab2 0x199431c81ad0146 0xc0c34782c5080a 0x159c3d385650d4a) (w 0xf5c2a6847908e6 0x27e013817d0896 0x34c3b7822b0b61 0x364294854f0196)))) (q (q (q (w 0x1a3c202809f04fa 0xc0c34584730aca 0x179c236860c813f 0x27c01f831901a7) (w 0xc0c06c809f04e2 0x36623985650d1e 0x73630285e70c55 0x159c36082590145)) (q (w 0x1a9434782c508f2 0x28e18184730aca 0x28c3a587c70359 0x10441eb8319039a) (w 0x1594352868f058a 0x159c23c87a70606 0x5f4225820f08e6 0x11cc2b280d9007e))) (q (q (w 0x2bc05684de839b 0xd441558279051a 0x190c30585e70c5e 0x1a3c20881cd0cf2) (w 0x11cc2b385650d66 0xfc01383030632 0x11b431241cd81b2 0x145a013c027013e)) (q (w 0x2c400b801f04e6 0x135426585bd0006 0x8c430e80a3035a 0x1acc2b784bb0e96) (w 0x1a9434782c50822 0x11e43d383030aca 0x982107c4730ace 0x7c3f5830f06ba)))))) (q (q (q (q (q (w 0x16f400180b1002e 0x6b405584d50996 0x83c236861d0146 0x12ec3a583d70896) (w 0xb1420886b30ade 0xc0c2b286a50d1e 0x11cc2b384790f4e 0xc23685a88007)) (q (w 0xc3c0cc84368007 0x16ec05881b9002e 0x11d426585dd0712 0x181405181ad0486) (w 0xf5c22580030b4e 0x1acc2b784bb0e96 0x1a9434782c50822 0x11e43d383030aca))) (q (q (w 0x9c2001c4730ace 0x9c18c800301a6 0x27c0e680d9007e 0x11f40d6400382fa) (w 0x1cf42368810804f 0x13ea001c003007f 0x1f1a04fc2630e66 0x28e084810701a2)) (q (w 0x332058c2e306c9 0x14402684b10f8e 0x3542b940518146 0x89c05340cd82aa) (w 0x1bc41fe40d381ca 0x11b419882d10502 0xf740f2835081b3 0x1ec412b419987be)))) (q (q (q (w 0x1dfc34a85f50afa 0xe320d6c4d70a0a 0x46409641b9869e 0x195c37a40a5814a) (w 0x5643ef41cd82aa 0x10ac22a41e5874e 0x4741b6835a841f 0x61e0c383ee84b3)) (q (w 0x2ce06780b30a4d 0x123a043c11d010d 0xb41cb4261874e 0x98e1d78358805b) (w 0xc2139c15f0745 0xc1c14a85d9099a 0x1dfa018c461060a 0x1f1c067804b006a))) (q (q (w 0x2cc3824035815e 0x73c0e980350622 0x109c2bd857d0f2e 0xe0c1818155052a) (w 0x18cc306403586fe 0x188c0d68625092a 0x11cc1be83850c42 0x14fc2b3867b05ca)) (q (w 0x183c30e85270d66 0x1854181816b02aa 0x5340d3404b8c26 0x1e5c0e780570dee) (w 0x17d426d84e70afa 0x141426b84e10efe 0xc440aa860f0c3a 0x15e30a86130606))))) (q (q (q (q (w 0x186c37d81cd0c41 0x189414a827f019e 0xe141c1837f0c46 0x15bc33d847306fa) (w 0x187402b85330a92 0x2b402581550c1e 0x18541818311015e 0x1f1c08140578c26)) (q (w 0xe0c1bf831b052a 0x14fc3bf867b006a 0x149c359850509ae 0x1874309804b00ae) (w 0xd630a81550c1e 0x12e081804f0211 0xdfc14a82df0ea1 0x9d2027c7a10706))) (q (q (w 0x1f9a02bc1c70576 0xd9c01a40b3870a 0x5543184035861a 0x5361808612819f) (w 0xe1429d416b86ce 0x1ae427e804e834f 0x1e5c0db85030312 0x6260aa80d503e6)) (q (w 0x13a402785ef0a81 0x18340c480d502aa 0x151a027c61d0c1e 0x1c24108418987ae) (w 0x18920d6c6910d1e 0x5cc3f941b78fa2 0x1d0a0e3c40f0bee 0x162c3aa41cd83c6)))) (q (q (q (w 0x8541e084bb07b6 0x90c06a83030332 0x73e3e384ac8333 0x1e9c2c5802704fa) (w 0x11e427984f70976 0x74c0c3821483a7 0x90c06a860f04ee 0x66430d853b0716)) (q (w 0x61e30e860d08f2 0x162401387150ea9 0xf0429586eb0f4e 0xe2c0cc81870642) (w 0x183c23c853b0486 0x119c309830309fe 0x10e42d480d50c3a 0x148c31040278c1a))) (q (q (w 0x61e013862509fe 0x139c25485f50209 0xf64223820509ca 0x416359818d0316) (w 0x8fc22f86bf07c9 0x115a0c6c2150426 0x186c0c6810508ba 0x12ec26b84b3030e)) (q (w 0xd44299852b0a5e 0x13fc310849b0c1e 0x187423386130606 0x183421c85a901aa) (w 0x189405e80270c4a 0x5cc4114027804e 0xc6401384650c32 0x2f610081fa804f))))))) (q (q (q (q (q (q (w 0x99a013c0270e01 0xce424d835502ba 0x4162de80270c2a 0xf120c3c0270eb1) (w 0x185419c81871042 0x416082849b004e 0xf3c3bb813506b5 0xbdc017882706aa)) (q (w 0x185419c849b020a 0xcb2013c829004e 0xdf437341058626 0x2261d28088826b) (w 0xa7c0de828b0e55 0xbac1ba8592830f 0xcb42de808505b6 0x184c1b386e706fa))) (q (q (w 0x189423c83010486 0x185c0448007030e 0xd9c09a4085804e 0x90c1898613065a) (w 0x185c04484790602 0xb340c34089804e 0xa6c04280890c4a 0xa0415a40859052)) (q (w 0x142044c0270c2e 0x15ea09ac52709ae 0x134426787c70e06 0x32c07385a900a2) (w 0x185c1b3852d065a 0x183c30e8295004e 0x22400582a708ca 0x175c373837d070e)))) (q (q (q (w 0xc043098367010a 0x9c30b84790486 0x39c3fd4085824a 0x5542d485bd046e) (w 0x9c30b80850113 0x9c0448616810b 0x113c3d887ec8113 0x2b4026883103ba)) (q (w 0x135c349874d020e 0x1bcc2a4853f0a0a 0xa5c22186f0824b 0xca4145832b08ca) (w 0x18840de8495000e 0x184c19680cb024a 0xeb436a85a905fe 0x185c238860f0c3a))) (q (q (w 0x2143128017004e 0x5ac30b40858112 0x3e439a4089804e 0x1834003822d104a) (w 0x3ca003c089010a 0x145c21886cb059e 0x216003822d0d9e 0xeb4079c0070209)) (q (w 0x164c11b8646820b 0x53c0aa81570b52 0x189423c82430dce 0x185c0448327020a) (w 0xdf4042860d004e 0xc4c197408581e6 0x1e3808007010a 0x184a01ac0350e41))))) (q (q (q (q (w 0x21623384650a5a 0x71a079c1730bed 0x109a082c621000e 0x150c3d884c100d2) (w 0x90420982e90de6 0x1a60aa801902a6 0xda41b384c30009 0x41c00c804d00d2)) (q (w 0x1b7426984f50e9a 0xc24226860f0c3a 0x9c30b815501aa 0x1bd41b4842680d3) (w 0x1a20a9c5410f62 0x1134184815307ee 0x1834362804f01aa 0x554307861d020a))) (q (q (w 0x1c30a80270c2e 0x184a082c621010a 0x6f4233861b0d56 0x183406a81a70c4a) (w 0x1c30a80270c2e 0x5ae2328619020a 0xe1418786b50cf5 0x184c31283670606)) (q (w 0x5ac116846708ee 0x1854013861702aa 0x2160828085000e 0x4160f785810165) (w 0x185c04280350bed 0x1aba01ac007004e 0x1aba042c1bd0f6a 0xd42d48471081e)))) (q (q (q (w 0x61e1b3879c82d7 0x11c401a80850b51 0x1c82042c16b0c42 0x185c04286250142) (w 0x16ac0038615004e 0x9bc0194085806a 0x1b7418783110d12 0xd9c18184b90d66)) (q (w 0x1a3430985850b0e 0xe1401a85a908ce 0x1c30a80270c2e 0x189423b84f8800f) (w 0x11940428619000e 0xc7c00f841a800f 0x1acc36e86a1061e 0x9ec0b685850b0e))) (q (q (w 0x12e41f3827d04f2 0xd9c07e8479070a 0x184c18180270c2e 0x1c19e86150682) (w 0xd60b9860c8067 0x12019c033036d 0x41c147804d02e2 0x134c034874d0032)) (q (w 0x113418481530dba 0x82c06a86c5009e 0x185c0aa860f0c3a 0xd4371404d804e) (w 0x16a40de8621009a 0xd1c186861507ae 0x203201ac007004e 0x12c082801d0322)))))) (q (q (q (q (q (w 0x426a81a702aa 0x13c42a5883101e6 0xef416e8295084e 0x138436e86b9041a) (w 0x16241b0836909ae 0x1e0c356858b0b0e 0xe14306819f085e 0xd43128479034e)) (q (w 0x554307861d0c2a 0xf5c01386170b52 0x14f435285fa803b 0x9c30b81550cf6) (w 0x14fc05840358c26 0x7fc0d585168097 0x8b40cb87490566 0xa52026c5db01f2))) (q (q (w 0x135c136804f80a2 0x18343aa858b0b0a 0x185c0aa860f0c3a 0x1be2034c479004e) (w 0x10bc0348287009a 0xf4c2008621033e 0xd41c083870c26 0x185c2d48007066a)) (q (w 0x743128577004e 0x1bb41928536806b 0x7cc1208796809b 0x1a0c092857909ca) (w 0x55437985490a0a 0x1884371804d0c1a 0x2243098035037a 0x183c30e801d066a)))) (q (q (q (w 0x9c30b85a9000e 0x9b402540078066 0x119400380ec803b 0x1c40d8622800f) (w 0xce0038544804f 0x121411f819d0bcd 0x65c18c83eb085e 0xcc2b286a508f2)) (q (w 0xd6036870e8067 0x1c31180331035 0x1c3b840338c4a 0x1d1411f863a8097) (w 0x18540cb855f085e 0x1c31186250066 0x1c13886228067 0x17dc20380330c32))) (q (q (w 0xce00386230066 0x1c31182d7102d 0x9c0198197009b 0x1c40886228067) (w 0x11fa019c03300d3 0x2161b483b7055a 0x1d9a044c4bd0a51 0x80c22940ed870a)) (q (w 0x9c3c4849f0b26 0x15b435c86170902 0x1a4c00386ef083e 0x188c239842f0ace) (w 0x10d420940f3800e 0x1bbc3a280f30c42 0x7542b386930c1e 0x1a942c1856d0d72))))) (q (q (q (q (w 0x188c30b84730aca 0xcc3068243000e 0x41617a82fa81e7 0xc04309836701e5) (w 0x1d4c31140f38c2e 0x4143b54125800e 0x55c2c9820300ca 0x1e4416e87af077a)) (q (w 0x189401386170c26 0x54e0ac82bd01e6 0x14c41b382bf076d 0x1ae42de804b02a6) (w 0x1c31184730ada 0x49434786170706 0xafc35c835682a7 0x35423983230ada))) (q (q (w 0x49434781530b52 0x188c019860d0706 0x5c2092c617000e 0x159434784b10522) (w 0xb42b784d70032 0x81c23980d50ed2 0xc24092860f0c3a 0x183430b85a901aa)) (q (w 0x55400386230066 0x16a43ae86170b52 0x185c239856d0d72 0x185a0a9c0070c46) (w 0x5c20b5c5a902aa 0xb400284c30312 0x5ac3b481030032 0x1a3c0a9836706d2)))) (q (q (q (w 0x15bc2b284bb09ae 0x18742d480d508e6 0x694019860d0c1e 0x185c0038623004e) (w 0xc2c12384c2800b 0x204200cc0d70962 0x6400b8517008a 0x183c1b484f1052a)) (q (w 0x69409283610c3a 0x12ec0798625004e 0x11cc2b2868f0ade 0xcc30680070c46) (w 0x10140c740178c2e 0x413e802d0526 0x11cc2b6850f002e 0xcc30683b50aa6))) (q (q (w 0x16f41b3835d000a 0x183c1b483d10a12 0x188c30b83610c3a 0x24a000c125000e) (w 0x19404e809b00de 0x164c00bc1590406 0x9c30b82db05d6 0x18943c8800106f6)) (q (w 0xd9c309800501e6 0x1c31186170b7a 0xda43e2857a8003 0x1834000862106c2) (w 0x185c30e860f0066 0x609280070c46 0x1e4400bc105002d 0x12c0ab85930033)))))))) (q (q (q (q (q (q (q (w 0xd9c30985bd0002 0x3cc31280270c2e 0x640134001800a 0x164c2de80f30c4a) (w 0x11cc2b686b90f12 0x1430b80070c46 0x1c5c25a40058002 0x22c21e83d5075e)) (q (w 0xc3c2ad881104ca 0x159c30986b30606 0x9c2ed8473000a 0x188c18c80f30c4a) (w 0x60258001000e 0x1bfc16d820f037d 0xedc1d680e70406 0x55c35c85930b7a))) (q (q (w 0x11cc392856d029e 0x13421e819306ce 0x176c40b855b1022 0x9c00386230c2e) (w 0xc0430980f30c4a 0x19ea002c0010c2a 0x188c239856d0d72 0x184a00cc155000e)) (q (w 0x142d4801908d6 0x1600386230c2e 0x102c31087291021 0xb041c7847b083e) (w 0x176c1d880cf05b6 0x1894013860f0c3a 0x141be800101e6 0x1a4c35985a902aa)))) (q (q (q (w 0x11cc2b686b90ace 0x1c3118617029a 0xdf416983308033 0x430a87cd000a) (w 0xd341c7402d8032 0x274037802d0f5e 0x594101823503d2 0xb04175859300ca)) (q (w 0xd9c1d883bf05b6 0x1acc34986b90096 0x16f423985670ada 0x9c30b860f0c3a) (w 0xc04309800501e6 0x1c31180010032 0x92c017873a800b 0x5c07381e50956))) (q (q (w 0x164c2de80650406 0x140a7804b02ae 0x189400086150032 0x176c30b802701e6) (w 0x43a002c1610003 0x464093851700c6 0x1d84073801700fe 0xdcc1aa836d0f5e)) (q (w 0x209a00bc5bd0002 0x41cd83c704b2 0xa200bc5bd002e 0xc30980c106e2) (w 0x188c00080170c2a 0x1600285bd000e 0xcec30980030c29 0x40038623067e))))) (q (q (q (q (w 0x5c0028026802f 0x3441a787c8800b 0x1b6410a80ff08c2 0x11241dd81d10dca) (w 0x1a1c16382430bbe 0x141425d86b30d4a 0x1d142b785670aca 0x90c180861308e6)) (q (w 0xcc225860d0c3a 0x142d480070c46 0x1892002c06907ae 0x403480050a46) (w 0x10bc18b86ee8003 0x188c0008816800b 0x10f42484001800e 0x5e07187e2800f))) (q (q (w 0x6fc0bb826309b1 0x52c08d811d0232 0x5c0ad85e90d8e 0x19b200cc06f00da) (w 0x92412586290942 0x3d426c40278bd2 0x1d3c20e40298a3a 0xbe239866a805b)) (q (w 0x5da019c56908ce 0xb2025c791075e 0x18a406580330b0e 0xce336802d8052) (w 0x1361ca839f02ed 0x5da034c0f70e59 0x19aa03fc3ab074a 0xb62045c0ed08ce)))) (q (q (q (w 0x79c023808f811e 0x3c0a5828303be 0x4bc26c811d01ee 0x1e4035815b0176) (w 0x512049c06f00fe 0x1fc049812900d2 0x1e4035806f02b6 0x24e0d3862880d3)) (q (w 0x196c0a2807d0065 0xdbc1b8812902ee 0x12240f684a48067 0xbcc0ed407d8c4e) (w 0x7ac04882d8813b 0x1f4048c66d088a 0x16c4314809d0cb6 0xa401b80430082))) (q (q (w 0x1364007813b002e 0x56c03c80330176 0x35e08e806f00d6 0x26a01dc03b011d) (w 0x76401d80470592 0x35c0a581df03ce 0x4bc26c811d001e 0x1bc0ad80330176)) (q (w 0x1a432a807900d6 0x16c403e86288067 0x75c1ac80190052 0x1e4035815b03b2) (w 0xa632d866d0caa 0x24a03ec36f0e3d 0x23401c85b1097e 0xa404d408d80b2)))))) (q (q (q (q (q (w 0x1a432a8079011a 0x13432d804b0cda 0x1f40bb82cb05aa 0xa6019806f02b6) (w 0x1474045c08b0c51 0x19b432d802909b2 0x1954019804b009a 0xa6035806f00d2)) (q (w 0xce12583af0291 0x69c32a81230d31 0x92400b86290b62 0x46c2f483cd028a) (w 0x17a4124808a8097 0x1a4016814280d3 0x19b4025807f0caa 0x4bc1b8865b0066))) (q (q (w 0x17a401481bf0236 0x5dc03d806b00da 0xa6037815b00fa 0xa4016c0c90001) (w 0xd9c18180cc8053 0x32c28a802e8067 0x42a085690ae6 0x18a412481550cf6)) (q (w 0xdf403685e90066 0x1fc32a83670606 0x192c037804d0cb6 0x2fc069402f8052) (w 0x17a40e2800102b6 0x1fc026802900da 0xce01785b100de 0x6408c805909b1)))) (q (q (q (w 0x1fc026815b0286 0xbc2d8801700de 0x2d426c401980d6 0x16c400b8077027e) (w 0x1a22017c06b005e 0x18e40198629097a 0x7c2c386dd06fa 0x16143598311061e)) (q (w 0x1b40178019004e 0x13432d830306ce 0x1fc32a80290c96 0x8f40df401980de) (w 0x7e03685e900f2 0x27432d87e10121 0x10c02086290caa 0x136407a80f7006e))) (q (q (w 0x4640df80cb02ee 0x5241e6814b023a 0x1b40ad85e9003e 0xa4325806b00de) (w 0x1fa432a401f8032 0x196c00b80f70b62 0x26c16482f3008e 0x94c0ef81d90076)) (q (w 0x19b41248629037e 0xa52013c5e90496 0x16142c48353039e 0xe2416c842f090a) (w 0x196c23c853b05e6 0x16c432a83030fd2 0x1ba4065801701ee 0xaf401381bb0f26))))) (q (q (q (q (w 0x18a411f86390cca 0x17a4125866d0492 0x641ad40278056 0x1fa432d836d023a) (w 0x92431480290c96 0x1b400f824b0cda 0x195403781770bd2 0x51400b80f70b62)) (q (w 0x56c0138177023a 0xa4325806b00de 0x9e036801f0032 0xae33584690c31) (w 0x1fa432d802f8006 0x195433686290b62 0x4640a2801701e2 0x192c0ad802709b2))) (q (q (w 0x92400c806b0052 0x17a4036801f0496 0x2a4095835a802f 0x1dc09e817709b2) (w 0x7c00b814100f6 0x5e037806b0032 0xdc06d83c301b1 0xc234866a8033)) (q (w 0x16c00080190caa 0x1ec1798097009a 0x5741b6837302ee 0x7e23480008033) (w 0x18041e680bd0df9 0x26405284d900c2 0xbcc04b85e9009a 0xdcc0bb807b02ba)))) (q (q (q (w 0x1272013c01706da 0x1aec11c80d9049e 0x14e408d813b017a 0x19540008027025a) (w 0x17c0118061005e 0x264052809709b2 0x5dc03d801705e6 0x5741b9804d06da)) (q (w 0x167400b80190bd2 0x1c6200bc1510b96 0xae413a4019870a 0x171c00185c48047) (w 0xa61b385c4804f 0x2a017c6db0001 0x1642019c37306da 0x158a01bc5c5018e))) (q (q (w 0x11bc000403b875a 0x10e00781848083 0x11e1b981c106da 0xe32021c0130085) (w 0x7c4272404b858e 0x1a61198000809b 0x1f634786a509c5 0x852010c0bd0041)) (q (w 0x7c304407f8316 0x2361c186708117 0x2047c0bf0001 0x32409940918a2a) (w 0x25e0bc80008127 0x204cc1830001 0x314000409d8452 0x2d61048000814b))))))) (q (q (q (q (q (q (w 0x205ec6a70001 0x31c00040bf8d0a 0x2e605c8000818b 0x205bc0b70001) (w 0x11b400040c38186 0x3261188000818f 0x2069c17f0001 0x89c00040d7844a)) (q (w 0x36e29c800081b3 0x2078c1a30001 0x1c8c00040f38b5a 0x4160c080008207) (w 0x2087c43b0001 0x1084000411b885a 0x4963d180008247 0x2093c80b0001))) (q (q (w 0x1f9400041298fba 0x4fe3ad80008257 0x20a0c6e10001 0x18dc00041438722) (w 0xde01b80008293 0x1942000c0930001 0x12c3434093803e 0x13ba025c479090a)) (q (w 0x95a0a6c0f501de 0x141a03ac08300ea 0xf2a041c5bf013e 0x36c40f409f82ba) (w 0x4fc07780f502f6 0x174a0a9c0d7024e 0xabc0184165804e 0x1962018c311062a)))) (q (q (q (w 0xe843c3416b803e 0x5c624c839c82db 0x5ce1c083610771 0x5de03580c50265) (w 0x16602c80eb0219 0x6e18a82a90035 0x22e063868b0115 0x1d8c04541798822)) (q (w 0x16c320417b8812 0x180a0bfc08b00c2 0x16cc2d280c702a6 0x101406385b082a7) (w 0x60e0d9808a8303 0x61620280c70cb5 0x38607080eb0c81 0x6261f9817b0ce5))) (q (q (w 0x5aa0acc1590ba5 0x624335418b8daa 0x1144024105820a 0x15403a40458d5e) (w 0x414045815903ea 0x1e242a48505095e 0x9cc2d0815705d6 0xeb40758367008a)) (q (w 0xcec33083370ca2 0x932022c16b0316 0x1160b58045020a 0xbb43bd873b0ef1) (w 0x1d6014850c80ab 0x22a02ec05d0115 0x1b4c14440eb835e 0x1643204105891a))))) (q (q (q (q (w 0x39c39f808f01e6 0x51c03b87f680b3 0xb1c22441598296 0x62622e85210eaa) (w 0x16da0c5c6a50095 0x636078801f0b66 0xf20c7c01f0b6d 0x93c0a5812500f2)) (q (w 0x82c3db878d0742 0x7840c68481029e 0xf406b86b0807b 0x4942ff8660807b) (w 0x55401e824f0122 0x31c407403d831a 0x5b41bb40798cba 0x24612780d7017e))) (q (q (w 0xbf4152806700a9 0x14641bb8171022e 0x2a02ac091049e 0x12640b8809f04c2) (w 0x102400b40678742 0xfec32640178116 0xdc406380170ca2 0x9443bc80710266)) (q (w 0x53c06280090116 0xcc0398132802f 0x24404e80170016 0x1540338087018a) (w 0x1e41d080f501de 0x3f40a88155007a 0x5e127814f031a 0x24400b81cd094d)))) (q (q (q (w 0xe8412780f501de 0x6340aa803d00f2 0x10400f8164802f 0xf403c801701f2) (w 0x103200bc18d02aa 0x4fc00f83a1000e 0x16da01ec017049e 0xdc4000405587fe)) (q (w 0x167c001806b0c9e 0x7c201801f0cfa 0x93c09f808b018e 0x54438883a1000e) (w 0xddc045803d00aa 0x3e40778007027e 0x3941d0824f033a 0x5c063801f029e))) (q (q (w 0x1560aa881c8003 0x93c09f80c7003e 0x16da000c0170002 0x4fc00080678c06) (w 0x5c063801f049e 0x168c2e4400181e2 0xca01ec03d00e7 0xddc03881330342)) (q (w 0x51c3e581430232 0x1dcc1d08175000e 0x53c127819d0336 0x1e01e80170002) (w 0x1c02a801f00cd 0x409380c7003e 0x165a000c0f1002e 0x1e2cc85a10006)))))) (q (q (q (q (w 0x5e06c80e50bf9 0x43411780a502c9 0x3640a7872f002e 0xc0a4401781ca) (w 0x2dc087833b0c82 0x434089822f0186 0x146a019c0e501b2 0xa8c00f81490006)) (q (w 0x43c14c829d0106 0x82c06180b70216 0x59201ec0fd0b7e 0x1dd419f83430676) (w 0x53c00b8033007a 0x1df426e401781b2 0x5e43a386670006 0xcec19f8141029e))) (q (q (w 0x23c38980d90eea 0x201a019c01701ca 0xcc2fe86410132 0x3940b381410e26) (w 0x23c07e85bf01b2 0x13ac2e44017802e 0x43402f80250256 0x5c06c814f0186)) (q (w 0x7c330402581ca 0x5c01ec1850067 0x19fc367873880ab 0x1f428f405f81b2) (w 0x171c18183850f0a 0x173406080ab00be 0x17e04780d90cfe 0xcf42e3827b00e9)))) (q (q (w 0x1cdc2e6805f0ba6 0x13ac2ea80150cfe 0x23c05280b70182 0x39406c80010156) (w 0x120c2f84015804a 0x5400f81570416 0x29a02fc0d900aa 0x5e202cc5a100b2)) (q (w 0x19e06c810d00ca 0x19c2fe87130a31 0x7c02f804100b2 0x1540ab8015021a) (w 0x39400b80d9029e 0x15804a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17114259489),(1,123703179010133),(2,114857398681837378816827484),(3,9150598488138068394000),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,12282175521),(12,4685909891720541372436),(13,56497869158019043824793587025449263124),(14,454916894383251488),(15,249),(16,596749969941091719748711989381),(17,130307430523052),(19,1013427578130890873),(20,116558702321757),(21,15301804132),(22,14295474325),(23,1867817),(24,31060366581669014535857774599062884043363029549076),(25,15033368672),(26,72845455256526777952116878),(27,116558232862804),(29,1148536666665009284),(30,1835104),(31,1884281),(32,213),(33,131956026753228),(34,77078171274625285733941334),(35,1080987620459790493),(37,7748194937404992988558750296588350),(38,217710416240657),(39,46525130010744942251767831228198420505),(40,123622995615119366364069913),(41,1116971880478351369),(43,15906668685),(46,84121834545192),(52,16711622825),(57,123155772538913),(63,11437445230550092996630),(66,14021110830164813267021),(68,299607786779900425502252507140),(69,1376296),(70,1585320400987480096),(71,10537345173),(73,14228062292),(74,779215654804922503),(75,11611218085),(76,101166680875141),(78,16711622839),(80,572010484829167671),(81,1012719580079057849254460727304),(82,14295441557),(88,1585320400853245984),(89,1720444883154165807),(90,12349374612),(92,10537312403),(93,990909026748571795),(94,87971467518092),(97,10268876933),(98,10537312389),(99,229),(100,12416524441),(102,29319919527919614859599897),(103,1585320400853270553),(105,11342749829),(107,12416639145),(109,12349153413),(112,9150553418602596302968),(117,828753601908244520),(118,572023679639806007),(121,14429692051),(129,1026922426577371176),(130,96723511450686485371133984),(141,7969961814928219381907),(145,7969822190145161535621),(147,127005875314838),(148,10537320595),(154,123625246117896358929367065),(156,68007870329103000978653317),(160,8301863581822666064008),(166,963870935705747542),(169,100615515480088),(172,5030587284512937070927060986265720),(177,1013423728363749521),(181,14362280022),(183,477411250738151442),(185,1585336894333083680),(187,990879889489010821),(188,1376377),(189,127008022519909),(190,1966201),(191,9150242665829321605160),(192,10201538584),(193,828759099466383400),(194,15033376864),(195,1531277205459083332),(196,945824577541333368260711047214),(197,8376949635118194771701115086454846),(199,10201530392),(214,15237402456538739040278),(218,4132548081012563050512),(220,56494339993990114379708428226505752596),(223,102266259734690),(225,1153054011731607725),(228,299613528476531285343993012246),(229,25502244956),(263,8892402626147359522989),(267,11437553349376742924335),(268,124830114018639879542071318),(269,855785096552431751),(292,105015642783906),(293,140200551743650),(294,16644964520),(301,1540300898059345987),(302,153933305790481),(303,8701468188776658409987367395074069),(310,229254953082957),(324,1153054011731583152),(330,15053020595190753755202),(336,1148550411433287887),(344,136354743648359),(347,1720444884831576111),(353,115465402853049207104331808),(367,123314603042287727034376258),(375,2271892347914856037619194541916176),(388,436899197472735254),(409,123709488275639),(425,1878068120527716429),(431,12987079838376621940768),(444,1040449723772100743),(455,311992929939422362203222278210),(472,114860497194348781022847008),(480,26297272838396777641328665),(486,8191210155471317213326),(504,126459139391609),(506,1117018063188721767),(531,14942340130748496445506),(537,16107995257),(548,504464188006580270),(561,1927607717301207090),(570,210015244501047),(573,208914457780309),(579,15436030054),(581,1153061708514517214),(587,12214804534),(593,9408956497308086419646),(603,7969822190145161576581),(604,572010484829167686),(605,3547447),(610,38387305910397901178683438),(612,1148550411634614491),(617,3449113),(619,3547417),(620,1026900988382969956),(622,954843394345042004),(631,963850593599782998),(642,3547457),(648,1008886589873487968),(649,56494340006369817336063035407614967874),(657,140203907670241),(658,125358687854678),(660,544983389372465174),(666,9150409303414520447096),(667,127006882062505),(669,572008835561480217),(679,125356540370998),(682,2271904730338006202848682145497134),(683,125358553636948),(696,27808430103891370167140360),(700,14647012062339038109700),(701,3911115110478942584878),(711,7181353014),(721,85772108308513),(730,66524614623264),(737,4685909895569302077472),(747,4685909893919564873760),(751,1396149973036507155),(758,520014102812356786808349774545902649942038),(762,14942245541958624911366),(766,828762946817564807),(767,1035951070872805472),(776,3137817),(798,14093884496543492988990),(800,1116972980930379896),(802,8892262985418631422092),(827,15301812327),(829,1585320401457291296),(831,1040432681274491015),(835,210015244501054),(839,3383639),(840,3383607),(841,3416445),(843,1720444884228038718),(845,1531279404482338836),(846,72846082459336082153635976),(847,186923084324932),(850,3383679),(857,3416405),(859,210015244632126),(860,3514721),(862,1153061708514517182),(865,1035953273654157408),(871,968375087236718727),(872,136354743648297),(876,1396185707164614694),(879,186923755462741),(882,1441221703438303264),(883,38387896215219308503482400),(891,1531279404817883218),(901,16107405433),(907,140203706269883),(914,544988887534764064),(919,15101255833),(926,15436906617),(930,69827109437502),(933,67),(938,1720444884832075831),(939,968375087236694169),(948,544953148775776264),(950,72845344589573134576918664),(960,4685968444013859741728),(961,1720444884026662999),(962,1531277205459083284),(964,193520556802065),(971,1441205211233648665),(972,122060220711095),(975,1711434935858536525),(980,7674566190327542120583),(984,222108462866487),(985,1878056576125411410),(987,85771570913305),(992,1117016417612955768),(995,15089819494548301324294),(999,1116993323036344440),(1001,6383294111765882896517),(1003,1116976830361927800),(1004,132506654728358),(1005,9150598491985956544632),(1016,614083548268930285512661434488),(1020,7342632904284024488068),(1022,136355549839480),(1023,1026943871618064480),(1025,127001042673703),(1033,125359358943328),(1034,125354527105048),(1036,101167352012950),(1048,1787965337627672585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x137407a85fd0f51 0x5e04c806d017a 0x1ac06d81390259 0x3bc01b84dd004b) (w 0x5c124821f01ea 0x9410f40178bc2 0x178c06280990492 0xe601c87a8806f)) (q (w 0x924036812909de 0xdc0a6821f0442 0x5e00b80030bc6 0xd241ca849d0791) (w 0xbe417e8043008e 0x53c003801705e6 0x540a9815108e2 0x1e62003c0410002))) (q (q (w 0x87c12480990ff2 0x3e41cd80f31032 0x5542cd4007800e 0x55c2d740178b1a) (w 0x1b3c1f8403782a2 0x6040aa851106f2 0x87c1248099018e 0x1c07c80f31032)) (q (w 0x19fc2ff4043802a 0x2640948511012a 0x11e2f2821f0492 0x1b0c3ff82770a6d) (w 0x10432440558a52 0x11c06580c700aa 0x10c0a981550ca6 0x540038037002e)))) (q (q (q (w 0xcc0aa818e800f 0x9200bc015000e 0x7c3e74025818a 0x5c003814f004a) (w 0x1c00a818e802f 0x54400f85a0804b 0x1c00b8025804a 0x960038024802f)) (q (w 0x92404c81290c81 0xfd2019c21f0be6 0x87c12480c7012a 0x17cc019867f0ce6) (w 0x1c00b8025003e 0x5e0208026800f 0x174a012c2fd0e15 0x3e400b4033803e))) (q (q (w 0x101c2e54037843e 0xdc0394043818e 0x22a01bc007002a 0x9b428940438086) (w 0x1a5c2e8820f0b96 0x49c0fe85cd004a 0x1a1c21782c70086 0x159435986a50e8a)) (q (w 0xccc2e284730ace 0x8fc2e785c10632 0x5c07c85b90492 0x43db85d5006e) (w 0x5400380730b46 0x1c019801502a6 0x174c06b80428003 0x16da003c001013a))))) (q (q (q (q (w 0x54000809d02a6 0x5e06b8178802b 0x5dc0ac40258002 0x5dc01c86408067) (w 0x1f6c01987c100de 0xce17e822302c6 0x191409e87db0261 0x9240368201006a)) (q (w 0x1f3c019403585fa 0x82019c03502ee 0x58c03d87cf079a 0xbf41b987db0f82) (w 0x46405c812e8043 0x168401a80210066 0x404e814f004a 0x1e00a8151000e))) (q (q (w 0x1c04e80170be5 0x27412640078002 0x1e003800101ae 0x1c33080c70ffd) (w 0x27406b801502aa 0x5cc2bd40018002 0x7c25140078586 0x5e20a8554802b)) (q (w 0x22a010c38504bd 0x25c045402583fe 0xd6101808a8067 0x22a01bc1f90115) (w 0x19404540398352 0x11e031808a8087 0x22a02ac0610115 0x34c045405980b6)))) (q (q (q (w 0x17e115808a80b7 0x22a030c0d70115 0x65c04540638326 0x19e0ca808a80cb) (w 0x22a037c0c90115 0x6c4045406980d2 0x101406384d880e3 0x1cc00f864080e7)) (q (w 0x1d615b81b480e7 0x84410a81d10311 0x1e623c82430eaa 0x1f601a81690d39) (w 0x17c3ab406b80d6 0x92c09d87d28107 0x6fa043c0c5026e 0x88201bc025006e))) (q (q (w 0x22e03282190196 0x1ca02ec05d00e5 0x1ca048c0e901be 0x2a204ac0e301ba) (w 0x1940414097823e 0x27611f80148107 0x159425d86a500f1 0x16c05a40798ade)) (q (w 0x940c1409f8186 0x1c60328070804b 0x1f62053c06507d5 0x4c039406380c6) (w 0x882005c00b001e 0x3e030806701f6 0x1ca009c07b0015 0x260088009001a)))))) (q (q (q (q (q (w 0x122a006c0330049 0x125a008c4990732 0xfc0be843d014e 0x1ec404085b4804b) (w 0xb8414a84270146 0x11cc2b784d70e96 0x2d203dc2e702aa 0xcc006832d0216)) (q (w 0xeb438b8063037e 0x3621e806f01ce 0x11540f6809d0f2d 0xb041c7847b083e) (w 0x1c941d882db06fa 0x1d2c2408155019e 0x1acc2b78505087a 0x1a4c0e5856d0d72))) (q (q (w 0x2061b384730ace 0x204063800d1029 0xfc0be80090632 0x93c10e400d830a) (w 0xa34044408180ca 0x61c3c2826b0e96 0x149423985670d66 0xf40068025018e)) (q (w 0x53c0988026801b 0x12642b78505020a 0x1af402b823b08e6 0x70c22880370046) (w 0xa8400582f70512 0x132424c8011018e 0xfc004817d087a 0x31c2ab400d801a)))) (q (q (q (w 0x360208411001a 0x56c3b680130135 0x10543aa858e8027 0xbd400540238832) (w 0x56c01a876d0026 0x20c42bc81068027 0x9e0338220804b 0x92201bc009037d)) (q (w 0x2401d403f8012 0x2600480868077 0x197a02fc05f0115 0x18d2043c4150f06) (w 0x34336408984b6 0xd841fc8016801b 0x2141dc808d0166 0x159c34983850f06))) (q (q (w 0x15b435c85650d4a 0x1d1200bc40b08f2 0xecc24f8367000a 0xb7c27681f6800b) (w 0x6c03d87c70bea 0xd9c39283bf070e 0xd7c0e4821701a2 0x55412180230dca)) (q (w 0x15bc26b84bb0a0a 0x159435285670d66 0x1ee239856d0d72 0x118a027c35f009d) (w 0x841f0824502de 0x12e42e18781015a 0x55423c83850032 0x2c402740198606))))) (q (q (q (q (w 0x140428184d30d72 0x314039402182aa 0x3fc1a981b8809f 0x23636c821508c2) (w 0x4a02ac05500d5 0x1dc02c8145023a 0x155a009c15b01ee 0x194202cc0c70082)) (q (w 0x149202cc0590082 0x5ec039406b818e 0x53c01c810c80ef 0xefc05580b508a6) (w 0x18f420f8031085e 0xd9c23f874505b6 0x120424f800508f2 0x1a4c359856f0976))) (q (q (w 0x8c2b686b90ace 0x16423985650d4a 0x39c03782430e96 0x31c40a80c70866) (w 0x16063854f0822 0x1acc36f826d0095 0x1600281848047 0x1d2c017807b0a9d)) (q (w 0x1640028813018e 0x116c3d94005818e 0xc637383b90a7e 0x1bc04f80f300ed) (w 0xfcc33985b70812 0x142e980c70cd6 0x14430882b68073 0x11e400e82950af6)))) (q (q (q (w 0x554121802104ae 0x1d2c1b38031070e 0x90c0aa85d70cea 0x1984063866b0c5a) (w 0x1602c80050072 0x31c0c080830e79 0x26401f40218822 0x3e4079821f00e6)) (q (w 0x6a007c00f00c2 0x2ac1dc83bf070e 0xfc01980b50052 0x1ae407c800f043e) (w 0x159c2b684d70d66 0xbc23980610ade 0x82c2c7830d0042 0x31c002800100b2))) (q (q (w 0x3c2e9401b830a 0x31c002801b005e 0x140358658800b 0x6e05c804e800b) (w 0x3b4002c01f0009 0x8405080928043 0x19ea010c0050082 0x192c02f80010a7a)) (q (w 0x31c1c286630c52 0xfe40c08041080a 0xbe06382b08053 0x14d402d804701d5) (w 0xbc33980650442 0xa42db862d00de 0x86a014c021000a 0x5a017c06100ce))))))) (q (q (q (q (q (q (w 0x11cc2b2868f0112 0x5e014800502aa 0x6429e808b0ce5 0x10432883670cf6) (w 0x19d4316815500c2 0xe140108029002e 0x1a00bc01f000a 0x2142b286a50166)) (q (w 0x1a4c23c856d0d72 0x9541c284730ace 0x159435280870d0e 0x1d2c002838508e6) (w 0x1406386d0800b 0x1601e801f002e 0x19aa003c0c70ced 0x1cbc00240178cee))) (q (q (w 0x6606386550b62 0x85c0e8808d0b69 0x15bc25d80050766 0xb1c12185670d66) (w 0x1594352875508ea 0x1c224847908e6 0x11d416386650c72 0x11cc2b286a50eaa)) (q (w 0x8606384790032 0x84014c0410c95 0x86063802b018e 0x8fc12e80750b69) (w 0x194110821d0196 0x198c23c86650206 0x159435284d7000e 0x400c84730ade)))) (q (q (q (w 0x104406380210c52 0x252003c0c70056 0x660888115008e 0x1c00280030051) (w 0x1e063802b018e 0x46c08984b700b9 0xcec037816101ce 0x31c2928021800a)) (q (w 0x31c40a8007080e 0xae20480068053 0xa40b5818f0042 0x15400980728043) (w 0xa620280068027 0x16d402481ed00e1 0x88406580010ed2 0x184032821d047e))) (q (q (w 0x2c090812e8003 0x1154220843f006e 0x1f43b6805700da 0x31c0b4803505fa) (w 0xdac0c584ce8017 0xecc2b8810906c6 0xc6121874b000a 0x4e079839b0025)) (q (w 0x13cc25d858b0045 0x8e3a580050766 0x135c37280250099 0x1e7a012c1510a0a) (w 0x1a7c0258035884a 0x94293857f0b16 0x54401885df015e 0x168402982430046))))) (q (q (q (q (w 0x9a400780130c5a 0xecc02086510812 0x1c23c8021000a 0x174c014863f0cea) (w 0xa40b5801f0052 0x3c00f867c801f 0x1bc40a400f8052 0x29400c4013818e)) (q (w 0xc2ab8161067e 0x4c0c080c7000a 0x4a402e4013801e 0x1bc04f87d70282) (w 0x1400985b70ba6 0x90c2f680788027 0x1a942b784bb01aa 0x153c00784730aca))) (q (q (w 0x439e4019818e 0x6600980c70032 0x168405d817f0015 0xdc40ae84cf04ba) (w 0x1ada005c005005a 0x1a940d682151006 0x2c2e940218d22 0x1ada005c6730042)) (q (w 0x1a940d6821507c6 0xfcc00340238d22 0x3c12180d50016 0x4c00c80610c5a) (w 0xf741ed83c08017 0x131425d807e804b 0xd401287550b16 0x90c06a80230aea)))) (q (q (q (w 0x3c29d800708f2 0xbbc13e82928047 0x1a6c12e81010f8e 0xd414a826900a2) (w 0x15d4267850b0a3e 0xe2401186730042 0x1944010c53b0716 0x35412184790016)) (q (w 0x141d980610c5a 0x19d4009800f000e 0x82005c0190c7e 0x141d980d50486) (w 0x11e431f8675000e 0x3c00c80410ca2 0x16c3e740078026 0xbc00d80b5043e))) (q (q (w 0x1f3c013801a8027 0xfc0198099016a 0x174c003862d0026 0x7c01580190016) (w 0xc020864e800f 0x1c00780050cfa 0x1ff42058003803e 0xe06380030896)) (q (w 0x16034806f0b6d 0x5a001c01f0005 0x32003c3f3018e 0x2e0638003080a) (w 0xcc0318097006d 0x27c05a80e100e6 0x1432c8681008a 0x19cc00185b7011e)))))) (q (q (q (w 0x2c3fe85d3000e 0x24196400d818e 0xd2c1d6803b002a 0x44020800d01fa) (w 0x1a0432c80070ce6 0x2c2e980030016 0x26063800b0ffa 0x10c0af81230fe1)) (q (w 0x1acc29f87890b42 0x1433583450dee 0xecc18c83670b6e 0x2402080930606) (w 0xa52002c0c70016 0x55400e86f7026a 0xd9c066838306ce 0xc0c06a81550612))) (q (q (w 0x2400280410126 0x1d2c33a866b0c5a 0x19ca002c0c70016 0x198434080070a46) (w 0x1ff4001800b000a 0x242002c0c70016 0x1941108181013e 0x121a004c061090e)) (q (w 0x1400380090002 0x1a0404086728003 0x1c00280610002 0x31c368801f0006) (w 0xb003e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h58 h59 h62 h64 h79 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1224,(R u52 (R u36 Z2659 36) 52),Z4026⟩,⟨Z372,Z1808,Z3211,Z4166⟩,⟨Z576,(R Z2059 u100 100),Z3616,Z576⟩,⟨Z924,Z2385,Z3880,Z924⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1391 u89 89) u123 123),(R u62 Z2764 62),(R Z4046 u26 26)⟩,⟨(R u1 Z411 1),(R u101 Z1896 101),(R (R Z3314 u96 96) u126 126),(R u1 Z411 1)⟩,⟨Z654,(R (R Z2194 u44 44) u59 59),Z3708,Z654⟩,⟨Z985,(R u79 Z2418 79),Z3915,Z985⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1558 32),Z2839,Z4098⟩,⟨Z498,(R u37 Z1960 37),Z3378,Z498⟩,⟨(R u79 Z767 79),Z2265,Z3760,(R u79 Z767 79)⟩,⟨(R u85 Z1103 85),Z2472,(R Z3947 u14 14),(R u85 Z1103 85)⟩⟩,⟨⟨Z179,(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z4138⟩,⟨Z542,Z2020,Z3515,Z542⟩,⟨(R u79 Z810 79),(R u62 Z2332 62),Z3840,(R u79 Z810 79)⟩,⟨(R u85 Z1167 85),Z2606,Z3996,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1335 u89 89) u94 94),(R u52 (R u36 Z2663 36) 52),Z4031⟩,⟨Z388,(R Z1813 u100 100),(R (R Z3236 u59 59) u64 64),Z388⟩,⟨(R (R Z591 u28 28) u44 44),(R u57 Z2076 57),Z3632,(R (R Z591 u28 28) u44 44)⟩,⟨Z953,Z2394,Z3885,Z953⟩⟩,⟨⟨(R u65 Z68 65),Z1424,Z2791,Z4057⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 Z1906 37),Z3321,(R (R Z455 u89 89) u105 105)⟩,⟨Z706,(R (R Z2217 u105 105) u123 123),Z3716,Z706⟩,⟨Z1027,Z2425,(R Z3923 u26 26),Z1027⟩⟩,⟨⟨Z141,(R u79 Z1591 79),Z2858,Z4115⟩,⟨Z504,(R u101 Z1985 101),Z3417,Z504⟩,⟨(R u79 Z774 79),(R Z2273 u100 100),Z3764,(R u79 Z774 79)⟩,⟨(R u21 Z1130 21),Z2484,(R Z3952 u14 14),(R u21 Z1130 21)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),(R u36 Z1726 36),(R u122 (R u121 Z2976 121) 122),Z4144⟩,⟨Z546,(R u36 Z2028 36),Z3525,Z546⟩,⟨Z818,(R u62 Z2343 62),Z3860,Z818⟩,⟨(R u85 Z1171 85),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4002,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1364 u28 28) u59 59),(R u52 (R u36 Z2667 36) 52),(R Z4037 u26 26)⟩,⟨Z395,(R u52 (R u36 Z1828 36) 52),(R Z3261 u125 125),Z395⟩,⟨Z614,(R (R Z2140 u44 44) u58 58),Z3661,Z614⟩,⟨Z962,Z2409,Z3899,Z962⟩⟩,⟨⟨(R u1 Z102 1),Z1434,Z2811,Z4082⟩,⟨(R (R Z480 u14 14) u26 26),Z1931,Z3327,(R (R Z480 u14 14) u26 26)⟩,⟨(R Z721 u94 94),(R (R Z2222 u105 105) u123 123),Z3722,(R Z721 u94 94)⟩,⟨(R Z1040 u116 116),Z2429,Z3932,(R Z1040 u116 116)⟩⟩,⟨⟨(R u36 Z156 36),(R u79 Z1599 79),(R Z2906 u116 116),Z4121⟩,⟨Z520,(R u101 Z1996 101),Z3433,Z520⟩,⟨(R u32 Z794 32),(R u37 Z2287 37),Z3789,(R u32 Z794 32)⟩,⟨(R u21 Z1142 21),Z2511,(R Z3957 u14 14),(R u21 Z1142 21)⟩⟩,⟨⟨Z290,Z1737,Z3052,Z4150⟩,⟨(R u79 Z551 79),Z2045,Z3572,(R u79 Z551 79)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2368,Z3866,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u32 Z1190 32),(R u52 Z2649 52),Z4011,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1373,(R u37 (R u21 Z2720 21) 37),(R Z4042 u26 26)⟩,⟨Z403,(R u101 Z1890 101),Z3298,Z403⟩,⟨(R u79 Z645 79),Z2170,Z3670,(R u79 Z645 79)⟩,⟨Z972,Z2414,Z3908,Z972⟩⟩,⟨⟨(R u65 Z117 65),(R Z1445 u96 96),Z2824,Z4087⟩,⟨Z491,(R u101 Z1939 101),Z3337,Z491⟩,⟨(R u79 Z761 79),Z2255,Z3752,(R u79 Z761 79)⟩,⟨(R u85 Z1061 85),(R (R Z2458 u44 44) u64 64),(R Z3942 u14 14),(R u85 Z1061 85)⟩⟩,⟨⟨Z172,(R u37 (R u1 Z1666 1) 37),(R Z2911 u116 116),Z4130⟩,⟨Z532,Z2009,Z3447,Z532⟩,⟨(R u79 Z804 79),(R u101 Z2317 101),Z3825,(R u79 Z804 79)⟩,⟨(R u85 Z1157 85),(R u52 Z2598 52),(R Z3983 u26 26),(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1770 36),(R u62 (R u57 Z3106 57) 62),Z4160⟩,⟨(R u79 Z557 79),Z2052,Z3579,(R u79 Z557 79)⟩,⟨Z920,(R Z2379 u126 126),Z3875,Z920⟩,⟨Z1215,(R u52 (R u36 Z2655 36) 52),Z4018,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1227,(R u52 Z2660 52),Z4027⟩,⟨Z378,Z1809,(R (R Z3232 u59 59) u64 64),Z378⟩,⟨(R (R Z588 u28 28) u44 44),(R u57 Z2067 57),Z3618,(R (R Z588 u28 28) u44 44)⟩,⟨Z926,Z2387,Z3881,Z926⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1393 u89 89) u123 123),(R u62 Z2767 62),(R Z4047 u26 26)⟩,⟨(R u1 Z420 1),(R u101 Z1898 101),(R (R Z3316 u96 96) u126 126),(R u1 Z420 1)⟩,⟨(R u79 Z656 79),(R (R Z2195 u44 44) u59 59),Z3710,(R u79 Z656 79)⟩,⟨Z988,Z2420,(R Z3918 u14 14),Z988⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1560 32),Z2840,Z4101⟩,⟨Z499,(R u37 Z1961 37),Z3399,Z499⟩,⟨(R u79 Z771 79),Z2268,Z3761,(R u79 Z771 79)⟩,⟨(R u85 Z1106 85),Z2473,(R Z3948 u14 14),(R u85 Z1106 85)⟩⟩,⟨⟨Z181,(R u101 (R u65 Z1698 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4141⟩,⟨(R u79 Z543 79),(R u36 Z2022 36),Z3517,(R u79 Z543 79)⟩,⟨(R u79 Z812 79),(R u62 Z2335 62),Z3854,(R u79 Z812 79)⟩,⟨(R u85 Z1168 85),Z2613,Z3998,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1341,(R u52 (R u36 Z2664 36) 52),Z4033⟩,⟨Z389,(R Z1814 u100 100),(R (R Z3258 u123 123) u125 125),Z389⟩,⟨Z606,(R u57 Z2080 57),Z3652,Z606⟩,⟨Z954,Z2399,Z3886,Z954⟩⟩,⟨⟨Z88,Z1428,Z2792,Z4059⟩,⟨Z459,(R u37 Z1907 37),Z3322,Z459⟩,⟨Z715,(R Z2218 u105 105),Z3718,Z715⟩,⟨(R Z1037 u116 116),(R u79 Z2426 79),Z3924,(R Z1037 u116 116)⟩⟩,⟨⟨Z149,(R u79 Z1595 79),Z2859,Z4116⟩,⟨Z512,(R u101 Z1986 101),Z3420,Z512⟩,⟨(R u79 Z775 79),(R Z2275 u100 100),Z3769,(R u79 Z775 79)⟩,⟨(R u21 Z1131 21),Z2485,(R Z3953 u14 14),(R u21 Z1131 21)⟩⟩,⟨⟨Z284,(R u36 Z1727 36),(R u122 (R u121 Z2980 121) 122),Z4145⟩,⟨Z547,(R u36 Z2029 36),Z3545,Z547⟩,⟨(R u21 (R u1 Z836 1) 21),(R u62 Z2346 62),Z3861,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1180,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4004,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1365 u28 28) u59 59),(R u37 (R u21 Z2710 21) 37),(R Z4039 u26 26)⟩,⟨Z397,(R (R u36 Z1840 36) u44 44),(R (R Z3263 u123 123) u125 125),Z397⟩,⟨Z616,(R (R Z2141 u44 44) u58 58),Z3663,Z616⟩,⟨Z969,Z2411,(R Z3901 u26 26),Z969⟩⟩,⟨⟨(R u1 Z103 1),Z1435,Z2814,Z4084⟩,⟨(R (R Z484 u14 14) u26 26),(R u101 Z1933 101),Z3328,(R (R Z484 u14 14) u26 26)⟩,⟨(R Z723 u94 94),Z2250,Z3724,(R Z723 u94 94)⟩,⟨(R Z1041 u116 116),Z2435,Z3933,(R Z1041 u116 116)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1601 u96 96),(R Z2907 u116 116),Z4124⟩,⟨Z521,(R u101 Z1997 101),Z3434,Z521⟩,⟨Z795,Z2299,Z3810,Z795⟩,⟨(R u21 Z1143 21),Z2541,(R Z3958 u14 14),(R u21 Z1143 21)⟩⟩,⟨⟨Z291,(R Z1760 u100 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4151⟩,⟨Z554,Z2046,Z3574,Z554⟩,⟨(R u85 (R u65 Z862 65) 85),Z2370,Z3868,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 Z1191 32),(R u52 (R u36 Z2650 36) 52),Z4012,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1388 u89 89),(R u101 (R u85 Z2736 85) 101),(R Z4043 u26 26)⟩,⟨Z404,(R u101 Z1891 101),Z3307,Z404⟩,⟨(R u79 Z647 79),Z2188,Z3675,(R u79 Z647 79)⟩,⟨Z980,(R u79 Z2415 79),Z3909,Z980⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1487 85),Z2829,Z4088⟩,⟨Z492,(R u101 Z1941 101),Z3339,Z492⟩,⟨(R u79 Z762 79),Z2256,Z3756,(R u79 Z762 79)⟩,⟨(R u85 Z1066 85),(R Z2459 u64 64),(R Z3943 u14 14),(R u85 Z1066 85)⟩⟩,⟨⟨Z173,(R u37 (R u1 Z1672 1) 37),(R u57 Z2924 57),Z4133⟩,⟨(R Z534 u15 15),Z2011,Z3495,(R Z534 u15 15)⟩,⟨(R u79 Z805 79),(R (R Z2325 u105 105) u125 125),Z3830,(R u79 Z805 79)⟩,⟨(R u85 Z1158 85),(R u52 Z2600 52),(R Z3984 u26 26),(R u85 Z1158 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z1773 36),(R u62 (R u57 Z3111 57) 62),Z4161⟩,⟨Z558,Z2053,Z3613,Z558⟩,⟨Z921,(R Z2381 u126 126),Z3876,Z921⟩,⟨Z1218,(R u52 Z2656 52),Z4021,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1251 57),(R u52 (R u36 Z2661 36) 52),Z4028⟩,⟨Z383,Z1810,(R (R Z3233 u59 59) u64 64),Z383⟩,⟨(R (R Z589 u28 28) u44 44),(R u57 Z2070 57),Z3619,(R (R Z589 u28 28) u44 44)⟩,⟨Z934,Z2388,Z3882,Z934⟩⟩,⟨⟨(R u65 Z64 65),Z1422,(R u62 Z2770 62),(R Z4049 u26 26)⟩,⟨(R u65 Z434 65),(R u101 (R Z1904 u69 69) 101),Z3317,(R u65 Z434 65)⟩,⟨(R u79 Z657 79),Z2205,Z3713,(R u79 Z657 79)⟩,⟨Z989,(R u79 Z2421 79),Z3921,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1562 32),Z2852,Z4102⟩,⟨Z501,(R u37 Z1970 37),Z3412,Z501⟩,⟨(R u79 Z772 79),(R Z2270 u100 100),Z3762,(R u79 Z772 79)⟩,⟨(R u85 Z1108 85),Z2482,(R Z3950 u14 14),(R u85 Z1108 85)⟩⟩,⟨⟨Z184,Z1712,(R u122 (R u121 Z2974 121) 122),Z4142⟩,⟨(R u79 Z544 79),Z2025,Z3521,(R u79 Z544 79)⟩,⟨Z814,Z2340,Z3858,Z814⟩,⟨(R u85 Z1169 85),(R Z2620 u59 59),Z4000,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1353,(R u52 Z2665 52),(R Z4034 u26 26)⟩,⟨Z391,(R u52 (R u36 Z1821 36) 52),(R (R Z3259 u123 123) u125 125),Z391⟩,⟨Z612,Z2117,Z3654,Z612⟩,⟨Z956,(R Z2404 u15 15),Z3895,Z956⟩⟩,⟨⟨(R u1 Z90 1),Z1429,(R Z2804 u126 126),Z4062⟩,⟨Z463,(R u37 Z1908 37),Z3323,Z463⟩,⟨(R Z718 u94 94),(R (R Z2219 u105 105) u123 123),Z3719,(R Z718 u94 94)⟩,⟨(R Z1038 u116 116),(R u79 Z2427 79),Z3927,(R Z1038 u116 116)⟩⟩,⟨⟨(R u36 Z150 36),(R u79 Z1596 79),Z2893,Z4117⟩,⟨Z515,(R u101 Z1987 101),Z3430,Z515⟩,⟨(R u79 Z776 79),Z2276,Z3773,(R u79 Z776 79)⟩,⟨(R u21 Z1133 21),Z2486,(R Z3954 u14 14),(R u21 Z1133 21)⟩⟩,⟨⟨Z287,Z1729,(R u122 (R u121 Z2981 121) 122),Z4147⟩,⟨Z548,Z2031,Z3550,Z548⟩,⟨(R u21 (R u1 Z842 1) 21),Z2359,Z3863,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1182,(R (R Z2643 u113 113) u116 116),Z4008,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1366 u28 28) u59 59),(R u37 (R u21 Z2716 21) 37),(R Z4040 u26 26)⟩,⟨Z400,(R u37 (R Z1888 u5 5) 37),Z3295,Z400⟩,⟨Z617,(R (R Z2143 u44 44) u58 58),Z3665,Z617⟩,⟨Z970,(R u79 Z2412 79),Z3905,Z970⟩⟩,⟨⟨Z113,Z1436,Z2815,Z4085⟩,⟨Z486,(R u101 Z1934 101),Z3331,Z486⟩,⟨(R u79 Z751 79),Z2252,Z3735,(R u79 Z751 79)⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),Z2437,Z3936,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29)⟩⟩,⟨⟨(R u36 Z160 36),(R u32 (R u30 Z1609 30) 32),(R Z2908 u116 116),Z4125⟩,⟨Z522,(R u101 Z1998 101),Z3437,Z522⟩,⟨(R u32 Z796 32),(R u101 Z2304 101),Z3820,(R u32 Z796 32)⟩,⟨(R u21 Z1144 21),(R (R Z2590 u113 113) u116 116),(R Z3960 u14 14),(R u21 Z1144 21)⟩⟩,⟨⟨Z300,(R Z1761 u100 100),(R u122 Z3091 122),Z4156⟩,⟨(R u79 Z555 79),Z2047,Z3575,(R u79 Z555 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2376 u126 126),Z3873,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u32 Z1199 32),(R u52 Z2651 52),Z4016,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1389 u89 89) u123 123),(R u101 (R u85 Z2742 85) 101),(R Z4044 u26 26)⟩,⟨Z405,(R u101 Z1894 101),(R (R Z3312 u96 96) u126 126),Z405⟩,⟨(R u79 Z648 79),(R (R Z2191 u44 44) u59 59),Z3689,(R u79 Z648 79)⟩,⟨Z982,Z2416,Z3910,Z982⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2837,Z4096⟩,⟨Z496,Z1958,Z3340,Z496⟩,⟨(R u79 Z764 79),Z2259,Z3758,(R u79 Z764 79)⟩,⟨(R u85 Z1068 85),(R (R Z2460 u44 44) u64 64),(R (R Z3944 u14 14) u26 26),(R u85 Z1068 85)⟩⟩,⟨⟨Z175,(R u37 (R u1 Z1677 1) 37),(R u57 Z2925 57),Z4134⟩,⟨(R u79 Z539 79),(R u36 Z2016 36),Z3501,(R u79 Z539 79)⟩,⟨(R u79 Z807 79),Z2329,Z3833,(R u79 Z807 79)⟩,⟨(R u85 Z1159 85),(R u52 Z2601 52),Z3986,(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u36 Z1774 36),(R u57 Z3117 57),Z4162⟩,⟨Z565,Z2057,Z3614,Z565⟩,⟨Z922,Z2382,Z3878,Z922⟩,⟨Z1220,(R u52 (R u36 Z2657 36) 52),Z4023,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1256 u26 26) u29 29),(R u52 Z2662 52),Z4030⟩,⟨Z386,Z1811,(R (R Z3234 u59 59) u64 64),Z386⟩,⟨(R (R Z590 u28 28) u44 44),(R u57 Z2074 57),Z3620,(R (R Z590 u28 28) u44 44)⟩,⟨Z936,Z2390,Z3883,Z936⟩⟩,⟨⟨(R u65 Z65 65),Z1423,(R Z2776 u22 22),Z4052⟩,⟨(R u65 Z437 65),Z1905,Z3318,(R u65 Z437 65)⟩,⟨Z704,Z2214,Z3715,Z704⟩,⟨(R Z1010 u28 28),(R u79 Z2424 79),Z3922,(R Z1010 u28 28)⟩⟩,⟨⟨Z139,Z1571,Z2855,Z4114⟩,⟨Z502,(R u37 Z1972 37),Z3415,Z502⟩,⟨(R u79 Z773 79),(R Z2271 u100 100),Z3763,(R u79 Z773 79)⟩,⟨(R u85 Z1112 85),Z2483,(R Z3951 u14 14),(R u85 Z1112 85)⟩⟩,⟨⟨(R Z191 u100 100),(R u36 Z1723 36),(R u122 (R u121 Z2975 121) 122),Z4143⟩,⟨(R u79 Z545 79),Z2026,Z3524,(R u79 Z545 79)⟩,⟨Z816,(R u62 Z2341 62),Z3859,Z816⟩,⟨(R u85 Z1170 85),Z2639,Z4001,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1363 u28 28) u59 59),(R u52 (R u36 Z2666 36) 52),(R Z4036 u26 26)⟩,⟨Z392,(R u36 Z1822 36),(R (R Z3260 u123 123) u125 125),Z392⟩,⟨Z613,(R (R Z2138 u44 44) u58 58),Z3658,Z613⟩,⟨Z959,(R Z2408 u15 15),(R Z3896 u14 14),Z959⟩⟩,⟨⟨(R u1 Z91 1),Z1430,Z2806,Z4064⟩,⟨Z474,(R u37 Z1911 37),Z3325,Z474⟩,⟨(R Z720 u94 94),(R (R Z2220 u105 105) u123 123),Z3721,(R Z720 u94 94)⟩,⟨(R Z1039 u116 116),(R u79 Z2428 79),Z3931,(R Z1039 u116 116)⟩⟩,⟨⟨Z155,(R u79 Z1598 79),Z2905,Z4120⟩,⟨Z516,(R u101 Z1995 101),Z3432,Z516⟩,⟨Z777,(R u37 Z2278 37),Z3774,Z777⟩,⟨(R u21 Z1140 21),Z2487,(R Z3955 u14 14),(R u21 Z1140 21)⟩⟩,⟨⟨Z288,Z1732,(R u122 (R u121 Z2982 121) 122),Z4148⟩,⟨(R u79 Z550 79),Z2035,Z3557,(R u79 Z550 79)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2362,Z3864,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u32 Z1187 32),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4010,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨Z35,Z1372,(R u37 (R u21 Z2719 21) 37),(R Z4041 u26 26)⟩,⟨Z401,(R u101 Z1889 101),Z3296,Z401⟩,⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),(R Z2165 u105 105),Z3668,(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29)⟩,⟨Z971,Z2413,Z3907,Z971⟩⟩,⟨⟨(R u65 Z116 65),Z1440,Z2823,Z4086⟩,⟨Z488,(R u101 Z1938 101),Z3333,Z488⟩,⟨(R u79 Z756 79),Z2253,Z3737,(R u79 Z756 79)⟩,⟨(R u85 Z1060 85),(R (R Z2456 u44 44) u64 64),Z3937,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z161 36),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2910 u116 116),Z4127⟩,⟨Z528,(R u101 Z2000 101),Z3439,Z528⟩,⟨(R u32 Z797 32),(R u101 Z2311 101),Z3823,(R u32 Z797 32)⟩,⟨(R u85 Z1156 85),Z2594,Z3982,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1765,(R (R Z3103 u116 116) u123 123),Z4157⟩,⟨(R u79 Z556 79),Z2051,Z3578,(R u79 Z556 79)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z2378 u126 126),Z3874,(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1205 u22 22),(R u52 (R u36 Z2653 36) 52),(R Z4017 u26 26),(R Z1205 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1390 u89 89) u123 123),Z2753,(R Z4045 u26 26)⟩,⟨(R u1 Z408 1),(R u101 Z1895 101),(R (R Z3313 u96 96) u126 126),(R u1 Z408 1)⟩,⟨Z650,(R (R Z2193 u44 44) u59 59),Z3707,Z650⟩,⟨Z983,(R u79 Z2417 79),Z3914,Z983⟩⟩,⟨⟨(R u65 Z127 65),Z1553,Z2838,Z4097⟩,⟨Z497,(R u37 Z1959 37),Z3341,Z497⟩,⟨(R u79 Z765 79),Z2262,Z3759,(R u79 Z765 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2461 u44 44) u64 64),(R Z3945 u14 14),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z178,(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z4135⟩,⟨Z541,Z2019,Z3506,Z541⟩,⟨(R u79 Z808 79),Z2330,Z3835,(R u79 Z808 79)⟩,⟨(R u85 Z1166 85),(R u52 Z2604 52),Z3992,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1785,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4164⟩,⟨Z566,(R Z2058 u100 100),Z3615,Z566⟩,⟨Z923,Z2383,Z3879,Z923⟩,⟨Z1221,(R u52 Z2658 52),Z4025,Z1221⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
