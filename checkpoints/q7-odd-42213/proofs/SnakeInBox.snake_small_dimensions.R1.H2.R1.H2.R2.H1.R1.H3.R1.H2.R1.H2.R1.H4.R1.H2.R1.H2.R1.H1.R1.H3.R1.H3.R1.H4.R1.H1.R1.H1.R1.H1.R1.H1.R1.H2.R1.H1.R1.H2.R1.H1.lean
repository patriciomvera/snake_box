import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2711946 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (lf 106113677861009) (lf 1441187619047702560) (lf 1603340847750594628)) (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (lf 483373) (lf 128106595147913) (lf 9298240007368015970476)) (node (node (lf 15944596496389) (lf 1597603) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783057) (lf 62128917192783) (lf 1711436586065690684)) (node (node (lf 12550627475) (lf 15302418532) (lf 12550627475) (lf 12550627475)) (lf 8254873627) (lf 68725987057741) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 9445602264933327044768) (lf 1612349146651181126)) (node (node (lf 7379454313395251101828) (lf 3539327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 1794253) (lf 8855513644349823500462)) (node (node (lf 12147957909) (lf 126455112319016) (lf 12147957909) (lf 12147957909)) (lf 33538661834789) (lf 132505178595529) (lf 1720444884026638398)) (node (node (lf 121506572230805) (lf 125358687682646) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311917) (lf 16980386013) (lf 3522845))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (lf 10846892702916925472774) (lf 15369576645) (lf 132506789159081)) (node (node (lf 96216999387271) (lf 85772107743256) (lf 96216999387271) (lf 96216999387271)) (lf 7449468967) (lf 14027432077) (lf 9445818464107210014928)) (node (node (lf 118207768879239) (lf 12886392896) (lf 118207768879239) (lf 118207768879239)) (lf 101717107859607) (lf 8855446076609906966672) (lf 141304224686273)) (node (node (lf 999887088542466190) (lf 131956831289446) (lf 999887088542466190) (lf 999887088542466190)) (lf 106115557073053) (lf 69825364451415) (lf 3260715))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (lf 1333088032240467976) (lf 127007486189767) (lf 62129722662957)) (node (node (lf 114908697043081) (lf 10940022812) (lf 114908697043081) (lf 114908697043081)) (lf 62125695688745) (lf 7449731087) (lf 2039991)) (node (node (lf 88520954929289) (lf 109964048269376) (lf 88520954929289) (lf 88520954929289)) (lf 101716973658265) (lf 122060220711062) (lf 3293443)) (node (lf 10805813401) (lf 12953575611) (lf 1585320401457348688) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (lf 303139) (lf 106115691421857) (lf 1603340847750348836)) (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 936859236700815496) (lf 62129856897103)) (node (node (lf 10182728842672787832836) (lf 15436374118) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 97318390276241) (lf 44535388905489) (lf 141304224522429)) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (lf 104466222637210) (lf 12839492374438441861196) (lf 3293463))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 680003) (lf 128108608659657)) (node (node (lf 9887797121270329483268) (lf 98965710602256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 1053962173398220994) (lf 62129722499121)) (node (node (lf 12147925125) (lf 138549740404776) (lf 12147925125) (lf 12147925125)) (lf 1387141674136125460) (lf 132505178595473) (lf 141304359002337)) (node (node (lf 103914386137229) (lf 15033262176) (lf 103914386137229) (lf 103914386137229)) (lf 68723570810909) (lf 139103322218653) (lf 3211559))) (node (node (node (lf 1543626759) (lf 3457381) (lf 1543626759) (lf 1543626759)) (lf 100616656707719) (lf 13758931077) (lf 8855486620552901755048)) (node (node (lf 11745222791) (lf 12215058456) (lf 11745222791) (lf 11745222791)) (lf 12819243183) (lf 15906611405) (lf 9445818464106941382832)) (node (node (lf 14429642887) (lf 14362787926) (lf 14429642887) (lf 14429642887)) (lf 101717107974313) (lf 1802436) (lf 141303956119745)) (node (node (lf 999903581216882830) (lf 16107044971) (lf 999903581216882830) (lf 999903581216882830)) (lf 139100905971885) (lf 140202833862863) (lf 3211569))) (node (node (node (lf 40134925950983) (lf 3342703) (lf 40134925950983) (lf 40134925950983)) (lf 92919941079177) (lf 118211393151111) (lf 68726792429613)) (node (node (lf 7674638256168252850316) (lf 13087506460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695672361) (lf 16040730831) (lf 1892535)) (node (node (lf 720660063086346376) (lf 126456722931776) (lf 720660063086346376) (lf 720660063086346376)) (lf 136902151184553) (lf 8255152219) (lf 3416479)) (node (lf 10805780625) (lf 140200686117047) (lf 1585320401457250336) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (lf 1351717) (lf 141300197728441) (lf 130307497435301)) (node (node (lf 92919001325701) (lf 3506557) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 1044949476249731208) (lf 69826438291535)) (node (node (lf 99516339626131) (lf 2031779) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833297) (lf 62128917192777) (lf 140754468700348)) (node (node (lf 51131384569877) (lf 123158724870216) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311931) (lf 12839492374438441746460) (lf 3473689))) (node (node (node (lf 13221568645) (lf 3342685) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 1613893) (lf 136905372803301)) (node (node (lf 95118293082253) (lf 109960827043856) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 7315529805) (lf 1657386792661942320)) (node (node (lf 47830433718279) (lf 109963242962996) (lf 47830433718279) (lf 47830433718279)) (lf 103916265447573) (lf 132506252353741) (lf 141304358969537)) (node (node (lf 8117414157133615939732) (lf 139653010145376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 139103053652125) (lf 3408169))) (node (node (node (lf 10134560903) (lf 3408231) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 47834058006599) (lf 909419)) (node (node (lf 26940249612297) (lf 123155503644696) (lf 26940249612297) (lf 26940249612297)) (lf 16040452263) (lf 1695823) (lf 1007667)) (node (node (lf 18143619768329) (lf 1491051) (lf 18143619768329) (lf 18143619768329)) (lf 106115288719513) (lf 14765555860) (lf 9482770506746634698944)) (node (node (lf 53328528777241) (lf 16644964464) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401697964) (lf 17114587355) (lf 3473717))) (node (node (node (lf 40134925950981) (lf 3457393) (lf 40134925950981) (lf 40134925950981)) (lf 101716705222793) (lf 1646665) (lf 110016824868412175078228012)) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 13893165199) (lf 8523849851)) (node (node (lf 828750302635262088) (lf 16644571200) (lf 828750302635262088) (lf 828750302635262088)) (lf 9150449853405433594024) (lf 14967087323) (lf 3178761)) (node (lf 15100813457) (lf 12819325111) (lf 1153045214564942032) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 7121298999747529801888) (lf 129757741613220)) (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (lf 4094009381) (lf 745539) (lf 140203907735759)) (node (node (lf 99516339658901) (lf 11274838056) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607889) (lf 101553310987325458780586000) (lf 69826438225983)) (node (node (lf 85837127663781805736280084) (lf 131954818023496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 16980353243) (lf 3293467))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 11953832472922519257092) (lf 136904835899561)) (node (node (lf 918828891648401540) (lf 126453501706256) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 7315496973) (lf 141303419347153)) (node (node (lf 10268893319) (lf 12080472116) (lf 10268893319) (lf 10268893319)) (lf 101167217803412) (lf 123709085524113) (lf 141304224751857)) (node (node (lf 10805764239) (lf 131956697071716) (lf 10805764239) (lf 10805764239)) (lf 139100906021021) (lf 69825498701915) (lf 3522857))) (node (node (node (lf 13355835527) (lf 3539303) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 56630687948871) (lf 1958123)) (node (node (lf 82209907429036952849072140) (lf 131951596797976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8781505959783715618958) (lf 6375989319) (lf 1666398938913718322)) (node (node (lf 1261025489527685140) (lf 16912924796) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614297241) (lf 1540282755446358038) (lf 3195139)) (node (node (lf 35736342700049) (lf 17047683198) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956079) (lf 1843297) (lf 3211583))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (lf 8560118005452542083208) (lf 1477220814650114056) (lf 139104396091565)) (node (node (lf 84672462880915) (lf 12080930868) (lf 84672462880915) (lf 84672462880915)) (lf 91882494649641645491191824) (lf 8781650092566125265038) (lf 8523833403)) (node (node (lf 10537361555) (lf 13423370312) (lf 10537361555) (lf 10537361555)) (lf 1531963) (lf 1810525) (lf 3211535)) (node (lf 123705863938201) (lf 17114325167) (lf 1153045214564843680) (lf 3227975))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863905425) (lf 11806208975238779502624) (lf 1603340847750594596)) (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (lf 876591) (lf 128106595131529) (lf 9298226494919463764140)) (node (node (lf 29139004497941) (lf 13423108168) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 53331750412305) (lf 1711436586065559612)) (node (node (lf 14698111123) (lf 15435874371) (lf 14698111123) (lf 14698111123)) (lf 12819341499) (lf 53332555702301) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (lf 88255274378863047984037892) (lf 9445602263833815416992) (lf 1612349146651181094)) (node (node (lf 7379454317793297612932) (lf 83572547584016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12685025453) (lf 1695939) (lf 9372022478413690945710)) (node (node (lf 99516339626117) (lf 11275165736) (lf 99516339626117) (lf 99516339626117)) (lf 29140480991253) (lf 114912858284177) (lf 1153061708313116862)) (node (node (lf 103914386186381) (lf 16644751446) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311901) (lf 15101304989) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3375461) (lf 1543577607) (lf 1543577607)) (lf 10847144907794593103878) (lf 13490495621) (lf 136904835670185)) (node (node (lf 113809185431687) (lf 10939990040) (lf 113809185431687) (lf 113809185431687)) (lf 4228243471) (lf 14832738501) (lf 9445818464107210014896)) (node (node (lf 12282159251) (lf 1491011) (lf 12282159251) (lf 12282159251)) (lf 12819292327) (lf 6107619411) (lf 141304224555201)) (node (node (lf 999903581619568790) (lf 16644882534) (lf 999903581619568790) (lf 999903581619568790)) (lf 139101174472877) (lf 69825364418639) (lf 3309867))) (node (node (node (lf 13745036271623) (lf 3211631) (lf 13745036271623) (lf 13745036271623)) (lf 1333091880732508168) (lf 113812943986823) (lf 68727060930637)) (node (node (lf 6493974569610265067656) (lf 98966515908636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 100949364644900102929432590) (lf 2089191)) (node (node (lf 101715094462601) (lf 117660629778496) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280873) (lf 1794139) (lf 3318163)) (node (lf 10805813393) (lf 140200686117051) (lf 12986944728738600452128) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (lf 319523) (lf 141300197744825) (lf 130307766132933)) (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 8560226109437932765320) (lf 62129856897071)) (node (node (lf 10182836931262867980292) (lf 1925283) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132503030833321) (lf 62128917192781) (lf 139104127525053)) (node (node (lf 51131384602653) (lf 2031683) (lf 51131384602653) (lf 51131384602653)) (lf 1548349) (lf 12839366271999406604316) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3195229) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 811075) (lf 128108608659625)) (node (node (lf 86321394720901) (lf 12214992912) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 1679437) (lf 1657386792662171728)) (node (node (lf 6641530511650192507012) (lf 139649252048936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387137825643986964) (lf 123709085556937) (lf 141304359002305)) (node (node (lf 121506572181645) (lf 131956428636256) (lf 121506572181645) (lf 121506572181645)) (lf 68723570745373) (lf 16980353229) (lf 3227943))) (node (node (node (lf 2617434119) (lf 3506533) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 15369543813) (lf 9150634525732254580904)) (node (node (lf 13892706439) (lf 105563317338136) (lf 13892706439) (lf 13892706439)) (lf 16040468655) (lf 14832738445) (lf 9445818463007429755056)) (node (node (lf 1253401) (lf 15033876576) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 1802388) (lf 141303419248833)) (node (node (lf 1318945) (lf 2031723) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 15101321423) (lf 3375413))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 13745036271621) (lf 13745036271621)) (lf 97318121808009) (lf 8486466157489772093634) (lf 68726792233005)) (node (node (lf 7674638256168252850312) (lf 109961632350236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 14027448463) (lf 1761463)) (node (node (lf 828750302635278484) (lf 12885778496) (lf 828750302635278484) (lf 828750302635278484)) (lf 136902151184537) (lf 6241869851) (lf 3514795)) (node (lf 12953329817) (lf 12953575599) (lf 1585320401323032608) (lf 3506497)))) (node (node (node (node (lf 1335443) (lf 3359055) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 106115557105825) (lf 129757943210180)) (node (node (lf 110511187370117) (lf 3539325) (lf 110511187370117) (lf 110511187370117)) (lf 3288703013) (lf 630851) (lf 69826438291503)) (node (node (lf 10537312403) (lf 98967321215016) (lf 10537312403) (lf 10537312403)) (lf 106114751733905) (lf 53331750363153) (lf 139104060407996)) (node (node (lf 51131384569869) (lf 125357748158536) (lf 51131384569869) (lf 51131384569869)) (lf 33539064504349) (lf 15101305051) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (lf 125906229436549) (lf 55530505183301) (lf 132506789388489)) (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 6241755205) (lf 1657386792527724592)) (node (node (lf 1252013892092182534) (lf 123157382692916) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 101716973625493) (lf 123709085556881) (lf 141304358904033)) (node (node (lf 8117414157133615939724) (lf 126459138850916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 9298167940976811278492) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3424615) (lf 11208302727) (lf 11208302727)) (lf 8486322024707362447522) (lf 56630687899719) (lf 876643)) (node (node (lf 44532435656713) (lf 125354526933016) (lf 44532435656713) (lf 44532435656713)) (lf 12819226767) (lf 5436465223) (lf 811091)) (node (node (lf 18143619751945) (lf 1925302) (lf 18143619751945) (lf 18143619751945)) (lf 136902151184567) (lf 1761367) (lf 9482770504547611443392)) (node (node (lf 35736342732817) (lf 138554572243056) (lf 35736342732817) (lf 35736342732817)) (lf 9298023808194401632412) (lf 14967038159) (lf 3506485))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 44535120453701) (lf 139104396091621)) (node (node (lf 3422724115) (lf 131951865233436) (lf 3422724115) (lf 3422724115)) (lf 62125695639569) (lf 16040845519) (lf 8389615707)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 9150418326558640242840) (lf 14832853147) (lf 3211529)) (node (lf 15101075617) (lf 17114325179) (lf 1013431976714698912) (lf 3227973)))) (node (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 9445602264933595545776) (lf 1062977070777794724)) (node (node (lf 110512261177481) (lf 3441023) (lf 110512261177481) (lf 110512261177481)) (lf 7315234853) (lf 12175328519692063703106) (lf 140203907735727)) (node (node (lf 10537345173) (lf 117659019165736) (lf 10537345173) (lf 10537345173)) (lf 3959857203) (lf 101553901283135817486237712) (lf 1720444884832075870)) (node (node (lf 85837127663781805736230924) (lf 16644636744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977629) (lf 14832853149) (lf 3326235))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 11953940561512599404548) (lf 128108474212521)) (node (node (lf 918828892453707908) (lf 131951059927056) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 14027432133) (lf 141303419347121)) (node (node (lf 12282175639) (lf 131953475846196) (lf 12282175639) (lf 12282175639)) (lf 103366241058964) (lf 132505178546321) (lf 141304224751841)) (node (node (lf 14966841505) (lf 16644866148) (lf 14966841505) (lf 14966841505)) (lf 106115557138605) (lf 53332690001999) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (lf 26940786663461) (lf 56630687883271) (lf 1941613)) (node (node (lf 82209907429036952849072136) (lf 16644243480) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 7449731143) (lf 2089209)) (node (node (lf 1261021641035644936) (lf 17047142526) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288703145) (lf 1540278906820018198) (lf 3227907)) (node (node (lf 53328528744465) (lf 139654889193596) (lf 53328528744465) (lf 53328528744465)) (lf 1432179870104240174) (lf 53332690051153) (lf 3244351))) (node (node (node (lf 79790579942186610048679940) (lf 3391859) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123400) (lf 1477224663142154248) (lf 139104127590605)) (node (node (lf 1220629) (lf 1490979) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 1712209) (lf 2072701)) (node (node (lf 12550643867) (lf 15033172035) (lf 12550643867) (lf 12550643867)) (lf 4228358203) (lf 68725987057755) (lf 3293455)) (node (lf 106113677893777) (lf 1581121) (lf 1153045214430625952) (lf 3375433))))) (node (node (node (node (node (lf 1106053) (lf 3539273) (lf 1106053) (lf 1106053)) (lf 123708011454617) (lf 1441187619047604256) (lf 1603336999258325028)) (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (lf 10994736881380318609442) (lf 128107132035209) (lf 1957999)) (node (node (lf 29138736029701) (lf 15033720928) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849681) (lf 53331750395977) (lf 1711436585126035516)) (node (node (lf 14698373275) (lf 15436636262) (lf 14698373275) (lf 14698373275)) (lf 12685107355) (lf 68725987057693) (lf 3211543))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 565315) (lf 1612345298024710182)) (node (node (lf 1155085) (lf 85771570872336) (lf 1155085) (lf 1155085)) (lf 11879686285) (lf 1794255) (lf 1974385)) (node (node (lf 10537312389) (lf 131952670539816) (lf 10537312389) (lf 10537312389)) (lf 33538661720085) (lf 132506252353743) (lf 141304359002361)) (node (node (lf 121506572230797) (lf 125359358771296) (lf 121506572230797) (lf 121506572230797)) (lf 33538661785629) (lf 139103322218701) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3391845) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 125907571875973) (lf 9150666052579048063176)) (node (node (lf 11745239183) (lf 92369177608216) (lf 11745239183) (lf 11745239183)) (lf 7449600047) (lf 15906480325) (lf 8892402629997261095088)) (node (node (lf 14429642899) (lf 1597622) (lf 14429642899) (lf 14429642899)) (lf 855785096552431766) (lf 5839151123) (lf 141303956250849)) (node (node (lf 999903581619568782) (lf 138553901154406) (lf 999903581619568782) (lf 999903581619568782)) (lf 139101174472861) (lf 140202833862875) (lf 3326251))) (node (node (node (lf 22541666164743) (lf 3244399) (lf 22541666164743) (lf 22541666164743)) (lf 1333091880732491784) (lf 118210990497927) (lf 68727060930605)) (node (node (lf 7674566190327676371080) (lf 12215091228) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446959) (lf 14027448519) (lf 2089175)) (node (node (lf 101715631349909) (lf 123158187999296) (lf 101715631349909) (lf 101715631349909)) (lf 136901614280857) (lf 6376104027) (lf 3326211)) (node (lf 12953329821) (lf 106115691372719) (lf 1585320401457348640) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (lf 1351843) (lf 106115557171377) (lf 130307766132901)) (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (lf 1532067) (lf 1044945627757707400) (lf 69826572574799)) (node (node (lf 86321931657363) (lf 16107462768) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 53331750395921) (lf 140754468831452)) (node (node (lf 33537050976269) (lf 2031811) (lf 33537050976269) (lf 33537050976269)) (lf 35738222026805) (lf 12839492374438441861148) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 1614019) (lf 132506789404873)) (node (node (lf 95117487743109) (lf 105562780467216) (lf 95117487743109) (lf 95117487743109)) (lf 15906218149) (lf 5436448837) (lf 1657386792662171696)) (node (node (lf 1237015) (lf 12215287860) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 132505178579145) (lf 141304358969585)) (node (node (lf 121508719730829) (lf 16644833376) (lf 121508719730829) (lf 121508719730829)) (lf 95509714830349899919622172) (lf 14832738461) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3539301) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 8412634141899923931268) (lf 9150666052579047833768)) (node (node (lf 13892968591) (lf 13087473688) (lf 13892968591) (lf 13892968591)) (lf 12819226791) (lf 15906480269) (lf 1007715)) (node (node (lf 18143619768341) (lf 15302312036) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297269) (lf 1605780) (lf 9482770506747171700960)) (node (node (lf 18143888220177) (lf 2031851) (lf 18143888220177) (lf 18143888220177)) (lf 139100905906333) (lf 17114603743) (lf 3391797))) (node (node (node (lf 22541666164741) (lf 3408241) (lf 22541666164741) (lf 22541666164741)) (lf 101716168319113) (lf 8486466154191170060422) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 14966972615) (lf 17249018041)) (node (node (lf 828746454143238280) (lf 15772155968) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614182553) (lf 8255135771) (lf 3547567)) (node (lf 15100813465) (lf 140200686117039) (lf 141302345490641) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 141300197728417) (lf 129757943210148)) (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (lf 4094042157) (lf 745549) (lf 110620845065368920025317422)) (node (node (lf 12147925139) (lf 12215189544) (lf 12147925139) (lf 12147925139)) (lf 132504104607913) (lf 62127843385361) (lf 1153060608667254972)) (node (node (lf 85835946946058649289785356) (lf 126457259802696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570860085) (lf 139103322218715) (lf 3522841))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (lf 6641602578041397330052) (lf 42336097181701) (lf 132506789388457)) (node (node (lf 112711552868493) (lf 123154966773776) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488437388) (lf 7315497029) (lf 132507192107241)) (node (node (lf 10268893331) (lf 125356405981236) (lf 10268893331) (lf 10268893331)) (lf 103366442524836) (lf 132505178579089) (lf 141304358904001)) (node (node (lf 8117414157133615890572) (lf 15301697636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665309) (lf 1826911) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3457383) (lf 13355786375) (lf 13355786375)) (lf 8486285992611741450374) (lf 47833655336967) (lf 1007723)) (node (node (lf 44533509398537) (lf 126454038577176) (lf 44533509398537) (lf 44533509398537)) (lf 16040583343) (lf 6376005711) (lf 811059)) (node (node (lf 10330320810210796666888) (lf 16107618416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101717107875993) (lf 52232641372183) (lf 3162371)) (node (node (lf 53328528777233) (lf 139654083887216) (lf 53328528777233) (lf 53328528777233)) (lf 1564735) (lf 17114587343) (lf 3522869))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034123428) (lf 44535120437257) (lf 132507057823917)) (node (node (lf 10134659219) (lf 16644276252) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 14966972559) (lf 8389615675)) (node (node (lf 1270046982634954770) (lf 139650862661696) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 9150449853405433495704) (lf 14967070875) (lf 3244301)) (node (lf 88521223381137) (lf 12819292335) (lf 1153045214564941984) (lf 3293509)))) (node (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 9445602264933595545760) (lf 1892455)) (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 1695949) (lf 132507191861423)) (node (node (lf 99516071190661) (lf 123156577386536) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 101553901350691461298487312) (lf 1720444884832075838)) (node (node (lf 88521223397525) (lf 138551887888456) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311925) (lf 139103053766813) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 13758963909) (lf 136905372803273)) (node (node (lf 1216014783430647814) (lf 16644177936) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449485359) (lf 14832771277) (lf 141303419314353)) (node (node (lf 14429659287) (lf 16644472884) (lf 14429659287) (lf 14429659287)) (lf 846777897163456660) (lf 132506252353681) (lf 141304224751809)) (node (node (lf 12819062927) (lf 139653278580836) (lf 12819062927) (lf 12819062927)) (lf 106115557138589) (lf 69825498701911) (lf 3195179))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (lf 22542605918217) (lf 98531217785703672605851654) (lf 68727060930661)) (node (node (lf 82209907429036952849055752) (lf 138548666662936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 5302181903) (lf 2040039)) (node (node (lf 1261025489527685128) (lf 12885450816) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115288703129) (lf 1540282755446259734) (lf 3252619)) (node (lf 53330676293657) (lf 1432213954964701230) (lf 53332690051105) (lf 3277119))) (node (node (node (lf 79791760605864921497911300) (lf 3539315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034107016) (lf 1477224663142137864) (lf 139104127590573)) (node (node (lf 15944596496403) (lf 1491107) (lf 15944596496403) (lf 15944596496403)) (lf 97318524493969) (lf 53331750412361) (lf 68726792364093)) (node (node (lf 14698127515) (lf 15033983072) (lf 14698127515) (lf 14698127515)) (lf 4228341787) (lf 53332555816989) (lf 3457297)) (node (lf 123705863938193) (lf 35738356260913) (lf 6913040483) (lf 3408201))))) (node (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 123708011454609) (lf 1441187618913386528) (lf 13134568224772871192612)) (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (lf 1433773) (lf 1044949476249747652) (lf 69826572574823)) (node (node (lf 29139004465157) (lf 15302156388) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766697) (lf 62127843418185) (lf 141304224653501)) (node (node (lf 981886983818403986) (lf 16107044931) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325083) (lf 68725718491165) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 581699) (lf 1612349146650951718)) (node (node (lf 42333143965709) (lf 10939924496) (lf 42333143965709) (lf 42333143965709)) (lf 15906250925) (lf 1794243) (lf 62129856946257)) (node (node (lf 12147990677) (lf 16644374568) (lf 12147990677) (lf 12147990677)) (lf 1387141674136125476) (lf 123709085573265) (lf 141304359002353)) (node (node (lf 103914654638229) (lf 126458870415456) (lf 103914654638229) (lf 103914654638229)) (lf 68723570810925) (lf 123709890863261) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3424613) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 15369609413) (lf 9150666052579048063144)) (node (node (lf 13892722831) (lf 98966247473176) (lf 13892722831) (lf 13892722831)) (lf 11879702695) (lf 13758931085) (lf 9445818464107209818288)) (node (node (lf 12282159239) (lf 13423263816) (lf 12282159239) (lf 12282159239)) (lf 106115288719541) (lf 14832672917) (lf 141303956250817)) (node (node (lf 999903581619536014) (lf 139653412798566) (lf 999903581619536014) (lf 999903581619536014)) (lf 103915996946589) (lf 15101321435) (lf 3178801))) (node (node (node (lf 40133852209159) (lf 3285391) (lf 40133852209159) (lf 40133852209159)) (lf 97318121824421) (lf 127007083520135) (lf 68726792429645)) (node (node (lf 7674638247921714299016) (lf 105563585773596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605737) (lf 14966989007) (lf 2089143)) (node (node (lf 6789122479188201341064) (lf 125357211287616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 6241869907) (lf 3350935)) (node (lf 15100813469) (lf 12953575607) (lf 12986944728738600452128) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 106115557171361) (lf 128108474179749)) (node (node (lf 110510650499205) (lf 3473789) (lf 110510650499205) (lf 110510650499205)) (lf 1053944579064430754) (lf 1044949476249747592) (lf 69826572574767)) (node (node (lf 10268876947) (lf 2031651) (lf 10268876947) (lf 10268876947)) (lf 132504104607917) (lf 62127843418129) (lf 140754468831420)) (node (node (lf 51129237020685) (lf 17046683715) (lf 51129237020685) (lf 51129237020685)) (lf 35738222026781) (lf 12839492372788972978204) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3293533) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 1630403) (lf 128108608430249)) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (lf 12684992653) (lf 6241787981) (lf 13577312605488510795824)) (node (node (lf 47830433718291) (lf 12080144436) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136010772) (lf 114912724066449) (lf 141304358969569)) (node (node (lf 8117288054694580748428) (lf 138553498501216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187765) (lf 16980353181) (lf 3375401))) (node (node (node (lf 4765048839) (lf 3359079) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 1630279) (lf 893035)) (node (node (lf 927837190414786694) (lf 109961363914776) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 13745439023113) (lf 15436529766) (lf 13745439023113) (lf 13745439023113)) (lf 106115288719529) (lf 14765555860) (lf 9482770506747171700928)) (node (node (lf 35736342732825) (lf 17046683755) (lf 35736342732825) (lf 35736342732825)) (lf 7084401006900703232156) (lf 14967070935) (lf 3424565))) (node (node (node (lf 40133852209157) (lf 3441009) (lf 40133852209157) (lf 40133852209157)) (lf 128104447385737) (lf 8486466157489704943750) (lf 110016824881924623630434348)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 16040714439) (lf 140754200363192)) (node (node (lf 828750302635278472) (lf 131954281152576) (lf 828750302635278472) (lf 828750302635278472)) (lf 7084382990303170461848) (lf 104576584825608357357961242) (lf 3383707)) (node (lf 12953329809) (lf 17114341567) (lf 141302345375905) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3178833) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357437477) (lf 106115288670369) (lf 127558718357668)) (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 745551) (lf 132507192058031)) (node (node (lf 86321931657349) (lf 105564391079976) (lf 86321931657349) (lf 86321931657349)) (lf 132503030800529) (lf 62128917192721) (lf 2089087)) (node (node (lf 85837127537679366701088780) (lf 13422649416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723570860061) (lf 123709890977949) (lf 3277083))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (lf 8412490009117514285188) (lf 55530236715013) (lf 136904835899593)) (node (node (lf 112710479093893) (lf 125353990062096) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 7315628109) (lf 132507057856689)) (node (node (lf 100615582834835) (lf 126455917625396) (lf 100615582834835) (lf 100615582834835)) (lf 103366442524820) (lf 132506252353737) (lf 141304358772929)) (node (node (lf 12819112091) (lf 15772450916) (lf 12819112091) (lf 12819112091)) (lf 139100906021045) (lf 53332690034775) (lf 3506473))) (node (node (node (lf 11208351879) (lf 3506535) (lf 11208351879) (lf 11208351879)) (lf 8486322024707295297670) (lf 56629748359175) (lf 1941739)) (node (node (lf 82208726765350394861289480) (lf 15771828248) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16040452239) (lf 7449747535) (lf 679987)) (node (node (lf 10330320810210796666888) (lf 2031798) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614297257) (lf 1540282755446358086) (lf 3187075)) (node (node (lf 53330676293661) (lf 16913465468) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 9371954918371161194702) (lf 3277117))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 40134926016521) (lf 40134926016521)) (lf 8560081976655523119240) (lf 1477224663142154308) (lf 139104396091597)) (node (node (lf 10403094675) (lf 139648446742556) (lf 10403094675) (lf 10403094675)) (lf 91882494582086001678942224) (lf 16040714383) (lf 8523833435)) (node (node (lf 1270064576834265106) (lf 13422362691) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 9150449853405299277976) (lf 122060556427418) (lf 3326221)) (node (lf 106113677893785) (lf 17114325175) (lf 9445746397716005126304) (lf 3342661)))) (node (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 9445602264933595480224) (lf 61029808136231)) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234829) (lf 1679555) (lf 9372026984762366017710)) (node (node (lf 10268876933) (lf 125355600674856) (lf 10268876933) (lf 10268876933)) (lf 1482805) (lf 123709085573321) (lf 1720444884831944766)) (node (node (lf 86322065875085) (lf 139651399532616) (lf 86322065875085) (lf 86322065875085)) (lf 35738221912093) (lf 15101305037) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613383) (lf 125907840344261) (lf 136905372803241)) (node (node (lf 9731956871) (lf 139647641436176) (lf 9731956871) (lf 9731956871)) (lf 4228243495) (lf 15906513101) (lf 141303419117745)) (node (node (lf 100615582834823) (lf 139650057355316) (lf 100615582834823) (lf 100615582834823)) (lf 105015777091735) (lf 8855378520966094717072) (lf 141304224686305)) (node (node (lf 855771900466610318) (lf 15435915366) (lf 855771900466610318) (lf 855771900466610318)) (lf 139101174472885) (lf 69825498701903) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1333091880732508196) (lf 118211393167559) (lf 62129722662989)) (node (node (lf 97316510998665) (lf 139648178307096) (lf 97316510998665) (lf 97316510998665)) (lf 26941189333009) (lf 7449862223) (lf 2040023)) (node (node (lf 1261025489527668744) (lf 13087801408) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136902151184565) (lf 12617996332616565440534) (lf 3260675)) (node (lf 53330676293649) (lf 106115691405495) (lf 53332555735073) (lf 3309887))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (lf 385069) (lf 114912455614601) (lf 8855504637150434525356)) (node (node (lf 29138736029715) (lf 12886237248) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 62127843434569) (lf 1711436586065690716)) (node (node (lf 120409073885339) (lf 15301640259) (lf 120409073885339) (lf 120409073885339)) (lf 8254906427) (lf 68725718605853) (lf 3522833)) (node (lf 123708011454621) (lf 1441187619047702576) (lf 1876069) (lf 3424585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x155a4eec4530aad 0x23d24efc4590b76 0x220441c49e18b5e 0x27962f289e38f1e) (w 0x48c11783c70679 0x48c114833c845f 0x27a6378871e93cf 0xf8e1f183ed051d)) (q (w 0x17ea1f6c6cf0e3d 0x222c42249eb8e6e 0x15724f6c86d108b 0x27be3c5876f1036) (w 0x131c05c49f182ba 0x27ce44b881a8173 0x11e42ae89f58ff6 0x222c44449f788a6))) (q (q (w 0x1bfc4fdc83713f3 0x199c2c089fd8bca 0x2806343871c93ff 0x152c339803b0899) (w 0x1e2a501c70d0a92 0x1562502c55913e6 0x225c44a4a078dae 0x1532505c8871413)) (q (w 0x21b2506c1290886 0x1aac37f8a0f93f2 0x284e08183289423 0x245a50ac6d70736) (w 0x259248bc97106da 0x25ca50bc73d0e76 0x26be50b89af0e92 0xa3a50cc1ed02dd)))) (q (q (q (w 0x5ba50dc3e107d6 0x17f43104a1d83d6 0x28861b38a1c943f 0x20dc3cec88b0f39) (w 0x289639587109447 0x25c2513c1210a95 0x1f92514c9ad03e6 0xdac48b4a2b9116)) (q (w 0x1cc43928972945b 0x276c39e8974945f 0x22144044a2f945e 0x28b41b389269463) (w 0x225c41a4917922e 0x17a4519c895145b 0x1dbc43c86d8946b 0xd841b289268edf))) (q (q (w 0x1f3e44087ce86c3 0x7b448e8a2112c9 0x1cac4b8487982de 0x288651789d713b2) (w 0x28de42a88731041 0x1bba51cc3f70689 0x255c4a38a3b8c86 0x18ec3094a3d922a)) (q (w 0x206e516881a947f 0x20fc41e4a2d8aae 0x17a4520c7eb107b 0x291651587cc9487) (w 0xe062b6838102ed 0x2314465836911b5 0x1b3c38d456d922e 0x1522524c557148f))))) (q (q (q (q (w 0xdb449e4a4b887a 0x28ea1b0c3611226 0x225c3f14a4d86c6 0x29463948710949f) (w 0x4ca529c897110d 0x7840df4a558f0a 0x296631e86ee94af 0xa3a52dc12111c5)) (q (w 0x10f42a84a5d860e 0x29860f081c094bf 0x1c4a531c5370bf5 0x1c6c1ee4a658cb6) (w 0x21aa533c6d10636 0x29ae4278a69912e 0x1e22536c1211279 0x1dac3cf47638ec6))) (q (q (w 0x1e26445886c8ed7 0x203a3cfc8350bd1 0xa1424d87c31066 0x29c608a833694df) (w 0x137626e84e11491 0x1082524c3bf0e21 0x1f12539c1eb07de 0xd123e2c2850ece)) (q (w 0x181253ac3e70492 0xf2c3884a778daa 0x296e08d8a5a94f3 0xa3a53dc5af0a95) (w 0x222c3e64a7d8542 0x24444c6801694ff 0x2a060898550931b 0xd12541c3cb066d)))) (q (q (q (w 0x293c44a4a85848a 0x101a543c405149f 0x83c13c4a89948a 0x196c38a4a8b841a) (w 0x2a3e0fc8168951b 0x210c548c897109d 0x2a5637b871e9527 0xa1254bc0f7037d)) (q (w 0x168452847c38f86 0x7b42e685f894a3 0x29a653488949533 0x2a763908a9b8d62) (w 0x1c7254fc5730be9 0x16a453c4aa194d2 0x2a9626286c09547 0x2232553c5850335))) (q (q (w 0x220444647cf8f9e 0x1f3e3e787029553 0x2a241974aab865e 0x1c0a556c21b05e2) (w 0x16b452f4aaf8b0a 0x2ace52283289563 0x101a55ac09902d1 0x179a55bc2db0396)) (q (w 0x2640b74ab983aa 0x231c1a688c89577 0xd641b2892c957b 0x100255ecabd157f) (w 0x28ac4444ac18fc6 0x1ec2561c4011457 0x5c2562c7cd1116 0x22043f34ac7822e)))))) (q (q (q (q (q (w 0x2b2e2038ac98f66 0x13b4566c5750bad 0x185a567c1c7037e 0x1db44494ad18882) (w 0x1f3c1934ad38e06 0x126c51888628f9f 0x220440f4a318d2a 0x2b562ab889b103f)) (q (w 0x20e456bc8810ffd 0x17a456dc47b15b3 0x1efc43f875a95bb 0xab43404adf8006) (w 0x9f2570c6130c2e 0x2b8e34082a7055a 0x1eca572c3c9051d 0x2b9e43787b39102))) (q (q (w 0x17a2572c3b715c9 0x22243814ae9907a 0x27ec3814aeb8ed2 0x2bbe43f880a95db) (w 0x155a578c6cd0c05 0x16742bb4af38b7a 0x19ec309459d82fa 0xee41e6828e95eb)) (q (w 0x2bde10d86048773 0x17823b2c7670ec9 0x2be644f8767907a 0xcda411c83f1045) (w 0x86c12f4afb8222 0x2bf6378870284bf 0x107257fc9fb0bd5 0x29042004b0187be)))) (q (q (q (w 0x28b42f24b038bca 0x253432e8954945b 0x2c1e5618702960b 0xca4522ca450801) (w 0x2c2e28885ea9613 0x1b02586caed0bc9 0x1792153c6c9054e 0xa9c3414b0f9036)) (q (w 0x28ac38042a78d82 0x2c4e1ce84071623 0x200a58ac6650e01 0x2c5e3db8803907e) (w 0xbc4288826308f6 0x1e563b687949633 0xf0450d4b1b82be 0x2c760f284230842))) (q (q (w 0xa58fc5170bd1 0x57a3adc75d0eb6 0x5ec0e1475d93ca 0x2c86039815c93cb) (w 0x21a2591c07908f1 0x196c3624b258f8a 0x2ca625a86fe964f 0x11ea3dcc76d0f71)) (q (w 0x2cb603c8b2b8a22 0x1f52597c17b0365 0x2b7c14247d58eda 0x2cc632d86fe95bf) (w 0x17aa599c2310669 0x144423b4b3595b2 0x1efe3df8284966f 0x126a59cc6cd0c01))))) (q (q (q (q (w 0xebc147480b9016 0xf1c1da828e9677 0x21c64398870876b 0x17ac3598b3d9076) (w 0x144459a8b2a967f 0x2d060be8576966b 0x222c3c64b438ba2 0x21143fe4b458f9a)) (q (w 0x2d26178825e968f 0x21da5a5c8450f61 0x1db63f686b30eda 0x20025a6c2a9066d) (w 0x2d3e3c8880190e6 0x145c4584b5182be 0x2d445954b538a22 0x278c2f54b5180f2))) (q (q (w 0x7740e888e696ab 0x2d66368871e96af 0x1d563ab87550005 0x101a3abc1790385) (w 0x21cc3da4b5b8fca 0x17925aec7910f6b 0x7bc20c4b5f83a2 0x1e3e440878e96c3)) (q (w 0x2d960ac8b638fce 0x2d9e2de8b0f15e5 0x25225b4c6d10e35 0x2c924b1c96306a6) (w 0x1c7c162869507ae 0x2d141954b258e36 0x1bc0af4b6b82be 0x152a5b7c10516db)))) (q (q (q (w 0x112c30b4b718af2 0x101c5b1815c96e7 0x2b4e56987ec96eb 0x9825bbc10502bd) (w 0x5e40d84b798436 0x2df605880e896f7 0xca45bfc6d10e05 0x1da43e688891703)) (q (w 0x157440d85e88ed3 0x2e0e5a7815c8f9b 0x15425c2c31101d1 0x1e45bc4b878896) (w 0x246c2de892a9713 0x2e2e0bc80f89237 0x1f4c5c04b8d8226 0x225c3d74b819122))) (q (q (w 0x2e4639c86c8971f 0x1bba5c9c17d0361 0x7a40b74b9586da 0x2e660f0816a972f) (w 0xc9a5cdc0f70381 0x197437f4a45948a 0x19941d38700973b 0x2e8628285e0973f)) (q (w 0xf425d1c81b0bc1 0xb3c06743d1870a 0x2e9e04e8170974b 0xbbc2034ba986da) (w 0x2cee1dd8b3a9757 0x1ab25d6c2a907a5 0xb845d7c71b14d2 0x10c42a84bb18d1e))))))) (q (q (q (q (q (q (w 0x2ed632d86ac9767 0x101a5dbcae704c5 0x73c2034b6596ca 0x225c4214bb98746) (w 0x2ef636a86029777 0x2d740af4bbf8656 0x2f0e03c82631783 0x1ab25e2c07904c5)) (q (w 0x1b4c3104aa19542 0x2cea5e4c55b178f 0x2f2e210841d0602 0xcd25e6c5a10a91) (w 0x1836377870f0c1a 0x3aa5e7c51508f5 0x1a1c38d4bd1818a 0x22565dd889497a7))) (q (q (w 0x226a54dca9b0e35 0x2aa44234bbb9102 0xa3a5eac7011553 0x213a1d8c3b10782) (w 0x1974311870114a6 0x8dc19a4a538bfa 0x1d2437742898512 0x2f6615581b497af)) (q (w 0x2f6e348869314dd 0x18825eec6d30c49 0x21ba5efc6ad14d6 0x214c3568be19102) (w 0x2f9643586b097c7 0x19745f1cbe30c45 0x1bc43438a5297cf 0x17f43438be694a7)))) (q (q (q (w 0x5c4017833897cf 0x27b43564be9823a 0x108c1f283b097d7 0xec45804bed8842) (w 0x2fb41878303051e 0x2fbe36686209603 0x17ea5f8c1210671 0x2fd62d28bf38a56)) (q (w 0x212a423c881108d 0x2eec4294bf7907e 0x2a6e3788a9a9777 0x1074211830f1435) (w 0x2156439885497f3 0x213a5fdc5250bf1 0x24c563484f971e 0x2e3e32e8700958f))) (q (q (w 0x5aa424c8731091 0x15325fec16f005a 0x47c0b88bff8062 0x300e01885509803) (w 0xce419b83831759 0x30160908336975b 0x1acc3ffcbe10ffd 0x2f8603b851508fa)) (q (w 0x2cec50d82c70841 0xc3450d4c078776 0xb62604c41d0846 0x286c1808c0b818a) (w 0x30241dd8b3b180e 0xf94187828e980f 0x303620e842307be 0xe22607c5a10e21))))) (q (q (q (q (w 0x5ec0d84c1182f6 0x3056339870e9827 0x153253ec2c914f9 0x10c423e4c178242) (w 0x306e26680ba9833 0x10723b2c7650005 0x189a60ec38b07aa 0x3140e34c1f88a6)) (q (w 0x308e05f80ea9843 0xce2612c28b07a5 0x293c3904c278466 0x1ac43ff847a9853) (w 0x188a615c5150d0e 0x2d3419c4c2d8bfa 0x8ec1ea8344969b 0x30c634386ac985f))) (q (q (w 0x1e2644487890d59 0x222617882ef1175 0x71a3f6c7ef0fd9 0x30ce1fa8345059e) (w 0x3b261ac2c70689 0xd40da4c378a7a 0x114c2fe86249873 0x30f606384f89877)) (q (w 0xce42a68441046d 0x2fde5fb8792987f 0x31064cc82f31161 0x310e0f98a1b0841) (w 0x214a622cbbb0e41 0x8345f848539102 0x311e2d0854a9103 0x31261e183b3051d)))) (q (q (q (w 0x30d61f28c350841 0x312e45682f312dd 0x1c72626c13b02d5 0xe8c4724c4f8de2) (w 0x2bbc3f94c5192b2 0x16845134aef8936 0xeec187842298a7 0x315e1df833698ab)) (q (w 0x316601a82ab046d 0x2e9205cc0370171 0x83462c405780ae 0x94e1078252974b) (w 0x11ba351c6590d45 0x1964350446f885e 0x196632c869e8d43 0x1132235c42f08d5))) (q (q (w 0x83c12b444d885a 0x83e107825484af 0x19fa12ac42f08d9 0x195c340446d8cae) (w 0x1a0632b86828cff 0x8d211bc20d046d 0x83411c4235841a 0x1a0e1068a7c8473)) (q (w 0x19c234fc74514b1 0x193c33746718c9e 0x19b6327866c8cdf 0x90a120c20b0481) (w 0x109421d420b8416 0x10ee213845c8487 0x1a5221cc4250871 0x824111445d8ca2)))))) (q (q (q (q (q (w 0x88e0a38a748413 0xa2232bc65715c5 0x7bc6044289851a 0x280e2538a028d2b) (w 0x2f8226ec5c309b9 0x19445ed4a7585e6 0x2b8e0f78c0694fb 0xa3b0c7610005)) (q (w 0x1d7c00147598eb2 0x1d7e3dd82848007 0xa123ddc7bd0509 0x201c24d42858f82) (w 0x1f06404849a8f7b 0x126a403c80d0935 0x204424d4809901e 0x203640984e28937))) (q (q (w 0x15ba271c81509c5 0x21ec36c456f904e 0x1b6643e86d8901f 0x15ba406c8971019) (w 0x222c407456f912e 0x1df6439877c901f 0x1e4a271c87309c5 0x1fbc3d04793907e)) (q (w 0x1dfe3f7877e8f43 0x1ef23afc8830ebd 0x22143d147bd9106 0x1fbe442882a8f47) (w 0x1eea3acc8850eb1 0x22143e047bb910a 0x1e0643f87808f83 0x1eaa3d2c87f0f49)))) (q (q (q (w 0x21fc3f947ab90fe 0x1fe643f87f88fe7 0xa12001c8670005 0x219c403428590ce) (w 0x1dee419877a900f 0x1fd23ccc8330f31 0x20cc41747f59066 0x1d8641987609023)) (q (w 0x1e6a404c8331011 0x1f843bb479b8fc2 0x128e25180168eef 0x5a216c42d002d) (w 0x127c00b442f885e 0x129e2538016893f 0x5a3f0c981002d 0x257c00b481392f2))) (q (q (w 0x209e4c48016902b 0x5a415c945002d 0x233400b482f930a 0x20fe4be80169067) (w 0x5a433c8af002d 0x54254401791d2 0x21ce48084a8802b 0x12a2005c00b0951)) (q (w 0x242c43940118022 0x88e1a782228953 0x204a3f0c9070fc1 0x23fc40a48139206) (w 0x209e4868826902b 0x20ba415c8fd1055 0x230c419482f9212 0x20fe482883e9067))))) (q (q (q (q (w 0x5a433c8a710cd 0x1284501401791c2 0x21ee10d8bbe90e7 0xc9a304c21b0c11) (w 0x2b7a43ec21b14ee 0x86443fc31d0636 0x1242441c32f0652 0x221629b86330882)) (q (w 0xce45a6802f046d 0x29fc422887c9117 0x4400a898c90fb 0x263244bc9cd0016) (w 0xc9a453c13f026e 0x22343ea8847177a 0x86c32e87011126 0x230e1158338915f))) (q (q (w 0x233623682b10e21 0x238629b8641091d 0x193c14b84b514dd 0x24da474c6030c0a) (w 0x1d6a47fc93108a6 0x15642ae854508aa 0x241611483389203 0x242e1ce83a311c5)) (q (w 0x1314466c8cd0e19 0x1684486c70d0a92 0x257e57386b2928b 0x1b343e888490c05) (w 0x197410d88af064e 0x25f6544832692f3 0x1c424c0c3e50841 0x1b444bc49858b5e)))) (q (q (q (w 0xe419a48af915e 0x11f2144c28912f3 0xab423649898a22 0x1c3c38883350992) (w 0x8f411f8ade9407 0xa26144833694ef 0x2a261868301051d 0x2a5256fc3d50831)) (q (w 0x142c24d4a958b72 0x197c3554ae78a02 0x2f6e080815e977f 0x2f8635887190bd1) (w 0x1ab2603c2f1080d 0x21da604c64f0ca2 0x21dc5f04c598f2a 0x217c3384be19082))) (q (q (w 0x28cc2f24c5b9012 0x317e375895698bb 0xcd2630c5b90bc9 0x2fc0e34c63868e) (w 0x6d45d2833a98cb 0x1e0e0018782974b 0x8da630c57d18c1 0x131c05d4c678542)) (q (w 0x31ae093854a98d3 0xfbc3914c6d8b5e 0x31c6231848898df 0x268a639c5ab1495) (w 0x3f43b04c7598be 0x31e644e871a98ef 0x31ee2fe86870c41 0x2c00880151029)))))))) (q (q (q (q (q (q (q (w 0x2ac04780ec902b 0x308e0418c2298fb 0x38a63fc3470831 0x31fa640c0bf0162) (w 0x19743004c7f87ce 0x32163788b8e9907 0x1c0a643c0fb0a95 0x322e1cb8c898dea)) (q (w 0x308e63e8c231319 0x31f615d82bd0e39 0x323615d82bd0e41 0x19ba647c0fb02bd) (w 0xa5c32787bd10b6 0xbe43af87c69923 0x205e3de88169927 0xa5c337451b8a36))) (q (q (w 0x10e43b287f6992b 0xcda64bc425004e 0xfd46054c99868e 0x326e32986029817) (w 0x1892085c7830215 0xae4616404d809a 0x137c3104783857a 0xefc64c44d989b2)) (q (w 0x136025804c993b 0x325264fc4ad0871 0x17f43004ca18962 0x329627e880a9947) (w 0xcd2653c3bf0e1d 0x106a654c347077e 0x3f42c74cab87d2 0x202c403875b105a)))) (q (q (q (w 0x32543e28860995b 0x194438d4c958c9e 0x1be438f4caf8caa 0x17f40264cb187ae) (w 0x32d603c847a9967 0x16fc2f484d70e35 0x326e3278c9a996f 0x1c0265cc3d70801)) (q (w 0x13f423d4b399672 0x32f6078810a9977 0x8da65fc03d0859 0x443f04cc18cf2) (w 0x992661c00b002a 0x992662c21d00da 0x2eca663c15f16ba 0x1b3465b4bb381f6))) (q (q (w 0x32fe1068cbe9993 0x22aa40ac96d1029 0x11724b6c9550632 0x1be438e4ccb90ca) (w 0xf2433c870e999b 0x31c29480e8999f 0x334e393871099a3 0x217e404885f0cd9)) (q (w 0x123a434c86908b9 0xe4465c4cd589f6 0xb7417387c29973 0x333e3938cce99af) (w 0x33661a383e70835 0x2b662f48ad908f9 0x1c7a66dc7ed1971 0x308a66ec7e31412))))) (q (q (q (q (w 0x1bac4d14c2383c6 0x338637289a299bf 0x283408a8b4d187d 0x2b6e56d85ea987f) (w 0xe3c66eccdd0801 0x339611d826099c7 0x57a658ccb114dd 0x28243904ce796c6)) (q (w 0x30a6614840499d3 0x982675c43708f1 0x49c64c4b4b9696 0x15e43884c99877a) (w 0x33be2d5889699db 0x1bfc678caa90c01 0x107a679c667095a 0x225a67ac31903de))) (q (q (w 0x113267bc5210a5a 0x33e62a5854d0986 0x39267dc007022a 0x31c29485b303c6) (w 0x2b0c57e4cfd894a 0x317662e89e89587 0x57a67fc6df18e9 0x339c2024bf797ee)) (q (w 0x340e3788b0c9a03 0x2c1e2c283a3160d 0x2022588cb110801 0x20d22dcc5bf0b72) (w 0x29042f24ce999d2 0x2d765ae815c9a0b 0x1c42683c5790bc9 0xb5459d4d098662)))) (q (q (q (w 0x7bc34a8ae31796 0x342e2c285e495c7 0xc3e1878303051d 0x17a2686c20d0669) (w 0x34460af8d0f93c6 0x5e0938129002d 0x179a689c30501d1 0x28ac2034d15967a)) (q (w 0x3466041848e9a2f 0x123a00bc115002d 0x153268dc0830a76 0x25e419b4d1d822a) (w 0x347e41e85e492f3 0x180c616825b0d59 0x28cc38d4d2190e2 0x1bc438d4a338bca))) (q (q (w 0x19dc2d5870c9a47 0xc1406280e89a4b 0x49c1da83369a4f 0x34ae3708c749a53) (w 0x33fe67f8d2d9292 0x38a697c6e11291 0x49c19b4d31817e 0x25e466083349a67)) (q (w 0x1e0c2024cc18e1e 0x34de262844c9a6b 0x188226cc4d90bd1 0x136469cc4d709a6) (w 0x109423b897689b3 0xac0744d3b884e 0xbac2034d3d81d6 0x5160a287e09a7f)))))) (q (q (q (q (q (w 0x27f26a0c39d0e01 0x4ca6a1c1d10b0a 0x1d1c37747878f0e 0x17a26a3c63d1a8b) (w 0x2ea6a4c1db0a26 0xae07480eb0056 0xd122f3c50d0bcd 0x47c0b84d4b825a)) (q (w 0x147c2fc4d4d8126 0x1a1c3788a109a9f 0x70416980ce9423 0x33e25285c70386) (w 0x2ebe34386f1175d 0x2ea6a8c10f02d5 0xa9401984cb0356 0x11ba019c0e501d6))) (q (q (w 0x1bc455041ab89da 0x4740b84aa18cba 0x1cfc3864d538126 0x355e339870c9aab) (w 0xecc624830f1301 0x114c6154c0d981a 0x35662298adc9857 0xe7432e8cf10e09)) (q (w 0x179440d855899e3 0x1bc457588989037 0x356e2c283a913d2 0x5c2606c7411819) (w 0x3140df4d5d8116 0xbd428b8b3e9abf 0x358e09c816e9ac3 0x1c826b2c07f03d2)))) (q (q (q (w 0x2cf42f54d678d0e 0x33045014d698d62 0xf430782369983 0x2aa655487049ad7) (w 0x35b60b5805102e1 0x35be58686cf1035 0x1c126b8c73514e5 0x2d3411b4aff95fe)) (q (w 0x35d65ee89dc9ae7 0x35de08b808b02cd 0x1b1a6bcc7090a95 0x114c2ae4d7b89f6) (w 0x35fe11d83449afb 0x36061e285af1449 0x240409781310ec9 0x20326c1c80b0936))) (q (q (w 0x27cc346845109ba 0x28dc31044dd9412 0x320e2fe8c82901b 0x2f4c6c2ca690d55) (w 0x10c42a44d878d0e 0x1c8c16583b09b13 0x2c740f283ef083a 0x35ae5a68d6a9b17)) (q (w 0x30aa6c6c4410a91 0x2a445e44d8f80ea 0xb1c1074bc993e6 0x364e3fd847a9b23) (w 0x2cca6cac5370d95 0x17f43014b33878e 0x36662a1881a9b2f 0x1c126cdc57b0b6e))))) (q (q (q (q (w 0x16043318b0b13f6 0x367629b85f89617 0x17d26cfc39d115d 0xec2a54da18e92) (w 0x8146d0403b8a92 0x1a6e34d87229b47 0x15426d2c5370be1 0x17ca6d3c1250886)) (q (w 0x14f42fb4da983e2 0x71a6d6c73f1b57 0x1ccc54c4daf819a 0x17e427581c69533) (w 0x36ce15682349b63 0x5c26dac1eb02d5 0x11042a64db783d6 0x36be2e58dae9b73))) (q (q (w 0x1a6634c85d50e45 0x1c3a6ddc5af0e25 0xca26dec67d0786 0x1cf43884dbf8faa) (w 0x21326e0c5af078a 0x7ac20e4dc38faa 0xdac102816a9b8b 0x2ad60f48ab49b8f)) (q (w 0x15326e4c6db131d 0x9da261c54b0986 0x372e11d821105b6 0x17d26e6c2ef0809) (w 0xdac5eb4dcf8b46 0x37462cf855097af 0x11b26e9c5a30a95 0x19cc30a4dd5898a)))) (q (q (q (w 0x18044f686aa9baf 0x37660f385f493db 0x17c26edc5a10e19 0x1d40ae4ddd8b96) (w 0x2141b3827a9bbf 0x378e0ed8b1e9bc3 0x12326f2c11b14f5 0x15d454f4de788ce)) (q (w 0x2a7e2d185f68aeb 0x19fa6f4c4410aa1 0x172c2f94deb8566 0x29263a18a489bdb) (w 0x13a627384e90e45 0x17ea6f7c4bb0a91 0x167c2fd4df183da 0x2c561d08b149be7))) (q (q (w 0x19fa6facdc91315 0x200c69d467f8562 0x37ba6fbc62110ae 0x2b5c3f34def897a) (w 0x37ee17886b09bf3 0x34ea6fec36b0ddd 0x25dc28889dd13ea 0x1a1c6fb49f58852)) (q (w 0x1c82215c42b084e 0x46c2a54d3b946a 0x14d405980ec9bef 0x380622084869bff) (w 0x1002701c2590c95 0x139c2444e0583ae 0x5042b080871c0f 0x382e08f816c9c13))))))) (q (q (q (q (q (q (w 0x36ce30b8db30c25 0x36e2706c5370921 0x21c0b74e0f821e 0x1b844c54e11827e) (w 0x1fb42034e139286 0x385e37089429c2b 0x1c3270cc4fb0bed 0x5aa70dc6730e4e)) (q (w 0xaac11a4e1d83da 0x38860c083889c3f 0x1002711c3491185 0x23c2444e25873a) (w 0x38a611583349c4f 0x11ba52ec2fb14b9 0x121c24884ef00aa 0x12dc2b2849a9c57))) (q (q (w 0xaa401e82349c5b 0x355a717c6150c26 0xb041204e318e72 0x28ea719c6210c4a) (w 0x148c61e4e3586ae 0x38de3788a32987b 0x2c00880151065 0x45407c483391ae)) (q (w 0x2e6e07a8b9a91af 0x4271cc387030d 0xa3a71dc51f0a56 0x4ec1a24e3d8706) (w 0xca271fc05706a2 0x38e40e0487f90fe 0x3906087854c9c73 0x2abe37883a9155d)))) (q (q (q (w 0x292a721c11d1699 0x13dc3504a4b8b3e 0x197430144f785ae 0x347e68f87d28d43) (w 0x39162c283a31619 0x340603982ef1a01 0x243a723c1291209 0xfd41a2490f8dc2)) (q (w 0x391a725c2451c93 0x80c0754e478692 0x291c2ac4e4d8a7a 0x393e039815e948f) (w 0x1bba62bc12118ad 0x243c47d4e518c72 0x243e622862291f7 0x311637885bd17a5))) (q (q (w 0x1bc4729c5bd0e35 0x395e1af8d469cab 0x38a272cc51315b9 0x57a72dc35b075e) (w 0x5342ae4e5d839a 0x398625f86129cbf 0x11b2546c38b1519 0x3712731c4cd0566)) (q (w 0x2740b44dc586ce 0x399e27385fa9ccb 0x2bca734c4af0b1d 0x39ae65b84d30d9e) (w 0x17ea736c4fb0bd1 0x5c255bcd95156e 0x1b2a737c3670122 0x1b0a738c6770a62))))) (q (q (q (q (w 0x2eec5e94e7385b6 0x37ae2668dea9ceb 0x36f2650c6a91941 0xd244824dbd8e56) (w 0x38b63278e2c920b 0x21ca73bc36517e1 0x4c61f48738b32 0x25163948944987f)) (q (w 0x2c1a62dc64f18b5 0x12bc6794b0783ae 0x34060ec8d0099e7 0x137267ec49d19f9) (w 0x22f226ec4ff0b86 0x263273cc9270136 0x2bda73dc9270112 0xe9c6494af78bfa))) (q (q (w 0x31da73ec8fb072a 0x29e263bc8fb0202 0x1fcc21c4a798b5e 0x8841954e7f9016) (w 0x8fc03282609d03 0x36ae3998daa9d07 0x3a1633c83110d95 0x2502743c6db12e9)) (q (w 0x35ac5f84e898dc2 0x35ae1b28121182e 0x1bba745c5390bf5 0x4bc2ad4e8d86ca) (w 0x1132747c4530a8a 0x2bfa307c03d0c1e 0x1882748c5110cba 0x3a562fe8e9388a6)))) (q (q (q (w 0x1c524dbc9b71985 0x902661c6790792 0x3c464b4e97808a 0x3c647d815f02ba) (w 0x156a74cc12f0ab1 0x7840c34e9b88a6 0x357274ec1c70392 0x35cc5f84d5d823a)) (q (w 0x8140b84d738242 0x4840488db69d3f 0x174444b4ea186ba 0x16cc2a745d18baa) (w 0x3a8e24f84a7085a 0xb5c34e846b00bd 0x8340908ea285af 0x3a965788b8e9d47))) (q (q (w 0x36da554caa91b2d 0x3784751426f84de 0x37861de83bf1d42 0x3a86209826b02e1) (w 0x9ec6f0809d19f5 0x4841ae8ea10456 0x3a861ae8bf09bc3 0xd7409082691b6d)) (q (w 0x197450842699d42 0x3a9e1ae8c049d47 0x9a4753826f1bc1 0x9a61ae81211d42) (w 0x9be28b85131331 0x17da6f0ce670be9 0x1ac2733c5310b4e 0x21ea160c2b90582)))))) (q (q (q (q (q (w 0x28d45e94ea1908a 0x34fe0ec8d3e9d53 0x6c416982af1c79 0xb4e0e18a61035e) (w 0x230e08a88c319f5 0x180c25a866114dd 0x389a530c8fb0c0a 0x170438d4e278886)) (q (w 0x7c40e04e3d8dee 0x17042e18a6e9d57 0x1fb41ff4ead91f6 0x19f43864eaf9126) (w 0x12bc2f24eb1919a 0x23ec5924eb38bd2 0x29f647d8a7c964b 0x29da441c8fb1105))) (q (q (w 0x23ec4744a7791f6 0x1d5647d875491d3 0x1d62001c8fb0005 0x23ec3b2475991f6) (w 0x1d6e47d875a8ecb 0x1f0a3b0c8fb0ec1 0x23ec3e247c391f6 0x1efe47d87be8f8b)) (q (w 0x1eea3afc8fb0ebd 0x23ec14247bb91f6 0x240647d8900850b 0x29ba658c8fb1961) (w 0x23ec66b4a6f91f6 0x324e47d8c9299af 0x32b264bc8fb192d 0x23ec0854cad91f6)))) (q (q (q (w 0x32f647d8cbc8217 0x360a64ac8fb1929 0x23ec43f4d8391f6 0x23ee27e8a6e90ff) (w 0x1b8475ac6dd129d 0x29bc21986009d6f 0x43408b898c9d73 0x3af6759849a9d77)) (q (w 0x39a4416c8071059 0x3afe22b86249cd3 0x115422e875b10c9 0x21964ee8af309b6) (w 0x3b0628d82eb14dd 0x9f2761c6e11191 0x1b12762c643013a 0x12d43374ec78d46))) (q (q (w 0x86c2fe8af70c06 0xab415086c49d93 0x17f4343890e9d97 0x1f43aa8770921f) (w 0x8243b087a680fb 0x1e9e36d895a8ee3 0x1eac1204ecd8dc2 0x14443584ecf8f7e)) (q (w 0x1c862de87209da3 0x3b4e36d86dd138d 0x342a76ac7650935 0x1b6c46d4d0b83ae) (w 0x3b6610d832a9daf 0x3b6e13d802f04e9 0x3b7615982b10369 0x20a63de88290b15))))) (q (q (q (q (w 0xc9c19480250ee1 0x3b7e1ae8d528ee3 0xf3a52ac75914a9 0xcd21e7c2870516) (w 0x16dc4054ee18692 0xd2c6134ee38b76 0x12fc2f9411d823a 0x4a42a74ee58992)) (q (w 0x3ba610d82649dcf 0x3bae0b780f502e1 0x254e4e686e112a5 0x2a824e6c6f11401) (w 0x19945374aa18d0e 0x1d9e3b388749ddb 0x11da6b5cd6b0ddd 0x81c2fd4eef88a6))) (q (q (w 0x306603c8c189de3 0x17ca779c545101d 0xd2c5f84ef58b46 0x35ce1a58d729def) (w 0x180a77cc3d91401 0x1f1214cc299053a 0x277277dc38d0732 0x3bf64f98a0907da)) (q (w 0xc7453b4eff8fc6 0x1a4c3df4f018636 0x35d62298d749e07 0x992782c1dd0809) (w 0xf546a54f0780f2 0x27cc5488d749a97 0x3c263458a6e9aeb 0x30b2192c325080d)))) (q (q (q (w 0x3a4a785c25f109e 0x3aa441a86cd1522 0x16f434385110bd2 0x3c3e4f98e9a9e1b) (w 0x3c4671987610f59 0x188a789c57b14f9 0x21144298d9704b6 0x2a444238d209e2b)) (q (w 0x17f4443888d111e 0x27743698e929a43 0x395444d881f10a6 0x16f42f04f178b7a) (w 0x280278dc5111e33 0x22745c786ad07fa 0x2a4442a89f910d6 0x1bc4343865d10a2))) (q (q (w 0x29ae5358e929e3b 0x2d1e3008b4708ed 0x101a78fc11b02d5 0x2f243c54d059a0a) (w 0x3c8e67384069e43 0x3a4a56acad517a5 0x2b5444d86d310a6 0x2b56229868717a6)) (q (w 0x992792c21b064d 0xffa793c4071592 0x1a82794c9cd149e 0x1082350c5fd0436) (w 0x84430c4f2b87ce 0x3cbe18d83269e5b 0x1c6a73ece7d1926 0x155a798c5bf0d22))))))))) (q (q (q (q (q (q (q (q (w 0x3cce22985430b82 0x189279ac75f10b5 0x1d8466b462594ee 0x85c17382649e6f) (w 0x147640b851c842f 0x17aa40bc1431719 0x2e36282847d0966 0x1bc03387590f91)) (q (w 0xf5c6664f3985ee 0x57c03687609e77 0x3cfe03c847c9e7b 0x2b9a7a0c5390be5) (w 0x3d0e2f285e90af6 0x3d1609781310ec9 0x3d1e37a83950e01 0x14045374f4994de))) (q (q (w 0x1bc45e94f4b8af6 0x1ac414b86aa9e9b 0x38960ee8e249e9f 0x1d6a7a8c58516bd) (w 0x10cc23b4f5388aa 0xf641eb87c29eab 0x3d660928b869eaf 0x2f4c7adc6cd0c45)) (q (w 0x1dc23d4f5d8d0e 0x3d8608d8ba69ebf 0x188a7b1c4b10e09 0x17827b2c2bf058a) (w 0x7dc78f4f678a22 0x3da602c81c09e3f 0x3dae032813102b5 0x10ec023804f04c5)))) (q (q (q (w 0x1d9422d855a808f 0x15a43b7443b9e8a 0x13c405f846e8ad3 0x36aa278c48b01d6) (w 0x19a43804dab8b9a 0x99415c820a9edb 0x1cc1324f6f84c2 0x3dce37a87009ee3)) (q (w 0x6fa7bac6ab1391 0x29dc5a44f7782f6 0x86c1cd832e9ef3 0xeb414287d69ef7) (w 0xe6410f832e9efb 0x3e0610b8f569eff 0x2a0a7b6c3a11ed9 0x237a08cc1190696))) (q (q (w 0x30bc6b34a839dae 0x941324c2f9eba 0xe641974ed7803a 0xa5c1324f838426) (w 0x3e1e1f3841c9f0b 0x1c7a7c4c0bf00bd 0x298a7c5c6f906f6 0xf144a04f8d83f2)) (q (w 0xd440b54f8f91ca 0x3cbe1ca8f2e9f23 0x1bfa05ec2c30179 0x16a47c642c38da2) (w 0x3e4e25a86b29f1b 0x387e30c80351c3d 0x3e4e5738f930935 0x3e5610983a5065d))))) (q (q (q (q (w 0xa3a1f1c95307c5 0x254c50d428f92a6 0x2c764a98b1c9437 0xed21dcc9530771) (w 0x254c57043b592a6 0x2cee4a98b3a95c3 0xa9a1d8c9530761 0x254c5f642a792a6)) (q (w 0x2fe64a98bf897db 0x1a52341c9530d05 0x254c621469592a6 0x31264a98c489887) (w 0x2f2a572c95315c9 0x254c0054bcb92a6 0x2a264a98a888017 0x52008c9530021))) (q (q (w 0x254c694401592a6 0x2b8e4a98ae29a53 0x3032187c953061d 0x254c5804c0d92a6) (w 0x362e4a98d8a9603 0x38ea52ec95314b9 0x254c1694e3b92a6 0x7ac0f988d085a7)) (q (w 0x7dc10288ec92a7 0x3e666bf82609f2f 0x11b27cdc1470689 0x133638984cd1dba) (w 0x3e7600580151055 0x93c18286971815 0x133626681b49f3f 0x2c00a8011105d)))) (q (q (q (w 0x89c33a861a9f43 0x297421046758c6a 0x3e9625a86aa9f47 0x108c20e83df14b9) (w 0x312452e89809f4f 0x1a6a4c0cfa70766 0x3ea6572869b87f2 0x4e40658e39038d)) (q (w 0x38ce0268e329c73 0x1c127d5c0ab007d 0x1b441934fad873a 0xe341cc87c29f5f) (w 0x3ebe7d787029f63 0x18127d9c20d0671 0x7b44764fb58bfa 0x7a44524fb783c2))) (q (q (w 0x19046ca48a583c2 0x1c9c7d48cd29f73 0x3eee06280e29f53 0xa3a7dec06302b9) (w 0x6d40d880b102f6 0x8ac7704fbf8772 0xfd41f8828e9dc3 0x91c064805e9f83)) (q (w 0x3f1610886029f87 0x1b227e3c17905a5 0xffa7e4c5370c82 0x447ce4fcb85ca) (w 0x3f361ef828e9f3b 0xa3a7e7c68b0d61 0x252a7e8c3b91826 0x38ac7e44fd383e6)))))) (q (q (q (q (q (w 0x3e6a715c3150c82 0x297413e4fd58492 0x396e1158e5b0c76 0x286a7e3c1351f8d) (w 0x37166e28423060e 0x8e27e6c3e51f99 0x3f5e139827b0c6a 0x28027e3c0131f8d)) (q (w 0x1d2c5804fd98d9a 0x3f044f2828e9603 0x3f6e63e83fe93cb 0x1a0a7eec68f0d59) (w 0x12bc23b468387e2 0x2fb417d83b09fbf 0x4ec70e4bed9f4e 0x51c0a1898c9c3b))) (q (q (w 0x3f8659e86b09f4f 0x2fb60ff874917d9 0x3f8e19b8ae51759 0x1c427f2c4f70389) (w 0x227c7ae4fe78e4a 0x3fa6410882310aa 0x26327f5ca0f171d 0x3fbe09a8fed8272)) (q (w 0x225a7f8c597112d 0x17ea7f9c5270a66 0x172c44b4ff58a7a 0x33e0c180ce9fef) (w 0x22f27fcc69d0d8d 0x2046404ffb81d6 0x13742288d929903 0x3ffe39f8d569ffb)))) (q (q (q (w 0x38a25f7c68717dd 0x9e413e82c715ca 0x40060fd84189c53 0x2862801c1351055) (w 0x1bba802c0850272 0x21e2803c63f0e8a 0x1d6c77148798272 0x1c3425f8df0a013)) (q (w 0x1fb443b4df1919a 0x8ac5458e28a017 0x28de51b8e949517 0x38a6288865d168d) (w 0x1bba806cc7d1fb9 0xa4c356500f8e72 0x404e29d8bd0a023 0x1f32640c3091901))) (q (q (w 0x40562dd850108b2 0x185c30a843f0cfd 0x8ac321869f066a 0x3bb63318eeca02f) (w 0x5280cc73b1475 0x3da280dc5970b4e 0x5f444b4f6980b6 0x407e400847aa03b)) (q (w 0x225a7f8c5a71fe1 0x3f6a810c5c50b92 0x4d44134fdb87b2 0x1244272846ea047) (w 0x114c63d5025891a 0x40a67a2849aa04f 0x3b3a815c1791319 0x4e4801502d87b2))))) (q (q (q (q (w 0x3f164238fc4a007 0x40be2f58a41080d 0x365a818cb4502b1 0x28dc4ee50338422) (w 0x40d61638256946f 0x1a1c2298bc91b25 0x3cd679a866ca06f 0x2e8e2888ba313b9)) (q (w 0x114c4ee86cd1019 0x145c2f5480d95aa 0x149444b503983b6 0x1d417a8f22a077) (w 0x1b8c7f2503d83b2 0x40fe29885fa9fcb 0x13a444b85751fc9 0x7cc2fa85f9097a))) (q (q (w 0x13a61f785cd0e46 0x10022bac5c5112d 0xdb48034fe599ce 0x410e4288c3aa083) (w 0x6ba6ecc5cd1bb1 0xdb451d504582fa 0x41263d58ee2a08f 0x3b5622d84591da9)) (q (w 0x3aa825c5170d61 0x1ffc355504d818e 0xc2417e828e8fff 0x1d0c2de89aca09f) (w 0x414637d89711442 0x3d5a80ed01d0385 0x1462829c06b0ec2 0x1ba44ab505583b2)))) (q (q (q (w 0x30a282cc9c320af 0x169444b505b85c6 0x2fd44cd505d8b2a 0x286c7d1505f935a) (w 0x7ac6e283c30766 0x3e8e37389d89b8b 0x77c58f50618b7a 0x418e28b82f51fc2)) (q (w 0x2032832c2f51855 0xbb4767480d8d0e 0x1c42833c3d707b2 0x2cf42f450698772) (w 0x208c2ab4b3d8d56 0x15640968c2ea0d7 0x30be4f98a911412 0x2532836c6e1129d))) (q (q (w 0xf8a837c9470c6e 0xf145124dbd9b7a 0x41ce5fa846ca0e3 0x3b42595c0771655) (w 0x76c5904ed190e2 0x41d60ed8e4e9643 0x3e7283bc53b0d95 0xefc66050798b8e)) (q (w 0x220a660c73d06be 0xd4c496507b9f2a 0x2a3443d507d86be 0x2d140ad4a8d865e) (w 0x4206064828ea0ff 0x26327c3c1eb1f0d 0x8cc30b5083810e 0x28247ae5085888a))))))) (q (q (q (q (q (q (w 0x4ec61a4f5d9522 0x7346634c3583d6 0x2d14197508780e6 0x36c62e58db0a113) (w 0x2f4257ac43f15e9 0x24c8414bd1860a 0x422e5ac832aa107 0x365a846cc11051d)) (q (w 0x1a74360508f9092 0x2d665278b58a123 0x1ce43398e2f1829 0x73c4764e2f8c62) (w 0xc7418d8624a127 0x1c6c1eb8a7c8c4b 0x1b844aa50958e3e 0x2fae5f58d96a12f))) (q (q (w 0x326a84cc51f1bb9 0x5ba44accaf112a 0x42761ac909b8276 0x427e03981d9198d) (w 0x41d2626c3591899 0x3f0484650a18f1a 0x1c32846c7130cfa 0x185a851c67b0b62)) (q (w 0x1a1c75a50a5805e 0x42a6032815ca14f 0x29ba5a8c1dd16a1 0x12fc46650ab8636) (w 0x73c79150ad8e1a 0x29ac4df50af80f2 0x29ae32886531812 0x29a66578a691811)))) (q (q (q (w 0x13fc26e868d17c9 0x2f961728fb089bb 0x7476b8b171311 0x3b5e2d490689313) (w 0x133a784c6891e11 0x10fc2d8852f0166 0x15d42fa443f8cf6 0x77c52184068aeb)) (q (w 0x290e10983268b63 0x26325accb591611 0xdc63450b180fe 0x31a609d9002806f) (w 0x3b12738c73f1ce1 0x1cfc7c64ec586da 0x36ae0f88daa9f1b 0x3252801c7451b39))) (q (q (w 0x384c52a4c95852e 0x2fb61a98bec94ab 0x2c0272dc35b1cb5 0x340674b0183fe) (w 0x405e80c9016819f 0x26021b3c3671b89 0x3471c4981869e 0x35860ef8d609b8b)) (q (w 0x3b5271cc64f1dd9 0x1cdc2744ed5884e 0x3bb63288f0889d3 0xb5a169c1e105a5) (w 0x3ecc7f142d78d2e 0x3c2627f8ffc8d2f 0x3e4a592ccaf1649 0x326c5304f93884a))))) (q (q (q (q (w 0x34ce1e58d3294c3 0x1c441588a5908d9 0x1bbc305803b089a 0x16843868549098a) (w 0xd8c80b42b18e76 0x182e0f18c8088db 0x3f1a640c4a51b89 0xb4416b4dc5821a)) (q (w 0xb5e1dc908c85a3 0x17c2604cc091f25 0x35d27c9d09920f2 0x1a743644fb38476) (w 0xd5c4644fc78a42 0x1d40af4fe386da 0x423c3e84ffd83b2 0x406636d88dea02f))) (q (q (w 0x41e64a0906f17ad 0x3fda846c0ab1f4d 0x1a6c8344ff78b8e 0x42ce7ab8404a11f) (w 0x30867e08c2113c9 0x3a72337c8610cdd 0x73c0ac43f987f2 0x42d6020898c9d3b)) (q (w 0x422a85bc17d0385 0x864195508b94fe 0x1f94504908aa173 0xd44606508b8fc6) (w 0x15d66f08574a177 0x15d482e85c91a9d 0x26b4394899b20be 0x2d665ac84008aeb)))) (q (q (q (w 0x23026a7c39b11e9 0xa2282fc1d703ba 0x79c2fb50bd876e 0x430629385f6a17f) (w 0x30a2861cc6902d5 0x3fdc5fd468f8d1e 0x3fda2d2c5a520ba 0x16942fd85f50a62)) (q (w 0x3fdc2fb45a583da 0x3d6c500505d83ce 0x431636d899e9403 0x431e17682e50f89) (w 0x43262ca85c70be9 0x10ba6f6c51f1bd9 0x2b9438850cb88ce 0x433e03988bca19b))) (q (q (w 0x2e34868c38d1929 0x2004420832f10f6 0x1e5416e8a7f108a 0x57c663878d0f22) (w 0x1e410d8b6a90f7 0x1e40ee887a96d7 0x2114546487b8436 0x255a546c21b14fe)) (q (w 0x562869c6e90dba 0x2b9c5744a05940a 0x43568458f0495d3 0xc7409790310655) (w 0x1b4465b8b24a1af 0x28244208f830656 0x1e343c5879514fe 0x3d5c86a4b258436)))))) (q (q (q (q (q (w 0x86c1c6839919ae 0x29fc66b8b5a996f 0x32dc5ac832f07ae 0x57c7b5806d0ec2) (w 0x16f44c389c9164a 0x2c960ee821b21ae 0x1264516839b0b1d 0x1d8421384290926)) (q (w 0x32dc032806d1022 0xbc45568895198e 0x1bec10d90d7164a 0x1f0a249c5bd03ba) (w 0x281224ccf570d1e 0x1262347c545025e 0x56224cc38d0732 0x88443f481193de))) (q (q (w 0x126244acf7f065e 0x3d5c5ac449997ca 0x281653f8ea093df 0x2c964dc887b1331) (w 0x17ea65bcf570801 0x3fda750c5a1215a 0x422c2024f6b98e6 0x82e022820aa117)) (q (w 0x2f8419586a714cd 0x1ee453f8a051412 0x1a9e10d87b10f5e 0x1a9c5a4820b04c9) (w 0xa143dd87dd0f52 0xe341cc908b07b2 0xa16178821b155a 0x82e3dd87a90415)))) (q (q (q (w 0x82a142c5bd0509 0x82e1c68399057e 0x17a2353c5270be5 0x44c53d4be19fc2) (w 0x51c0418f889fc3 0x341a845c25108ce 0xae464a4d079082 0xcac5bc8b8d0636)) (q (w 0x28143da88011082 0x1e343c8879514fe 0x86c03c815f198e 0x43664f18158a1ab) (w 0x196c38650db8bd2 0x39ae73585e8a1bb 0x10a6213842915e5 0x10127a0c1e71e81))) (q (q (w 0x2f967ab840117ca 0x437e05581250369 0x172c870c0c7038d 0x43963148ad0a1c7) (w 0x31c0e384e701d5 0x33be2cc8ceea1cf 0x26b2874c2c9051d 0x15e468f50eb8dc2)) (q (w 0x43b628386aa9a3f 0x1e42673c06119cd 0xbb47ab501fa03e 0x43c61168b72a1df) (w 0x1f0a879cfb11129 0x101a87ac38f073e 0x43b2877c40121de 0x43b671e849b0cbe))))) (q (q (q (q (w 0x43de1c983a50f85 0x181287cc4bb0899 0x9fc7d850fb8042 0x3d525f2cbe521de) (w 0x15542e088090a0e 0x43f618d83289eab 0x124287fc6e111b5 0x44c5bd51018a72)) (q (w 0xcbc149840696f7 0x10f47fb51038732 0x441e1e28984a20b 0x41a2884c6db127d) (w 0x79c473510b8b5e 0x36b60f88daca21b 0x12a400880150859 0x23d2887c44b088e))) (q (q (w 0x332a888c0fb14f6 0x1574523890109b6 0x19c22a89f09203 0x332e10d8f6e88ab) (w 0x38f454a83d910c9 0x16f427e8d830a86 0x444e3f8824290cb 0x445606e877f1081)) (q (w 0x1152854c1312151 0xb141f644558262 0xfb64808a470ab2 0x252a480d03b20b9) (w 0xc9413251178dc2 0x1e4c3da87eb064b 0x4466178815d0f22 0xfb64f98a0907d9)))) (q (q (q (w 0x2c8a6efc1d91bbd 0x1e2c0ae511b8862 0xf5c66b43ed87da 0x2ed288ec4070802) (w 0x3ec53d4bb5858a 0x446603c911894f7 0xc963f687b90649 0x210459685550bd1)) (q (w 0xbc488c8325100a 0x155603c851103ba 0x1562687cd0f02b9 0x447e2e091198a86) (w 0x32927dfc1e31f7d 0x329675985e918c2 0x29ba4c4c0271311 0xd440b751218b06))) (q (q (w 0x43c08f883ea247 0x449605f80e4907f 0x3fb2893c0c101c5 0x2f327f6c10f023e) (w 0x2c00a84a9085a 0x21cc29880110953 0x168453185fb1bc2 0x2ecc43e51298e7e)) (q (w 0x2ecc197512b951a 0x1f144344bb390fa 0x42ee0f590ba90d3 0x2b161328ac5065d) (w 0xe2c1cd89e10e21 0x355c7e38cee93c3 0x30541d9830f1892 0x3fe27e3c6331222)))))))) (q (q (q (q (q (q (q (w 0x104e624870b0826 0x44b6197831d192d 0x209a897c5990a91 0x15dc44b4827821e) (w 0x44ce08188e4a263 0x15e43858d7b0bc5 0x44d62188ca29af7 0x33436384e7038d)) (q (w 0x44de677870b0d3a 0x29fc4f98a070651 0x266a89cc78d0f16 0x148441a82d91f66) (w 0x1a742098d7b09d6 0xecc1878c4919de 0x1ad438644139222 0x6e47d382d91db6))) (q (q (w 0x91454281cb0826 0x31241f38981069e 0x6e648883b3061e 0x303489b834105b1) (w 0x33bc20980cd0d3a 0xecc1878c4907ce 0x44e40ac43419222 0x22f403090128827)) (q (w 0x2a343c6907502be 0x1ad64938fc71376 0x57c3c68a7f20f5 0x30360e8810300f2) (w 0x7bc54690a11179 0x266c7e386b51376 0xd042098131181a 0x262c46d810303a2)))) (q (q (q (w 0xf1447a838b1396 0x312415b83b3061e 0x42ec0dc89271222 0x1e0c64a41b99222) (w 0x281476c90870636 0x266c7e389bb0436 0x21042f185130a1a 0x1e2c3ca8a7f1522)) (q (w 0x1a9437d90750f1a 0x7440818579124e 0x42821a0c5af11ea 0x40c20945e3951a) (w 0x2a3636985568d6b 0x255a6bdc2db04bd 0x2b340e34edb8dce 0x3ece06290e7037e))) (q (q (w 0x33d445e83410bc5 0x415c4e1895707ce 0x23d408185bd124e 0x1a621a0c8db130a) (w 0x1d44cd43f387e6 0xfcc14745e3917a 0x17447d4869b19de 0xfce4888d25199e)) (q (w 0x239234dc35d18ad 0x153a4c2c9410736 0x443c00a800b0256 0x34dc2a44c578cf6) (w 0x108a667c70d0076 0x6fa35bc70f0d6e 0x20ac50d8c490192 0xecc0c388fd18d2))))) (q (q (q (q (w 0x113472086b70786 0x333c2d581eb1802 0x1bbc71788731bca 0x61e1b586e114b2) (w 0x1ade1c586b51f1d 0x3c9469bc6d715e5 0x213442187d513e6 0x3f1e1a98a589f53)) (q (w 0x40c0e890311db1 0x407e80f815ea027 0x3eca818c6e11229 0x296403088ab081e) (w 0x1e4c4a3815f20ea 0x4b409887d3181a 0xcbc50d830f056e 0xf0c1d98c490d6e))) (q (q (w 0xfec2ec85530716 0x16f44a888fd1286 0x1ade0e8810312b6 0x1e3467a90751155) (w 0x196c33c8a051436 0x239408186b70e1e 0x40c410d86e111fa 0x23f6370894c8d6f)) (q (w 0x61c8838ec30d6e 0x213c5bc41879c5e 0x42240af46b79876 0x30361cd810316f3) (w 0x3a025c1cb8308f5 0xd946b54e2f94fe 0xd7c3068cc09ad7 0x3306744860d877e)))) (q (q (q (w 0xcba843c2052251 0xc3c7fc50899b86 0x8da7fcc3b31892 0xefc654834712f2) (w 0x439e6848344a143 0x44de10e84370c09 0x24447e08fa721cd 0x1a661f78698a1cf)) (q (w 0x449a6f8c5a11be1 0x8146f0512780fe 0x44ee28f85f0a273 0x17c207ac0f50255) (w 0x449c216513d8a56 0x312401b810f0602 0x3ac4883854b0076 0x14fc44b912f0e22))) (q (q (w 0x81489c85fb1bde 0x303201bc9110b42 0x28ea758c1cf0436 0x1684667512786d2) (w 0x37762928ddca273 0x32aa684c5a11a11 0x21148194cab869e 0xa1c182802aa067)) (q (w 0x45062c185eaa27f 0xb7420251438a0a 0x451e2fe84d8a28b 0x3cf663b868f1e79) (w 0xaa8a2c3d92289 0xa3a015c0e9055e 0xd4461a5149860a 0x2f4c1bf83da986b)))))) (q (q (q (q (q (w 0xd44210437f9ace 0x1b3c617514b8402 0x1b3c4064c2f97a6 0xd447c3480d95aa) (w 0x343668688f895ab 0x45027c3c1210a9d 0x20b42c751418a16 0x3c94896887c8b1f)) (q (w 0x1fc0b3512d8436 0x13362d784cca29b 0x2f6a8a7c06d1e89 0x1b45bb4bdb80da) (w 0x1a2422c8a1ea2a3 0x28244f98e6aa2a7 0x44fe062913e9cd7 0x16bc09383cb1749))) (q (q (w 0xe7c1738406974b 0x455e055844ca2ab 0x1fc28acc11b0aa1 0x362423c47558eaa) (w 0x38cc2ae47f188a6 0x456e4ee84530da6 0x204a8aec3051f65 0x160c656515f8116)) (q (w 0x17942be8ae6995b 0x141424d51618bd2 0x45963438e3ca2c7 0x202a413c11f104d) (w 0x1b3c2a187ab1e62 0x2a444f989dd22b6 0x12428adca09195e 0x459e220809d0c76)))) (q (q (q (w 0x3dd632786511ee9 0x90a395c72b18dd 0x11de23d84770042 0x31be08280ff0ec9) (w 0x423a826c5232099 0x1104245508f8e4e 0xc846cb51698c76 0x2a2e31d8a8aa2d7)) (q (w 0x43ea617ca09185d 0x1d8287dcb770442 0x18ec568516d96ee 0x1104865848ca2df) (w 0x834878809d1c1e 0x31cc008420da1ca 0x44bc24684e508de 0x432e220809d22ce))) (q (q (w 0x2952591c4531645 0x78c5d250e58a8a 0x43c6229911a974b 0x43d27aacf5521e9) (w 0x1d0c6f8511b98ee 0x124402a8486a2e3 0x1484296800aa2e7 0x33ae0378ceaa2eb)) (q (w 0x45de098845b0ab9 0x3c4274cc5451d31 0x2f22788c4531d1e 0x3ffa8bcc13108b6) (w 0x3f64749517b8b42 0x2eee5dd8e929fb3 0x1a1c5488a091fb1 0x1d6463b8b6c9fb3))))) (q (q (q (q (w 0x3dc28bec7a90f5a 0xf7c1c44f7185e6 0x31dc5b687608713 0x25825b6c7c307bf) (w 0x25c28bfc99b1bfa 0x25ba8c0c7390e82 0x41444065183901a 0x28844cd89c313a2)) (q (w 0x2582828d1810df6 0x460e2de89692306 0x28848288a170e7a 0x250250bd1810df6) (w 0x42ea828c6e11bfa 0x20347d151859222 0x255c830918513a2 0x41444d689c312e2))) (q (q (w 0x24aa828ca1722fe 0x248448d8925101a 0x3ea248ec553123a 0x4392492c45313c2) (w 0x27742ae8cb300e2 0x2a4477e83fd04ca 0x210c7d487b913e6 0x16f4229821b109a)) (q (w 0x27866bf8d7487fb 0x20943488c911c29 0x2d9c5798a370afa 0x75c2de880d08a6) (w 0xc9c68f854896cf 0xe6c0eb8b670dae 0x32ce2de821b1c26 0x32cc47a85af22b1)))) (q (q (q (w 0x18146cb84310866 0x86c37389d907fa 0x270c49e89570bfa 0x26b44cd89bb124e) (w 0x23a2659c14b0df6 0x150c68283d707b2 0x2d9c0eb84d116b2 0x26144728f9d01f6)) (q (w 0x15e42d785ab0a9a 0x10c4219865b0e1a 0x18146cb873910e6 0x16f440683fd12aa) (w 0x25344ad85fd0436 0x253c4968915128e 0x32cc37086db1296 0xfec0a58e130df6))) (q (q (w 0x61a659d05111d3 0x252c49687a70e2e 0x192439c86e11282 0x3242659ccb30c96) (w 0x2d9c2688d050a86 0x23a46594b6783ae 0x324636d8eda91d3 0xd02659ceb71385)) (q (w 0x418440689d10372 0x26ec4b8895713b2 0x61e0c38e888373 0x256c1a0c5bd1019) (w 0x35fe3708d1f92aa 0x285c47481b9030e 0x445c4d641879922 0x61e65981870373))))))) (q (q (q (q (q (q (w 0x266c70ac6e1128d 0x24b20c3c18720a3 0x61c872c93d0dc2 0x27cc5488f10830f) (w 0x19c03788351e23 0x45662298add0bd2 0x253a8bfc55516a1 0x1d7c3e351858dce)) (q (w 0x87c1eb83d905ee 0xe2c3018401080e 0x15e438687110cb6 0x1f8c41a88430bca) (w 0x4564282851322b6 0x246c49585fd03ba 0x248c48f8919118a 0x1d7e35285531242))) (q (q (w 0x2304419839b16cd 0x15e42d785990b56 0x181432d84330e1a 0x86c2de83fd1b2e) (w 0x384c46988df0bfa 0x16bc38643fd8df6 0x24946cb88f50cb6 0x26ec4ec821b1d62)) (q (w 0x85a3e3c3fd00f2 0x2bcc76488250f72 0x202c7d885431f52 0x1d8427e850510ba) (w 0x8fc11e8add0eb6 0x1adc2de80ff020a 0x25344a8895b10f6 0x1e40ee84531286)))) (q (q (q (w 0x3c148688d9690bb 0x3bf43f188430802 0x141435b823d0436 0x1e40ee845315ba) (w 0x6fc0d187109183 0x41a41fa80c51a4e 0x2172462c5af03c6 0x1bec1fe87c70dc2)) (q (w 0x44ac3d843fd8d4a 0x1d843d68fb11996 0x16bc8348131056e 0x3fc08288f107da) (w 0x16f40ee8079181a 0x271c46a821b10f6 0x260c4df89091366 0x1bec352875f07fa))) (q (q (w 0x237c1a088d887db 0x45fc37089d087fb 0x1d7e2298d1f07fa 0x23544e085550925) (w 0x24743af89b3138e 0x213c13243ed87da 0xfb40dc4493a04e 0xfb647481871922)) (q (w 0x236c392873907f9 0x4354606911087fb 0x26ec493821b00f2 0x77437d86a50e72) (w 0x45fc4e8475f87fa 0x2b2c10b47ad924e 0xf5c7ab8fb119ae 0x3fc08288c10ec2))))) (q (q (q (q (w 0x27244ea8b250b7a 0x8f411f81dd130e 0x45fc4dc80790d6e 0x1d7c3d68725123a) (w 0x61c37d845307fa 0xa1235bc3ed11d2 0x7744e389c10aaa 0x248446a87250e72)) (q (w 0x1adc4e189bf1366 0x6e41f688e9030e 0x19422d89f0850b 0xa1482840658262) (w 0x150c2be8a2c850b 0xfb60808f450936 0xf5c10b8c6114f9 0x3bf43da88411d2a))) (q (q (w 0x1e2c3c887951522 0x238c2aac3ed02be 0x144c09688a9118a 0x27c427d84fd0a0a) (w 0x1b6c49f85bd15ba 0x23e449c893d0e72 0x244c03c81dd125e 0x442235bc8c71262)) (q (w 0x77435b893b1e1a 0x24cc49888ff125a 0x24f449b8935118e 0x61e4748187050a) (w 0x37ea142c73f2271 0x21ac1328af708ea 0x214454887b9108a 0x1a1c178902710b2)))) (q (q (q (w 0x25c44ec89d10436 0x37c439d89bb124e 0x333a23ad171128a 0x11d446d86b78e76) (w 0x11d60c385a1050a 0x124a142c285030d 0x2764178821b00f2 0x285c4dd892713a2)) (q (w 0xa1489c873b0e52 0x270a142c18708ea 0x61c2d082850d6e 0xa1435b899a850b) (w 0x24f2142c1870b42 0x61c2d082850d6e 0x341434e8e72830f 0x3b9c2bc8cef0e16))) (q (q (w 0xe2c53c88f503ae 0x2fc465f828f12f2 0x1c0028e43217a 0x16f44ab8d730696) (w 0x1a6c4b883f313b2 0x26b4488864b11b6 0x35ac7614007830e 0x1e0c38007050b)) (q (w 0x27cc504913710c9 0x57c3c6878b108a 0x25c44f8812f07da 0x144c45e8e852142) (w 0x2b7427d84fd0a0a 0x255c373906113b2 0x23d42fe807903a2 0x272c4dd89270c96)))))) (q (q (q (q (q (w 0x29e422989ad1316 0xfce00386a5030e 0x239223ac6e112b5 0x27c44a189510aaa) (w 0x16f456e850509fa 0x1b8403c81dd08a6 0x445c0c38a791d9a 0xfcc66080072062)) (q (w 0x1e1f988fd030e 0x3c341f9cedb13b1 0x274434d897103ae 0x255a249ca7911ea) (w 0x74456e8555a0c2 0x144424988db00f2 0x26b449389d111ea 0x61a249ca7908a6))) (q (q (w 0x1b6c48e4285850a 0x16ec2db8cac8c97 0x8fc56e8adb1312 0xbc458c851116a2) (w 0x25444aa88e503ba 0x192c03c89411296 0x18343708943050a 0x1bec53c80070926)) (q (w 0x153a003c453030e 0x2fc419b803d0e12 0xa160908d730696 0x341c3c888010fe1) (w 0x23d41f6815f0f2a 0x141428988bd174a 0x1e44f88add09fa 0x255c14288db03ba)))) (q (q (q (w 0x272c49389d90b7a 0x1ce439389ad1316 0x1c50b8453030e 0xfec76d8752850b) (w 0xfb61428007142e 0x4841b28d79066d 0xff61fe88d086cb 0x45142038f5502b9)) (q (w 0x1fb43ca8803039e 0x34cc42c885711da 0xbc4813880d1e12 0x252c4d589b1069a) (w 0x35fc4bd89a9134a 0x24741b283fd00f2 0x285c14283ed0e4a 0x1e6598187000e))) (q (q (w 0x4142142c3d714dd 0x169446d4007800e 0x3cf47c04365800e 0x1fec3ca87b91dfa) (w 0x73c4f88131100a 0x26321f6c07908a6 0x3b9c8738115049a 0xfb459184310a9e)) (q (w 0x433466189cb1316 0x276453c88f51222 0x1c6474a43ed8dce 0x1fec3f68a91080a) (w 0x3d145ba43fd900a 0x10dc404849b21ea 0xbbc1fe8b230866 0x170c2e08dad117a))))) (q (q (q (q (w 0x25c40e783ed0b6a 0x255c37390a113b2 0x433415b836500f2 0x262c00385a11986) (w 0x29e447a89111396 0x270c49389bb030e 0x7c470c43659336 0x16d41fe88bd196a)) (q (w 0x1b9c4ec880d1b1e 0x29244b881cf05e2 0x314c4e888db12ae 0x270c47a845306ca) (w 0x16844cd89bb124e 0xd960c38a79000e 0xd941588d09188d 0x1c4a0c3c007030e))) (q (q (w 0x20247ab83ff0716 0x141c27f865b0cc2 0x22746fd86ad1c7a 0x2a4442a87ed10d6) (w 0xbc4343902710b2 0x270c4b889d113b2 0x272c4cd89bb124e 0x1d0c39f87291316)) (q (w 0x1c2d081870e76 0x29820c3d0d3000f 0x3e7c7df43658df2 0x3d5c18d8a4487db) (w 0x45821fec2e719ae 0x22940b844938eca 0x183643e8b5a8b4b 0x5c40b5808b2045)))) (q (q (q (w 0x192e0f48d65104e 0x204a1acc35902d5 0x1a6e0b88d6d0062 0x1ade4e485111ee9) (w 0x350238cc129184d 0x86c64d8849111e 0x382a392c6550c9e 0x35044b5475f8126)) (q (w 0x7fc6d047ad9272 0x1fc61788bde8f8f 0x2c32409c3531a89 0x744427c5850752) (w 0x1a9e2e586a690bb 0x2a32432c4b90151 0xa3a26acd3909aa 0x70472683870622))) (q (q (w 0x14945e890e3018e 0x77c2f443878406 0x21f61d7830e90f7 0x22a662a8bf91886) (w 0x128425288730a7d 0x14dc6c690ac9183 0x7c42f885951182 0x1aba2cac5950bea)) (q (w 0x7cc86448c1a016 0x421c01b48c58e86 0x41ca01bc74311b6 0x1c443868a630786) (w 0x434c3a185a1000e 0x1072003c7431302 0xd1c1df82311f9a 0x378462b48c79952)))))))))) (q (q (q (q (q (q (q (w 0x231c2d091070e1a 0x1e3a188c5000e 0x2442463c2db1b1d 0x1b8451448e38dc2) (w 0x238c00383fb0bb2 0x211465140079a56 0x10245428c4891d3 0x37842544409869e)) (q (w 0x1d0c7088bf50b42 0x1c1a88205118a 0x1b840a580368953 0x28f2003c4a9000e) (w 0xde48a895706d2 0x562254c59b1685 0x3c9a00ec15d003a 0x1d0e0ee82e70742))) (q (q (w 0x23161d083911d59 0x2ebc44c8f151135 0x19742fe8f4d0d0e 0x24c09a886691ff) (w 0x4d48af48678132 0x5ac6b688671162 0xecc710486782e2 0x443c2cf85489213)) (q (w 0x24661a88b009227 0x2dca48dc3a71485 0x6041e9491d8466 0x247e2bd849a87a7) (w 0x248617182e50a35 0x19c63e288610ce1 0xcda491c50b177d 0xc7c1c583a314b6)))) (q (q (q (w 0x24ae3798e38924b 0x24b62c28c8b0e06 0x3ca2495c6f51255 0x7645d5492f85e2) (w 0x215c4018cea9263 0x127425d8ec69267 0x27cc50a8e9a8977 0x3a743c6878b14fe)) (q (w 0x18c46d949358206 0x24e6370882a926f 0x244400780090026 0x3e1ce83fe8013) (w 0x4e22985110f99 0x20a249dc4b31fbd 0x39941b8493d896e 0x167c5f9493f82d6))) (q (q (w 0x26061b58d46928b 0x1a1c4e68d4b1791 0xd7444049ab9412 0xefc686488191f2) (w 0xc6421048f991f2 0x26e61d488ae9363 0x3a024e4c7f70871 0x88453f8845177a)) (q (w 0x7741788cc693ab 0x290e3a49126942f 0x3942522c5a30aa1 0x3fac3564a4986d2) (w 0x298632e86870de2 0x2a1639785a31bb1 0x101a546c5930be9 0x393a565c2f503b2))))) (q (q (q (q (w 0x168c6354b0183b2 0x11ce2398600964b 0x1522300c63715c1 0x24e44c64b438b46) (w 0x1f6097807c9273 0x15e42c280170a9d 0x18641548bd8802f 0x1a1c7494b5b9dba)) (q (w 0x172c0f68c8096cf 0x156e367855a96eb 0x122a5d2ce6115c1 0xab425f8235005e) (w 0x3bc2245cae10c26 0x153225fc74b0a7a 0x40343e24bbd823e 0x1d621cbc3970756))) (q (q (w 0x3d9469a4bbf81fe 0x2c49c4bd98bfa 0x14ac71d801517bf 0x37842fd85c517e7) (w 0x4492397c72f0bea 0x28ac6034bf58106 0xe8c0e78a2b8e0a 0x130c307854c98a7)) (q (w 0x27e45bf8f248c1f 0x77c5d54b7f94fe 0x29fc4fc8fae9757 0x322e2c38a6e98af) (w 0x324603780671e21 0x99264dc47513b1 0x16042f54b5d96ba 0x32ce03c8d0e9953)))) (q (q (q (w 0x38a606c1cf1819 0x38e0fd80ed09d6 0x3a65fcc57106d 0x13f43e6400f85e2) (w 0x1b445c74cc18b76 0x1f5444783271987 0x19746cb884d1092 0x33ae70385609997)) (q (w 0x16b42cd80e30015 0x16b42cd800a9a0f 0x34362cf903e9a13 0x343e08183a9065d) (w 0x1f240988fbd05ed 0xaec3e187bb0ec2 0x371217bc4070802 0xf440da4d1f83c2))) (q (q (w 0x12b412143d1835e 0xe8c0e984069a57 0x1d1431886ee9a6b 0x223c661832c9a73) (w 0x365c42688490faa 0x174247432d8cba 0x2ef62218bbc9987 0x152a6a2c11b11ed)) (q (w 0x46c5224d4b8b36 0x3ecc1638f88948b 0xcba6b9c0bf159e 0x25626bcc2950526) (w 0x36861588d7f8dc2 0x36ce24e84a50b65 0x340a6e2c6371c01 0x111c6e84d038b7a)))))) (q (q (q (q (q (w 0x298460e8aa09ba3 0x1c0450589cc9543 0x108c210838b07aa 0x1bc432e8aa105b6) (w 0x292c22086009543 0x30761018ff48c03 0x212a6eccf1d18f5 0x1ce452c4df1907a)) (q (w 0x381e002812a9c03 0x8e2705c2f51b1d 0x11cc50f4e19860e 0x221c4468a91108e) (w 0x7bc21044738bfa 0x2bb657685e0943f 0xec2710c38b1a05 0x7945fccbf90606))) (q (q (w 0xba43594e43963a 0xc0c6248c149c9b 0x296e0c48a5a9c9f 0x1d6a728d0d90bd5) (w 0x702730c06f00ce 0x277c5374e65817e 0x2f765ee8e9a9ce7 0x2ae2740c7f308ed)) (q (w 0x1d047274ab98a2e 0x7bc062802a9c9f 0x2dc2674e858602 0x1fe03f9124816f) (w 0x9e2393c7271a49 0x2a02692c27b1c32 0x47c5ff4a818882 0x300e08f8c0297ff)))) (q (q (q (w 0x3b2474c8e910d9 0x2a3a70cc2010632 0xe841ed4a8f8236 0x348c1628f8b14de) (w 0x20243ef86f10e3e 0x3ac63c9815e8e3f 0x2d02763c74b1a19 0x347034b418b36)) (q (w 0x3b262cd90449c0f 0x3a2778c4490a9d 0xec459740e9817e 0x17ca180c3011512) (w 0x213a260c4c10996 0x27e459c484f8de2 0x23a43564b2f908a 0xdb446e48e98d0e))) (q (q (w 0x12dc40449299252 0x1c0438185c31eae 0x224c71e8d230e3a 0x1bc43e587d51412) (w 0x2efe0828bbe9673 0x39aa26ac4d309a9 0xa8c8744e6b8b7a 0x14bc5fa42a38706)) (q (w 0x2a241f08f768707 0x387c2674bf583c6 0x39160eb8e449c3f 0x38ca21cc0210871) (w 0x27cc2ae85570da6 0x2bc2674f0d9522 0x168c74540af8892 0x12542c6444983fa))))) (q (q (q (q (w 0x45419d458d8b22 0x185c5b9842c8b23 0x3a2c11989389d17 0x3c1e5648f069d17) (w 0x3aae0be85c71d55 0x3c4611883c90675 0x318a78ac5ab0e25 0x318e7e68b3b0462)) (q (w 0x3c9e08881231271 0x184a444c8891895 0x166c7034c4ba21e 0x34d2794c54d0a92) (w 0x14b42484d3585de 0x40c72e4f3d887a 0x127425085d69cbb 0x3dd6854875a9eab))) (q (q (w 0x4e48a64f7797b6 0x17a42bd88fa9f03 0x348a47dceb30bca 0x225a7cfc9e9058a) (w 0x7127d4c5930b3e 0x4ec8914faf82f6 0x1a6639a86989f7b 0x438a14fc29f10c9)) (q (w 0x167c89e486583e2 0x3f7e39d8c0e9f9b 0x2422106c63b0419 0xf9463143e187c2) (w 0x24260f58fbc87cb 0x19c2631c741220d 0x194443446718c9e 0x30860f18c2090d3)))) (q (q (q (w 0x432a7dec7411ff1 0x1d2c454420d841a 0x12ee26284ba9153 0xc02262c4511981) (w 0xbbc84f430183f6 0x3fae07f90d69983 0xe1a734c4af1cd1 0xa0c49043878b96)) (q (w 0x248603c8c908507 0x3b02648ca7f2259 0x32bc38f42838506 0x3b0604e848e8e3f) (w 0x5fe1d8817f0711 0xe263a582051b39 0x17ca3d6c64f0f59 0x42fa6cec5d91f6e))) (q (q (w 0x34fa7dbc5970b8e 0x2a941534ff58742 0x5f40bc8bde954b 0x30961438c249ff3) (w 0x6d2805c2930c05 0x2e72811c5a90796 0xea45094b9d8de2 0xe0e05983829427)) (q (w 0x152a81fc0b10365 0x74c6e650458226 0x25046ec894c9b9b 0x344a828c95912b6) (w 0xb143134d138a7a 0x34ac23c5073857e 0x78485b4d2b88f6 0x2a362e38a8ca10f))))))) (q (q (q (q (q (q (w 0x13cc34082870d45 0x371413882a71f72 0x292c29b86dd11c2 0x12f42fc4fb98c7e) (w 0x46c6e9509f8bea 0x1d563aa8d2aa143 0x15da856c5a31b4d 0x363285bc17d0b2e)) (q (w 0x187c52350bd8b26 0x1e544208e6aa17f 0x8643b250c98f16 0x1d947719160a197) (w 0x275a085c10b0eb6 0x3e02868c9590dc2 0x118c2474f8183d2 0xe2c1088aa8a1ab))) (q (q (w 0x2aa632e83370672 0x57a3aec0790eb9 0x32a286bc159229e 0x16ec2db849b15ce) (w 0x14dc54c4ca99e86 0x43662de8f9e9e87 0x36a23c3c8070f0d 0x3abc7b950e38a72)) (q (w 0x2aea757c39107ae 0x1fdc21c4abb8402 0x42a464b80f121ae 0x1a2c11e86229ee7) (w 0x32ee2288cbaa1cf 0x3cea397c5a30e5d 0x196c50486c10d0a 0x1bc42008b110fc6)))) (q (q (q (w 0x4522874c3d70722 0x3ddc77151098622 0x36262bc8d88a223 0x32c45378cdb1141) (w 0xb9c68b8f6c99b7 0x293c8a24d178742 0x451452790d8a247 0x1fac41e8e6aa257)) (q (w 0x8543a1512d8fc6 0xe8c2c2902e842b 0x7841ac474383ae 0x1b3c575502f8276) (w 0x114456e5137906e 0x336e66d913989fa 0x44f62db85431459 0x2e0a490c9211069))) (q (q (w 0x1d9473084550bb6 0x262465e51499e8a 0x2e160588b84a29b 0x2b82566cacd037d) (w 0x17a28a7c6130992 0x144c7af515b89fa 0x178425886fe9ebf 0x8b432644b18b02)) (q (w 0x39328afc6130c32 0x16043e04e4d8cca 0xace1598c1aa2e3 0x3bd212bc05304ad) (w 0x17362e68c1b83ce 0x461e5dc82db1a79 0x1d1c20e887d0841 0x393c144830e90fb))))) (q (q (q (q (w 0x4392144c315077e 0x14dc7154b3b9676 0xefe1df90e49c57 0x3dca594c4b31651) (w 0x393e3028603096a 0x349a013c0271cfd 0x3140f181c50346 0xec41808fba9ee7)) (q (w 0x205c0a387e09f77 0x12a42ea89b6a313 0x6a40d6854aa317 0x171c2e589b68353) (w 0x5160a48144835b 0x173e2e985cf136d 0x17c070c0e109f1 0x71c23482cd05aa))) (q (q (w 0x1f840be81490022 0x2ac0f18b7b0362 0x2cc2e780c50352 0x6940a281c08293) (w 0x2cc0f185cf0292 0x25320a2c0c50156 0x6940e08149a312 0x173e055814888d3)) (q (w 0x3aa070c05501c1 0xb24070805f09ca 0x173c0e382cd05aa 0x6c43f0817d0022) (w 0x2cc0f1846916f6 0x38606281a90156 0x78c16481491ae5 0x166c5c942c98156)))) (q (q (q (w 0x14c605894c859b 0xb2407540df81be 0x462c0a280c501be 0x26dc27384f3035a) (w 0x2cc0f181a9059a 0x205c4a640df81c2 0x37e05580df0fc2 0x241c070cfc11299)) (q (w 0x5260a481be828b 0x37c147817b028a 0x31c05580b1120e 0x78c0d482cd136e) (w 0x78c0a440df8166 0x44c3f080bf033e 0x241c07080ab01be 0x357c1d840df8162))) (q (q (w 0xec2070c1e30346 0x286c7d7414587d6 0x20120a4ca89061a 0x2fbc5e941a38efe) (w 0x6b608789388353 0x2fa2164c59f1de1 0x2a2450f416182c2 0xfae5fc8b1c861b)) (q (w 0x358a234cd6b21c9 0x26044aa45cf810e 0x4d449c45d39c2a 0x174a483c5cf0eff) (w 0x286c43e45d38dc2 0x21f61af874718aa 0xd7c43e8d471205 0xd7e87286e112aa)))))) (q (q (q (w 0x21f609281131271 0x27fc51983a714f9 0x16f43788b0d1b36 0x26063a391269207) (w 0x36e45688039126d 0x25344dbc63d0882 0x1b476a4a1f863e 0x3a642a182610962)) (q (w 0x1ed441e88930aba 0x1f4c3ea89f30ede 0x2d2a5c9c7cb0fa2 0x10c44818af702a6) (w 0x3ec2a5854d0af2 0x16f45c98ed91e5e 0x54e37885fd0436 0x2c84132891b1cf9))) (q (w 0x240e3ca87b90faa 0x209445090bf0ab9 0x1b407f8a769697 0x240c76c891b1e5e) (w 0x54c11e8b4b0faa 0x404c472910712b2 0x86c2de894307f6 0x15392a2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(3,139103321989303),(4,163),(5,119860593524869),(7,96718677764131257546350633),(8,119860593524871),(9,279805582297442755326731616278),(10,119860593524883),(11,7231938902102366756957),(14,1261025489527685125),(19,262470492037476336092465086485),(21,515044718533180521813973803150),(25,66800826099900788803485832),(27,1153027619693330472),(29,1802373),(35,807226369888206533188024401961),(38,1612345298024325127),(43,113260906021007),(50,31133308234798268361678855),(62,14456814951072598404406563834676953092),(63,7674566194725924208775),(87,8707854109071897665669),(91,71334740861516989099909253),(92,108313439240333),(94,1216014784571498502),(103,8302021209458690121872),(111,1026907036435193956),(112,477902286114187410320435323021),(113,62569032400989367489888392),(116,7674638256168252833927),(120,693269394247027544480156811270),(122,6641530511650326749316),(133,32154296157679423409373186054131757113508085415940),(140,1139511323186667673),(142,1031424932129742981),(162,869299744127860893),(164,549703714644382321117173522574),(169,191579574001277106431208032232478984679466019426869270),(176,6789217054780443140229),(191,66195809909387146512580765),(195,1139536063473451095),(209,2695441),(212,115465624213973144219402310),(213,1035950524204638342),(214,84122639843460),(220,1835104),(260,10773348923201055662084),(261,262474118335261281219997130761),(262,76473118411317472434397337),(263,1035923583082487942),(266,309514328670750137589407219717),(267,10920927390935567114248),(273,106115154387079),(279,828761848849604741),(282,810742502202318980),(283,1026915284316102788),(284,1026919682631049348),(288,1324083581899038726),(289,1459221259950268420),(297,1035927981531660455),(298,1035945575462789254),(299,1035927981531652233),(303,10920927384338698674214),(308,1008912431551160473),(311,1080973868241920017),(321,152464114477142015958780081212701322723377),(322,21103644591356310488466182758950354988),(324,76473450290564718604460194),(327,102266259734690),(332,1603336999258267693),(335,1207024624592855044),(337,105016045478050),(339,633901471333153050184327495884),(344,139104932864184),(345,130302598029444),(352,1657386790648406055),(353,1711436585126035507),(356,123708816654469),(358,986391683225854100),(360,596759340149382546285063635079),(361,549711874340239876355876110484),(363,76473007690303589288525981),(379,1961803823414759016182111563419314597774636487886028029956),(384,66498041319243261519470732),(390,77378373754334915199254673),(391,1085473625552068770),(402,1072075721021279122924192833544),(406,309519165776233357734404456468),(416,4685981958111478079561),(428,9187302795410364612756),(431,9187347831403886215220),(432,101715093651496),(434,484583194484865643738354659482244573675556),(435,9445872482559229968537),(447,945882304302671851153596612654),(448,155039394127890),(449,7564070381717485133959),(451,596755108650588329170550530184),(452,8892344075503443386521),(459,556765430383695264656238594625199506169885),(472,869298643609600157),(474,851279847053607069),(476,1139514621251829917),(479,139101174472756),(487,864795044384989340),(488,5111711971772587458231506138464396),(489,76169411036720840517574803),(495,8215069157966257656968425051930630),(496,139101174456467),(497,1148524020670759074),(498,8449478085502700003490),(501,77380144655275689210282141),(502,5132046386646391644936225783185553),(505,2031742),(508,5172564160201938812955371760664718),(510,67128589915620850930703460413957505056),(516,626455997522892336470261244054),(521,232759023736076107084845989908),(532,1540300898059345987),(533,7379269648765816537155),(534,887298196832829572),(535,896305396087570564),(540,1459208065542299657),(541,8296352310013454361379438493581316),(543,9335083938325132976273),(548,1153045213155139729),(550,1026932878649892996),(554,3468379739159299039239),(558,13503521126143398363182),(564,1153058405080047668),(565,1035945575865450695),(566,9187509996730573037737),(567,1035945575865442438),(569,115154243088435036375621705),(570,17047691390),(571,99143871148963304418385990),(581,41875550220003123045443992934264668325),(585,479136350120297425260026517543042636890116),(588,8194407950801318875095517702299680),(589,15053020595190753755202),(591,923326993851793540),(593,932334193106534532),(595,986377388634980484),(596,17114554525),(600,114860939934234693262360653),(605,628946386297930151885222052014),(607,1085491220019945617),(608,1013431975707672717),(609,1679508),(610,3579060206902842753046),(614,76473413554704755757129876),(618,13209409044479287631951),(620,108211847827261846859669536),(622,4685981949314176983088),(625,128452427041132916653998094),(628,1148554260529291457),(632,38552277361872608571644550915801882760),(635,131957436235919),(653,2271892346101135253292025345753104),(654,2271892347914856037619194541916176),(682,136345952182359),(685,1540298698364862486),(692,15237452008780970213426),(694,101709120864280),(695,124826092304153396034289690),(698,9408979024647776108616),(710,1567320846489067548),(711,307041169708493860410606764060),(712,103366241058963),(714,1153060607929073883),(718,139103120875677),(722,6789090951241090170896),(728,29319919473864323226796049),(732,122408425186410819356295234),(742,140202833739933),(743,905324690909896839),(744,140204377366732),(745,1121502420355907656),(753,1117002668414541833),(755,106389051217826614702506001),(768,9298280541413594374345),(772,13134568224770857803817),(773,779215654804922503),(774,250084442072927238925756735520),(775,128106527760532),(786,487301963791058876397327453678848872620036),(805,1080965075907518576),(811,623994324093810174514053849224),(812,1144046262788341934),(822,13429734148748914294828),(823,15053101672080754704428),(824,37480722248663321169739820),(826,1085493417432424617),(831,1135039063399170237),(832,1135037413527748780),(833,105015642824869),(839,3468379716618840866835),(842,9445602263833815302289),(843,58035486826500206351319188),(844,140203907473601),(845,495235562099890609634571075656),(847,1121528813467541688),(848,107599010140683813456879657),(849,1144045712428351662),(851,1013430876330262673),(858,232759023736076107085114449942),(859,1657456611449118793),(876,1945622115810689074),(908,125906430894213),(911,7748194943147316844747545991725117),(912,14093884489946423287870),(914,4612167959117216260137),(915,140204713058509),(917,1148557009174118593),(919,9408960997607634895005),(929,4612122911576070422557),(938,6652877960071084024494451570294788),(939,8191210140627708854419),(940,1769950938648330244),(941,1787965337157812228),(942,240188780772654411993527296020),(943,905324690440110213),(944,1823994134176776196),(945,3318039),(946,1842008532686258180),(947,1661881595122647120),(948,15385147558008749203476),(949,3514653),(950,1445717610041311280),(951,1860053722890649650),(952,51177306242105847302383458256748167174),(955,3350797),(957,3318031),(958,3481873),(959,84122774061188),(960,3252501),(961,1612345298225864751),(963,2150158270771006118223134326931462),(964,1715933587817988144),(967,3449113),(969,3514649),(970,3547417),(972,3318043),(973,3350811),(974,3416349),(975,1855536379099480096),(976,3547421),(977,3219749),(978,3252517),(979,16711598206),(981,3252519),(982,14020390286112150470763),(985,3449129),(986,3481897),(988,3547433),(989,1769972931565568044),(990,14352044320389790793794),(991,1783483730447679532),(992,14499618272979467206722),(993,1819512527466643500),(994,1842030525603495980),(995,9187491980684071280797),(998,29319919505397767626555414),(999,37783433282875301464260644),(1002,3547445),(1008,1026900988382969956),(1014,3547457),(1015,3219805),(1016,279807698323495988993156718633),(1017,3252549),(1018,3318085),(1020,3252551),(1023,1481746407194722384),(1024,3481929),(1025,3514697),(1027,14794766178158820032578),(1028,14942340130748496445506),(1029,14610298737421724516418),(1030,4685981958111276752969),(1031,1878068121400131634),(1032,28412966809682178847457300),(1033,1121528813937238199),(1034,981897982156210240),(1035,12282208403),(1037,29319919527919614859411478),(1039,3449175),(1041,3514711),(1043,1080948033208762480),(1044,262472305979671133941301526556),(1045,100065357119620),(1046,12876304794493026664514),(1047,1035908187637710950),(1049,981897982155882520),(1054,3514721),(1055,1008890439170834528),(1058,3416421),(1059,3449189),(1060,3481957),(1063,38388006895683748143300637),(1065,3449191),(1066,3481959),(1070,37783433305411991298613273),(1071,2271899778577775274351287710793772),(1074,1013423728363749521),(1075,6789122479188066500624),(1076,33854018585804027250196524),(1080,3481969),(1081,1153060609002791112),(1084,55616233018523269959516200),(1085,12986944728737795022865),(1086,10537312390),(1087,51177427936563469212387987540404125700),(1088,106113812078644),(1089,51177427936563469212387987541813526534),(1090,1085493419378811016),(1092,1080969473349263401),(1093,8412544059460069523593),(1098,51177428023221085793878941840464576518),(1099,136354073264332),(1106,88520953921552),(1107,1116993323170717828),(1108,72846082535910472374567072),(1111,4612194980714644938793),(1120,11843318662559812943920),(1121,900821092691943571),(1122,21104029996757999467943174895263260718),(1123,438269161471225461044219682833),(1126,9445872508401713119436),(1131,99516138307731),(1136,8892344063958369771656),(1137,1499299),(1140,38387564223370526038982704),(1148,1139516820946182196),(1149,479138343962291102634094280808997119688736),(1150,16711975012),(1151,38388006967746293205286953),(1152,633900262407274882162256085149),(1154,824258248953725061),(1155,7416419867933875036292),(1156,106115154256008),(1157,810733703222796349),(1158,1153060608935755996),(1159,38387564200851427920691238),(1161,1031448024357388493),(1163,101715093749800),(1164,72846082535909921343643801),(1165,11363757328498919055401),(1166,127558718234757),(1167,1010196854899879905402200621122),(1168,874016801191287242531287539721),(1169,13577312605488041173069),(1170,6789217054778697719869),(1172,9298280511169976664088),(1173,37783470270965980770877486),(1174,63140865380791356107833936900438474781),(1175,314474553079777614144354091049),(1176,11806208974137992618001),(1177,13245217148622694719493),(1178,255041944922882352690147565590),(1179,75264524633086273017675908),(1180,9798992004),(1181,1477231810236194886),(1182,269902968640626434001976442908),(1183,5030535291636561755090362555351188),(1186,1153045213423935648),(1193,106113677393944),(1199,1337631218984419376),(1201,1121513967375269952),(1206,869294795519819792),(1212,103366442524805),(1214,19647258416744840498020384),(1216,1121528811856863401),(1218,864791194482745397),(1220,34155733401252737667211269),(1222,136349240836228),(1237,68625127698899583332016240310006505542),(1239,1157562001754161216),(1240,77380144655278989221560465),(1243,9187564042125124731048),(1244,4612194980714175078429),(1252,1837510434241421316),(1254,14093884498193834369086),(1258,15385071001762416197637),(1262,12618036868861838114889),(1263,12618036870511105556559),(1264,8377105639140408215795171444056137),(1265,2892057),(1266,549700692219197857197966205078),(1267,6936804533563372576901),(1268,1720444885033271358),(1269,9408852908468268966048),(1270,34156213174253781957345348),(1271,67128589915629615827394634609185783828),(1272,28412966809682178847457288),(1273,3383639),(1274,60450460408816211336028227),(1275,31133308234815862963617800),(1276,3416445),(1277,3121505),(1278,37783433354953239219109920),(1279,37783433323428041827393568),(1280,945894393560868001294238335014),(1281,77380587588826831726772405),(1282,15385071001762416369684),(1283,1540282755446104086),(1284,3383679),(1285,3137917),(1286,13490364549),(1287,3121521),(1288,38388006967749042118557776),(1289,11363757328498918924313),(1290,11363568183911840456729),(1291,279803767727882993844539785224),(1292,1013411081497002120),(1293,106115691282594),(1294,869295893421146248),(1295,75264524506977786064044085),(1296,141295700901952),(1297,2892061),(1298,1148557007965921468),(1299,14765432985),(1300,136350247157824),(1301,309519165960660268824102510624),(1302,29319919527919614859722784),(1303,1157562001888608320),(1304,2271904730338006202848682145497134),(1305,38387896273767753061204000),(1306,1724931989905735712),(1307,33249260523596731722121289),(1308,1148519072331514006),(1309,1153058407294894249),(1310,1153022671891005480),(1311,1062975419631304873),(1312,2892097),(1313,1121520015763841193),(1314,123708212748441),(1315,115465033918161135642271766),(1316,1153058409174016169),(1317,15101173961),(1318,1153058407294869673),(1319,3137857),(1320,140204712927420),(1321,38388006967746293205008422),(1322,108099036648620036),(1323,7010469897823791005838),(1324,1153058409979388088),(1325,86321931657268),(1326,869296994543542434),(1327,120960038019220),(1328,38388006967746293205008432),(1329,9445818456959310438560),(1330,139102986403949),(1331,945882303675396962261567692846),(1332,572019282264440880),(1333,8486011239493997764656),(1334,136349710721076),(1335,262470492037476332793191841836),(1336,103366442524819),(1337,9445881489759491457177),(1338,4169450589554852831249),(1339,2150190453584585897409895756611588),(1340,140754468380829),(1341,16979828757),(1342,314470321470415540720478142508),(1343,3416373),(1344,1031445274437066899),(1345,10201579544),(1346,140204444491933),(1347,1724914395571945504),(1348,869296994543485073),(1349,76473007604735746594119816),(1350,140752589643936),(1351,1013396238090027144),(1352,3383655),(1353,2941285),(1354,1720444883154198590),(1355,7010483406423381401742),(1356,1148550411231821977),(1357,38388006967750141026107440),(1358,38387564232372776082063408),(1359,9445746397715199426717),(1360,5192774759006483017719016221106277),(1361,1153060607928737949),(1362,633901471333153050184327495877),(1363,703187724824897537175839735820),(1364,455616643811156761033801769052),(1365,37783433282875301464145940),(1366,279804976653788186213557207060),(1367,14020097521897922011165),(1368,112713432014996),(1369,1445688469291941908),(1370,905307647808536721),(1371,435603969843311442845647254387574379651132),(1372,106389641527148872808505361),(1373,7416460413524660895889),(1374,136901613223960),(1375,136901614051380),(1376,1855518784765788192),(1377,38388006873149807692054560),(1378,18135842865286575351300104),(1379,7416419867934143488133),(1380,2629929),(1381,11806425149670160539665),(1382,5152286703870634715870868393869454),(1383,628941247698974383220416757902),(1384,127558718398628),(1385,1445724208050700348),(1386,1153027620096893081),(1387,3449161),(1388,29319919473868721810046984),(1389,29319845686892427106058248),(1390,29319919473868721944264712),(1391,7121289990348714803263),(1392,9298240004618901356740),(1393,9445602261634590720145),(1394,1139514621721690274),(1395,123314603042287727034376258),(1396,8702163913194689032935436039241760),(1397,1878069772278267964),(1398,37783433305411993916276796),(1399,11990861078954968186946),(1400,1603349094557589540),(1401,12618144956902162448454),(1402,1139538264443166921),(1403,13134545706772720951337),(1404,1724931989905834064),(1405,846777897163399315),(1406,1711437685778513980),(1407,37782916796576829731733536),(1408,10330469437794794242065),(1409,29319919527907518889558048),(1410,1080989267109322861),(1411,4612235510912603635741),(1412,19647332235247982129446932),(1413,37783101264009320020279328),(1414,37783433305411993916112928),(1415,1544788004811014176),(1416,37783433354935644885319712),(1417,37783433354935644281241632),(1418,14020088513050473668653),(1419,2695465),(1420,279803768023161519357078847496),(1421,1950076232515354632),(1422,9445602261634255175837),(1423,12987016787982039646225),(1424,10330613552982870114321),(1425,99135717629532080812924953),(1426,15100977309),(1427,8892402627796626964589),(1428,1711436586065436741),(1429,99136086609449551411879953),(1430,99136086609449551411879961),(1431,15385147566807593812028),(1432,1711498158918287452),(1433,1031425481885720733),(1434,34155733486834876428845064),(1435,12101573072442572193860),(1436,51344007512730298545539453113579569196),(1437,869298643609600052),(1438,34156213174251582665654304),(1439,34156139337732942207516704),(1440,14899962013),(1441,15101100189),(1442,2531609),(1443,32644723813294625893433412),(1444,89464680070542517336350758),(1446,101167217877140),(1447,2695449),(1448,279803768023161519357078741012),(1449,900799097895395409),(1450,1265564827779727392),(1451,864776896871931929),(1452,314465182133603519358027694100),(1453,69219120623130597913763988),(1454,14508622630536774728990728),(1455,12986944728738600034329),(1456,7121298999747529801873),(1457,2629913),(1458,19647258394216945212899348),(1459,108203546837467422681391177),(1460,1720444884026638387),(1461,250085952787434856848778534932),(1462,3122248619648405961909656206986831367122337798),(1463,10330505473189352775685),(1464,1212509),(1465,127558718095493),(1466,1013423726082072711),(1467,10330415389651463372805),(1468,18135842811238431282331656),(1469,990895282853224595),(1470,62870636653085369849487502),(1471,126035128835757662777286697),(1472,15790975927630359339028),(1473,24181209932196912868540424),(1474,72845455256526777952116878),(1475,125908846542981),(1476,89464237222577360865640473),(1477,86321730322579),(1478,106397573627091220791820296),(1479,14020088513050473963580),(1480,76473745654672370307825840),(1482,1153058409375146137),(1483,828746454143213704),(1484,828748653367836820),(1485,999887088206897294),(1486,14020097521898996146268),(1487,14020088513050473570349),(1488,12986944728738600427593),(1489,279805582297442758076450619465),(1490,9298240004618901397700),(1491,7416419872882147139732),(1492,9187383865151929393300),(1493,11806353092076122742801),(1494,76169411045734638519812244),(1495,38388006967749042118574128),(1496,38387896287284599256899625),(1497,1032535088169139764695795048484),(1498,13577871053488552017967),(1499,1661854653530554376),(1500,11806479192864883712025),(1501,14130701413051953504329),(1502,13490135173),(1503,14499438108649850052614),(1504,1337586683192967176),(1505,22064667280066536146149396),(1506,10920801280799883444249),(1507,1612349146651058246),(1508,15237506057473788264470),(1509,633883637795502616463772221585),(1510,16980385988),(1511,12101573059248230899720),(1512,8892267488468502978696),(1513,14093884496544566927454),(1514,1607853794636169276),(1515,1121523865665151129),(1516,108210667235642776568061984),(1517,10330361346456203501573),(1518,886468435086330460110831534102),(1519,981897982155833478),(1520,34156213124710336557350944),(1521,34156213174254881468710950),(1522,1000352270494138392211066626080),(1523,38388006967746293204910118),(1525,34156213174254881670037540),(1526,75263934175139180162859165),(1528,101167217803417),(1529,1013429776953229513),(1530,58337201673477412225163406),(1531,1607802660835196936),(1533,9445818456959444705440),(1534,828750302635278469),(1535,10268778629),(1536,101165808427141),(1537,120956547833989),(1538,103366442524825),(1539,11806425149670160670752),(1540,1010270297401675909507230244912),(1542,2398315440155648008200),(1543,140754468741308),(1544,104466222637213),(1545,8117414171977224265876),(1546,1153060609002873020),(1547,13154820249),(1548,12101951365465422241817),(1549,123709957996701),(1550,9445818456959310045329),(1551,13208364209365737611302),(1552,67102135271651103778979985),(1553,74961075566961964667256977),(1554,1135012671898640540),(1555,1031425481885515909),(1556,38387453479834795660148768),(1557,314470925933311835585707646984),(1558,1612349146651205670),(1559,1022594089789506730268404990039),(1560,13577375657532561612848),(1561,8191183131675536392342),(1562,1153027619761283225),(1563,72846082459336082153635976),(1564,66497856797758229383905413),(1565,13208332683068834390054),(1566,8781650092015966797969),(1567,905324692319305875),(1568,8855337954475728314409),(1569,77379554359465331444252834),(1570,115457101809203891151839319),(1571,16980385940),(1572,1139516821281816738),(1573,1062977070777974990),(1574,1121496923267866772),(1575,1720444885033402430),(1576,1135007172125007933),(1577,309519165960660268822827343897),(1579,15385147558008749203492),(1580,3023129),(1581,307042076661112988414421516332),(1582,38388006895683750760792096),(1583,2031831),(1584,12987079838376621506589),(1585,139104395731101),(1586,8191210140627239051399),(1587,1026918033095172228),(1588,10268893316),(1589,14765432989),(1590,16980025501),(1591,15089733919008555704326),(1592,7674777890300112208007),(1593,16980222153),(1594,2031702),(1595,14942159953224739758086),(1596,1909596069181636702),(1597,13208440776058035019846),(1598,1720444884831576111),(1599,7121289989799294664864),(1600,8191286701821307068551),(1601,13134644792563942072388),(1602,14020097521898996146236),(1603,1802261),(1604,1711436584052031547),(1605,20771337599841348607198328976205774877),(1606,1720444882952527919),(1607,1261089811427696648),(1608,1032472520945181810018459394054),(1609,277330607695589446404865884176),(1610,37480832969660160073408558),(1611,2804229396311583113222),(1612,106115154485405),(1613,2080894),(1614,1139516820879220884),(1615,1459210814321369092),(1616,1639378441399312433),(1617,1603340847884836932),(1618,65803925514002631188525785215066701853),(1619,1153060608667033781),(1620,8276094665860639745236720230613024),(1621,77380661164111953510400169),(1622,1382790498151249048521751127997607798269591556),(1623,210015244607582),(1624,519972560299795235629690440237428496515116),(1625,240188780329932554224498057238),(1626,12101424440460527869977),(1627,1000352270494106844473351045152),(1628,11806488233050628382752),(1629,12101501009351378804744),(1630,19949194611138482535448580),(1631,13023964316573926596644),(1632,2398261396959851085841),(1633,8560226109435851899015),(1634,10920927381589449711621),(1635,14508622630536774728974344),(1636,115465402853036562720612384),(1637,37783101291044111051563044),(1638,1720444884026376251),(1639,1153060608130384072),(1640,8892262985418631422092),(1641,1148557009375428796),(1642,1044945627757215825),(1643,14905446628855839596585),(1644,9445602263833748349104),(1645,778601280548190779253291435926694441270371757453742440456),(1646,38387896201692564689485856),(1647,16644497494),(1648,17114792022),(1649,314473645684265489936201023517),(1650,1333157301674344456),(1651,1445730799080120340),(1652,1589840494832894014),(1653,64987400661665223802011784),(1654,140754468438109),(1655,139104865722574),(1656,309519165702432888233877053493),(1657,4612235513113841639501),(1658,9445818439365111021713),(1659,1117025213370474697),(1660,125357748551812),(1661,125357748822163),(1662,623994625845600194305648066696),(1663,86),(1664,2398355975300804935697),(1665,38388006895682650913603616),(1666,29319919527907518755242016),(1667,547227834528895546174341185669),(1668,121509860581509),(1669,12987070831177568362525),(1670,1153054010859167904),(1671,11363757328497979400217),(1672,29319919473846178935898120),(1673,72846082454832482526281868),(1674,13614134027244725207072),(1675,37783433323410446352719904),(1676,8560226109437932347527),(1677,8892375589155761168519),(1678,13154820243),(1679,999920074092650643),(1680,115154353777909426801123369),(1681,1720444885033402462),(1682,4706083587042561680726951893991556),(1683,8892267488468502978700),(1684,828761848916754589),(1685,99143871148959455724503044),(1686,1753174),(1687,16711860310),(1688,6493974569610130817159),(1689,139100570427549),(1690,11806479192864413949969),(1691,12618144956902162350131),(1692,1121528813736173752),(1693,38387453493361538668937248),(1694,7674638256168252850309),(1695,11806208974138261053457),(1696,14020088513050138124341),(1697,37783433354953239218593817),(1698,1143998427991883804),(1699,1121528811856863416),(1700,12986944728737324933137),(1701,14698127508),(1702,905324690909896837),(1703,1116978473857425461),(1704,828750302635278483),(1705,7416419879479216906373),(1706,1139543212715417820),(1707,1153060609002873052),(1708,255044968012293734397047472136),(1709,38388006895683748747452445),(1710,6789217058628868120709),(1712,4169450602750603173905),(1714,101165338599559),(1715,14093884491596093440062),(1716,34156213124709237045723168),(1718,828750302635262087),(1719,309514329740872988338164072470),(1720,9408924951217289167001),(1722,15237474527328594370598),(1723,55616491367525793297211525),(1724,1387137825576951828),(1725,10921269684298993442854),(1726,12618036868861838041110),(1727,16913473660),(1728,140204712665245),(1729,465523892125557326400555437718122614956036),(1730,1724940787072729168),(1731,38387896287284599861264464),(1732,761925),(1733,77380661294719091550208157),(1734,15369732297),(1735,314470925933311835585707712529),(1736,1035925232349929606),(1737,1855527031841275912),(1738,77380144848956865694474416),(1739,1603340847884836900),(1740,29319919527921814218211350),(1742,8302034753246813429788),(1743,4612194980714980483113),(1744,136904298659964),(1745,9187491980684071280793),(1746,9445818456959444811977),(1747,120959769223301),(1748,1013431976714698897),(1749,1148550411231920273),(1750,9335137992517187502225),(1751,8301967182757513920662),(1752,9445746389467654258838),(1753,1135030266232430748),(1754,869295893421146260),(1755,869295893421129864),(1756,15369576596),(1757,139104060145821),(1758,9408979014204631015586),(1759,1950091627557437460),(1760,139104932602013),(1761,2924853),(1762,1121522215256924358),(1763,9187491964736656031892),(1764,16711139395),(1765,8560050433308336906277),(1766,11806208975237504278545),(1767,1153045214564450461),(1768,125909182554260),(1769,15100780692),(1770,1080994217999245484),(1771,1139543212447015076),(1772,38388006967746293205090369),(1773,140754468831457),(1774,1153054010859290831),(1775,10330505479785952755729),(1776,1153045214430617760),(1777,12987016787982039588881),(1778,16979828889),(1779,8560329692229227577479),(1780,125908846977172),(1781,138554573168781),(1782,1013430876330598560),(1783,1712333),(1784,2924897),(1785,1153045213625295008),(1786,1032259),(1787,14765236377),(1788,2695489),(1789,13577312605486631624745),(1790,1153058409375342745),(1791,72845344589573134576918664),(1792,1139547611097276600),(1793,9150634525732254580777),(1794,11806353092076257116189),(1795,810733705035423879),(1796,64987400661665223802036359),(1797,314470925933311835586848563217),(1798,8892375602350102446216),(1799,125907571515539),(1800,7416419880578728534151),(1801,67),(1802,16711745608),(1803,2039875),(1804,72845455346594921403482248),(1805,1148557009375502556),(1806,1013411083510292628),(1807,584376917663376681140430995624),(1808,57126431012789236640964640),(1809,1031424932129874068),(1810,96718677692073663508422681),(1811,936859236700397701),(1812,309519165702432890982991708228),(1813,5192893615155299808378178881724585),(1814,15053034108739421585474),(1815,15385039450176544210949),(1816,1139547611097506012),(1817,108209708004949294739423255),(1818,1153058407294886057),(1819,38388006954232195318513696),(1820,309519165997544756919495245870),(1821,1013429776953188487),(1822,1720444884026613847),(1823,62266801009150399167463567),(1824,13154590867),(1825,9445818439364708155549),(1826,4612235510914549817373),(1827,100617462030469),(1828,828762948495523990),(1829,828762948495548566),(1830,13577366650331427348521),(1831,3969913778372893708621487526767959160459042834),(1832,29319845686869884097708052),(1833,14093884496544365551703),(1834,14093884498193632993367),(1835,1121528811856863413),(1836,29319919442341872734969864),(1837,69218419633349396719222920),(1838,10330415388002196004872),(1839,103366625956788304536084501),(1840,14647043593583743614985),(1841,131957302001805),(1842,8191075029339883053191),(1843,77380144799411770892746909),(1844,307041169708493862060008423452),(1845,124834577955048838641868832),(1846,1585381974309847072),(1847,7121204408760111628421),(1848,9335137996365679403184),(1849,3813571725788089097428966604677465285943738412),(1850,13245334269153927553118),(1851,136901345706137),(1852,1117003217700716560),(1853,9150490364358582894632),(1855,262470492037476336092465086468),(1856,119997989111268247358480454),(1857,10920936384940078211079),(1858,62871669760841434258440337),(1859,136902083592256),(1860,16711680064),(1861,8560320674032574939270),(1862,1153058409375244441),(1863,12618036865012607426579),(1864,309519165702428384634585186336),(1865,13208364209366475923529),(1866,13208364209366677250121),(1867,1324083581899038729),(1868,1540282755445891091),(1869,12618036865013211799574),(1870,10330469431197724491796),(1871,8301904129062719357064),(1872,9445872508401713160352),(1873,38388006967746293205270608),(1874,940942028867029695485570416676),(1875,106115490029721),(1876,314473646385412920766806753312),(1877,8302021207809422663822),(1878,2576128491667288936085707345477676),(1879,4686036004053637881904),(1880,1932061834005872648),(1881,1585320401457225760),(1882,16711598182),(1883,2039910),(1884,3969679664935280474793129573946818688950059052),(1885,1116979029519540358),(1886,8276094660117651752209828521984032),(1887,13208332681418627137543),(1888,8560226109437932544153),(1889,16711352344),(1890,9187383869000824160409),(1891,1085491219013312672),(1892,986376289861664908),(1893,8892402627796626940069),(1894,2039934),(1895,32038674249289998237229062),(1896,15680241429890661425200),(1897,16711139430),(1898,262474421489161483201370275844),(1899,9445872500151751557277),(1900,11363649242107862130708),(1901,2089208),(1902,8744747577974843482260),(1903,7416460411875863240837),(1904,1031427681043259561),(1905,119687567288493311217205314),(1906,1067476821644779680),(1907,120959433875589),(1908,10920927384338698674184),(1909,828750302635253896),(1910,279808000370424893023302664236),(1911,12101528030949210136644),(1912,120960037585029),(1913,15385134050510213890067),(1914,1013431975908999325),(1915,100617461989529),(1916,115457101795693092269465647),(1917,15089914069593136472110),(1918,124826276812127629019258942),(1919,97020982960991158001016894),(1920,2150190453584401461496005454520324),(1921,119688342114800850189107244),(1922,11806353092076257017881),(1923,11843138484485361008665),(1924,4685981949314176983048),(1925,33249260523574189116170278),(1926,124832438024648248009474088),(1927,15237474523479968129046),(1928,1139536611954237588),(1929,21104030009139818081447655068085469228),(1930,139104060285116),(1931,38388006954235494054682697),(1932,12987079838376689066064),(1933,106390158108042179981795401),(1934,108505778346419773397311553),(1935,869295893689606294),(1936,10367565622014466637846),(1937,19647258394216945212882952),(1938,11363649245956354228265),(1939,99516339626118),(1940,986396082614501511),(1941,9445602261634725052576),(1942,129757741613093),(1943,1387177408666705956),(1944,14093884496543895789647),(1945,12618144960200965808201),(1946,277331515939669825596911108140),(1947,2150098845719447346883892655210500),(1948,152458630924802334858062705820768063848457),(1949,1720444884026400827),(1950,1085495067304075400),(1951,12101424440460393652249),(1952,8302034753246343700625),(1953,1148550411231764633),(1954,15089828501747556081668),(1955,1711436585125765173),(1956,517249969098023311461261407400700556984364),(1957,170159960956085300133604519592278347857964),(1958,14093884498193834369118),(1959,1657386792661942317),(1960,12987070831177568067609),(1961,119989097659022580941733892),(1962,1144037465621446861),(1963,14905541226988472623148),(1964,125908846616709),(1965,1612356293946564646),(1966,15237582624166085640230),(1967,12101501001654193168401),(1968,7416419872882147172505),(1969,14020088496555651866684),(1970,1612345298024652847),(1971,12987016787982040137801),(1972,999908529421893767),(1973,1139547060267901129),(1974,14020088513049668362285),(1975,89471357796387604540751878),(1976,10920981420936351916049),(1977,596754201993243226928542097553),(1978,8052809885368284702762095066890244),(1979,8052809885368284702762095335383058),(1980,27039040427022260400586103174857123343236390338564),(1981,93091014645392451370721300),(1982,307041168638452088749129302044),(1983,11363649248705133256724),(1984,828746454008995975),(1985,11363487112520941248532),(1986,10920963408737201324040),(1987,120959433875609),(1988,7305658333200229924999),(1989,1720444882952626235),(1990,9335137992515777699993),(1991,1139514621787897884),(1992,7121267459154894831764),(1993,77379554481075717402075318),(1994,11363433064927097757716),(1995,869283249036984348),(1996,732917934022602877949127720968),(1997,855785096552431751),(1998,119860593524918),(1999,1720444885033271343),(2000,1035947774888738918),(2001,16644497534),(2002,13577312605486631723077),(2003,136351724003460),(2004,136354543149262),(2005,59243416400319521383055493),(2006,14020088505352482988085),(2007,8191210155471317213326),(2008,14905446628856040955950),(2009,42207532655818064223487422742362464392),(2010,1603338098971279396),(2011,1153045214363517085),(2012,348491351827690944771328031123709822967977),(2013,4462608014786254092587878518456456),(2014,626470506366834265832541364386),(2015,76472675441733133644497041),(2016,105015642783906),(2017,7305698876042572267655),(2018,1896106160080855138),(2019,9445854494551147290807),(2020,77380144857960215047700649),(2021,11806425149670295044143),(2022,1153045214564819145),(2023,13577312601638340788271),(2024,626464157218722869561577939092),(2025,106115087212640),(2026,855785096552456327),(2027,4888516330822665503396764843049092),(2028,124826276857168573095288894),(2029,115464222261428487545389103),(2030,13577375657532561162287),(2031,139104932864188),(2032,16979828883),(2033,136901614182424),(2034,19647332235236435579535368),(2035,1148557009912299708),(2036,12655038453846748413990),(2037,3209972179399069605907),(2038,136349710737557),(2039,136349710737540),(2040,1117016417478754461),(2041,1117016417277452433),(2042,11806479192864682352657),(2043,136354543165644),(2044,927853683961716870),(2045,74961075454363176883257360),(2046,10330505479785952739345),(2047,1139543212245655772),(2048,58337681405931764137042065),(2049,9187564039927510933664),(2050,1013411082570768519),(2051,1121528813467402409),(2052,2150175607069896720337864199553028),(2053,13134568224772871036973),(2054,115465993148859566883962927),(2055,1139547611097530552),(2056,13577312605488510509093),(2058,34155954870289456265691158),(2059,1391671665398423588),(2060,136899399237656),(2061,1013431426018943123),(2062,614085362469514625425823998102),(2063,24181209932196912868524040),(2064,1148554259522642124),(2065,76472859940697968619978892),(2066,70126184003803232857030790),(2067,108203546837467422882717769),(2068,2150158273491163044391430960373764),(2069,1116979029653635204),(2070,2576128482599459764183561348112390),(2071,1121496923066540180),(2072,16711483432),(2073,1878091761571389541),(2074,1035927981732978822),(2075,314470925933311839435676106760),(2076,12987016787981905371153),(2077,9150670551779823460556),(2078,34154847921514998585786385),(2079,66497856833787026402918545),(2080,1121528813467279513),(2081,15348154995619142377510),(2082,14765236371),(2083,1153058407294771353),(2084,89162190343223924555874370),(2085,13577312605487772336145),(2086,7637857366808617689224),(2087,837766848812695697),(2088,628949710696188990089914540102),(2089,172881056005580874663032708443925809012742),(2090,6815127335798129937043955002908697),(2091,2031847),(2092,2031718),(2093,314470018906806646047871598609),(2094,77380403053827703516528797),(2095,702645111263600673),(2096,1116993319412162647),(2097,4169459609949992132625),(2098,314470925933311835586848497672),(2099,2576145826151573220054400730718214),(2100,9445872497402972487837),(2101,1932095923027591238),(2102,16711991398),(2103,1121524412534521928),(2104,1148557007965921437),(2105,1612345296145604655),(2106,10330613552982870097937),(2107,77380144848956864083656849),(2108,75263934125583086956118080),(2109,51177427936563469212387985891740778502),(2110,136902151184436),(2111,1391626030229389320),(2112,837764099563708551),(2113,1117003218775326857),(2114,1044961021121699973),(2115,8191340761509577040022),(2116,1607818055877165076),(2117,1040442027123286151),(2118,9150409305613543809165),(2119,77078356138423477672886429),(2120,77380144848956864553672879),(2121,8264843959344669401113),(2122,63473212966837899587181743815665393708),(2123,16712073328),(2124,1153045214430617801),(2125,828762947488784520),(2126,1121496923267866760),(2127,1153045214564819104),(2128,15100780697),(2129,1153060608197370013),(2130,1044961020785795205),(2131,1121496371297132655),(2132,10330568516987066195975),(2133,2150158270771006118239079124811820),(2134,123708548292741),(2135,180758892994059742028555821076),(2136,9150274191577006022788),(2137,1000352270494106844472545738784),(2138,136349240819719),(2139,123709958086813),(2140,11363433067675876753413),(2141,9335137974922383736985),(2142,125909182669001),(2144,77379554490089513927573649),(2145,828750302635262084),(2146,136902620463176),(2147,15089945617330784911409),(2148,10367642179909597126688),(2149,123615100264526885496700934),(2150,9445872497403442348194),(2151,1116971875176751113),(2152,2064508),(2153,231),(2154,8560226112736668483719),(2155,1012719580152844817852717539348),(2156,14093884498192760496175),(2157,29319919473846178935914516),(2158,140754468700269),(2159,8117414157133615865989),(2160,8191286718314249896081),(2161,1013431976714641553),(2162,1474612),(2163,13208377720165357707305),(2164,5192893615759135137032029528875040),(2165,15033884768),(2166,4549872033103966266778950729439387015143039042),(2167,1000352270494138392211066683424),(2168,99139185689483229163495449),(2169,67132261031769992436841700808414363654),(2170,14905446628856040898589),(2171,14905446626656480772125),(2172,1026935627428962436),(2173,881497936505247464562423439365),(2174,1387141674538803220),(2175,12282167320),(2176,8560302670631463428232),(2177,96725429056282854917668884),(2178,1117016417612931269),(2179,140754468479133),(2180,1085469776657268881),(2181,1153060604506030237),(2182,1013415480079679516),(2183,125908712800453),(2184,3122248623636678210952499758036985970612707346),(2185,1747451636101980164),(2186,106690655276233193636855816),(2187,16711942240),(2188,1540282755714834454),(2189,2150098845719558013830939430526982),(2190,1000352270494106844473351020576),(2191,1540300897656692758),(2192,17614238568165740544017971682778382365),(2193,14130777953351474946080),(2194,7674566190327542120583),(2195,1153058407294967977),(2196,139104395993248),(2197,314474552489409746190603722784),(2198,11843381705806361255968),(2199,16980336836),(2200,9150584980637319004314),(2201,819740897645371413),(2202,1603389776487833701),(2203,1589839394113216572),(2204,29319919505397218072068104),(2205,9445746397716005118153),(2206,3579082731498989207584),(2207,72845455396146612939227281),(2208,12987016787980898795549),(2209,12986944719391476154397),(2210,11806488200064071442464),(2211,108211847827263496127111200),(2212,4561042777616958811132911104646839579655159812),(2213,77378373754333265394868369),(2214,153823748218492402459968619448435975823366),(2215,9298240004618901496004),(2216,10330415394599735599109),(2217,13208377720165559361615),(2218,11806208965891655467037),(2219,68916298890444174362026125),(2220,140212620182001502745039476981978791936025),(2221,12986944728737727979552),(2222,42207877481547381159018757182532493448),(2223,614090803742624650713156321413),(2224,8276094662233603991441753449431069),(2225,1010191112170163810792387452994),(2226,14093884491596093415511),(2227,1031438677367398553),(2228,8449545644995675234440),(2229,107598382906348208862437427),(2230,8215069155850157857294708054753286),(2231,125907571646628),(2232,973058653721318497156032217154),(2233,1044949476249731207),(2234,1085487370991116421),(2235,12618036868861837647879),(2236,15237506057473787895815),(2237,139104396026081),(2238,5984004101564573910334227410468870),(2239,2292152471877090238220027570757657),(2240,141304224686144),(2241,594280739471172763566899650624),(2242,17114644582),(2243,53173338968778835835357546122576109593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711946,get4 s2711946 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711946 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac4b6865b20ed 0x1e544228b211b2e 0x54c5038825103a 0x41da0a9c21b0b7a) (w 0x196c0ed88ab12da 0x17f44a18d971c9e 0x1cc6bc8c929207 0x1a4c130825f029e)) (q (w 0x28245798e530c3e 0x1f54481884313e6 0x86c1fd87950f72 0x1b5c368812f12a2) (w 0x1ed46bd425f8636 0x1e44342861f0d86 0x365c4818e530cb6 0x209442688a115e6))) (q (q (w 0x86c36886d704be 0x325c717425f825e 0x150c25a878d1cfe 0x1b646cb8af71206) (w 0x17f410d8943109a 0x179c24d44b592a2 0x150c2bc829505f2 0x152c3b287c904ca)) (q (w 0x2efc0a7876f107a 0x212c07d8105029a 0x240c7928ed91086 0x12d43ca87b90faa) (w 0x17f410d894307f6 0xbe6097813112a2 0x1f4c42487931205 0x28247cf44b58fa2)))) (q (q (q (w 0x134442186f105f2 0x441c7ce8af712b2 0x130c472859b0862 0x3ec081854b0a9a) (w 0x4bc12f84b51db2 0x287c10d85bd02a6 0x18f43a386db12b6 0x425c4c08d4706a6)) (q (w 0xd4c48a8eb706be 0x258c84b89811a8e 0x1b7c84b8d4707f6 0x284c5a28e5c82a7) (w 0x54e0a98e1484bf 0x233c31e88131191 0x425c2e9815305f3 0xd7e3a38fc682a7))) (q (q (w 0x13b42d08dc5054d 0x15c46f98f9d09e6 0x252c29b90030bf6 0x54c1af863d0e8e) (w 0x17920a9ce15212e 0x253c2de8d971be2 0xfec10d894b12c6 0x296450f86e10dbe)) (q (w 0x1b8436e86db12b6 0x15e42d089150e8e 0x103c38787110cb6 0x1b843a381cb14b2) (w 0x385418f89b6854f 0x196c80b8d0e86bf 0x86c0ff8d9511ca 0x130e53e8868896b))))) (q (q (q (q (w 0x16f442781e511c9 0x253c4b184b51296 0x105c0e583fb129a 0x1b7c36e86db12b6) (w 0x18f43a38a5906a6 0x29641a98959122a 0x1d1c0a982a706be 0x1d1c70a91271c2a)) (q (w 0x43920a9c5d305f2 0x425c0a98e151cae 0xa9e2e390b682a7 0x274217cc1ff1b9d) (w 0x167c52f435382a6 0x105e231848686bf 0x6fa25ace4721c9 0x4392279c1c309ea))) (q (q (w 0xc747794347868e 0x174029848889eb 0x1b0e09b89388bcf 0xd1236cc4c90d01) (w 0x304a3b7c05300a2 0x326487247c9824a 0x240e5e88c489027 0x30612680c105b1)) (q (w 0xcba126c7d907b5 0xec460949158536 0xc0e0f28303061e 0x3c4a4b1ceb30b1d) (w 0x1eec12649818b02 0x23064608406849b 0x1f5440f8d37064d 0x26de72a88a11136)))) (q (q (q (w 0x287e8a28fb12239 0x1dc619480ff0ee1 0x350252fccbf0bc9 0x2c3c2ae4b458da2) (w 0x437c5bd8938961f 0x3fc7a991489697 0x374c4724b93820a 0x2fa61948a1301f6)) (q (w 0x257e179895f1ee1 0x24e25f7cbb114dd 0x3dda5fccda7208a 0x16dc4fe4c0b9d32) (w 0xe843e249fd8de6 0x2d165a283288743 0x3ec56b8c190aa1 0x2b2c81e85150fce))) (q (q (w 0x86c53f8bb29827 0x2ecc2bc8b7e9767 0x27fc2bd8cda9833 0x16f43788d032256) (w 0x126c5c990d698ab 0x3acc2bd84fd1016 0x2ddc80485e50bd2 0x1ff441b90a9171a)) (q (w 0x3fac03c8c190f1a 0x1d946544b938436 0x2d2410582649927 0x1f943d88c07080a) (w 0x42ba105c2f10436 0x22c49c4c998736 0xd640b88d6d026e 0x3e6a1acc11b03ea)))))) (q (q (q (q (q (w 0x7544274cbf87ce 0x9461288cbe99b7 0x3a92629c58518a5 0x34de32e884513f2) (w 0x35042bc865b156d 0x1f543f2889315fa 0xe74378853714fe 0x357e72288e4956f)) (q (w 0x16e26b1c0751a21 0x27a247dc8fb171a 0x4462527ce25149e 0x34247784b8d8b6e) (w 0x1dfc0b5400b8016 0x16c617a85b08eff 0x34262bd86f315d9 0x3ae26b5cb9f1e91))) (q (q (w 0x7a403f42998532 0x235e46b90e480ff 0x7a46b28d5d0efd 0x48609090e48eff) (w 0x2052578caf11a81 0x2ee2295c52b0a3e 0xa9405d481585e2 0x2f7a05dc0eb01ca)) (q (w 0x406c2cb82a58022 0x5415245978b4e 0x6bc055853e802b 0x257a152c0051ff2) (w 0x3f14446495f8a2a 0x9be13788ba97bf 0x3662093c12721c9 0x17926b9c5b70afa)))) (q (q (q (w 0x16ac00a4ce999d2 0x3dc21645ab8b32 0x15de2a4803b0aee 0x182630484ad0d65) (w 0xfaa6bdc15312c1 0x2bc21f5c1e50e8e 0x1f443ea88491126 0x40e2578c39d064e)) (q (w 0x444a4f1d07513c6 0x41fc5094d998f7a 0xd8c8724d9b8206 0x1c0c2bc8d8c9b9f) (w 0x1bc45e9889913f2 0x253c4aa898512b6 0x1b7423686e121ca 0xe8c6424dd39486))) (q (q (w 0x11d43708941129a 0x237c56588be9be3 0x10c4248809d0136 0xe8c32e85ed1946) (w 0x256c4ba89bd1c6a 0x290c32186dd138e 0x37cc7a68eb69be7 0x22343f68a09108e)) (q (w 0x290c6f88893110e 0x16d46bf8e151ba6 0x32126e9d0970db6 0x37ce7a68df19416) (w 0x374c717c6e111c9 0x1b84300894c9ba7 0x425c44c89f9190a 0x2f4c8364e359afe))))) (q (q (q (q (w 0x425c2da86dd1c6a 0x1b6c23a8d7f0de2 0x113c8284e359c2a 0x1b8475b85ed091e) (w 0x190c526846d0112 0x24e41fd86db1c2a 0x374c1c589e715f6 0x38d41ce90e506c6)) (q (w 0x2582236d0971afe 0x3a222f6c94717da 0x2423685ed1486 0x2c94872446d9ba6) (w 0xac41ab89468bdb 0x31cc466435788da 0x2c962d089e79b1a 0xd5e236873b06ae))) (q (q (w 0x9c47e485cb0d45 0x381c1e781ab11c2 0x152c3888a63034e 0x410436e86df0b42) (w 0xf3e3a28a4d0d3e 0x3652236c6f11625 0x1a0616582870d02 0x1b2455282711c19)) (q (w 0x1a0435142718a6e 0x292c044888504e2 0x1b7c7dc81ab09da 0x1b6c36e869f079e) (w 0x1a940a987450c7e 0x27b2138ce1506ae 0x3b0424684fb0862 0x376422788c9013a)))) (q (q (q (w 0x1b8432185fd0cba 0x385475b88fd0d0e 0x1a9470a86fb0c02 0x3f3489d883286af) (w 0x1cec2d08595172a 0x190c13883571afe 0x38545218e891c2a 0x7b44138ba886af)) (q (w 0x3854820836d200a 0x23647f19006879f 0x33c21abc357079e 0xd5c64d43cf8bfa) (w 0x164c2a443578db6 0x165639d85948d03 0x2552364c5a32089 0x113c3008eb720a2))) (q (q (w 0x290c37d86e10db6 0x2b2c45548279c2a 0x224c3f6883392aa 0x23864a0839d15fa) (w 0x25544a78aa91299 0x151c47090e506c6 0x123c2438dc50136 0x15e437086430dba)) (q (w 0x164c00a851f104e 0x3b341ab8a430b3e 0x116c83343639c2a 0x294c5308b11104f) (w 0x1bec4a68b0520a2 0x73c4a889550de2 0x253c4a488e518a2 0x290c12c86dd0df6))))))) (q (q (q (q (q (q (w 0x1b7c3708d8d1282 0x10c434048e19486 0x3bd427d852b13da 0x1a1c32e85fd221a) (w 0x1b744b4896f12ce 0x372c665452b8312 0x25544a78a5314c2 0x4394295839d129a)) (q (w 0x24e40448d8d18d6 0xd8c47090ad208a 0xd5c52186db0dba 0x385432186e11d9a) (w 0x1a14533436384e2 0x29c7e487d91d5a 0x66c45582db0f76 0x40c0f88bb90526))) (q (q (w 0x1fb43d08a091a1e 0x221c4a8894911ca 0x1c0c1ec8be91126 0x242c56190e9156e) (w 0x72c29b86f11286 0x15e42d1894121ca 0x1d148018da5149a 0x3b341ab8a4306c6)) (q (w 0x385432186df0dc2 0x44ec00a429384e2 0x1cec2d085951f9a 0x385413882931afe) (w 0x211489a849084e3 0x3d346c3889909f6 0x3b12149c65d0de2 0x365c356821105b6)))) (q (q (q (w 0x226444e884510e2 0xb6c11d8be686c7 0x2743218ec504f2 0x198410f8bea8a57) (w 0x1bdc519459585da 0x238622190248d03 0x34f2485c5af1b4d 0xef48724a4da212)) (q (w 0x24e40508eea877b 0x299e7b4846e94c7 0x3d32250c4a11199 0x198c23b48cd95f2) (w 0xeec19a4aa58cba 0x30148724aa98462 0x12862cc84a095f3 0x120e2a384831b6d))) (q (q (w 0x2e5628085bb0bc1 0x2ac209ec13d1b69 0x5c8724ba98236 0x25e64bc90e4802f) (w 0x249a2eac5d521c1 0x117c7044be7a062 0x1984808860297d3 0x30162298f0c97db)) (q (w 0x456a6cac57b2279 0x6c3ad4db58b76 0x2a9c098812f1dc6 0x1dac0ac815f1ea2) (w 0x1da45c0878d106e 0x39ca6dbc5850206 0x101c36b831b0576 0xca4881857b1c4a))))) (q (q (q (q (w 0x29fc3b489f30fd6 0xe743c6878b0f26 0x6740e34dc583ba 0x16043b4419d8392) (w 0x2bfa6e5c78d1b8a 0x57a6e9c50b0cc6 0xca26e2c1dd1b8a 0x101c15d91032156)) (q (w 0x15ec5864e098802 0x3bf45604e258de6 0x199c2868afe9583 0x3d345058aae95ff) (w 0x75c3688b089417 0xb22583c39b160e 0xd7487242c9823e 0x73c081910286bb))) (q (q (w 0x391e75390e49c6b 0x43921e3c3c721c9 0xcd48724225844a 0xce619c90e4866b) (w 0x4392117c22f21c9 0xd348724337866e 0xebe1d790e4869b 0x43921ddc3bb21c9)) (q (w 0xcf4872433b8676 0x4ae18f812a867b 0x4392091c12321c9 0x45487241118222) (w 0xcc619890e4822b 0x4392094c12921c9 0xd6c87243338666 0x8a611490e486b7)))) (q (q (q (w 0x43921a4c34921c9 0xedc872434b8696 0x8ae11590e4876f 0x4392118c23121c9) (w 0xc7c1bb42338466 0xdce18f837286ef 0xdc21b7c31f06dd 0xc7c11a4371863e)) (q (w 0x8e618f8238846b 0x43921e5c3cb21c9 0x289c87243c98792 0xed61da90e4944f) (w 0x439260bcc1721c9 0x2eb48724b4d969a 0x2b9657290e4975b 0x4392613cc2721c9))) (q (q (w 0x31b48724bcb9796 0x241648290e498db 0x4392501ca0321c9 0x3274872488b9116) (w 0x336666c90e4993b 0x439267dccfb21c9 0x28348724c3f987e 0x31fe63f90e4941b)) (q (w 0x4392694cd2921c9 0x2b8c8724aa39546 0x354e6a990e495c7 0x4392635cc6b21c9) (w 0x2fc48724b339666 0x388e71190e497e3 0x4392727ce7721c9 0x3574872426984d2)))))) (q (q (q (q (q (w 0x29e653c90e49abb 0x4392461c8c321c9 0x3b9c8724e539dbe 0x47608e90e49caf) (w 0x439208cc11921c9 0xc7c7eb4e5b9cb6 0x1a5e34b90e49ce7 0x439257dcafb21c9)) (q (w 0x34cc8724e779dc2 0x39f674690e49a67 0x4392746d08521c9 0x2a2c8724ea5a19a) (w 0x249649290e49517 0x439248ec91d21c9 0xc7c49b48a99152 0x3d618f80f4926f))) (q (q (w 0xf4249fc31f127d 0xc7c24543d1863e 0x3a9e7c390e48917 0x439268ecd1d21c9) (w 0xf948724a7194e2 0x1eb618f87ac87cb 0x3492745ce8b21c9 0xc7c70f4d25863e)) (q (w 0x3ae678890e49c3f 0x4392760c31f1e51 0xc7c7034ec59e4e 0x1c6638c90e4863f) (w 0x4392703d02321c9 0x16448724edf9dee 0x5860b090e48b23 0x4392144c28921c9)))) (q (q (q (w 0x1dfc8724ca7994e 0x2aa655490e48eff 0x3972770c213065d 0x16b400a4e5d80ea) (w 0x41485c4ee78b36 0x3bce1d18a2a9de3 0x389e0418e271319 0x3bde60387690fc9)) (q (w 0x2fca6e1cdc31a1d 0xb3c075451f8a3e 0xb1e1da81fd058e 0x18a424384671d15) (w 0x15474542cf9a3a 0x119e68e84870922 0x34744c681290a99 0x3a167428b3a97e7))) (q (q (w 0x3a2e27d85171ff5 0x145c7458bf51179 0x27625fac1e51222 0x16f47ae4f0d87de) (w 0xe861c883a09e23 0x3c4e1d3821f1995 0x225a793c5811ba5 0x394a794c571097a)) (q (w 0x47c5c34e53840a 0x27cc3c78c0a9e93 0x3d5a605c7e30fce 0x202c6058e0522aa) (w 0x15f42de81d71012 0x31dc3474f538b06 0x3d5c3df90a90eb6 0x45548a28bdb07ae))))) (q (q (q (q (w 0x3d4c89690c91c0a 0x32c27a9c5bd03ae 0x28244208c611d66 0x45543c587952192) (w 0x3f43474f69a28a 0x3e7637189c29f0f 0x11c4498851b228e 0x334c4dd81870716)) (q (w 0x262c4e589d11c36 0x2ed43e2451b84b2 0x3c141c5838f0e26 0x146c1788c0722c2) (w 0x17a475985790afa 0x342c4eb91550bca 0x2a44438884113b2 0x1e2c3c887951ed2))) (q (q (w 0x262c4e58c0b1eee 0x1b3c722451b9f0e 0x29fc4fc8b44976b 0xd4e1a9896e968b) (w 0x24e2605c1e71ccd 0xa5c8054cd382f2 0x241c090816a9a17 0x354e1ae81eb1aa6)) (q (w 0x3cc42c0857b10bd 0x386e37887030e02 0x5343ad8eb31015 0x62c2c64f69820a) (w 0x16361098f848317 0x13361e581270999 0x8d27c2c11b1b71 0x184c2a68039055a)))) (q (q (q (w 0x2c5c695454d8c2e 0x1fd43b084571d06 0xff4783445780f2 0x41407f8457143e) (w 0x386a1fec07916f2 0x1f8c3f28a0913f2 0x350425b866c88af 0x23ea336c39d0e06)) (q (w 0x22344488ad7107a 0x32e43e288610cda 0x84c22b9145143e 0x1bc40ee807907fa) (w 0x8ac30d43fd873a 0x45d424844578c76 0x2afc19c466d8c66 0x21866f889cc8feb))) (q (q (w 0x2f82307c60f0fe9 0x455414247f585e6 0xa160eb8e05228a 0x22a247dc44b1cad) (w 0xea44ac41f383e6 0x75c77b48a991ca 0x34ae25e85b2962f 0x2c5e2c283a9162d)) (q (w 0x37c65d58c570fc9 0x86436a90e710fd 0x386e19783290426 0x1da272bc2e11f9d) (w 0x4482783c3a90b0a 0x34543584fb98afa 0xbcc68ac6870b7a 0x270c45e88f503aa)))))))) (q (q (q (q (q (q (q (w 0x34b449389ad13a2 0x38ec63880149f8b 0x363422090bd0b3e 0x2ef47078939010e) (w 0x31c62918c709c77 0x3f1e24480590065 0x34aa6f3c6291bcd 0x158424485ab0ae2)) (q (w 0x21c0a0846517d2 0x2fa60b281c08283 0x8348b384bd15c1 0x24e471d81410c76) (w 0x3e146c68bbd1c1e 0x2fa46b2420d8882 0x150400a85710ae6 0x36e4272805b00b2))) (q (q (w 0x2ef470789391c76 0x3992272cd8d097a 0x2c5c7f789710402 0x5479489d70ae6) (w 0x26b425e85ab0a82 0x80649388f513a2 0x1b9c129828b07f1 0x3f144ec8fef00be)) (q (w 0x129429184e709d6 0x139424686370402 0x36e407d8c1709f6 0x5040438de70af2) (w 0x2ef470789391c76 0x8342208f851b1a 0x145c0ea85ea8283 0x3c1c45e88370403)))) (q (q (q (w 0x15e407d81eb1f8e 0x275c58b8971010e 0x274447a89270b56 0x122431b8463135a) (w 0x38ec10681410922 0x305c7078939010e 0x3ec5de8f850882 0x10ba0a0cd8d1b72)) (q (w 0x8362488487010e 0x2634246809d126d 0x305c7078009085e 0x5043198bbd0882) (w 0xdb435f8e7284a7 0x299a145c675208e 0xa2c2a643f982ca 0x383c5de820d182e))) (q (q (w 0x21c246805d0012 0xa2e22081410c66 0x7244b883d5160d 0x26b407d83f9143a) (w 0x16414589d711ea 0x15cc2cc846500b6 0x446f3848d0ae2 0x3e1460b8253010e)) (q (w 0x14dc6c684bd1b72 0x2ef4319820d0a42 0x50400484411c1e 0x16cc3398c4a80b7) (w 0xea468183f28283 0x26b447a89a303a2 0x9b451d88db13ae 0x16c51f8ad10d72))))) (q (q (q (q (w 0x158422085370c66 0x36e4016809f01ea 0x14840a085710b32 0x121c25e85370a76) (w 0x18cc02d8441091a 0x1d2c715420d8af2 0x36e4016809e84a7 0x6ac12985f9040e)) (q (w 0x221429b805b0882 0xb46dc42538e96 0xfe613582348517 0x3eb2232c6df18bd) (w 0x1f5436288930cb6 0x25c411a8d0f04d6 0x36cc27782531d96 0x4094237847f0516))) (q (q (w 0x8342bc86330882 0x23d402d88db08ca 0x326a129c9d70422 0x26b40e88d030dc6) (w 0xea412984611f52 0x236c106857913ae 0x11944d188f500b6 0x3b2c1fc86c484a7)) (q (w 0x33dc01c84ef204a 0x36e43398cef21a6 0x18cc2208253225e 0x110430b8465041a) (w 0x9c42a640398c66 0x94e319844108e2 0x36cc33987390d81 0x11bc23f84ef04a6)))) (q (q (q (w 0x119401c86dd204a 0xe63198441041a 0x16c01c831f1b71 0x105a01cc4410a92) (w 0x2632106c0110a42 0x1ae404f826d14b2 0x121c56886130a76 0x36e4089842f091a)) (q (w 0x166c106805b0012 0x18cc01c8d8d0b5a 0xa2c33642538882 0xe46c6859b04a6) (w 0x49c6dc40398882 0x502135c03904a7 0x128c24385490a6e 0x18cc004842f093e))) (q (q (w 0x9ac22080391a3a 0x83429691728283 0x3a342208141041b 0x34420a0c6330072) (w 0x2d5483a42718b7a 0x22f449381d111b6 0x296447a88db135a 0x184c11583330d72)) (q (w 0x45cc27d853b15a2 0x36e42a480fb0af2 0x3a340a090bd094e 0x2401c8d1d04d6) (w 0xe6319805b0882 0x26320a0c1a71bd1 0x9ae71184b5022a 0x2b92145c12711e9)))))) (q (q (q (q (q (w 0x1b121fcc7092122 0xa0c20344178d3a 0x5421f874e8507 0x147c22486a70b9a) (w 0x23d445e90bd0b46 0x7740e781d9135a 0x16c46d803912e2 0x11045a1442f8396)) (q (w 0xcc6dc4461935a 0x42f428f81cb011e 0x26b46c68fa9018e 0x118447a81cd117a) (w 0x36e2019c05b11b6 0x2ec04189391736 0x3ea47fb80c70066 0x73445e8d8d0b3e))) (q (q (w 0x42f428f846111ea 0x72c02d88db135a 0x11860898db88067 0x122223fc08318e1) (w 0x308c0a484ed1c4e 0x152224fc523018e 0x24230849f1dce 0x22f421781cb0882)) (q (w 0xcc0e888f503b6 0x291a019c05b11b6 0x24e2217c9f31412 0x127e047808308c2) (w 0x139c0e081a10a91 0xfbc32c44a38882 0x67627c819d05aa 0x172c4d685171a21)))) (q (q (q (w 0x121c314819d0b6a 0x236c01c89d10882 0x32c07d803300b6 0x44c092898d08c6) (w 0x263406580510946 0x22f40308113024a 0x18ec5704113893e 0x44e0898db8833b)) (q (w 0xb560898ee71bd1 0x110457a848b15a1 0x316483a448b8072 0x128e17985170d66) (w 0x27ac2da8baf13b1 0x275c25189ad1dea 0x270c70f865b0cf6 0x11042458629090a))) (q (q (w 0x22402a80fb11b6 0x22f44e882f3131a 0x2a040928e7b093e 0x49c01c81131dce) (w 0x5202ac05b05aa 0x16c22080551d82 0xb54092898d024e 0x1560898ee71502)) (q (w 0x37c2089c39d1ded 0x28ac45e865b1e5a 0x18ec24089271c4e 0x275c570839d090a) (w 0x168c2d685af135a 0xe44e884410af2 0x152423089710066 0x152129c2530882))))) (q (q (q (q (w 0x3b5202ac25303ca 0x3c340e142539de2 0x43da16ac5b50b7a 0x331c197848185c2) (w 0x15f43b288090432 0x17948b091770a02 0x27c0f782d51a22 0x29fc4e5898b04b2)) (q (w 0x21048a0878b13e6 0x1e3486989c30f2a 0x236c081806102be 0x36f427b81c8813f) (w 0x9c42da89d90e56 0x27c73c85171bc6 0x4ac07a80ef01ee 0x2104004802d063e))) (q (q (w 0x3c1c4eb90d30f2a 0x184019815f0f1a 0x274402a88f50206 0x36e402d88db0072) (w 0x301c5658e78813f 0x1fac04f89710736 0xcc081815f0f26 0x236c02a88f500c2)) (q (w 0x27e01c89d100b6 0x249c044826b12ad 0x3740c7903881ef 0x1df441e8b01031f) (w 0x1f9c3f487eb0f1e 0x40e20e4c51705e2 0x145c0c8818d222a 0x64c3be80dc831b)))) (q (q (q (w 0x6340af89e30f22 0xbc428b81c91596 0x6468a0810a831b 0x4043db8131107a) (w 0x84450b826516ba 0x236c4e5898b0b22 0x64e077897105e2 0x2f6c0af90a90321)) (q (w 0x1f9c3f5878f107a 0x3bc0c9838b180e 0x22f40478083131a 0x262c4b880f7031a) (w 0x23d403080331396 0x274402d88db00aa 0x3472077c09f0072 0x63a07bc09f0882))) (q (q (w 0x23c45e851705e6 0x1e443be80f71272 0x450408580412152 0x18401989cb1316) (w 0x3f404f803913a2 0x236c02a88f50202 0x31144ec408f80b6 0x1ba437389d71386)) (q (w 0x20d45048957193a 0xe44e880fb011e 0x992047c0ef013e 0x8442f587050d52) (w 0xd1c4eb83390b0a 0x454538838b193a 0xd1c38c876f131a 0x1ed4420895707ca))))))) (q (q (q (q (q (q (w 0x1e343c8879513f2 0xcc004808f02be 0x236c02a88f500c2 0x27c01c89d100b6) (w 0x8ac30b408f81de 0x27c0478be70c76 0xd12047cc750882 0x2baa04fc3e5068e)) (q (w 0xe8c77987e51256 0x2f04131823d1a6a 0x16847d489d709a2 0x15447a898b0af2) (w 0xbcc4ab809f12e2 0x110416789c313a2 0xcc03090bd0a3e 0xe4004805b11b6))) (q (q (w 0x22f46c6808f135a 0x24e4041805100a6 0x3ec016812b1cf6 0x1466dc805500b6) (w 0x1840198eb11701 0x15e402d88db0206 0x2f344eb83a90a92 0x14468e805511ea)) (q (w 0x14604789ad0882 0x20d48bb8bdb0925 0x30bc7f48f870f16 0x1564e5898b0b7a) (w 0x42f428f85e717e5 0x8ec4ec8055135a 0x249c220809f0dce 0x1ba44e1881311ea)))) (q (q (q (w 0x14472d86eb1346 0x274402d88db0066 0x1c647d380090072 0x270c314914e80ab) (w 0x15602a8956811f 0x12247d4846317e5 0x14422090bd0a3e 0x341207bcd8d01df)) (q (w 0x255c19b838b20c2 0xbc46c685790066 0xe44e8805512e2 0x4442085c0f7135a) (w 0x1f9c331812f0f1e 0x2ee46298d0516ca 0x31c42d589d70746 0x278c47a898d117a))) (q (q (w 0x3ec0938129022a 0x272c4c584410216 0x3dc4d680510066 0x16c46d8d8d0af2) (w 0x274402a897105e2 0x195a02acc750072 0x18ec22b8a8b0992 0x11046c68055124e)) (q (w 0x45ba02ac0510072 0xccc6dc40f78456 0x16f43438e368217 0x63e638898c831b) (w 0x1e3c7bb80fd21ad 0x42e085805481fb 0xcec2c88129031d 0xcea0c7c70b19de))))) (q (q (q (q (w 0x275c33f8c530516 0x13246b088bd031e 0x18642bc89d10cb6 0x144220834712e2) (w 0x42c07b892700aa 0x3bc4d6805b11b6 0x1566c689570072 0x1f5411f823d20f5)) (q (w 0x1c0c42888930c4e 0xea434386f10ed2 0x1c8c1f4895681df 0x25c407789d90e6e) (w 0x13bc08183a91dee 0x3ea447a89d709da 0x36342bc85a30b42 0x18ec22789c3124e))) (q (q (w 0x147c24884890c52 0x274422089ad217a 0x16c46d898b0072 0x15402880331396) (w 0x33846e98db681df 0x236c4c5803913a2 0x15401989cb00b6 0x3de2bc89d701de)) (q (w 0x42e01c84410339 0x1f9c771878f1ee9 0x301c682810501fe 0x63e6e982f11dee) (w 0x1b3c2ad843b008d 0x27e44f987b50e06 0x42a43c6878b0f22 0x41407f875b1e8a)))) (q (q (q (w 0x1e4c86b40478ff2 0x413445e41919702 0x64402382db05e6 0x16dc771849b03ca) (w 0x25c46e984d108e2 0x11e4c589cb031e 0x86424d8f451add 0x249c0238a5f1c4a)) (q (w 0x1b944d18dd30216 0x23d477385ad09a2 0x16c46d898b01ee 0x274402880331396) (w 0x1544eb80ef0072 0x42a463740478af2 0x52474540f7a1ae 0x16d445e81e5018e))) (q (q (w 0x5262f290390bd6 0x4b40638b211179 0xfbc2e881c3038a 0x15bc0b9818f83ca) (w 0x126c2a186f30b6e 0x13444e5898b01ee 0x6440ce89268323 0x21043ca80550882)) (q (w 0x1b944d18149106a 0xcc02880ef13ae 0xe44e8805b11b6 0x38c45e41918012) (w 0x69459f82db05e6 0x198c0858927031e 0x21043ca81910a16 0x23d477385ad0292)))))) (q (q (q (q (q (w 0x11c1ce83a912e2 0xcc02d88db0012 0x3bc01c89d100a2 0x11e2bc805513ae) (w 0x255c047818d19bd 0x11042bc804713b2 0x3bc019803913a2 0x3dc654404793ae)) (q (w 0x11e0238d8c811f 0x27cc5488bc70aad 0x38e2dd868908b2 0x1e4c41e801d1925) (w 0x2042085c82322ee 0x13ec86d4149820a 0xcc0a4844f22d2 0x154077810500a2))) (q (q (w 0x41a20a4c05b11b6 0x392c1118a390ea6 0x52409689570492 0x3bc2ec80390012) (w 0x11c2d78a81131a 0x50438841498032 0x3f0c06483f5159e 0xe4004875320d2)) (q (w 0x16bc07785d900a2 0x255c1a786e7008e 0x45a20a0c553025a 0x1e5422788411cda) (w 0x5240a0801d1022 0x15408280510066 0x2634077805b11b6 0x6402385af1502)))) (q (q (q (w 0x41c47c589d8803b 0xba44b88a091efa 0x331c50b878b05c2 0x1b410c8b7916ee) (w 0x6242d7801d124e 0x41437d80331396 0x15401c89d101de 0x7602d88db008e)) (q (w 0xb8442087c522c1 0x331c3ca83a50726 0x1b410c8bdb16f2 0x4144e5898b124e) (w 0x28944ec414191b6 0xca45e989710716 0x155c36b86cf142a 0x15e427d9169089e))) (q (q (w 0x282442085e50bd2 0x1e2c3ca8a7f13e6 0x3bc02880330f1a 0x434c4e1803913a2) (w 0x16c46d804700aa 0xc4c1f38b608293 0xe2c1cd8971069e 0x25c42048caa831b)) (q (w 0x38144ec8a2109e2 0xde41be8bd3209e 0x1e6c27d81770702 0x66c8b085e90ad6) (w 0x1dac41e87e5032a 0x1f2c3e98a7f1412 0x1ac45e818d065e 0x4b44ab801f0036))))) (q (q (q (q (w 0x240a4815902be 0x1444e5898b0882 0x154c08280010df6 0x7447a81410c76) (w 0x236c02390d31386 0x2744019805501de 0x662000c05b0072 0x8c197401b9446)) (q (w 0x763ce8a7f032a 0x607785550001 0x16bc22f80f519d5 0x268c6dc8d8d19de) (w 0x16c22080190002 0x6023805500a2 0x4b43588c5902a9 0x1584343807305e6))) (q (q (w 0x139c4e18927117a 0x18a431d84fb0a46 0x117c4ec848d0912 0x363407d8cef0dca) (w 0xe44e884411b72 0x144019805b11b6 0x1554587401f808e 0x12043564023889e)) (q (w 0x30f405486850336 0x126c4048c5b0eee 0x21c44208f952282 0x1e443ca879d14fe) (w 0x278c0ac88bd0f1a 0x262c2ff9169124e 0x437d80511396 0x23d46b980230206)))) (q (q (q (w 0x40542bc8cef0b5e 0x7c4d190d31386 0xcc02a80ef008e 0xe44e8805b11b6) (w 0x16f43438a468047 0x8c27d8e508153 0x15e42d788f50206 0x11c02a80ef0066)) (q (w 0x291a011c05b11b6 0x3d650489f30b7a 0x27cc50480a907e5 0xcc0ac878b0153) (w 0x270c01c89d101de 0x236c00f89a321a6 0x163a0a0c12d00b6 0x208c759889f1c7a))) (q (q (w 0x10bc2ac881b106a 0x52680a85bd0d0e 0x8c0a080fb1bd1 0x308445e4023825a) (w 0x41a46f18957050e 0x3b6c4ec87530b7a 0x274407785d90012 0x236c00f89a30072)) (q (w 0x16bc41a802300b6 0x4c403e4141808e 0x5640af8c071596 0x50447a81030736) (w 0xcc4c5847112e2 0x16c46d800100aa 0xe44e8801f1346 0x56203ec78b0fc6))))))))) (q (q (q (q (q (q (q (q (w 0x27642de91611e8a 0x262c08189570dce 0x402a80331396 0x7c4d1805b11b6) (w 0x1e2c01c89d101de 0x30c5fa4141906a 0x158c00a90df1272 0x1404734843f03f6)) (q (w 0x17946f185e9117a 0x36041e289d90b7a 0x50447a85af1502 0x272c4c5883500fa) (w 0x3bc37d80510066 0x236c023803913a2 0x8c00f89a300b6 0x5406682d680fb))) (q (q (w 0x16740f281c712ae 0x1c8438983d50cf6 0x36041e289d90d0e 0x30e50489d10b5e) (w 0x1abc2c184b9032d 0x277c3d088711016 0xe04420883b191a 0x45841bf8ae70d9e)) (q (w 0x16f43438e3d17a6 0x1f7c3cb86e713b2 0x1d84001875b12ae 0x262c098812f1e8a) (w 0x10ba001c3fb1396 0x2a2066c5bd0d0e 0x30c47a81030006 0x3bc00080330012)))) (q (q (q (w 0x434c4e1803913a2 0x16c46d804700aa 0x27cc011801f1346 0x3e8a001c07d1412) (w 0x434c4e1807d019a 0x2744077801f1346 0x1faa011c9570072 0x1a1c5f28e3d15d2)) (q (w 0x3b6c4ec85bd0153 0x4c40978f450ec2 0x282400189710046 0xcc4e5898b00fa) (w 0xe44e880ef0002 0x7c4d190d31386 0xe02d88db00aa 0x272c4b880a907e5))) (q (q (w 0x282401c89d10066 0x474c87610eca 0x270c4f991771316 0xc2da805521a6) (w 0x236c077801f1346 0x3d941ed402380b6 0x2f4c39086cd0df2 0x27444d189d90d0e)) (q (w 0xfec5048a910b6a 0x1d6c3ed80231db6 0x262c4f991771d32 0x270c01c80ef0002) (w 0x268c02d88db21a6 0x600185b5003e 0x10fc2c785630029 0x37a2011c6fb0312))))) (q (q (q (q (w 0x3400280230256 0x15e402d81ab09da 0x30c43a990dc801b 0x31c16d812d17ea) (w 0x2a040118c230292 0x458457388f50a86 0x348b4892701ee 0x13ec2808edb13b2)) (q (w 0x378c2f48579117a 0x20d443585e51d66 0xc2da80010f16 0x7c4d190d31386) (w 0x3bc2ec80470df6 0x272c019805100aa 0x16c4e8898b11b6 0x8c419d40018072))) (q (q (w 0x36289887a8007 0x2e7a00fc0b31a4d 0x1bc43ea8b391126 0xc9c14d86ac8047) (w 0x3b3a019c39905da 0x48c0da404f809e 0x137c79d40518156 0x3d6a03ec85f1e6a)) (q (w 0x17a054cc7d0572 0xf2c38a405f8196 0x35420340c38e7e 0x1dd414f40d381a6) (w 0x3be2e590c081ab 0x4ae4cd8d7d1345 0x50644b86dd1f41 0x27220a4c6770d8d)))) (q (q (q (w 0x180c010865f0eca 0x39d463d41558c0a 0x5ec73181b2831b 0x287a0c7c5af1b76) (w 0x26320c8d1510ec2 0x392c1da8afb12f2 0x64e1a48fd51222 0x64c7d381231209)) (q (w 0x234040898c8327 0x1f484a419597ce 0x202c28e8e8080fb 0x2a445048a00832f) (w 0x142c7a541998d0e 0x361c37f8f471762 0x39dc5f3419d8de2 0x386c53b8ebe834b))) (q (q (w 0x1b5418d831d0432 0x270a0d5c329065e 0x7264d189d9101a 0x784279805714ad) (w 0x4140368b7880af 0x1ee474181908447 0x1e42135c7ed0f2a 0x2f0c0af861f1da2)) (q (w 0x774178807916a2 0xa7e6c2871c8517 0x34b4090835d0279 0x9f613e8be6827b) (w 0x9ba115c22b17cd 0x21449c426f96a6 0x3d547f781c6859f 0x4f42a98e85149a)))))) (q (q (q (q (q (w 0x2cec06283af077a 0x24441ae8bcb0e9a 0x388216ac3bf03d6 0x4f447a81d50b0a) (w 0x27641df89d7077a 0xb5427d8aec85af 0x1bc42c282d7117a 0xeec4eb88f51436)) (q (w 0x24441c583bf077a 0x276409e85bd0bb2 0x394c61f8938827b 0xd741028ba71ada) (w 0xb5e1ae877e85ab 0x3a7c5ff8d6d0141 0xb5416b820506ba 0x230c5ff82ce85af))) (q (q (w 0xb5c16a835d1d3e 0xb561ae8a72859f 0x220472383af061e 0x1c145ca892c85af) (w 0x136c49642e98b0a 0x16c4cd8d691656 0x2b5c382865d1376 0x2ae441b883913f2)) (q (w 0x27442c2851703aa 0x11a44d688f5117a 0x43441de838b1c26 0xb6c15b82cf077e) (w 0x297454482d717ce 0xb2c39185b5075e 0x22041f18b3b05aa 0x4f2165ce470776)))) (q (q (q (w 0x26b209ec26908d2 0xb3c09e826908d2 0x9a209ece470596 0x2ffc0504269859e) (w 0x354c3bf8d6d02e2 0x4f4723841506ba 0x7ac2e740a184d2 0x9a60428be6827b)) (q (w 0xd9a050c1210141 0xb2e6bf873d0012 0x252c167c341129d 0x251c4ad82d592aa) (w 0x1b7416581870c62 0xdac6d086df1a5a 0x1b6c39e8dfd0dc2 0x4f449c41879afe))) (q (q (w 0xdac0c38bbd1c82 0x16c4868dfd0906 0x1cf41b581871a8e 0x254c56f41879afe) (w 0x99c2de89cd0716 0x14ac149836314a6 0x34b434381870296 0x2ef4692823b0dbe)) (q (w 0xdac02d809d0c86 0x15e46fb42678142 0x27e455786ff11de 0x99c4d28e551132) (w 0x1a1c0c386f10142 0x1b7c6968a4300b6 0x23bc0fb8f6084cf 0x395444c89f9155e))))) (q (q (q (q (w 0x34b4133865d134a 0x28402d8a430dbe 0x99e343818706d6 0x3c7c08d81350d35) (w 0x2abc30988eb03ee 0x264c44c863913f2 0xdac05083411caa 0x197432d82670d0e)) (q (w 0x1b7c6964293830e 0x1f82149c2930597 0x300467c810f200a 0x19741b589a5040a) (w 0x1d244a542d7830e 0xa4c16b86e11492 0x1d24211429384ce 0x144416d8f9711da))) (q (q (w 0x46c47586ab0d5a 0xe2c1d485790a96 0x221c43587010dfe 0xb5e050818706d6) (w 0x34b40428e5510f1 0x43c08f86df1272 0x9640c3836b07f6 0x254c73790c2810b)) (q (w 0xb2a1aec36b0296 0x2141ae83638b7a 0xa4c16b8a091e9a 0x61c378868704ce) (w 0x42743b7883e810b 0x36c2133c94b189a 0x30042c9801518d2 0x99c3a48da3213e)))) (q (q (q (w 0x3d341ea85b512a6 0x61c1b5814b139a 0x15e445487028527 0x1d243708da305f2) (w 0xb5e05081870df6 0xb5c4a583e704cd 0xdac0a585b512a6 0x6aa133c1870de2)) (q (w 0x3c7c6e388a901f6 0x3a4c369855f025a 0x1b8483c895108a6 0x384c1fd8267222e) (w 0x1f5434386fb06d6 0x226c429881f1142 0x2145f388450d42 0xa4c44c89f9173e))) (q (q (w 0xb2c05081870de2 0x253402d89468357 0x2b1c70886c284cf 0x16c47781f71e3e) (w 0x310454d429386d6 0xa4c475835904de 0x23fc4fc8aaf04ce 0x39542de83411132)) (q (w 0x2f9c0d586df1a5a 0xdac0508687010a 0x241a042c6a5030e 0x22e44338abb023e) (w 0x1b740f5847106d6 0x9be2c28ab88357 0xa4e1ab88af17cd 0x20f40d5826f134e))))))) (q (q (q (q (q (q (w 0x52c1d48c851122 0x26cc23881870142 0x6ae36e808500b6 0x7dc78f8ac7120d) (w 0xdac0d588f104df 0x9ba0d5c6dd010a 0xd8c4d3426f86d6 0x9bc47883a90526)) (q (w 0x11c402d89b30356 0x61c36e80a10296 0x3c6c16541ab810a 0x2abc2c28891107a) (w 0x6ac4ca81870142 0x20ba137c0850dba 0x35b478f81351802 0x23c40fb836b0236))) (q (q (w 0x9be36e808504de 0x30041ae90050359 0x5020d6c20506d6 0x149c53141419226) (w 0x172c2d185f91902 0x6b432481411bc2 0x2f5c3a48c01151a 0x6ac13789a7040a)) (q (w 0xdac36e86a5010a 0x46c6008cf8810b 0x37f4318836b03ee 0x4ec4aa41ab8e8e) (w 0x6b6042836b1e3e 0x6b445d8cdb11e5 0x61c1b580a10c96 0x21436f8d2d0b7a)))) (q (q (q (w 0xf544d888aa835b 0x16f44728d5b19b6 0x6b437081ab0e8e 0x2840f586df1a5a) (w 0x174c238818706d6 0x2dd40084187810a 0x39044158d0d151a 0x8146868c01089a)) (q (w 0x6ac37081871296 0x1d1c6fe863108e2 0x425c04285d306d6 0x1c12042cecd010a) (w 0x8320c3c3a90b0a 0x21ca0d5c5990a8e 0x9e45f341ada302 0x9be1bd8ccc841b))) (q (q (w 0x101c1eb82e70f89 0x9e68a28efb0802 0x71c0e180bf2055 0x417c84988d085af) (w 0xd660e788da86af 0x2d341088fc11f31 0x72c0b5435d8672 0xd8e1a5813b0242)) (q (w 0x440cf85332249 0xd0c0298865037e 0x22d2008c0bf054e 0x23420cfc8a303ba) (w 0x43fa1a1c1d903be 0xd9e1b190eb03ba 0x14cc29c85970549 0x2ac69e8d130a4e))))) (q (q (q (q (w 0x3921b5c0c50246 0x48c61380ab1116 0xa9c7d38ff30326 0x3961fa80c50dc2) (w 0x72c07288e31a51 0xd8c87f40e586ce 0x76437088bc86f3 0x396072837986f2)) (q (w 0x1dbc7fb80b32249 0x2fc5c28fc11842 0x26321bec53d1222 0x3f041da822f15f6) (w 0x2632117c91107ea 0x83c6c88b8b06d6 0x8bc37483450326 0xb1c19b41939d8a))) (q (q (w 0x461a2876f0022 0x182c5be8c670669 0xfd47e083b51666 0x2fc7558ff30022) (w 0x1b844888193000a 0x72c1b380e506f2 0x3961ac88f48023 0x461b180110dc2)) (q (w 0x441a6836301c9 0x16a433c80c28327 0xd341b188da8187 0x3ae4266422f8022) (w 0x64c0e580c3024e 0x5433d8f148187 0x49c1668fd11b5e 0x3f040a385a90796)))) (q (q (q (w 0xd466942c7899a 0x3b14703833b0362 0xd616385a90796 0x30c01a873f14f1) (w 0xd3448881930396 0x3fc40d940358022 0xc445c28cd1037a 0xfd47e083b50162)) (q (w 0x349c14740c38a7a 0x3fdc5c28c110166 0x26347d382d7017e 0x146061853d00a2) (w 0x31468980b31fed 0x14f41da81b39ee6 0x3e9c7d78a4c837b 0x3fc47fb8865018e))) (q (q (w 0x6c2163c53d0b4e 0xb1c02881790222 0x14645e80c3037a 0x702061c0bf037d) (w 0x142088c1c5067e 0x64c008834d0396 0xd34488822f03b2 0x23fc4dd40518022)) (q (w 0x27644e889d71386 0x16d4374854f221e 0x49c5f385f71f6e 0x64c0e585a301de) (w 0xfec37380350e9e 0x1440088349069a 0x171c05f8110837b 0xa9400a893902fa)))))) (q (q (q (q (q (w 0x112407781bd0a66 0x72c2d18127102e 0xd34028874f0326 0xfec37380350022) (w 0x764008834d117a 0x441a689ad045e 0x20aa008c22f03ba 0x2f9a01ac42d11c6)) (q (w 0xd0c0cf40518c82 0x5fe146817e8223 0x35da0c9c6550f59 0x78c1c1419f83ea) (w 0x2e092800a837b 0xa22092c16302c1 0x7c4353416191f2 0x7162d18f4082c7))) (q (q (w 0x1802077c1f101dd 0x193c79a422f8072 0xa361ce89248513 0x217a152c6511461) (w 0x109473f42c78c9e 0x9e2128026859b 0x341a16bc1e31695 0x16ec89c433f8156)) (q (w 0x3860a280e08687 0x2d12054c2bd0151 0x41c00e4145873a 0x41e2bd89fc803b) (w 0x3eea15ec6f11fb5 0x145c2d8435983de 0xd9e38583f886c7 0x2f9a1b5c65f0c11)))) (q (q (q (w 0xde6377836d86da 0x2f9a1bfc63f17cd 0xc245f34307860e 0xc2e1858be68613) (w 0x2f9a112c22517cd 0xc4c5f342fb85f6 0xc5618a8be68627 0x2f9a1c0c63917cd)) (q (w 0x18d45f343838c86 0xeee3158be6875f 0x2f9a1f1c62f17cd 0xd3c5f3436986d2) (w 0xd6e1ad8be6869f 0x2f9a18bc31717cd 0xbf45f342ff85fe 0x25e04b8be685fb))) (q (q (w 0x2f9a04dc09b17cd 0x2445f3409d813a 0x2360468be68123 0x2f9a040c08117cd) (w 0x8a45f340898112 0xd561aa8be68453 0x2f9a1a4c34917cd 0x91c5f34245848a)) (q (w 0x92e1258be6848f 0x2f9a113c22717cd 0x2545f3422d845a 0x9b61368be6812b) (w 0x2f9a124c24917cd 0x9d45f343f99b9e 0x9ce1398be684eb 0x2f9a13dc27b17cd))))) (q (q (q (q (w 0x964107427784ee 0x8de12c8236841f 0xdd211ac2590469 0x964326437584b2) (w 0x105612c86468813 0xdda051c2590145 0x9641b9437784b2 0xdbe12c836e86e7)) (q (w 0x146a12cc25906e1 0xe746e5437183ba 0x185c15682348847 0xc5413d44258c26) (w 0x259c02d8960885b 0x10ee1a58af8885f 0x108221fc34f0689 0x32da210c315069e))) (q (q (w 0x30da224c1d91fea 0x2ac18b844d83fa 0x10b61a7842c88af 0x38ca22fc09d04f5) (w 0x2340764469a2fa 0x24e2056c0ad0612 0xebc36244818492 0x235404289688907)) (q (w 0xbfc14744858dba 0x215c0d444898616 0x14470448b913e 0x22f42f18bce893f) (w 0x4b45e444a39336 0x3a618080e8894b 0x99411f80290ea9 0x207c3d98e8f178a)))) (q (q (q (w 0x2b5c591807908a6 0x128c6fc8aca8603 0x11a40ac44a7917a 0x27cc548878f1d1e) (w 0x11a622987e30fce 0x92425acfa70689 0x205c07489388973 0x253c6be8946897b)) (q (w 0xb405144c99292 0x13360878f90805b 0x3bac0b7813f1271 0x4de09b84cc89bf) (w 0x133626f876f1271 0xca4012c0250411 0x1eec1ca831b1e5e 0x1c46442098f46))) (q (q (w 0x3fc18e832a89bf 0x13961148ede8657 0xeee1dd822d16e5 0x110431b8ba508cd) (w 0x48430786ee89cf 0xdfc1bc44eb957e 0x2a1c38e44ed8e72 0x39c155823889df)) (q (w 0xc5c02c805d04ee 0x166002853b1a36 0x83202ec22b0671 0x24e2073c27d206a) (w 0x71c0bc817b2102 0x4fc36144f18386 0x13de3438022827f 0x30c4358850718b5)))))))) (q (q (q (q (q (q (w 0xe5487e451b8d0e 0x3cbc865849a8a57 0xa22296ce390cc6 0x156c77c4541896e) (w 0x43b479d8f450f8a 0x2154411886b113a 0x409c2ca88571522 0x20342e1868708a6)) (q (w 0x2c40408d308a93 0x205c61089390612 0x1a4c627454d83c6 0x41fc197455987b2) (w 0x1b410c8ac48abf 0x66479d8a768ac3 0x3d5c1ff87e31412 0x6420ccc68705e2))) (q (q (w 0x1e4c3f2826502a2 0x1f443e98a7f0f6a 0x1d840cc82131f06 0x180a0a8c2f10ac2) (w 0x19a45ea8669043e 0x16f48bb4199874e 0x144124842c843f 0x89413e45618112)) (q (w 0x15ae1238053051e 0x9d22b8c1ff1ccd 0x343400a456b8ad6 0x150c7788d828ae7) (w 0x522c8c9dd0dae 0x147a2cbca8d0b96 0x164e2fc85f50b26 0x164c2e485c50029)))) (q (q (q (w 0x165c2fc4593928a 0xc2415a45999d8e 0x24e22cdc2270162 0xcd2048c2690122) (w 0x2041394269844a 0x1adc4cb45a78492 0xd241e482688b63 0xf26863849a84d3)) (q (w 0x307a2b4c5670ad1 0x31c00a45b38476 0x137e26f88dc8b8b 0x172629582890289) (w 0x40022cdc67d0b35 0x4d404845d38626 0xc2407645e782e2 0xcea184c1e30162))) (q (q (w 0xa091c1231872 0x1ca45514003878e 0x13365fe84cc878f 0x10121f4c3e92295) (w 0x2322007c00f0022 0x234a202c9410142 0xe5464445eb8142 0x17ae2f589668bef)) (q (w 0x1642300c39d0f9d 0x3ce2302c0791976 0x23449c460980ea 0x334c0d7460b8102) (w 0x16b40598081011a 0x11e22d6c3171bfe 0xb1c7a344799cc2 0x47c49c42818502))))) (q (q (q (q (w 0x37fc2e280ea8c1f 0x184e18b85c583c6 0x37fc2e285290029 0x37944ac4619862e) (w 0x18a62b187c08c3f 0x15a315c2451891 0xb14126462f82f6 0x18d60bd84f2858b)) (q (w 0x18e648d8f250511 0x18ee3f687d52205 0x136231fc1e30c31 0x210442c88a11992) (w 0x26ec339871289b3 0x22f2320c0090772 0x184e67b8e790c26 0x3c8a321c6e91385))) (q (q (w 0xc7418d8e610792 0x192655986479016 0x2bda325c8171271 0x2352326c21b2112) (w 0x23ba327c8f10236 0x237a32ac8d30236 0x1e540c846579a8a 0x67c49c46598fda)) (q (w 0x1ee47bc46699f02 0x18344268399071a 0x166a306c2f115ee 0x2d8c49843cd879a) (w 0x339c200459b9602 0x149c29980148cdb 0x19d633b8d548a4f 0x358a33dcb41112d)))) (q (q (q (w 0x1bba33ec51303b6 0x1d1c1bf869b86d2 0xa7e343829e8d3b 0x1a9e4ac88ff1299) (w 0x1aa67ae804f0915 0x1e22357c3a71dc1 0x1ae63328b9f1af2 0x1afe57b807917ed)) (q (w 0xa3a360c0290485 0x3a2c18480c507c2 0x22f473c83131846 0x13ec28885171336) (w 0x1aa21f0c00903ca 0x20f437c86610576 0x2cf45f08d3b106a 0xaee34385e91d52))) (q (q (w 0x13f627e8a351e61 0x437c055808d06b1 0x39621acc00903ca 0x1aa64cd88bd0bc6) (w 0x7ee1e081fb207d 0x79429a80b301d1 0x1c4ab40e98012 0x14d645789ba800f)) (q (w 0x111622290a50921 0xd3c1a2862b0835 0xe9c3df44918012 0x334444b462b872a) (w 0x33d41f383728d87 0x240a1b9c0090d2a 0xdce004837303de 0xad201dc03b21f1)))))) (q (q (q (q (q (w 0xa3a113c0b1044e 0x2450d428f8012 0x1b160048b1c856b 0xed21dcc0090771) (w 0x2459d43b58012 0xec600483b08d9b 0x310a34ac0090d29 0x2462446df8012)) (q (w 0x1c160048ae48dcb 0x34a2385c0091511 0x2418747158012 0x1c760048d8a861f) (w 0x3f02169c00905a5 0x244f247218012 0x1ca60048ed68e47 0x3082395c00920d1))) (q (q (w 0x247de47378012 0x1dd60048ea48eab 0x3efa3bbc0092215 0x2485d47898012) (w 0x1e6e00489188f2f 0xe1a1f6c00907d9 0x241f243878012 0xa8e00482a287cb)) (q (w 0x390a3cec0092211 0x2418147a18012 0x38600480e08607 0xfaa2bbc0090aed) (w 0x2457143eb8012 0x7ce00481f28f47 0x27a233c00908cd 0x241b3409f8012)))) (q (q (q (w 0x1eb6004908e86cf 0xd72186c0090619 0x24278435d8012 0x1536004854c89e3) (w 0x1222273c00909cd 0x242b544898012 0x2600484bc8ad7 0x81e3a582071e55)) (q (w 0xf3a25ec2a70029 0x43c04843cf8862 0x1f3e1a889568f77 0x24220ec2b50839) (w 0x4360b7816b021a 0x5be7c0819f1319 0x10720cfcaf70ce1 0x107636281e5060e))) (q (q (w 0xc4c2e982270569 0x250458288ab06d2 0x8f45db42278cb6 0x98a2e9ce5705c2) (w 0x2842054c23d0152 0x1a1c32e8b9d08e6 0x98e04d9100847b 0x11ce45688892095)) (q (w 0x95e13a825704f9 0x1e4478087b51711 0x57c5b58437052a 0x86c35f8b79198e) (w 0xd0482c429580f2 0x268c4ec867193a2 0x20a235fc4651336 0x2d3c72e47db9276))))) (q (q (q (q (w 0x270c22988bd0946 0x1f7e4cd84651346 0x1a1c54885b31355 0x1b0423c45b388a6) (w 0x1fcc5098d0f063a 0x1fec3ed85871016 0x15942e185b30f96 0x262c4e18453101a)) (q (w 0x11944cd89a31396 0x92c25a447993b2 0x275c1f384790776 0x17fc1a789ad000e) (w 0x92e4e886bf11b6 0x2e3c7a3900d0531 0x221c421886b113a 0x16cc2b285c310aa))) (q (q (w 0x1bc440690270bfa 0x7340ab42998cba 0x190a0abc8bd0bc6 0xd3c12589bb0532) (w 0x26b400389d712ae 0x27444e5898b0d7e 0x266c4b889a313b2 0xd044d6424b88ca)) (q (w 0x268c86980071386 0x60c4c6429988ca 0x70c00c80bf112e 0x4b47a281c710ca) (w 0x3c840ad41839316 0x161c3ef849b0306 0x114c4e5898b0206 0x266c23289a31386)))) (q (q (q (w 0x12bc3ff893a8307 0x3b9426743bb896e 0x60c22385330982 0x272c4c588290fbe) (w 0xf9c1dd89ad0af2 0x255c2da85651452 0xd043438453101a 0xa644eb8f091386)) (q (w 0x1e423289a312e2 0x31920c1c8db1336 0xf9c7fb82d71f4e 0x1c041c582d7a1be) (w 0x29d43fe88bd13f2 0x12dc25984af08fa 0x276437885790956 0x415c0c1447992ae))) (q (q (w 0x60e12589d113b2 0x11f68138a930d41 0x16f42bd858117dd 0x2cc00444b58de2) (w 0x260ff90df05ae 0x158c4af88bd1fe6 0x26b40ff84791052 0xe541d388f5096a)) (q (w 0x22bc4dc89570716 0x60c4dd821b0cba 0x1e414c89d71e12 0x272c4c5899b0496) (w 0x268c4ec89d111b6 0x2ce4b8857908ca 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644874441),(1,1031419432960950324),(3,139104865755329),(4,5030594721221887479899985164869777),(5,119860593139845),(6,12986944728737325260817),(7,792336938111085706143752126505),(8,100609676443681),(9,279805582297442755326731616278),(10,14631420108),(11,7231727227970198937652),(13,106691098052134158999961620),(14,126032730542822310992363525),(15,72845455400650212566605969),(17,420610109544294034534921802653665629536309),(18,10773348923201055662101),(19,32039854985043498058162197),(21,515044718533180521813973803150),(22,7379382258549992243241),(25,911216960371609801127262306349),(26,108311694327940),(27,1153027619693330472),(28,16175112393),(29,1026941675346919621),(35,138555109974217),(38,1612345298024325127),(39,32039153918680209994088487),(40,132506789158952),(42,136354811420724),(43,57430138351365318950174864),(44,4888635187574468950867056771113000),(45,15369576601),(46,1031425479670136872),(47,7637843850511506276487),(50,31133308234798268361678855),(62,285857938265471552119492961168991994482789004662390828),(63,936832844864520327),(64,79723788034088),(66,16711688345),(68,110510113611816),(70,79723788017704),(71,3925312291963820732886496538083335138504343577),(72,84122438541352),(74,110510113595432),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,8449478081103512387636),(80,12953264180),(81,7379382251952721133609),(84,945894399795930544750801002504),(86,7674624745369370665000),(87,8707854109071897665669),(89,628948502213127245532771123253),(91,71334740861516989099909253),(92,108313439240333),(93,515044717463179285298995593348),(94,1216014784571498502),(96,71938096854073946101915783),(97,7010483408622471749767),(102,124826276857168573766492182),(103,8302021209458690121872),(105,11806281034482084618249),(106,1783485376896278532),(111,1026907036435193956),(112,7121294479103190245517),(113,15237519568273341603919),(114,1116978479695929377),(115,574473698252265853157117050920),(116,72845898122517876999069831),(119,1153045214430617745),(120,693269394247027544480156811270),(122,15237582622516415488022),(123,1012719580152844824450391343129),(126,8539907198078586317027548869140505),(131,4612172460519565484064),(133,39187906601334986866819359137068886097504411762706),(134,6789122481387425939496),(136,1008889889078911009),(137,309519165370242854677112946708),(138,10000425012),(140,1139511321576022068),(142,1031424930250530868),(144,10268876852),(145,8117414157133615767604),(146,689133765310586932),(147,10537312308),(148,10000310324),(149,103372308125991632708026390),(155,869295344135118995),(158,905329640322834567),(159,100615582834820),(160,1031448024357388390),(162,15385147566805177770004),(164,77380587593335930254631088),(168,95043005503197983679880139653632428742667049717874694),(169,136902150586440),(170,59152937974807478257833098148273266694),(171,693321382779975224727099850772),(176,9335137974922450968628),(177,123709823770769),(183,614073875866217661653094383761),(191,8080543201829485658269),(195,14020088505352818434077),(197,12839492374438441623585),(198,38387896287281850947977286),(199,76473413554704757569093789),(200,3568500369119495685656052648375407914512433158),(201,1711473419906539573),(202,1116972981668618280),(203,3657474676673702198465681123325030137288212496),(204,4612235513113841410093),(206,34712080154089011998579407579641958084629661843497),(207,484582695740388723586099905649049239650345),(209,2695441),(210,1031427681042202664),(212,115465624213973144219402310),(213,76473450466225446378971271),(214,1139543211574362176),(217,41210956487182760944245299135150006417),(220,1835104),(222,923348435066822791),(226,1013431975439212689),(228,76775940166535082154901577),(249,1085491218207932468),(253,8117436682278578372753),(256,12987016787981905403921),(259,72846082535910472508899473),(260,7971749583082149293950498632990760),(261,8437762201608271202782193664729120),(262,8560118003803140194344),(263,1035923583015108649),(266,309514328670750137589407219717),(267,10920927390935567114248),(271,103367843513969610435272711),(273,18135842833758628912242693),(274,95118829191208),(275,41377089612630849633968840106953736208),(276,90718635196456),(277,125905154768936),(278,125905155432488),(279,1135044010664796361),(280,125905692565556),(281,125905155432500),(282,774709854475821097),(283,1026915284114505769),(284,1026915284114505781),(286,38388006967746293205270601),(288,1324083581899038726),(289,1459221259950268420),(290,100617059360808),(291,96218475716648),(292,100616522227752),(294,3910998008641085620268),(296,1040437629144195207),(297,3434459057412926519724668644701292419684179986),(298,1035945575462789254),(299,574473698252265859756737200168),(300,9150449853405432553513),(303,37780887443024900887027720),(305,8560302670631463428136),(307,100065826603080),(308,1139511322648936488),(309,4828284216538635942648966024136528921958227986),(310,101715899654184),(311,1720444884026368059),(312,314466089639706018971379728392),(313,6789194543930004275240),(314,8560118009300832780328),(315,8560081975006121230376),(316,1012731670886960647221872500768),(317,8560118009300832550952),(318,8560118009300698333224),(320,63140865378312755687914631901024313397),(321,29231281732643855111468430980750954842354535055392),(322,3568292112821534100119627774984186879459794973),(324,33853944789819433645621292),(325,279805582297348167637781389332),(326,828746452464836669),(327,12483674284),(329,5050877102110045638707539054338072),(330,17614360282425264705092823679706013716),(332,9335169500116016832585),(335,38387896287284599861149758),(337,12819341489),(338,277332120254960645426268094510),(339,15101288605),(344,139104932864184),(345,130302598029444),(346,12953575596),(349,21103786607845174016140741836808716320),(350,115464222261430136812830767),(352,1657386790648406055),(353,1711436585126035507),(354,4095654601112622153772),(355,277331515718263861816842534956),(356,123708816695429),(357,2039894),(358,32039854985043498058162180),(359,69519949814703289415688265),(360,596759340149382546285063635079),(361,67103500263154165560295572),(362,72544035688058037488771145),(372,63145469517483154905729446549880422429),(379,1961803823414759016182111563419314597774636487886028029956),(380,1153045214564720797),(381,106114751782952),(382,97318524297256),(383,132503030849576),(384,8539149489011801589452036743962649),(385,8892321541560777023636),(387,106114751766568),(388,7674624743720103247912),(389,132503030833192),(390,9445602264933461328017),(391,132504104681649),(393,106114751537192),(394,132504104607784),(395,132503030603816),(399,702645114753835061),(402,1072075721021279122924192833544),(405,1387137824704372755),(406,309519165776233357734404456468),(408,103916265185332),(409,101715899752500),(410,103366442385460),(411,103366442254388),(412,101166076821556),(413,103365100077108),(414,846777896022474804),(415,66800272769640569601327237),(416,4685981958111478079561),(417,3579060206902842753032),(419,106115288719412),(420,101717106917416),(421,101717107744820),(422,136901614297140),(423,106115288719400),(425,131948912115776),(426,101717107744808),(427,1008892088639037473),(428,8117436673481679872040),(429,106115287646248),(430,732916120596831347971469942792),(431,123708817088660),(432,101715093651496),(433,4169401061503622676497),(434,484583194484865643738354659482244573675556),(435,626470506219318860588716105780),(436,136902151184424),(437,911231467481404650877782196265),(438,136901614051368),(439,7084382990301290471465),(440,8052730660229118212312928069328921),(441,348491185593042016226789747139867763449897),(442,9150449853405433364521),(443,9150449853403419287593),(444,1153058409375014952),(446,41210956487175507130942580042698465415),(447,136905372803112),(448,136904835899432),(449,136904835670056),(451,72846082598943822647009416),(452,8892344075503443386521),(459,556765430383695264656238594625199506169885),(464,15089999660526313381934),(471,132506789388328),(472,106115557081245),(474,103915527053364),(475,139100906020916),(476,139100905914525),(477,4169459607749828091974),(478,106115556941876),(479,139101174472756),(483,1148557008301170740),(484,2292174755704676234238833057022001),(485,139100905775156),(486,9335083920729994043432),(487,487786158579730872423454089269),(488,5111711971772292256281481385705525),(489,76169411036720840517574803),(495,8215069157966257656968425051930630),(496,626472620400368865830089924648),(497,128108608430120),(498,1031430430359216180),(500,77380661164109204261380241),(501,1121528811319918749),(502,626470506182420855094418505873),(505,2031742),(508,136901613223976),(510,11602063195353064818048482612109113848472841560089),(514,100059853520920),(516,9150666052579047833641),(521,232759023736076107084845989908),(522,9150666052579048063017),(523,72846488539933675336630447),(526,9445602263833815261224),(528,77380144655278989154451496),(529,382498151756759435198178190410558245904404),(530,8560320682276898119721),(532,1540300898059345987),(533,7379269648765816537155),(534,72846340790326953545629736),(535,864775247806136384),(540,1459208065542299657),(541,103366375186484),(543,7121298996997542559784),(546,1044961021591625861),(548,8194885799888424430850827299790865),(550,72846082459334432886194312),(554,3468379739159299039239),(555,72846082373759442292351016),(558,13503521126143398363182),(559,70125113957525222973448232),(560,125907571548307),(562,215),(563,8560320688878599569460),(564,3579409816984144139623361319069662355600343046),(565,1035945575865450695),(566,38388006945207401125904416),(567,1035945575865442438),(569,7464521003396424211307206332121129),(570,17047691390),(571,99143871148963304418385990),(574,2576175538829538377213880067072041),(575,932355636938809479),(576,824250550828695592),(577,72846562344935913623519272),(578,136896043286552),(580,132503634845736),(581,15790984946377372188742),(584,633901771793504323041865416744),(585,479136350120297425260026517543042636890116),(588,8194407950801318875095517702299680),(589,15053020595190753755202),(591,8560325195776761331845),(592,1153060608935755995),(593,99141067694259250158682137),(594,15237690708907875033158),(595,614078711089700586282214195225),(596,17114554525),(600,114860939934234693262360653),(604,74960411407617964272287784),(605,628946386297930151885222052014),(606,123708884222109),(607,1085491220019945617),(609,21103766337811040899765554716277588012),(610,3579060206902842753046),(612,103371644043204984465768470),(614,57430765657760713921446034),(618,13209409044479287631951),(620,15938558893469087686688),(622,4685981949314176983088),(623,1013416029232005144),(625,128452427041132916653998094),(626,824242853374230568),(627,9298280541413594177588),(628,1148554260529291457),(629,1153058407227531316),(630,1139547611096883240),(631,38387896273750158727315488),(632,67102393526067036201074820),(633,932349587209011350),(634,15385134050510213914643),(635,420610109544294033325885302574594197520437),(638,314473646016451016044577366048),(653,4103510000577356596779294784278745862937903148),(654,2271892347914856037619194541916176),(655,123709689569481),(659,123709689569425),(661,1387177408666705940),(662,28135300469020532069232304747031250388287192449030),(666,74961813094416700242567209),(672,33853944789828779494457388),(676,1416251145350903116102499759410182019317178372),(678,67102135204090511493201960),(682,136345952182359),(684,14093884498193162969135),(685,1540298698364862486),(687,18135842811234582790307848),(688,8892235973168259457064),(692,1860040528415645746),(693,574460400068223070638363279400),(694,101709120864280),(695,124826092304153396034289690),(696,77380144799411770893017245),(697,9445818456959176261792),(698,9408979024647776108616),(699,999920078253367430),(710,10920963413135516311560),(711,307041169708493860410606764060),(712,31243031957005462884253126987209399862195376168985),(713,1153061707440529568),(714,34156213151735781605679149),(715,1153045214631919776),(716,9445818456958505066656),(717,2398346968101550194705),(718,139103120875677),(722,6789090951241090170896),(723,55617340003327623834951720),(725,16980353230),(726,72845344517513890667569192),(728,1657456617690325089),(729,8377090783555639188407467368964169),(732,122408425186410819356295234),(738,72845824349043035194138760),(740,567642165837541605569224058171043128639508),(742,140202833739933),(743,905324690909896839),(744,140204377366732),(745,4169428075403597389832),(746,9408771827179080302737),(753,1117002668414541833),(755,6789122479188268449832),(757,1026875694917255192),(758,15100780596),(763,1711436584052023349),(768,37783433282878050243330084),(770,255944746921214765512029718413402192626781014425149465),(772,18610672720312785016853357644136726537),(773,80274080735272),(774,1260136400556413822885832252738319740590768132),(775,84122639941766),(777,74962293128645767057440784),(780,72845824132859806914510888),(783,100066095472764),(786,487301963791058876397327453678848872620036),(788,14500127188533453094978),(789,14610384314609596538926),(791,57430876266165912873386128),(794,7637807833260030664854),(796,419248647505930095806747381927993737068585),(797,15975173130948329078804),(799,8892312514568165326888),(800,76473708761174323391340644),(801,16644497510),(803,84566322181403751128929602548857719520970731082162196),(804,240211040135984216050200990290960186704831786275512340),(805,100615851131012),(806,31133566403657354145243156),(807,1035909834756816920),(810,1026902635367858200),(811,1143996227424321560),(812,589390163151597349977310011418315700977670),(820,55616380669045303128768657),(822,41408107677786795868889108),(823,15053101672080754704428),(824,9150665994296005156937),(826,1139543211977179341),(829,1117014767204663453),(830,3579091728798478139409),(831,1135039063399170237),(832,38387453493361539474481184),(833,105015642824869),(839,3468379716618840866835),(842,1153027620096901265),(843,58035486826496356852596788),(844,140203907473601),(845,1153058409375342632),(846,136905372475432),(847,1121528813467541688),(848,107599010140683813456879657),(849,1144045712428351662),(851,623990695286736554524389654569),(852,614078711089628541882651115545),(855,11363757328498583478292),(858,232759023736076107085114449942),(859,1657456611449118793),(860,762608847633171727719290216468),(863,1144050660901716065),(865,614091105309879644986851598476),(866,1153027619828400285),(868,15100780691),(870,106115557081140),(876,1135037413527888044),(879,9445746381770670342316),(882,139101174472878),(898,139100905914420),(901,106115355779217),(906,101166747983924),(908,125906430500916),(910,9445881505703014105245),(911,7748194943147316844747545991725117),(912,12819292332),(913,67102135280663800793243798),(914,4612167959117216260137),(915,140204713058509),(916,1153060607928680605),(917,1153060607593136285),(919,9408960997607634895005),(923,8191178622027387027601),(929,4612122911576070422557),(938,76473450484232698465886397),(939,8191210140627708854419),(940,1769950938648330244),(941,1787965337157812228),(942,240188780772654411993527296020),(943,905324690440110213),(944,1823994134176776196),(945,3318039),(946,1842008532686258180),(947,1661881595122647120),(948,15385147558008749203476),(949,3514653),(950,1445717610041311280),(951,855785096552194183),(952,51177306242105847302383458256748224518),(954,1153060607593136180),(955,140754468323485),(957,3318031),(958,3481873),(959,828746454008995892),(960,3252501),(961,1612345298225864751),(963,2150158270771006118223134326931462),(964,9335043388883103547537),(967,3449113),(969,3514649),(970,3547417),(971,1139543209829392537),(972,3318043),(973,8892344059559316529305),(974,132503634845841),(975,1855536379099480096),(976,1153054008711512221),(977,1153027619828146228),(978,3252517),(979,16711598206),(981,3252519),(982,9408979020803647176861),(985,3449129),(986,3481897),(988,3547433),(989,84122639867944),(990,14352044320389790793794),(991,1783483730447679532),(992,14499618272979467206722),(993,1819512527466643500),(994,1842030525603495980),(995,9187491980684071280797),(996,8117414171977224265861),(998,29319919505397767626555414),(999,136352395370649),(1002,3547445),(1014,3547457),(1015,3219805),(1016,279807698323495988993156718633),(1017,3252549),(1018,279807697917627077077349171217),(1024,3481929),(1025,3514697),(1027,14794766178158820032578),(1028,14942340130748496445506),(1029,14610298737421724516418),(1030,4685981958111276752969),(1031,1878068121400131634),(1032,28412966809682178847457300),(1033,106115154288692),(1034,96718677764131256136867865),(1035,12282208403),(1039,3449175),(1041,3514711),(1043,172882219891467661308025227170367557402663),(1044,262472305979671133941301526556),(1046,12876304794493026664514),(1049,96722920826060015942467609),(1054,3514721),(1058,3416421),(1059,3449189),(1060,3481957),(1063,38388006895683748143300637),(1065,3449191),(1066,3481959),(1070,37783433305411991298613273),(1072,38388006967746293205024828),(1074,1013423728363749521),(1076,33854018585804027250196524),(1080,3481969),(1086,10537312390),(1087,51177427936563469212387987540404125700),(1089,51177427936563469212387987541813526534),(1098,51177428023221085793878941840464576518),(1099,136354073264332),(1106,88520953921552),(1107,1116993323170717828),(1120,279807698323392388059114111008),(1122,21104029996757999467943174895263260718),(1123,438269161471225461044219682833),(1126,314474553079777631738687881296),(1131,84672462872628),(1140,38387564223370526038982704),(1149,125908846420020),(1150,16711975012),(1151,38388006967746293205286953),(1152,633900262407274882162256085149),(1156,106115154256008),(1157,139101711081605),(1159,38387564200851427920691238),(1162,11363685274753373151252),(1163,101715093749800),(1166,127558717841460),(1167,1010196854899879905402200621122),(1168,874016801191287242531287539721),(1169,13577312605488041173069),(1172,9298280511169976664088),(1175,314474553079777614144354091049),(1176,11806208974137992618001),(1177,13245217148622694719493),(1178,255041944922882352690147565590),(1180,9798992004),(1182,269902968640626434001976442908),(1183,5030535291636561665014521515900981),(1201,479138177808791629520348145693450481958940),(1206,869294795519819792),(1212,103366442131508),(1214,19647258416744840498020384),(1216,2576175538225075449395465035399212),(1218,864791194482745397),(1220,34155733401252737667211269),(1222,136349240836228),(1239,1157562001754161216),(1243,2576175537922622588514282166984740),(1244,4612194980714175078429),(1254,14093884498193834369086),(1258,15385071001762416197637),(1262,12618036868861838114889),(1263,12618036870511105556559),(1264,8377105639140408215795171444056137),(1267,1153060608935690441),(1268,1720444885033271358),(1270,34156213174253781957345348),(1271,67128589915629615827394634609185783828),(1272,28412966809682178847457288),(1273,3383639),(1274,60450460408816211336028227),(1275,31133308234815862963617800),(1276,3416445),(1277,3121505),(1279,37783433323428041827393568),(1281,77380587588826831726772276),(1282,15385071001762416369684),(1283,1540282755446104086),(1284,3383679),(1285,314474553079777631738687561757),(1286,13489971252),(1287,3121521),(1289,11363757328498918924313),(1290,11363568183911840456729),(1291,279803767727882993844539785224),(1292,1013411081497002120),(1294,869295893421146248),(1295,1000352270494106844472881258528),(1299,14765203508),(1300,136350247157824),(1302,29319919527919614859722784),(1303,1157562001888608320),(1305,38387896273767753061204000),(1307,33249260523596731722121289),(1310,1153022671891005480),(1312,2892097),(1314,123708212748441),(1317,15101173961),(1319,314474552489441271389002047513),(1320,140204712927420),(1321,38388006967746293205008422),(1322,108099036648620036),(1323,7010469897823791005838),(1324,1153058409979388088),(1325,86321931657268),(1328,38388006967746293205008432),(1330,139102986403949),(1332,572019282264440880),(1333,8486011239493997764656),(1334,136349710721076),(1335,262470492037476332793191841836),(1336,103366442246196),(1339,2150190453584585897409895756611588),(1340,140754468184116),(1341,16979828757),(1342,314470321470415540720478142508),(1343,3416373),(1345,10201579544),(1346,140204444491933),(1350,140752589643936),(1351,1013396238090027144),(1352,3383655),(1354,1720444883154198590),(1355,7010483406423381401742),(1356,1148550411231821977),(1357,38388006967750141026107440),(1358,38387564232372776082063408),(1359,9445746397715199426717),(1360,5192774759006483017719016221106277),(1362,812186593374793230411010482246),(1363,703187724824897537175839735820),(1364,1031430429889372212),(1365,37783433282875301464145940),(1366,279804976653788186213557207060),(1367,14020097521897922011165),(1368,112713432014996),(1370,905307647808536721),(1371,51346624230808135353569145714945564725),(1374,136901613223960),(1375,136901614051380),(1376,2576121063724821755389052287680544),(1377,38388006873149807692054560),(1379,7416419867934143488133),(1380,2629929),(1381,11806425149670160539665),(1382,5152286703870634715870868393869454),(1384,127558718398628),(1385,1445724208050700348),(1386,1153027620096893081),(1387,3449161),(1388,29319919473868721810046984),(1389,29319845686892427106058248),(1390,29319919473868721944264712),(1395,123314603042287727034376258),(1398,37783433305411993916276796),(1399,11990861078954968186946),(1400,37782916814576383022219300),(1401,12618144956902162448454),(1403,13134545706772720951337),(1406,1711437685778513980),(1407,309515538777373061912037949457),(1408,10330469437794794242065),(1409,29319919527907518889558048),(1410,1080989267109322861),(1412,19647332235247982129446932),(1413,37783101264009320020279328),(1414,37783433305411993916112928),(1416,37783433354935644885319712),(1417,37783433354935644281241632),(1418,14020088513050473668653),(1420,279803768023161519357078847496),(1421,1950076232515354632),(1423,12987016787982039646225),(1425,99135717629532080812924953),(1426,1153060608935731401),(1427,8892402627796626964589),(1428,1711436586065436741),(1430,99136086609449551411879961),(1431,15385147566807593812028),(1432,1711498158918287452),(1434,34155733486834876428845064),(1435,12101573072442572193860),(1440,14899962013),(1441,15101100189),(1443,32644723813294625893433412),(1444,89464680070542517336350758),(1446,101166680801332),(1451,864776896871931929),(1452,314465182133603519358027694100),(1453,69219120623130597913763988),(1454,14508622630536774728990728),(1455,12986944728738600034329),(1458,19647258394216945212899348),(1459,108203546837467422681391177),(1460,1720444884026638387),(1462,3122248619648405961909656206986831367122337798),(1463,10330505473189352775685),(1464,1212509),(1466,1013423726082072711),(1467,10330415389651463372805),(1468,18135842811238431282331656),(1469,990895282853224595),(1470,62870636653085369849487502),(1471,126035128835757662777286697),(1472,15790975927630359339028),(1473,24181209932196912868540424),(1474,72845455256526777952116878),(1475,125908846542981),(1477,86321730322579),(1478,1540284404982276118),(1479,14020088513050473963580),(1480,76473745654672370307825840),(1481,1393940871415209480194240137420358345258434585),(1483,828746454143213704),(1484,828748653367836820),(1486,14020097521898996146268),(1487,14020088513050473570349),(1488,12986944728738600427593),(1489,279805582297442758076450619465),(1490,9298240004618901397700),(1492,112713432015001),(1493,11806353092076122742801),(1494,76169411045734636842025012),(1495,38388006967749042118574128),(1496,38387896287284599256899625),(1497,15385575404921151725609),(1498,4612122919273859915805),(1500,11806479192864883712025),(1501,14130701413051953504329),(1502,13490135173),(1503,14499438108649850052614),(1508,15237506057473788264470),(1512,8892267488468502978696),(1513,14093884496544566927454),(1516,108210667235642776568061984),(1517,10330361346456203501573),(1518,886468435086330460110831534102),(1519,1715962174986035298),(1520,34156213124710336557350944),(1521,34156213174254881468710950),(1522,1000352270494138392211066626080),(1525,34156213174254881670037540),(1526,111234309995293603084910637),(1528,101166076862516),(1532,120959769223302),(1533,9445818456959444705440),(1535,10268778629),(1536,101165808427141),(1537,120956547833989),(1538,124832438024648248009498664),(1539,11806425149670160670752),(1540,1010270297401675909507230244912),(1541,9445818456959444689053),(1542,2398315440155648008200),(1543,140754468741308),(1544,104466222637213),(1545,544727772133488835955274227729),(1546,1153060609002873020),(1548,15385147562956551528489),(1549,123709957996701),(1550,9445818456959310045329),(1551,13208364209365737611302),(1553,74961075566961964667256977),(1554,1135012671898640540),(1556,38387453479834795660148768),(1557,314470925933311835585707646984),(1558,1612349146651205670),(1559,1022594089789506730268404990039),(1560,13577375657532561612848),(1561,8191183131675536392342),(1562,1153027619761283225),(1565,13208332683068834390054),(1571,16980385940),(1575,1720444885033402430),(1576,1135007172125007933),(1578,95044101629423264749338153777749519144639299129180168),(1579,15385147558008749203492),(1581,307042076661112988414421516332),(1582,38388006895683750760792096),(1584,12987079838376621506589),(1585,139104395731101),(1588,10268893316),(1589,14765236276),(1590,16979828788),(1591,15089733919008555704326),(1593,16980222153),(1594,2031702),(1595,14942159953224739758086),(1596,1909596069181636702),(1597,13208440776058035019846),(1599,7121289989798958989364),(1601,13134644792563942072388),(1602,14020097521898996146236),(1603,1802261),(1605,20771337599841348607198328976205774877),(1607,1261089811427696648),(1608,1032472520945181810018459394054),(1610,37480832969660160073408558),(1611,2804229396311583113222),(1612,180758892735805324996622098452),(1613,2080894),(1615,1459210814321369092),(1616,1639378441399312433),(1617,1603340847884836932),(1618,65803925514002631188525785215066701853),(1619,1153060608667033652),(1622,1382790498151249048521751127997607798269591556),(1623,210015244607582),(1624,519972560299795235629690440237428496515116),(1625,240188780329932554224498057238),(1626,12101424440460527869977),(1628,11806488233050628382752),(1630,19949194611138482535448580),(1631,869295895434543239),(1632,2398261396959851085841),(1633,8560226109435851899015),(1634,10920927381589449711621),(1635,14508622630536774728974344),(1637,37783101291044111051563044),(1639,1153060608130384072),(1641,86322065752196),(1642,1044945627757215825),(1643,14905446628855839596585),(1644,9445602263833748308020),(1645,38388006895683748143276049),(1646,38387896201692564689485856),(1649,314473645684265489936201023517),(1650,1333157301674344456),(1652,38387453493361539474243616),(1654,140754468438109),(1655,139104865722574),(1656,309519165702432888233877053493),(1657,4612235513113841639501),(1658,9445818439365111021713),(1660,125357748551812),(1661,125357748543540),(1662,623994625845600194305648066696),(1663,86),(1664,2398355975300804935697),(1665,38388006895682650913603616),(1666,29319919527907518755242016),(1668,4612122919274396909628),(1669,1603336999258169389),(1670,1153054010859167904),(1671,11363757328497979400217),(1672,29319919473846178935898120),(1674,2576145825246059577589428860092448),(1675,37783433323410446352719904),(1676,8560226109437932347527),(1679,999920074092650643),(1680,115154353777909426801123369),(1681,1720444885033402462),(1683,8892267488468502978700),(1686,1753174),(1687,16711860310),(1689,139100570230836),(1690,11806479192864413949969),(1691,15385147569556372815908),(1692,1121528813736173752),(1694,7674638256168252850309),(1695,11806208974138261053457),(1696,14020088513050138124341),(1697,37783433354953239218593817),(1700,12986944728737324933137),(1701,14698127508),(1702,905324690909896837),(1703,1116978473857425461),(1704,828750302635278483),(1707,1153060609002873052),(1708,255044968012293734397047472136),(1710,6789122479187865673780),(1711,55011880739633654970171457),(1714,101165338599559),(1715,14093884491596093440062),(1717,4237311749177297981555786200275051154778791982),(1718,828750302635262087),(1719,309514329740872988338164072470),(1720,9408924951217289167001),(1722,15237474527328594370598),(1725,1121506265894813760),(1727,16913473660),(1729,465523892125557326400555437718122614956036),(1731,38387896287284599861264464),(1732,761925),(1734,15369732297),(1735,314470925933311835585707712529),(1737,1855527031841275912),(1738,4612122917624860950560),(1739,1603340847884836900),(1740,262473514794756239832709087236),(1741,37780887443024900887068680),(1742,8302034753246813429788),(1743,4612194980714980483113),(1744,136904298659964),(1746,9445818456959444811977),(1747,120959769223301),(1748,1013431976714698897),(1749,1148550411231920273),(1750,9335137992517187502225),(1751,8301967182757513920662),(1752,9445746389467654258838),(1754,12986944724889437282336),(1756,15369576596),(1757,139104060145821),(1759,1950091627557437460),(1760,139104932602013),(1761,13171538247721515458585),(1762,1393940871747516479141375800033539079272562696),(1764,16711139395),(1766,11806208975237504278545),(1768,125909182554260),(1770,1080994217999245484),(1771,1139543212447015076),(1772,38388006967746293205090369),(1773,140754468831457),(1774,1153054010859290831),(1775,10330505479785952755729),(1776,1153045214430617760),(1777,12987016787982039588881),(1778,16979828889),(1781,138554573168781),(1782,1013430876330598560),(1783,1712333),(1785,38388006967746293205286972),(1786,1032259),(1787,14765236377),(1789,13577312605486631624745),(1791,72845344589573134576918664),(1792,1139547611097276600),(1793,9150634525732254580777),(1794,11806353092076257116189),(1796,3568538477255042852988783921808678113652244500),(1797,314470925933311835586848563217),(1798,8892375602350102446216),(1801,67),(1802,16711745608),(1803,2039875),(1804,72845455346594921403482248),(1806,1013411083510292628),(1810,4612122919274396745760),(1812,309519165702432890982991708228),(1814,15053034108739421585474),(1815,16711385116),(1816,1139547611097506012),(1818,96725429056282854917644313),(1820,309519165997544756919495245870),(1821,125909182521497),(1822,1720444884026613847),(1823,62266801009150399167463567),(1826,4612235510914549817373),(1828,828762948495523990),(1830,13577366650331427348521),(1831,136900204765236),(1834,14093884498193632993367),(1835,13577312601638340780073),(1836,29319919442341872734969864),(1838,10330505473189151449105),(1839,103366625956788304536084501),(1840,14647043593583743614985),(1844,307041169708493862060008423452),(1845,124834577955048838641868832),(1848,9335137996365679403184),(1852,1117003217700716560),(1854,1153058409375014964),(1857,10920936384940078211079),(1859,136902083592256),(1860,16711680064),(1863,12618036865012607426579),(1864,309519165702428384634585186336),(1866,13208364209366677250121),(1867,1324083581899038729),(1868,1540282755445891091),(1869,12618036865013211799574),(1870,10330469431197724491796),(1871,8301904129062719357064),(1872,9445872508401713160352),(1873,38388006967746293205270608),(1875,120959433646132),(1877,8302021207809422663822),(1878,2576128491667288936085707345477676),(1879,4686036004053637881904),(1881,1585320401457225760),(1882,16711598182),(1883,2039910),(1885,1116979029519540358),(1886,8276094660117651752209828521984032),(1889,16711352344),(1891,1085491219013312672),(1892,986376289861664908),(1894,2039934),(1895,32038674249289998237229062),(1897,16711139430),(1898,262474421489161483201370275844),(1900,11363649242107862130708),(1901,2089208),(1902,8744747577974843482260),(1903,100616321048628),(1905,119687567288493311217205314),(1907,14832746653),(1908,10920927384338698674184),(1910,279808000370424893023302664236),(1911,12101528030949210136644),(1912,11363433067675876794373),(1914,1013431975908999325),(1917,15089914069593136472110),(1918,124826276812127629019258942),(1919,97020982960991158001016894),(1921,119688342114800850189107244),(1922,11806353092076257017881),(1924,4685981949314176983048),(1925,33249260523574189116170278),(1927,15237474523479968129046),(1928,124826276857168573766492198),(1929,4612194981816908029997),(1931,38388006954235494054682697),(1932,12987079838376689066064),(1934,108505778346419773397311553),(1935,869295893689606294),(1938,11363649245956354228265),(1939,4612194978516762591264),(1943,1387177408666705956),(1944,14093884496543895789647),(1945,12618144960200965808201),(1947,2150098845719447346883892655210500),(1949,1720444884026400827),(1950,1085495067304075400),(1951,12101424440460393652249),(1953,1148550411231764633),(1954,15089828501747556081668),(1955,1711436585125765173),(1956,125908846583941),(1958,14093884498193834369118),(1959,1657386792661942317),(1960,12987070831177568067609),(1961,172881056634404904272801227475779668123673),(1963,14905541226988472623148),(1964,125908846616709),(1967,12101501001654193168401),(1969,14020088496555651866684),(1970,1612345298024652847),(1971,12987016787982040137801),(1972,32154218092820564943392167222132992806042644660230),(1973,1139547060267901129),(1974,14020088513049668362285),(1975,89471357796387604540751878),(1976,10920981420936351916049),(1979,8052809885368284702762095335383058),(1981,93091014645392451370721300),(1982,307041168638452088749129302044),(1983,11363649248705133256724),(1985,11363487112520941248532),(1987,3468379716619109343251),(1988,7305658333200229924999),(1990,9335137992515777699993),(1991,1139514621787897884),(1992,7121267459154894831764),(1993,77379554481075717402075318),(1997,855785096552431751),(1998,17114792038),(1999,1720444885033271343),(2001,16644497534),(2002,13577312605486631723077),(2003,136351724003460),(2004,136354543149262),(2005,59243416400319521383055493),(2006,14020088505352482988085),(2008,14905446628856040955950),(2009,42207532655818064223487422742362464392),(2010,1603338098971279396),(2012,2150175606465101724096830399414301),(2021,11806425149670295044143),(2025,106115087212640),(2028,124826276857168573095288894),(2030,13577375657532561162287),(2031,139104932864188),(2032,16979828883),(2034,19647332235236435579535368),(2035,1148557009912299708),(2036,12655038453846748413990),(2037,3209972179399069605907),(2038,136349710737557),(2039,136349710737540),(2040,1117016417478754461),(2043,136354543165644),(2046,10330505479785952739345),(2047,1139543212245655772),(2055,1139547611097530552),(2058,34155954870289456265691158),(2060,136899399237656),(2062,614085362469514625425823998102),(2063,24181209932196912868524040),(2064,1148554259522642124),(2066,70126184003803232857030790),(2067,108203546837467422882717769),(2068,2150158273491163044391430960373764),(2070,2576128482599459764183561348112390),(2071,1121496923066540180),(2073,1878091761571389541),(2075,314470925933311839435676106760),(2077,9150670551779823460556),(2078,34154847921514998585786385),(2081,15348154995619142377510),(2082,14765236371),(2084,89162190343223924555874370),(2088,628949710696188990089914540102),(2089,172881056005580874663032708443925809012742),(2090,6815127335798129937043955002908697),(2091,2031847),(2092,2031718),(2093,314470018906806646047871598609),(2094,77380403053827703516528797),(2096,1116993319412162647),(2097,4169459609949992132625),(2098,314470925933311835586848497672),(2101,1932095923027591238),(2102,16711991398),(2103,1121524412534521928),(2105,1612345296145604655),(2106,10330613552982870097937),(2110,136902151184436),(2113,1117003218775326857),(2115,8191340761509577040022),(2117,1040442027123286151),(2118,9150409305613543809165),(2123,16712073328),(2124,1153045214430617801),(2125,828762947488784520),(2128,15100780697),(2129,1153060608197370013),(2131,1121496371297132655),(2132,10330568516987066195975),(2134,123708548292741),(2135,180758892994059742028555821076),(2136,9150274191577006022788),(2137,1000352270494106844472545738784),(2138,136349240819719),(2142,125909182669001),(2145,828750302635262084),(2146,136902620463176),(2148,10367642179909597126688),(2151,1116971875176751113),(2152,2064508),(2153,231),(2154,8560226112736668483719),(2156,14093884498192760496175),(2161,1013431976714641553),(2163,13208377720165357707305),(2167,1000352270494138392211066683424),(2168,99139185689483229163495449),(2169,67132261031769992436841700808414363654),(2170,14905446628856040898589),(2173,881497936505247464562423439365),(2177,96725429056282854917668884),(2178,1117016417612931269),(2179,140754468479133),(2182,1013415480079679516),(2183,125908712800453),(2186,106690655276233193636855816),(2187,16711942240),(2189,2150098845719558013830939430526982),(2191,1540300897656692758),(2193,14130777953351474946080),(2194,7674566190327542120583),(2196,139104395993248),(2198,11843381705806361255968),(2199,16980336836),(2200,9150584980637319004314),(2201,819740897645371413),(2203,1589839394113216572),(2207,72845455396146612939227281),(2209,12986944719391476154397),(2210,11806488200064071442464),(2211,108211847827263496127111200),(2214,153823748218492402459968619448435975823366),(2217,13208377720165559361615),(2218,11806208965891655467037),(2219,68916298890444174362026125),(2220,140212620182001502745039476981978791936025),(2221,12986944728737727979552),(2222,42207877481547381159018757182532493448),(2223,614090803742624650713156321413),(2224,8276094662233603991441753449431069),(2225,1010191112170163810792387452994),(2226,14093884491596093415511),(2229,107598382906348208862437427),(2230,8215069155850157857294708054753286),(2232,973058653721318497156032217154),(2233,1044949476249731207),(2235,12618036868861837647879),(2236,15237506057473787895815),(2237,139104396026081),(2238,5984004101564573910334227410468870),(2239,2292152471877090238220027570757657),(2240,141304224686144),(2241,594280739471172763566899650624),(2242,17114644582),(2243,53173338968778835835357546122576109593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711946 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c0ac90fb1e89 0x255c1a78c2f0f16 0x40c2c1857d0936 0x16f44e5898b03a2) (w 0x60e2fe84651346 0x39a425b84b313d9 0xf9c21f424b8b1e 0x30b44ab812d0476)) (q (w 0x226c40f8853223e 0x268c4ec868722ca 0x60c12542d788ca 0x1c4d689cb1316) (w 0x60e2fe868713ae 0x122c367882313bd 0x10fe2de8459031a 0x26b421f82d70305))) (q (q (w 0x268c4ec89d7000e 0x60e00089bb08ca 0x29fc5048b691db1 0x202c7bb878d0f16) (w 0x74408185830d1e 0x3df216bc5bd0496 0x32445f6831b21ce 0x2114407885310e2)) (q (w 0x226444d889d08b6 0x159c2be9165031a 0x60c16b84950dee 0x26ec2de85fd087e) (w 0x270c00089ad0d0e 0x262c4eb90d3000e 0x268c4ec88db1396 0x60e238897108ca)))) (q (q (q (w 0x211427a90fb0ec9 0x116c2ef8ae70f2a 0x17f46c388a11132 0x262c4e18bd3031a) (w 0x15ec2de86f11396 0x197423289a313b2 0x274400089bb20ae 0x45e4120862288f3)) (q (w 0x1eac6b588871522 0x1ae453744b59016 0x35ac44987d50a56 0xa3c3e48fa68983) (w 0xec420c83070e46 0x11a183c3e7069e 0xae453044cf8df6 0x40c1d484c114a6))) (q (q (w 0x197434386f11052 0x12cc25789ec8573 0x272c4c582b8895f 0x1a1c32e85fd095e) (w 0x170c0c642b993b2 0x203a260c6f108b2 0x37cc44c884522d6 0xae42e0856722ca)) (q (w 0x26ec32e85fd0982 0x1bc423289a3099e 0x60c23c905913b2 0x2ce46d89d10166) (w 0x2ebc44d88530f05 0x1bc42de8e55096a 0x13042fe865d0d0e 0xae60bd828e8307))))) (q (q (q (q (w 0x170c23cc82d0b11 0x114c40683bb0aca 0x272c4c5899b0682 0x12ba267c6871346) (w 0x16f423c44af896e 0x40c4f745338aca 0x202423c81d70736 0x2062125c4af0496)) (q (w 0x76428c818b0fde 0x2f641608f0507fe 0x30b476783d905ca 0x203c42988710636) (w 0x226c44e845b0fda 0x45940c688a11132 0x14cc12586f70ace 0x1a1c2fe84af0b2a))) (q (q (w 0x122c367906a8317 0x11642e18479831a 0x13d40aa82648acf 0x226411f87b9108a) (w 0x1bdc8b28f0b1142 0x62c12582f10436 0x165425785670a66 0x11c400089bb0bfa)) (q (w 0x434c4e18687099e 0x11944d189cb1316 0x284a125c9d911b6 0xe740e781030c8e) (w 0x20341dd85651052 0x1a1c27b834108a6 0xe744e5898b1386 0x236c232899b1346)))) (q (q (q (w 0x2764059824b20ae 0x12bc25a43bb93a2 0x270c34385fd22ca 0x11944d189cb1316) (w 0x221c504865d0de2 0x255c37489d9190a 0x221c3f68a09057a 0x26ec6cf8c851126)) (q (w 0x27641ce86fb008e 0x2cc12588db0776 0x32d43b843bb93a2 0x15742ab80490dae) (w 0x266c22884ff09c6 0x11c23289a31316 0x2b5c58a8b8f1376 0x226c44e89f9103e))) (q (q (w 0x170c0118d231132 0xe7437883bb0d1a 0x262c059824b0df6 0x27644e888db1396) (w 0xca2011c4651346 0x3fa43e5821f18de 0xf6c1a782bf185e 0x359c36886f912ae)) (q (w 0x26b42de898b17a6 0x268c4eb8971000e 0x884197404988ca 0x87c74c8c6f0eb6) (w 0x228444d87d5103e 0x2a447b240b38b7a 0x1be479283db0f96 0x2f4c6b380490da2)))))) (q (q (q (q (q (w 0x26b42de898b0166 0x268c4eb8971000e 0x2d7a024c5fd08ca 0x9fc61783ad106a) (w 0x9bc4ab83db069e 0x1f5c2de86871ace 0x272c4c588070fba 0x25c400389ad087e)) (q (w 0x74447a424b93ae 0x20f478c85e507c2 0x26b42de824b113e 0x92e4eb8971000e) (w 0xf6c17082bf1e15 0x16f43438d6704de 0x554650826484df 0x3a0c1958d971e32))) (q (q (w 0x1ee43ea8845107a 0x9bc4508899113e 0x216c024824b0436 0x201c3de849b0fba) (w 0x17f44e5898b1016 0x266c00089bb087e 0x275c4b88007135a 0x248a024c4651346)) (q (w 0x308a125c50b0ece 0x63c27d8b7b0e16 0x22f478c83c50b5e 0x7440ed883d11ea) (w 0x4594519889f0396 0x16f44e886870dee 0x1240008007135a 0x16f400089bb0496)))) (q (q (q (w 0x1c14c89ad1336 0x1a1c01188db12e2 0x268c4eb90d31386 0x1264ec89d108ca) (w 0x73c081864917c9 0x8b47d5418f9012 0x51c7d3887d0896 0x1cda137c8170c16)) (q (w 0x23d4137c26f079a 0xf246c788bd031e 0x255c2da86871e76 0x266c40685c30092) (w 0x434c4e189d111b6 0x276423289a313ae 0x3920c7c98b1396 0x2b5c5f284a304de))) (q (q (w 0x63c450889b0fda 0x1244ab85b508a6 0x266c40685c31012 0x434c4e189d111b6) (w 0x276423289a313ae 0x1eba0c7c98b1396 0xa442c68737094a 0x2f9428d8c3101ca)) (q (w 0xc0445e87e710de 0x262c03c82f120ca 0x16d422986871396 0x266c40689570b86) (w 0x268c86989c311b6 0x3f64435427f88ca 0x316c7ab83c91fba 0x63c1cc838d1f62))))) (q (q (q (q (w 0x272c4c5880904fe 0x266c40685c30092 0x268c86989c313a2 0x63e4dd89d908ca) (w 0x200c4358fa51ddd 0x9fe28388571522 0x1f4c120879322f9 0x24d41948131025e)) (q (w 0x262c47a80e50206 0xa6646d84651346 0xa6408183d91611 0x16d413788f501ca) (w 0x382c45e880d12ae 0x274486989c31336 0xa6623289a311b6 0xbc46fd830110dd))) (q (q (w 0x9bc6a78298875b 0x189c31086d5075a 0x26ec0c7850704fe 0x16d422986871316) (w 0x382c45e880d12ae 0x434c4e180491336 0x236c4e889d913ae 0x15220c7c4651346)) (q (w 0x114c0c78e951266 0x236c4e5898b1336 0x268c86989c30d0e 0x1244ec89d108ca) (w 0x45e46378b08831f 0x2b2c27787e30da2 0x9be34381d905ea 0x16f44d685a121c5)))) (q (q (q (w 0x31bc87942998b6a 0x21c428c91770582 0x227405987d5103e 0x359c48788a11136) (w 0x3d5c13788bd0532 0x1f04404849b1032 0x11c44e5898b1016 0x1a1c00089bb0b2a)) (q (w 0x2ce23289a313b2 0x79c77a859d0a3d 0x9be2da85bd135a 0x126454e81dd20a9) (w 0xe6c1e488f504de 0x2cc40c8f57071a 0x272c4c587c11012 0x159c343859508e2))) (q (q (w 0x268c4ec80011376 0x143c46040b388ca 0x22f407282c185ea 0x26ec32f829904de) (w 0x76416042998002 0xeee7fb8da88583 0xb041e2c8bd0a72 0xa6412589ad0b42)) (q (w 0x26ec32f84ab11b6 0x86c81642998002 0xbd45f58be31852 0x1a1c2ca85fd03b2) (w 0x26b45fc8041078a 0x23d42d7826f0496 0x197c14c838d0736 0x236c4e580b30956))))))) (q (q (q (q (q (q (w 0x276434380011376 0x11944d190d31386 0x27444eb8023031e 0xf647e540b38092) (w 0x29920c7cc911d9e 0xc8447a8d970b5e 0xc6c0c7838b0736 0x634616880f08b6)) (q (w 0x44dd85fd0b2a 0x266c3f6884510a6 0x203445088991136 0x1bdc2e0854322ca) (w 0x1a1c02480b3092a 0x272c4eb90d31386 0x11944d189d913a2 0x2600488bc8093))) (q (q (w 0x28244f48f9f0499 0x96c61840b38b82 0xd141a7852d064e 0x8ec1ea907312ae) (w 0x307c4e6812d0daa 0x2f244388e8f16ce 0x27cc5488a0922f2 0x224c443888f0faa)) (q (w 0x1bc44e5898b0e06 0x170c2e084530d0e 0x11944d1899b101a 0x30ac27d8008831f) (w 0xc1c03c85d305c2 0x168c40685b5056e 0xa7a004c341135a 0x29bc1268e390a0e)))) (q (q (q (w 0x2446d425b8de2 0x255c12d84651346 0xea41ca83a711ea 0x170c514818f0716) (w 0x266c40683410b82 0x11944d189cb1316 0xb32004c97111b6 0x320c6cb8cf30052)) (q (w 0x26ec32e85fd1d46 0x1bc437d89cb008e 0x211c7a685c308e2 0x268c443888d1412) (w 0x11c4dd418f88ca 0x1bec0c78047973a 0x8c02490590012 0x11a137c9d113b2))) (q (q (w 0x9bc8b2889913f2 0x11944d190590012 0x276402486fb0046 0xcc767400993a2) (w 0x45e460f86d506ee 0x1a1c5b385b31e76 0x272c4cd90571386 0x2a443ea83fb13a2)) (q (w 0x282415e888f10e2 0x224c4ab87ed110e 0x1241ce802315fa 0x268c00489d911b6) (w 0x45940c7403388ca 0x255c01986e91386 0xe7457e88871412 0x276401180490012))))) (q (q (q (q (w 0x264e884651346 0x8e45e81db0d51 0x21144ea82cd1905 0xce32e81590f1a) (w 0x3bb444786f51ad5 0x328c4f688490d16 0x2dda023c5fd0cba 0xb3421c89d50f1a)) (q (w 0x19747898047004e 0x2676d8008808f 0x328a019d0150065 0x3fc013810b1096) (w 0x9e80a865d0066 0x131424d8c6f0825 0x108c0ac403388aa 0x2e0c24d806718de))) (q (q (w 0x114c0ee8d95098a 0x39846378dc48093 0x36542dd8ee30936 0x1ad2085c45303ba) (w 0x1e7a0c7c1dd0736 0x3ed2137c0e30a02 0x1b5c78742998646 0x1db4203429f8f16)) (q (w 0x119440889a28583 0x1a64393889685c3 0x74417085bd13b2 0x26b447a81ad0206) (w 0x11944d1800718c6 0x6b64b8800911b6 0xf6c30c86290fb1 0x56c295806100f2)))) (q (q (q (w 0x13cc06082b885c3 0x2e1469e8fa7131a 0x3b22060c529018e 0x106444b8fa701c2) (w 0x2c8c1a785ad06b2 0x30477385510862 0x255c40b82e101f6 0x22f434283d50632)) (q (w 0x436469189e91e62 0x227c0f284b11a92 0x1f544fc8801106a 0x27cc41188f50f2a) (w 0x2174412881d1042 0x272c4c585bd0256 0x1bc446d89710012 0x270c22981ad13ae))) (q (q (w 0x3864cd84651346 0xae624e852520b9 0xb862988ff70cf5 0x178c0ab829f1b35) (w 0x40c232899b1346 0x366c14f815a82af 0xc64103834f00f2 0x244d1810302ae)) (q (w 0x55e46d84651336 0x23d42d1874b0bf5 0x23d42d182b905c2 0x255c0ab80090e96) (w 0x25c407089ad1452 0x270c22981ad13ae 0x27644cd84651346 0x1242070d0571db6)))))) (q (q (q (q (q (w 0x10620abc3152302 0x3e8a0d6c1e50762 0x16140e882079a06 0x275c0d688f50752) (w 0xd3c1a2824502ae 0xf9c0968009062a 0x25c446d80e112ae 0x355a14fc4651346)) (q (w 0x22f467a875519de 0x26ec27d85130ce6 0x40c0e88295203e 0x262c8c08c6311ea) (w 0x255c1f380091396 0x11944d1845312e2 0x270c14f88db00f2 0x3b8c30242e19336))) (q (q (w 0x1d6c53f89f31002 0x14143c6878b0f22 0x2de480f815f0432 0x1e422983a903a2) (w 0x3145668736860f 0x33d406083b10782 0x3c5c01186850632 0x17641f389d90b7a)) (q (w 0x7944cd89a308a6 0xc8e47a88170dce 0x244e5898b060e 0x266c46d84651346) (w 0xc1c0818322860f 0x270c232800911b6 0x21042588604860f 0x29fc4fc89f31002)))) (q (q (q (w 0x1e343c587910f2a 0x225c074898c8647 0xa3a005cee70016 0x7ec0df80c502fe) (w 0x304773800b02fa 0x23d418c81ef102e 0x3c5c42e80230d0a 0x1cd44ec86f10b7a)) (q (w 0xa7c17089d7060e 0x266c00489c308a6 0xf9c0978131025a 0x268c46d80e112ae) (w 0x255c374846512e2 0x84c54886248017 0x2de43c586d50432 0x1e40e68e5d04be))) (q (q (w 0x12fa074c3a90206 0x3a445e88651f52 0x236c4e5898b11ea 0x114c00389d70012) (w 0x266c23289a31386 0x1d2c2b8901c82ff 0x7347638ff6839b 0x1d2c0bf85a30572)) (q (w 0x1d2c21086e90012 0x2400589ad1452 0x3844ab83e7025a 0x14dc2cc400b92e2) (w 0x14ec61140e18e96 0x26b451480e082ff 0x91404a842c81c3 0x55c3728fa7039b))))) (q (q (q (q (w 0x55e028897107ce 0x55c4eb8585040d 0x11944d1841b0716 0x25c41a7831507ce) (w 0x16f4427415791ea 0x1cd43a089d913ae 0x2447a81d102ae 0x236c4ab800b12e2)) (q (w 0x24e20abc4651346 0x55c40b81ad039a 0xd3c18a805107ce 0x2c4b880090ac2) (w 0x3254502415792ae 0x1e3428682df0726 0x41d46888cc716f2 0x744081821b00e6))) (q (q (w 0xe2c0308b78839b 0x7be29d8cf506e6 0x7bc45e90610399 0xf9c00486a513ae) (w 0x40c10d84651346 0x2a9a0e6c8db03a2 0x1cc6cb8f7701aa 0x88c42487930ed6)) (q (w 0xea43e887d316f2 0x7447f581031a1e 0x46040e640d58436 0x268c4c580d513ae) (w 0x25c400488db08ca 0x55c4e189570016 0x22f429d86c681ab 0x365c83a86850cb6)))) (q (q (q (w 0x282442487931caa 0xcbc3e587d10fa6 0x11944d188db0012 0x1a4424d41cd8436) (w 0x3b544f889b71e8a 0x76c03989ff1c4a 0x7be2de86f10436 0x7bc0bfc17f1179)) (q (w 0xe2c0e6810501fe 0x236c4e5898b083e 0x11944d181e50012 0xc3c2068c10839b) (w 0x7347d141e587ce 0x26ec1f387a103ca 0x318c4eb88170072 0x2cc53741cd8012))) (q (q (w 0x1e2c864839505be 0x76c83a8b79198e 0x136438f41e580e6 0x1ebc3dc8a090166) (w 0x7bc1ca8a7704c2 0x3fac4ff81e5020a 0x16f410d81db00e6 0x2ce2fe86f10332)) (q (w 0x22f429d83191845 0x73439a89d90166 0x23d4631881713ae 0x262c01c89bb01aa) (w 0x25c400488db1396 0x268c4e189570016 0x255c374815708ca 0x25c4004800b01c2)))))))) (q (q (q (q (q (q (q (w 0x27cc50a89dc8017 0x2ce3c6878b14fe 0x20d431d8f571df9 0xf7c7308ca51082) (w 0x7742de80b302be 0x24d409781310206 0x272c4c58fa30167 0x236c4cd800b12ae)) (q (w 0x375a06ac4651346 0xb641a282d104da 0x24e41fa82450192 0xebc7ac86411f4e) (w 0x3262d78fe10bfe 0x3b46ff9157225d 0x78c27d81950b8a 0x26ec2fe802322b2))) (q (q (w 0x266c229898b0192 0x8e4ab8fe11346 0xee4064c3f11821 0x255c01182ff0912) (w 0x8e0ee89a30b7a 0x276439385d10f59 0x8e4eb85af0046 0x31bc037842316ed)) (q (w 0x160424d80331e8a 0x16f468184fd08aa 0xce1ce81dd0de2 0xfca070c1950c7d) (w 0x23d40118d950066 0x244e5898b01aa 0x236c00589ad03ba 0x11944d189c308a6)))) (q (q (q (w 0x1d72011d0571336 0x1414734849b18de 0x3ccc32c882482af 0x27c456e812f02ae) (w 0xd0c22985bd08aa 0x3e8c0abc1dd00f2 0x434c4e1895701aa 0x2c4d189cb1316)) (q (w 0x26b446d84651336 0xff41f940d58046 0xe744e581dd1726 0x35423289a3135a) (w 0x2435288db0016 0x270c4c5899b0046 0x5dc00e4023a0ae 0x17041eb87990ec2))) (q (q (w 0x1b9c71a89d91eae 0x1e4c4ab8a7f0fd6 0x3f94098812f0f1a 0xe6c08189351cba) (w 0x270c4cd89cb1316 0x7642f189a321a6 0x16842da8dad117a 0x236c004802308ca)) (q (w 0x302c480401d8016 0x168400e88f50b3a 0x16d400480230e7e 0x28542ab401d93ae) (w 0x1e343c58a7f13e6 0x1a8c0a48ff681ab 0x3bc18b8dad17a2 0x22f403081f10a7a))))) (q (q (q (q (w 0x1b9c06a8e5d02be 0x23d4072810312ae 0x1cfc2d088db0016 0x270c22980090046) (w 0x11944d189d721a6 0x225a077c01d1336 0xae433a8ff70b3a 0x1cfc2d080ef0293)) (q (w 0x3be4eb80090046 0x39408180d502bd 0x2c23289a311ea 0x16840a4417791b6) (w 0x3bc03c81770e7e 0x434c4e18453003a 0x266c00489a313ae 0x7601188db08ca))) (q (q (w 0x2bf415e8e351915 0x27e41ce85c10b86 0x1e4c3f5878b1412 0x1e3453f81030a56) (w 0x272c4c58fa301df 0x11944d188f512ae 0x526005801d11b6 0x161c5c0876b0335)) (q (w 0xe742e085c31016 0x3b40528fa302ef 0x7c429e83171cc2 0x57c45e812f00c2) (w 0x262c0a48e5d02b2 0x8c4cd80091396 0x268c47a810312ae 0x7446d846501ca)))) (q (q (q (w 0xa5c3e241498016 0x36ba0cdc4071c5a 0x38b458841cd87ea 0x1c8c1488f571586) (w 0x12ac5a08897039a 0x4c47a287610936 0x5745bb80ff025a 0x236c4e5898b02be)) (q (w 0x255c01181e7073a 0x7400586f10b6a 0x11944d185c30b82 0x32e415e819a839b) (w 0x28243f58afd0e02 0x1e343c5879313f2 0x262c37885c3039a 0xe7423289a31396))) (q (q (w 0x1c8a0cdc00b003a 0x14f41848bd11f4e 0x66c03085e308ae 0x236c4ab86e713b2) (w 0x5240f385b50012 0x2d0407041cd8046 0x1f12070c009102e 0x14ac716829b057a)) (q (w 0x1da40a28a090fd6 0x1e343c5879314fe 0x7961ce815b0abe 0x2b639b80ad0a99) (w 0x5242da80e112ad 0x236c0e681d9117a 0x3bc0af41498016 0x262c47a80e50206)))))) (q (q (q (q (q (w 0x119400589a31396 0x266c0a48079003a 0x24f438041cd91b6 0x1cda0f7c6f115fa) (w 0x7ee1fd83d1211a 0x2fc44b80af0145 0x2df476e85c5018e 0x168c5a081fb0622)) (q (w 0x79c2da86fb01f6 0x66c0ec88bd0a7a 0x255c0118079039a 0x2c4cd801d0292) (w 0x225a057c8db0012 0x6bc018817d016e 0x3fc401680a31dba 0x2df405880c7089a))) (q (q (w 0x1cdc1be802d8622 0x255c05781e5025a 0x66c0ec88bd0a7a 0x262c2e181cd03ce) (w 0x119400489a31396 0x1e42da801d0046 0x5241bb88db1336 0xc61f9800b07f6)) (q (w 0x27cc50a89dd0c85 0x255c3c6878b14fe 0x23d4072810302be 0x236c232899b1346) (w 0x1502057c0310016 0x5143f59103112a 0x1e343c98a7f0ed2 0x2f205bc39d02be)))) (q (q (q (w 0x348c06b80dd09ae 0x1f8c3f48a090efa 0xf643e1844905d6 0x35e3788cdd07ae) (w 0x22f407085ad1fed 0xa441e880a501ae 0x1d843bc85a30f86 0x3ec08280ff177e)) (q (w 0x33741ec83d7016e 0x1a944e5898b08aa 0x1bec4cd83fb0012 0x8c05781e7073a) (w 0x7401889570de2 0x11944d1800b11b6 0x3e9c0ca845681af 0x79c05640e18286))) (q (q (w 0x37fc40b8194815b 0xc5c07080ad1fee 0x35c0ec88bd0a7a 0x2c46d800912ae) (w 0xfcc01180af03ce 0x8641eb8f36815b 0x3e1c22a8cdd1932 0x23d40728103181a)) (q (w 0x236c4cd89cb1316 0x268c0568031073a 0x7400586f108ca 0x2c8c24b845c815f) (w 0x90c62b858b1a46 0x84c3358a0915ae 0x1f8c3f287e71a2e 0x335c50f8f5708da))))) (q (q (q (q (w 0x1d8443187f71062 0x41407f8bbf18de 0x33741ec83d7016e 0x35e378839d08aa) (w 0x12dc7cf821b0b91 0x51450486af065e 0x1e343c58a7f0ed2 0x79c0164143873a)) (q (w 0x7c107402d8a7a 0x1cdc37483451fee 0x79c1be802d0e42 0x50c0ad401f8a7a) (w 0x3ec2d181ae8287 0x349c147817b0286 0x51c7d3802d0156 0x22f429e801f025a))) (q (q (w 0x6240f380d703b2 0x272c4c58957015e 0x266c00486a51346 0x8c2ec88db08ca) (w 0x2b41bb8031003a 0x7e1f9800b07f6 0x196c4dd86850905 0x22843808f6d1a46)) (q (w 0x1d847ab863b1126 0x3940818f8719ba 0xe744e5898b11ea 0x14f403780670062) (w 0x242f183170046 0x236c4cd801f00f2 0x2c37884651346 0x171c39b402d803a)))) (q (q (q (w 0x18fc18480e100cf 0x1e40308957005a 0x7c2f1853d1336 0xb6004802311b6) (w 0x36ac1fb85d51f51 0x104c4ab812d03e2 0x268c47a80e50206 0x2c00e839d08ca)) (q (w 0x236c00f85e30062 0x8c004802d13b2 0x37fc8108a9e803b 0x2764399801d03fa) (w 0x1e429e8317005a 0x8c00f80610bc6 0x7600488db1336 0x7e2d0873f1b49))) (q (q (w 0x1d6c24d80a702ed 0x170c2e0806b1e8a 0x4c408180ef02be 0x31c7d44023825e) (w 0x22f40f883bb0176 0x383479e84430046 0x57c03085371d3a 0x26b400f89d701de)) (q (w 0x2400e85b50b7a 0x23d4081898b1396 0x268c46d800b01ca 0x12cc166402388ca) (w 0x1b410d864d1556 0x18b402889bb1386 0x3bc0af80230c66 0x26b400f89d70de2))))))) (q (q (q (q (q (q (w 0x262c2de85c10b86 0x2423289a31396 0x3942da801d08e2 0x23d4081800b0736) (w 0x306a011c3f311b6 0x268c2de89ad0a6e 0x2400e80230b6a 0x160457f402388ca)) (q (w 0x8c1f9402d8936 0x18c637802c8047 0x39ac6308282805b 0x20f43f285e91d66) (w 0x22543e587d314fe 0xe6c5ac83d907ae 0xe44dd8fa30063 0x2435289cb1316))) (q (q (w 0x40c072801d08e2 0x8c0c789570262 0x11944d1800b11ea 0x3dac00f406f91b6) (w 0x26b400e8009003f 0x14459340ad80de 0x6446a0868505b6 0x1f944498d231772)) (q (w 0x29fc3ea8a090f26 0x26ec44a87cb0fa6 0x1bc45ac83d90072 0x14dc4e5898b13b2) (w 0x2400e806f135a 0x4bc09880ad13ae 0x8c07281030826 0x268c00588f50736)))) (q (q (q (w 0x1be76d88db08ca 0x34c2c785630c25 0x3acc2f28e6b0322 0x20f43f2815f0bd2) (w 0x1f2c3e98a7f0f26 0x2d6409883d9112a 0x6244e5898b0826 0x7401c89bb00de)) (q (w 0x2c0ee868f0012 0x8c23289a311b6 0x3bec3378602815b 0x15a471e83210d26) (w 0x282442085e50b1e 0x1e343c58795108a 0x34440af85030a1a 0x2be1cc81dd0bfa))) (q (q (w 0x22f405dc3171845 0x1a9468880af09f6 0x7401c89bb0046 0x205c05681dd0012) (w 0x1bc4c589cb0312 0x268c86989c312ae 0x2be46d800b08ca 0x158c54a90530c25)) (q (w 0x87c75985e50b1e 0x43244f98a091082 0x272c4c5878b0f2a 0x416a069c1dd0312) (w 0x1d843df8f570d26 0x2ea06bc06b0eb6 0x35c45e80bb8a76 0x2bc06981590262))))) (q (q (q (q (w 0x774347801d0012 0x2b41c683990046 0x1bc4c589cb102e 0x268c86989c312ae) (w 0x2be46d800b08ca 0x14ec61180c90f39 0x2bc10d8cc1117a 0x255c056838b102e)) (q (w 0x7401c89bb00de 0xfcc46d800b0012 0x1cfc639905c815b 0x16bc05689ad0a6e) (w 0x1bc00e800913ae 0x39ac7b684c2815b 0x282441e88931a46 0x22543e587d30faa))) (q (q (w 0x1bc41ec83d713fe 0x272c4c589d9149e 0x104c0988e250d4a 0x268c1ce802303ba) (w 0x2c01c89bb08ca 0x2400e88db015a 0x29fc48a40af9db6 0x112417587e508da)) (q (w 0x1ac3ad87610f7e 0xc24033406b873a 0x19e45e85370c26 0xd141be86e9041d) (w 0x22f45e8806706ee 0x4c405b806100d6 0x262c209868f025a 0x14dc1fd86a51396)))) (q (q (q (w 0x11944d18009003a 0x2bc4d6806f03ce 0xf5c1ec83d512ae 0x2b41ce88db16b2) (w 0x2b64ec800b0046 0x22f473c80e100cd 0x326856864a80cf 0xddc45e81e706fa)) (q (w 0x2b40ec895700ce 0x1bc05789ad11b6 0x2c1fd8009003a 0x19c0a380c880cf) (w 0x2bc4d6806f12ae 0x14dc2e64067803a 0x26b4037801d0012 0x3af2033c067015e))) (q (q (w 0x27cc4208c6f171a 0x1e2c3ca90c908b6 0x17a056c15d13e2 0x352c44b405f88c6) (w 0xd47d3824900be 0x153c40b843d0886 0x262c056803580c2 0x77407d80231396)) (q (w 0x255c03780670b5e 0x11944d190d31386 0x7446d800b13b2 0x100469f8f56815f) (w 0x327c14c85688193 0x20f42f485e51ed2 0x1f943f5912d108a 0x4c42fe80ff0fc6)))))) (q (q (q (q (q (w 0x34e0828f450fee 0x101c06482db02fd 0x2bc098876101a6 0x8c23889cb1316) (w 0xe44dd80ff020a 0x205c0ee8009003a 0x434c4e1895700de 0x2c4ec84651346)) (q (w 0x35a057c8db00ce 0x16bc01a40c980c6 0x1e2417188bc806b 0x1efc7ab82b71e0a) (w 0x4c4069875b0ec2 0xe641c68035015a 0x11c44e5898b015e 0x3fc08280fb0046))) (q (q (w 0x2400e80391376 0x1bc03385af03ba 0x268c86989c312ae 0x236c00589d908ca) (w 0x3acc64b8af6806b 0x2094420884d043e 0x77407f821b04d6 0x262c86989c3006a)) (q (w 0x26ec01184711396 0x2400e80670072 0x236c23289a313b2 0x140c01640358016) (w 0x416476a80ad0f9a 0x3fc08289cb1316 0x1bc44ff839d1c4a 0x77423289a313b2)))) (q (q (q (w 0xe44dd80230016 0xd44eb88db00ce 0x1122016c01d0012 0x3d143b0849b225a) (w 0x2ec45e802d0262 0x3fc08289cb1316 0x77437889ff1c4a 0x7401c89bb0046)) (q (w 0x1bc1ce88170012 0x276401a89d712ae 0x19c23289a30016 0x4324854402d91b6) (w 0x345c7ab8a6f0ec2 0x27fc1ec83d7005a 0xe743788a4f1c4a 0x262c0ee803513ae))) (q (q (w 0x414011800b1396 0x19c01c89bb01fe 0x2764004801d11b6 0x3bd2005c4651346) (w 0x14dc1af81e71fee 0x74004800b135a 0x3b6c03380fb00de 0x27641a086428013)) (q (w 0x268c005c9570dce 0x764cd89d108ca 0x7ac50e8fed02e1 0x24e40f581368047) (w 0x244848093010e 0xb64b8801d12ae 0xb4004879712ad 0x3d9a016c97113ae))))) (q (q (q (q (w 0xd62c28aaf13f6 0x1b1420e82fb0761 0x1d3401a88f500cf 0x268c37d87170b7a) (w 0x27444cd85d908ca 0xfc6f5915e80df 0x61a01fc22d0896 0x19742fe80e717be)) (q (w 0x47c01f89bb0c8a 0x270c37d8009000a 0x802043c8f513a2 0x2fc45e81d50036) (w 0x3ec08781731272 0x3fbc0b381c3038e 0x2447a8585010e 0x1514084401b93a2))) (q (q (w 0x3b8c40e87811d36 0x8442198d37065a 0x19742fe80e7168e 0x6401f89bb0c8a) (w 0x46c0b38fef0272 0x272c4c5801b0312 0x144437d80090296 0x270c22989d10b6a)) (q (w 0x6e4cd84651346 0x5e434582e911e9 0x70c4fc8bc91076 0x4d43fe87fb1002) (w 0x262c030809108f6 0x268c22985110012 0x270c00d899b08ca 0x7ac37185b513a2)))) (q (q (q (w 0x245c03789d907de 0x1b9c4b8802d0012 0x2448b806f13b2 0x2bba00dc971005a) (w 0x1acc3588aa50d12 0x22f41ac8fee807f 0x46c0b3803f01a2 0x15e42c0858511ea)) (q (w 0x20d423d85e100c2 0x20844f9880110e2 0x4c229812b0396 0x244e5898b1386) (w 0x27444cd85111a12 0x276437184651346 0xb44b8801b00de 0x2200dc009122e))) (q (q (w 0x25c400d809d0046 0xa9200dc009122e 0x447c7cf84db1742 0x3d441e812b0aba) (w 0x221c44889f31412 0x266c4c58585155e 0x11944d189d90b7a 0x59c09d8956807f)) (q (w 0x1be01f88f50236 0x7ac35283151ae2 0xf0405c40878012 0x5e45bd854f035e) (w 0x2b42bc8aec815b 0x24404b88bd0a26 0x7ac4cd811b010e 0x1bc423289a30b7a))))))))) (q (q (q (q (q (q (q (w 0x35c401f88f513b2 0x21e3528009062a 0x6c043809d0045 0xb44b88009122e) (w 0x2e7c5078e4c8037 0x2b5461a83b0810f 0x16f401a88f512ae 0x1bec00489d90e9a)) (q (w 0x266c2ec84651346 0x25c40168edb13a2 0x2b60008534806b 0x16f466d8f1f11e9) (w 0x2423289a313b2 0x27440568034815f 0x18e201ac01b005a 0x1f2c41a87010962))) (q (q (w 0x1f3c00440ad910e 0x11942aa89a28173 0x1be03780088177 0x22f42c281d51add) (w 0x35c43d0831911ea 0x1a9403780d18e6a 0x2e405d800903d6 0xfa2037c4651346)) (q (w 0x3d7c45e40d38632 0x20844ab880101a6 0x266c00484530256 0x364a069c4651346) (w 0x270c06bc4531aea 0x144c18781ad049e 0x8ec02b88bd02f6 0xf9c40b834502de)))) (q (q (q (w 0x23d408d89570276 0x1843528009007e 0x268c05c80bb00de 0x3e7201fc99b08ca) (w 0x2ec01f873501a6 0x22f47f780ae807f 0x2401180990126 0x11944d180b901a2)) (q (w 0xfe05d803f0012 0x24c7f78d511319 0x8e0f58023027a 0xb400d803f0069) (w 0x2440b3401b92e2 0x178489b8ba2805b 0x1f3c4b840358a22 0x1e5c4eb403f8012))) (q (q (w 0x144c06b405792e2 0x8ec12788bd1386 0xc0c1a281ad02de 0x59c03083e7102e) (w 0x161447a81f70236 0x15c4ec85bd0af2 0x266c00e897112ae 0x2400d812d007e)) (q (w 0x190a037c4651346 0xf541a2823b1aea 0x1c0c4438a0913d2 0x16f402b86f100de) (w 0x266c096800913b2 0x744ab84651346 0x255c373801b007e 0x25c401180088037))))) (q (q (q (q (w 0x6e00d801d807e 0xc3a011c8691465 0xd1420c83190c5e 0x23d40fb83e70276) (w 0x255c35f80570752 0xe2c4b88009007e 0x6e00e8edb0036 0x762de8eff1c09)) (q (w 0x2fc01fc10f0c1d 0x25c075816700af 0xb6c45e84fb03d2 0x20d4201800d0bd2) (w 0x27642de8efd0fc6 0xd544f0406f9336 0xfc0b340938276 0x3445e81e9012e))) (q (q (w 0xd141248093106a 0x1ba44e1806f07aa 0x6c0eb839b0276 0x268c4cd89d90b7a) (w 0x244ab835508ca 0x78440b802c80df 0xb608d83550276 0x1bc47a800912ae)) (q (w 0x1dc2898d5880df 0x86466b897c8127 0x15140998a550ec6 0x2774057c23f0dae) (w 0x272c4f98d750256 0x75c2de80090296 0x1bc1cd801d07ae 0x6c23289a31336)))) (q (q (q (w 0x36d424d40b993b2 0x20d413c914318c2 0x2eaa05dc1d70fc6 0x190a068c00d1482) (w 0x272c4c580bb0172 0x268c4cd895713b2 0x2e600d806f08ca 0x3b9a069c08b2161)) (q (w 0x37fc36140d799fa 0x46c76483d10622 0xfd48ae40e18012 0x3d62d7878881cf) (w 0xfec2ec80d701c1 0x5ec52b40d78036 0x2634390828f017e 0x3d406b80ab0162))) (q (q (w 0x46c40b80d301ce 0x34445e88a50276 0x255c4ec85bd0012 0x176423289a31336) (w 0x23d400d806f0d7e 0xbbc88a40d18172 0x1dc28981df001a 0xfb40da88bd014a)) (q (w 0x255c4ec85bd03c2 0xe2c03786bf1336 0x275c08d85af1346 0x119400d80d1073a) (w 0x3600480b911ea 0x3eca052c1df0125 0x3d4069879d07ea 0x7845bd81b102f6)))))) (q (q (q (q (q (w 0x22f408d85af0276 0x275c00689c3014a 0x23d4068838b073a 0x266c35f806f0172) (w 0x16f400d85d90012 0x255c23289a313b2 0x6dc6399130801b 0x17c67783450376)) (q (w 0x336c4c689d70492 0x426c0b688f5021e 0x27642de802d0ebe 0x2741aa84651346) (w 0x255c004813b001a 0xb45cb88bc805b 0x2744ab83550276 0x2eca016c009001a))) (q (q (w 0x2eac68287e50af2 0xe6c0eb85bd05de 0x2ab485a803080bf 0x2ad407d810f023e) (w 0x44dd805f117a 0x272c4c581d70736 0x11944d189d90b7a 0x6c016800d08e2)) (q (w 0x64ab80090276 0x205c08d908302d1 0x23d400dc1e10276 0x344ab80090002) (w 0x2ed451640019db6 0x5c2006c1d70b0a 0x3242016cd65007e 0xdac5a48265008a)))) (q (q (q (w 0x1fa442287b310e2 0xe6c60387e50fce 0x11610d82f103ae 0x7a40b4805701d5) (w 0x2a3481d40578276 0x7b43998a991a1a 0x2760be82d280df 0x7b470e87bb2135)) (q (w 0x44d6895706aa 0x32c0e040b98012 0x7b400440cb8342 0x225a068c001135a) (w 0x3aea04ecff7013a 0xf9c26640cb8196 0x26b44ab8351040a 0x229a06bc0090002))) (q (q (w 0x4dc84d80d717fe 0x26b44ab820506a2 0x109206bc0090002 0x26ec7778f490862) (w 0x21b44378bb315ae 0x16d42f984fb1bf6 0x270c20481c90d0e 0x26b405c89a321a6)) (q (w 0xe6c06880090002 0x276406b897108ca 0x3a070c99b13a2 0x36c444983d50fda) (w 0x16844eb874f15fa 0x255c07085791f52 0x2e41788001135a 0x35c4b8839b01a2))))) (q (q (q (q (w 0x2409d89d113b2 0x300c4c6400f92ae 0xd4409b8e9f1ada 0x38608d85a303f2) (w 0x34c45e906520b1 0x27444cd89a3102e 0x255c070897113b2 0x11940048001135a)) (q (w 0x23d409d8a8f00c2 0x44d68009001e 0x3e4ab86e712ae 0x16342bf858700f9) (w 0x30643d9855915fa 0x1f943f38a0913f2 0x74c69a846d0fc6 0x1bc406b897105de))) (q (q (w 0x262c89489d70752 0x1a9400089ad1396 0x27644e180d1001e 0x266c05c807711ea) (w 0x2ecc821407d917a 0x1af411a861b1376 0xacc05a84c70476 0x34c03f8f8900ae)) (q (w 0x11944d1810f007e 0x30744cd80b912ae 0x3c29e83bb0592 0x1fe00089ad0012) (w 0x12ec07c81810f39 0x131c70180d31a4e 0x1fc2a88dd102d2 0x11940b183bb08d6)))) (q (q (q (w 0xea403e853d0172 0x344007912913ae 0x2400089ad1386 0x1a14627407f91ea) (w 0x9541ea8a0909f2 0x172c43280c7110e 0x15e47d48afd16ea 0x275c1d4813b00fe)) (q (w 0x276406884652252 0x3c03e853d11ea 0x2400089ad12ae 0x2ecc3d8407da0ae) (w 0x1bc004407f9dd2 0x3c00089ad00fa 0x27429285f280df 0x26ec09d84471fee))) (q (q (w 0x46c4eb839d00fe 0x7e489485a3148a 0x2e4177899b00ee 0x3c037879b12e2) (w 0x244ab8001135a 0x205c0698a8e801f 0x2403789570276 0x3c45e8001135a)) (q (w 0x1be71d89ba801f 0x2e400480779372 0x27440078001135a 0x275c003897080fb) (w 0x74c556806e80ff 0x5a44b880fb0736 0x147c06790831212 0x2e40f6813b0be6))))))) (q (q (q (q (q (q (w 0x44d68009001e 0x23d44ab89d1117a 0x38fc54b84cc813b 0x4ec1a883e71f22) (w 0x26ec07d8f7a816b 0x38ec1af8a7f019f 0xe6c0e984070fca 0x3fdc2e580b512e2)) (q (w 0x26b4004800f03da 0x22f44e882f30002 0x23d404e89570172 0x168403e89d6813b) (w 0x44d688f5013a 0x4f4205908680fb 0x27608b8ebb1fde 0x2740b884110361))) (q (q (w 0x347c28f908302fa 0x2760fc85f50be6 0x32e08b8fef0195 0x26b400785a30139) (w 0x24fa04ec0090002 0x173c5638ebb1fde 0x3c05c809d04b2 0x2400089ad03f2)) (q (w 0x245d4800e813b 0x44d6809d1fee 0x3c03e801b8036 0x2b4c69a407d8012) (w 0xe242f989710af2 0x33c1af409d8a6e 0x101c3f28a7f0072 0x2d44b882ef03a6)))) (q (q (q (w 0x255c04e8ff70b96 0x44a44eb83a90de2 0x2400780b903da 0x22f44ec8001135a) (w 0x1d5a04ec8f500fa 0x5a41ff908307aa 0x255c449813b0fda 0xbbc1ce8afd0196)) (q (w 0x36744b885791fe2 0x62429b80b90712 0x26b47c689d703f2 0x2d6004800f0002) (w 0x276405a8ba91fed 0x44d6809d117a 0x1f6004807d001e 0x14e42d08c730775))) (q (q (w 0x44d6807d001e 0x27403b89d6813b 0x44d680b911ea 0x1de4e8800f0012) (w 0x1dc004801b001d 0x38642658ff68037 0x26429c8389097e 0x1dc12c802c80ef)) (q (w 0x6c00780990172 0x44d6807d0406 0xe1c7d440778012 0x26403b801b0276) (w 0x44d6807d001e 0x1af402b409d8012 0x2742fd83bb1e7a 0x3c04c853900ee))))) (q (q (q (q (w 0x26b403e82030036 0x1ba00dc0090002 0x15d44b889d71b3e 0x3c23881ed09d2) (w 0x6c00089ad0012 0x6a02bc0b913a2 0x2400780571e86 0x2552000c001135a)) (q (w 0xd044754009a14e 0x3e47988f111ee 0x3ad44aa8341128d 0x22d41a088b08037) (w 0x22cc45d88b9117e 0x251c059894e80af 0x34ba037c94312a2 0x437084650036))) (q (q (w 0x6e400086e112b6 0x1de1a0906c8037 0x6a03ed18312e9 0x200dc0010db6) (w 0xdb401640998db6 0x25e0f4802d812e 0x256a04ec6e10001 0x86411140b58b7a)) (q (w 0x57c12e832e8173 0x20d43ca87d51e22 0x2e47a291611082 0x1e2a05cc1030826) (w 0x3c42065c159019a 0x33a441a824d057e 0xe4c1d28ced0bca 0x1cf401b80b90716)))) (q (q (q (w 0x1a1c4a889431282 0xde00086dd129e 0x28cc42086d11b7d 0x36344a640cf8bca) (w 0x250c238826f0316 0x15e436e894f12a2 0xdc1cd80b9019e 0x256c4a789590d0e)) (q (w 0x250c238810312a2 0x237a01bc0010dba 0x22aa05cc975010a 0x25040229063012e) (w 0x2324343808504ce 0x11c436e895b129e 0x2d401b8001016a 0xde4aa801b19fe))) (q (q (w 0x2502016c02d1159 0x7440eb88c9010a 0x232201bc001006e 0x26401b4045810a) (w 0x45941b28bd2806f 0x2824424915321ce 0x17f43e587d11522 0xde04e8036812f)) (q (w 0x16141d48d0312b5 0x2d62de8a0a8133 0x33e00086db0131 0xda068c38306f1) (w 0x2e2067ccff019e 0x121405a80d38db6 0x7440eb83530002 0x33fc00d8471019e)))))) (q (q (q (q (q (w 0x1a6a00dc09d006e 0x86450b40378706 0x54424c876100da 0x16f4065868f0262) (w 0x33e7178000816b 0x200dc1b90036 0xda44a040d78596 0x400d8d7f0562)) (q (w 0x16d440687a681c3 0x253c7ef840f0bea 0x1b74070836f128e 0xac42d089af0296) (w 0x6c2ec8d7f01ae 0x2a82070c9550002 0xe044a680e79fa6 0x176436d86ef12b6))) (q (q (w 0xda43a486dd129e 0x167c2cb40eb9282 0x2a3429385f90bf6 0x3a47e988ab01eb) (w 0x253c4a084530e92 0x250c2ec8951128e 0x3a600086dd01ae 0x38407480eb12a9)) (q (w 0x4370801b0002 0x3a604284de81c3 0x250407080450001 0x11944a440e1813a) (w 0x3e675a800081d7 0x17d42fd8def0b2d 0x22ac0f885a10213 0x1cec081839b207a)))) (q (q (q (w 0x3846bf89470002 0x43ba087c0010036 0x3bc36a83df08d2 0x13dc40681511426) (w 0x4bc0e781030736 0x25443d389350262 0x253c4a380011286 0x436e80eb021e)) (q (w 0x3be04e895501c2 0x43e158836d1191 0x311c1b781650211 0x1cec1fd85a10562) (w 0x4260008d7f021e 0x31a450c87bb02d5 0x23241b681ed1802 0x282475681a8821f))) (q (q (w 0x1f8c33286631522 0x1bc41788c071626 0x45e49783d907ae 0x31a207ac1ed01e9) (w 0xfc0b581710116 0x22ac07a86ed1aca 0x23240f6811703a6 0x114c3d38e130736)) (q (w 0x1b741788a6b1d6a 0x6c0008109021e 0x11940778d2d01c2 0x484b809d128e) (w 0x35fc39d8b248117 0x386045801b0002 0x2504077c749006d 0x26e44d940f58002))))) (q (q (q (w 0x42637d86dd045e 0x1a82087c22f1299 0x424087821b1b86 0x26e421741098df6) (w 0x11c408488c9010a 0x11c41a9800101ea 0x38400d808b013a 0x1da43f2883281eb)) (q (w 0x3634220857904c6 0x13dc22d887e8213 0x2f644a8895b20a2 0x51411087e510a2) (w 0x253432e8ccb1e26 0x40c0e7894f0212 0x250c1fd83a90df6 0x253471d88c88213))) (q (w 0x1b6c07581090526 0xea400d84710dba 0x38404580010706 0x4370895501ea) (w 0x213 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031669),(1,1031419432960950324),(3,139104865755329),(4,1121528260825440367),(5,1116954836505124937),(6,37782510954693659789369373),(7,628946083992553136999522557980),(8,100609676443681),(9,279805582297442755326731616278),(10,14631420108),(11,7231727227970198937652),(13,131956428996661),(14,2576121064631516120100024168710173),(15,1139547061341659337),(17,1416263396513012974414863700835078460525608992),(18,10773348923201055662101),(19,6277794502699178549932525964766633351148876160826176121806870),(21,515044718533180521813973803150),(22,75262716541395027907379216),(24,778591552793337310337917950485979336652670510160322658310),(25,1416267478904515311246132898013367328699752473),(26,2535581006038756245751482861297724),(27,1153058407294967848),(28,16175112393),(29,1026941675346919621),(31,10268876934),(34,136902151159832),(35,1986207767390018531577325266344509889809802776706927558681),(36,11419163621355654997136057096798790690139919294486),(38,1612345298024325127),(39,32039153918680209994088487),(40,132506789158952),(42,136354811420724),(43,628946083992661255283329335312),(44,4888635187574468950867056771113000),(45,15369576601),(46,1031425479670136872),(47,2576116112871358942543529073942545),(50,31133308234798268361678855),(51,1153027619828244520),(53,778601280547845078224642046779783892877672045452244099078),(55,38219361811385622953780626177814405145),(59,75264118345303854112497737),(62,628946083992553156790731857984),(63,136354542354496),(64,79723788034088),(66,16711688345),(67,37783433377461888755277865),(68,110510113611816),(69,1080973872201113629),(70,79723788017704),(71,3925312291963820732886496538083335138504343577),(72,84122438541352),(73,255044968012293730546609291281),(74,110510113595432),(75,51344007483017621798070096920179974180),(76,628928550693888560699759919133),(77,110510650499112),(78,1499189),(79,8449478081103512387636),(80,12953264180),(81,7379382251952721133609),(82,255044968012293730548219977745),(84,945894399795930544750801002504),(86,4594123672353767642172445292335061995740315689),(87,9683596954127011907639249467124903922866678071319),(89,172881056756109265415283791985043514302489),(90,11601929382714598245982037498824397542916716961812),(91,11419230527669487787305589122121555504634131447814),(92,1144051203006005272),(93,560806444330315277978652228222634265223197),(94,1216014784571498502),(96,337600155806670026622429278840628433797265),(97,7010483408622471749767),(100,11601851326021518975445353038336094262323702800393),(101,2576145825246059555041190462275604),(102,124826276857168573766492182),(103,10469416988),(104,1153058407294640168),(105,136897653899288),(106,695750715045193414815976235033),(107,704565),(111,1026907036435193956),(112,1080949680797818909),(113,15237519568273341603919),(114,1116978479695929377),(115,42539210825787757973162061343763505248),(116,1121520015226404888),(117,1491030),(119,1121520015763841064),(120,693269394247027544480156811270),(122,1080949676771287069),(123,1012719580152844824450391343129),(124,12214648885),(126,8539907198078586317027548869140505),(131,4612172460519565484064),(132,1080949676032983069),(133,93545788386145527065908552389117127930400909899743238),(134,6789122481387425939496),(135,9298280533165377765476),(136,1008889889078911009),(137,309519165370242854677112946708),(138,10000425012),(139,11602063196714194285700041864433651068925267746848),(140,1139511321576022068),(142,1031424930250530868),(144,10268876852),(145,8117414157133615767604),(146,689133765310586932),(147,10537312308),(148,10000310324),(159,100615582834820),(160,1031448024357388390),(169,136902150586440),(170,59152937974807478257833098148273266694),(171,11602052036813190164409318060932028972446676910105),(176,9335137974922450968628),(177,123709823770769),(193,95044101707482679588738763543908080999597659390279705),(197,778600532898859797768653749527991873738735905541932253209),(198,38387896287281850947977286),(199,240188780588150949056281255958),(201,1711473419906539573),(203,3657474676673702198465681123325030137288212496),(204,4612235513113841410093),(206,34712080154089011998579407579641958084629661843497),(207,484582695740388723586099905649049239650345),(209,2695441),(210,1031427681042202664),(213,76473450466225446378971271),(217,41210956487182760944245299135150006417),(220,1835104),(222,923348435066822791),(226,1013431975439212689),(247,63140905975320217622819762066220875804),(249,1085491218207932468),(260,7971749583082149293950498632990760),(261,8437762201608271202782193664729120),(262,8560118003803140194344),(266,309514328670750137589407219717),(267,10920927390935567114248),(271,103367843513969610435272711),(274,95118829191208),(275,41377089612630849633968840106953736208),(276,90718635196456),(277,125905154768936),(279,1135044010664796361),(280,125905692565556),(281,125905155432500),(283,1026915284114505769),(284,1026915284114505781),(286,38388006967746293205270601),(288,1324083581899038726),(290,100617059360808),(291,96218475716648),(292,100616522227752),(293,34156213142726385274159181),(294,3910998008641085620268),(296,1040437629144195207),(297,3434459057412926519724668644701292419684179986),(299,574473698252265859756737200168),(301,11602063196714194285707471922779261502663931838508),(307,100065826603080),(308,1139511322648936488),(309,4828284216538635942648966024136528921958227986),(311,34155954870293305093644320),(312,314466089639706018971379728392),(313,6789194543930004275240),(314,8560118009300832780328),(315,8560081975006121230376),(317,8560118009300832550952),(318,8560118009300698333224),(319,108505261770026216487231561),(320,63140865378312755687914631901024313397),(322,3568292112821534100119627774984186879459794973),(324,33853944789819433645621292),(325,279805582297348167637781389332),(326,828746452464836669),(327,12483674284),(329,5050877102110045638707539054338072),(330,17614360282425264705092823679706013716),(337,12819341489),(339,15101288605),(344,139104932864184),(346,12953575596),(349,21103786607845174016140741836808716320),(350,115464222261430136812830767),(352,34156139261156903793066016),(353,1711436585126035507),(354,4095654601112622153772),(355,277331515718263861816842534956),(357,2039894),(359,69519949814703289415688265),(362,72544035688058037488771145),(363,6378295565507824872181262870629153668430537858524967363485721),(379,1961803823414759016182111563419314597774636487886028029956),(380,1153045214564720797),(381,106114751782952),(382,97318524297256),(383,132503030849576),(384,8539149489011801589452036743962649),(389,132503030833192),(390,9445602264933461328017),(393,106114751537192),(394,132504104607784),(395,132503030603816),(399,702645114753835061),(401,25669016468274300082589059119124785577121659822105),(402,1072075721021279122924192833544),(405,1387137824704372755),(408,103916265185332),(409,101715899752500),(410,103366442385460),(411,103366442254388),(412,101166076821556),(413,103365100077108),(414,846777896022474804),(415,66800272769640569601327237),(416,4685981958111478079561),(417,3579060206902842753032),(419,106115288719412),(420,101717106917416),(421,101717107744820),(422,136901614297140),(427,1008892088639037473),(428,8117436673481679872040),(429,106115287646248),(430,732916120596831347971469942792),(431,123708817088660),(432,101715093651496),(433,4169401061503622676497),(435,626470506219318860588716105780),(436,136902151184424),(438,136901614051368),(439,7084382990301290471465),(440,8052730660229118212312928069328921),(442,9150449853405433364521),(444,1153058409375014952),(447,136905372803112),(448,136904835899432),(449,136904835670056),(459,556765430383695264656238594625199506169885),(464,15089999660526313381934),(470,153825908822542031559765264096823915913241),(471,132506789388328),(474,103915527053364),(475,139100906020916),(477,9150598491436335333521),(478,106115556941876),(479,139101174472756),(483,1148557008301170740),(485,139100905775156),(487,487786158579730872423454089269),(489,76169411036720840517574803),(495,8215069157966257656968425051930630),(497,128108608430120),(498,1031430430359216180),(501,1121528811319918749),(505,2031742),(508,136901613223976),(514,100059853520920),(522,9150666052579048063017),(523,72846488539933675336630447),(532,1540300898059345987),(533,7379269648765816537155),(540,1459208065542299657),(541,103366375186484),(543,38387564200851428122222671),(546,1044961021591625861),(554,3468379739159299039239),(559,70125113957525222973448232),(560,125907571548307),(562,215),(563,8560320688878599569460),(566,38388006945207401125904416),(567,1035945575865442438),(569,7464521003396424211307206332121129),(570,17047691390),(571,99143871148963304418385990),(572,38387564200851427920896070),(574,2576175538829538377213880067072041),(575,932355636938809479),(576,824250550828695592),(578,136896043286552),(581,15790984946377372188742),(585,479136350120297425260026517543042636890116),(588,8194407950801318875095517702299680),(589,15053020595190753755202),(591,8560325195776761331845),(592,1153060608935755995),(595,614078711089700586282214195225),(596,17114554525),(599,4169459612149284053069),(600,114860939934234693262360653),(604,74960411407617964272287784),(606,123708884222109),(608,38388006967746293205229647),(612,103371644043204984465768470),(618,13209409044479287631951),(620,15938558893469087686688),(622,4685981949314176983088),(626,824242853374230568),(627,9298280541413594177588),(629,1153058407227531316),(630,1139547611096883240),(632,67102393526067036201074820),(638,314473646016451016044577366048),(653,4103510000577356596779294784278745862937903148),(654,2271892347914856037619194541916176),(655,123709689569481),(661,1387177408666705940),(662,28135300469020532069232304747031250388287192449030),(684,14093884498193162969135),(685,1540298698364862486),(691,4685981958111746515023),(693,574460400068223070638363279400),(694,101709120864280),(695,124826092304153396034289690),(697,9445818456959176261792),(699,999920078253367430),(710,10920963413135516311560),(712,31243031957005462884253126987209399862195376168985),(713,1153061707440529568),(714,34156213151735781605679149),(715,1153045214631919776),(717,2398346968101550194705),(722,6789090951241090170896),(723,55617340003327623834951720),(725,16980353230),(728,1657456617690325089),(729,8377090783555639188407467368964169),(732,122408425186410819356295234),(743,905324690909896839),(745,4169428075403597389832),(755,6789122479188268449832),(757,1026875694917255192),(758,15100780596),(763,1711436584052023349),(768,37783433282878050243330084),(772,18610672720312785016853357644136726537),(773,80274080735272),(774,1260136400556413822885832252738319740590768132),(783,100066095472764),(789,14610384314609596538926),(794,7637807833260030664854),(797,15975173130948329078804),(801,16644497510),(807,1035909834756816920),(810,1026902635367858200),(811,1143996227424321560),(820,55616380669045303128768657),(822,41408107677786795868889108),(824,9150665994296005156937),(830,3579091728798478139409),(831,1135039063399170237),(832,38387453493361539474481184),(833,105015642824869),(839,3468379716618840866835),(842,1153027620096901265),(843,58035486826496356852596788),(846,136905372475432),(847,1121528813467541688),(848,107599010140683813456879657),(851,623990695286736554524389654569),(852,614078711089628541882651115545),(859,1657456611449118793),(868,15100780691),(870,106115557081140),(876,1135037413527888044),(879,9445746381770670342316),(898,139100905914420),(906,101166747983924),(908,125906430500916),(910,9445881505703014105245),(911,7748194943147316844747545991725117),(912,12819292332),(914,4612167959117216260137),(916,1153060607928680605),(917,1153060607593136285),(919,9408960997607634895005),(923,8191178622027387027601),(929,4612122911576070422557),(940,1769950938648330244),(941,1787965337157812228),(942,240188780772654411993527296020),(944,1823994134176776196),(945,3318039),(946,1842008532686258180),(948,15385147558008749203476),(951,855785096552194183),(954,1153060607593136180),(955,140754468323485),(957,3318031),(958,3481873),(959,828746454008995892),(963,2150158270771006118223134326931462),(967,3449113),(969,3514649),(970,3547417),(972,3318043),(974,132503634845841),(977,1153027619828146228),(978,3252517),(979,16711598206),(981,3252519),(985,3449129),(986,3481897),(988,3547433),(991,1783483730447679532),(992,14499618272979467206722),(994,1842030525603495980),(995,9187491980684071280797),(1002,3547445),(1014,3547457),(1016,279807698323495988993156718633),(1017,3252549),(1018,279807697917627077077349171217),(1024,3481929),(1025,3514697),(1028,14942340130748496445506),(1029,14610298737421724516418),(1030,4685981958111276752969),(1032,28412966809682178847457300),(1033,106115154288692),(1034,96718677764131256136867865),(1035,12282208403),(1039,3449175),(1041,3514711),(1043,172882219891467661308025227170367557402663),(1044,262472305979671133941301526556),(1054,3514721),(1058,3416421),(1063,38388006895683748143300637),(1065,3449191),(1066,3481959),(1072,38388006967746293205024828),(1074,1013423728363749521),(1080,3481969),(1086,10537312390),(1089,51177427936563469212387987541813526534),(1099,136354073264332),(1106,88520953921552),(1107,1116993323170717828),(1122,21104029996757999467943174895263260718),(1123,438269161471225461044219682833),(1126,314474553079777631738687881296),(1131,84672462872628),(1140,38387564223370526038982704),(1149,125908846420020),(1150,16711975012),(1151,38388006967746293205286953),(1157,139101711081605),(1166,127558717841460),(1167,1010196854899879905402200621122),(1168,874016801191287242531287539721),(1172,9298280511169976664088),(1175,314474553079777614144354091049),(1176,11806208974137992618001),(1178,255041944922882352690147565590),(1180,9798992004),(1201,479138177808791629520348145693450481958940),(1206,869294795519819792),(1212,103366442131508),(1216,2576175538225075449395465035399212),(1218,864791194482745397),(1220,34155733401252737667211269),(1222,136349240836228),(1239,1157562001754161216),(1262,12618036868861838114889),(1267,1153060608935690441),(1268,1720444885033271358),(1272,28412966809682178847457288),(1273,3383639),(1274,60450460408816211336028227),(1275,31133308234815862963617800),(1276,3416445),(1279,37783433323428041827393568),(1281,77380587588826831726772276),(1283,1540282755446104086),(1284,3383679),(1286,13489971252),(1287,3121521),(1289,11363757328498918924313),(1291,279803767727882993844539785224),(1299,14765203508),(1300,136350247157824),(1303,1157562001888608320),(1305,38387896273767753061204000),(1307,33249260523596731722121289),(1310,1153022671891005480),(1317,15101173961),(1319,314474552489441271389002047513),(1320,140204712927420),(1321,38388006967746293205008422),(1322,108099036648620036),(1324,1153058409979388088),(1325,86321931657268),(1328,38388006967746293205008432),(1332,572019282264440880),(1334,136349710721076),(1335,262470492037476332793191841836),(1336,103366442246196),(1340,140754468184116),(1341,16979828757),(1342,314470321470415540720478142508),(1345,10201579544),(1346,140204444491933),(1350,140752589643936),(1352,3383655),(1354,1720444883154198590),(1357,38388006967750141026107440),(1362,812186593374793230411010482246),(1364,1031430429889372212),(1368,112713432014996),(1370,905307647808536721),(1371,51346624230808135353569145714945564725),(1374,136901613223960),(1375,136901614051380),(1376,2576121063724821755389052287680544),(1377,38388006873149807692054560),(1380,2629929),(1381,11806425149670160539665),(1384,127558718398628),(1387,3449161),(1388,29319919473868721810046984),(1389,29319845686892427106058248),(1390,29319919473868721944264712),(1395,123314603042287727034376258),(1399,11990861078954968186946),(1400,37782916814576383022219300),(1401,12618144956902162448454),(1403,13134545706772720951337),(1406,1711437685778513980),(1408,10330469437794794242065),(1409,29319919527907518889558048),(1410,1080989267109322861),(1413,37783101264009320020279328),(1414,37783433305411993916112928),(1416,37783433354935644885319712),(1420,279803768023161519357078847496),(1421,1950076232515354632),(1423,12987016787982039646225),(1425,99135717629532080812924953),(1428,1711436586065436741),(1430,99136086609449551411879961),(1431,15385147566807593812028),(1432,1711498158918287452),(1434,34155733486834876428845064),(1435,12101573072442572193860),(1441,15101100189),(1446,101166680801332),(1451,864776896871931929),(1453,69219120623130597913763988),(1454,14508622630536774728990728),(1458,19647258394216945212899348),(1462,3122248619648405961909656206986831367122337798),(1463,10330505473189352775685),(1464,1212509),(1471,126035128835757662777286697),(1473,24181209932196912868540424),(1474,72845455256526777952116878),(1475,125908846542981),(1477,86321730322579),(1480,76473745654672370307825840),(1484,828748653367836820),(1486,14020097521898996146268),(1487,14020088513050473570349),(1490,9298240004618901397700),(1494,76169411045734636842025012),(1495,38388006967749042118574128),(1496,38387896287284599256899625),(1497,15385575404921151725609),(1501,14130701413051953504329),(1502,13490135173),(1503,14499438108649850052614),(1513,14093884496544566927454),(1517,10330361346456203501573),(1518,886468435086330460110831534102),(1520,34156213124710336557350944),(1522,1000352270494138392211066626080),(1528,101166076862516),(1532,120959769223302),(1533,9445818456959444705440),(1538,124832438024648248009498664),(1539,11806425149670160670752),(1540,1010270297401675909507230244912),(1543,140754468741308),(1545,544727772133488835955274227729),(1546,1153060609002873020),(1548,15385147562956551528489),(1554,1135012671898640540),(1556,38387453479834795660148768),(1559,1022594089789506730268404990039),(1560,13577375657532561612848),(1561,8191183131675536392342),(1565,13208332683068834390054),(1571,16980385940),(1576,1135007172125007933),(1578,95044101629423264749338153777749519144639299129180168),(1579,15385147558008749203492),(1582,38388006895683750760792096),(1584,12987079838376621506589),(1585,139104395731101),(1588,10268893316),(1589,14765236276),(1590,16979828788),(1591,15089733919008555704326),(1594,2031702),(1595,14942159953224739758086),(1596,1909596069181636702),(1597,13208440776058035019846),(1599,7121289989798958989364),(1602,14020097521898996146236),(1603,1802261),(1607,1261089811427696648),(1611,2804229396311583113222),(1613,2080894),(1615,1459210814321369092),(1618,65803925514002631188525785215066701853),(1619,1153060608667033652),(1622,1382790498151249048521751127997607798269591556),(1623,210015244607582),(1624,519972560299795235629690440237428496515116),(1625,240188780329932554224498057238),(1626,12101424440460527869977),(1630,19949194611138482535448580),(1631,869295895434543239),(1632,2398261396959851085841),(1633,8560226109435851899015),(1634,10920927381589449711621),(1635,14508622630536774728974344),(1637,37783101291044111051563044),(1639,1153060608130384072),(1641,86322065752196),(1642,1044945627757215825),(1643,14905446628855839596585),(1644,9445602263833748308020),(1645,38388006895683748143276049),(1646,38387896201692564689485856),(1649,314473645684265489936201023517),(1650,1333157301674344456),(1652,38387453493361539474243616),(1656,309519165702432888233877053493),(1660,125357748551812),(1661,125357748543540),(1663,86),(1664,2398355975300804935697),(1665,38388006895682650913603616),(1666,29319919527907518755242016),(1669,1603336999258169389),(1670,1153054010859167904),(1674,2576145825246059577589428860092448),(1675,37783433323410446352719904),(1676,8560226109437932347527),(1680,115154353777909426801123369),(1681,1720444885033402462),(1686,1753174),(1687,16711860310),(1689,139100570230836),(1690,11806479192864413949969),(1692,1121528813736173752),(1696,14020088513050138124341),(1697,37783433354953239218593817),(1701,14698127508),(1702,905324690909896837),(1704,828750302635278483),(1707,1153060609002873052),(1708,255044968012293734397047472136),(1710,6789122479187865673780),(1711,55011880739633654970171457),(1718,828750302635262087),(1722,15237474527328594370598),(1725,1121506265894813760),(1727,16913473660),(1729,465523892125557326400555437718122614956036),(1731,38387896287284599861264464),(1732,761925),(1734,15369732297),(1738,4612122917624860950560),(1740,262473514794756239832709087236),(1743,4612194980714980483113),(1744,136904298659964),(1747,120959769223301),(1756,15369576596),(1757,139104060145821),(1760,139104932602013),(1762,1393940871747516479141375800033539079272562696),(1764,16711139395),(1766,11806208975237504278545),(1768,125909182554260),(1770,1080994217999245484),(1772,38388006967746293205090369),(1773,140754468831457),(1774,1153054010859290831),(1775,10330505479785952755729),(1776,1153045214430617760),(1777,12987016787982039588881),(1778,16979828889),(1782,1013430876330598560),(1785,38388006967746293205286972),(1786,1032259),(1787,14765236377),(1789,13577312605486631624745),(1792,1139547611097276600),(1793,9150634525732254580777),(1796,3568538477255042852988783921808678113652244500),(1797,314470925933311835586848563217),(1801,67),(1802,16711745608),(1803,2039875),(1806,1013411083510292628),(1810,4612122919274396745760),(1812,309519165702432890982991708228),(1814,15053034108739421585474),(1815,16711385116),(1816,1139547611097506012),(1820,309519165997544756919495245870),(1826,4612235510914549817373),(1828,828762948495523990),(1830,13577366650331427348521),(1831,136900204765236),(1834,14093884498193632993367),(1835,13577312601638340780073),(1836,29319919442341872734969864),(1839,103366625956788304536084501),(1848,9335137996365679403184),(1854,1153058409375014964),(1859,136902083592256),(1860,16711680064),(1863,12618036865012607426579),(1864,309519165702428384634585186336),(1866,13208364209366677250121),(1867,1324083581899038729),(1868,1540282755445891091),(1872,9445872508401713160352),(1875,120959433646132),(1877,8302021207809422663822),(1878,2576128491667288936085707345477676),(1879,4686036004053637881904),(1881,1585320401457225760),(1883,2039910),(1889,16711352344),(1892,986376289861664908),(1894,2039934),(1895,32038674249289998237229062),(1897,16711139430),(1903,100616321048628),(1905,119687567288493311217205314),(1907,14832746653),(1911,12101528030949210136644),(1912,11363433067675876794373),(1918,124826276812127629019258942),(1921,119688342114800850189107244),(1922,11806353092076257017881),(1924,4685981949314176983048),(1929,4612194981816908029997),(1931,38388006954235494054682697),(1934,108505778346419773397311553),(1938,11363649245956354228265),(1939,4612194978516762591264),(1943,1387177408666705956),(1944,14093884496543895789647),(1945,12618144960200965808201),(1949,1720444884026400827),(1951,12101424440460393652249),(1954,15089828501747556081668),(1955,1711436585125765173),(1958,14093884498193834369118),(1959,1657386792661942317),(1960,12987070831177568067609),(1961,172881056634404904272801227475779668123673),(1963,14905541226988472623148),(1964,125908846616709),(1969,14020088496555651866684),(1971,12987016787982040137801),(1975,89471357796387604540751878),(1976,10920981420936351916049),(1979,8052809885368284702762095335383058),(1983,11363649248705133256724),(1985,11363487112520941248532),(1987,3468379716619109343251),(1991,1139514621787897884),(1993,77379554481075717402075318),(1997,855785096552431751),(1998,17114792038),(1999,1720444885033271343),(2001,16644497534),(2003,136351724003460),(2004,136354543149262),(2006,14020088505352482988085),(2008,14905446628856040955950),(2009,42207532655818064223487422742362464392),(2010,1603338098971279396),(2012,2150175606465101724096830399414301),(2025,106115087212640),(2031,139104932864188),(2032,16979828883),(2034,19647332235236435579535368),(2035,1148557009912299708),(2037,3209972179399069605907),(2043,136354543165644),(2046,10330505479785952739345),(2047,1139543212245655772),(2055,1139547611097530552),(2060,136899399237656),(2063,24181209932196912868524040),(2066,70126184003803232857030790),(2067,108203546837467422882717769),(2068,2150158273491163044391430960373764),(2071,1121496923066540180),(2073,1878091761571389541),(2075,314470925933311839435676106760),(2082,14765236371),(2084,89162190343223924555874370),(2088,628949710696188990089914540102),(2091,2031847),(2092,2031718),(2097,4169459609949992132625),(2102,16711991398),(2103,1121524412534521928),(2105,1612345296145604655),(2110,136902151184436),(2117,1040442027123286151),(2123,16712073328),(2124,1153045214430617801),(2128,15100780697),(2129,1153060608197370013),(2132,10330568516987066195975),(2135,180758892994059742028555821076),(2137,1000352270494106844472545738784),(2142,125909182669001),(2145,828750302635262084),(2146,136902620463176),(2151,1116971875176751113),(2152,2064508),(2154,8560226112736668483719),(2163,13208377720165357707305),(2167,1000352270494138392211066683424),(2168,99139185689483229163495449),(2170,14905446628856040898589),(2177,96725429056282854917668884),(2178,1117016417612931269),(2179,140754468479133),(2182,1013415480079679516),(2183,125908712800453),(2187,16711942240),(2189,2150098845719558013830939430526982),(2193,14130777953351474946080),(2194,7674566190327542120583),(2198,11843381705806361255968),(2199,16980336836),(2201,819740897645371413),(2207,72845455396146612939227281),(2209,12986944719391476154397),(2210,11806488200064071442464),(2211,108211847827263496127111200),(2214,153823748218492402459968619448435975823366),(2218,11806208965891655467037),(2220,140212620182001502745039476981978791936025),(2221,12986944728737727979552),(2225,1010191112170163810792387452994),(2226,14093884491596093415511),(2230,8215069155850157857294708054753286),(2232,973058653721318497156032217154),(2233,1044949476249731207),(2235,12618036868861837647879),(2236,15237506057473787895815),(2237,139104396026081),(2239,2292152471877090238220027570757657),(2240,141304224686144),(2242,17114644582),(2243,53173338968778835835357546122576109593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711946 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc4aa8d9f1299 0x1bec045801b0002 0x27408480f501c2 0x22e370836e8037) (w 0x19a00dc01b019d 0x27144b4873d06d2 0x26bc88340cf8dba 0x38669783411afe)) (q (w 0x3860708dc11339 0xda40708a2f00cd 0x1f44b24067819e 0x1b6c69786dd00ce) (w 0x19e23280010036 0x1b8401b873d12b1 0x44bc23f8014806f 0x3866f288ca819f))) (q (q (w 0x19c37080371281 0x37046bf40378002 0x232a033c0010036 0x1b6c03e40f59bee) (w 0x34bc36e806712ca 0x33a084c4650002 0x11cc08fc431037a 0x4ae421886b15ee)) (q (w 0xb5c368824b04a5 0x282463d916517a6 0x25c195812b1522 0x257434385bd0ace) (w 0x86c2fe897312d6 0x25a44b28d2f1d0e 0x259c5fc84650dba 0xdc08480011b1a)))) (q (q (q (w 0x19c00d89730b5e 0x6c033897301c2 0x25bc6e089d2806f 0xde000801b006e) (w 0x2f9474c8b6f0ec1 0x20d43f6879513e6 0x16f422a85e91082 0x3b4c033c51103ba)) (q (w 0x25e36e89bf1306 0x3adc88b83411c29 0x1cac17e827681c3 0x3843d341098702) (w 0x1b8423280011a5e 0x29ec06540e18002 0x1e54064916c8257 0x21041cc838d0932))) (q (q (w 0x3260ee8de306c6 0x28cc7ab86f71011 0x62c125859519d2 0x33c220894d0ace) (w 0x4bc06488ab037a 0x1a1c2de89510256 0x774020894308e2 0x2fe436d86e108ea)) (q (w 0x148c00a40c98b5e 0x34bc064894a8257 0x35fc00086e108ca 0x6c01b8eb701c2) (w 0x843ac40c98002 0x27743d48eef0a8a 0x20e44f98c0515ae 0x2b742f48043106a))))) (q (q (q (q (w 0x2322010c51108a6 0x400d86e11bca 0x43209ac0c901c3 0x46c086c1e10bce) (w 0x4d446e8929026f 0x326000801b0192 0x1d84082806d142d 0x3f9c4e385bd0932)) (q (w 0x3fac1058bb30716 0x363402089b30436 0x26fc04b899517f2 0x16bc0ee86dd1306) (w 0x4d6229917e812f 0x30c464b8399033d 0xf641eb8c072152 0x210c43580ff0a16))) (q (q (w 0x2f8461487e30f16 0x1a1c2de80cd0196 0x32e09a81dd05e2 0x10c421c84ab019d) (w 0x22fc3b2860d0fee 0x3fac5ae807300da 0x263c4e789bd0436 0x10409a81dd05e2)) (q (w 0xe2c07d8b64819b 0x36340668fe70a96 0xbc406590c517f2 0x25c09a85af03ba) (w 0x2b9c4509164819b 0x2d40a78c6f064a 0x7743438be10262 0x122a05ac2f10b7a)))) (q (q (q (w 0x2d421384291046 0x2d617885bd14d2 0x31bc43b8c090c19 0xbc46638325020a) (w 0x3022067c21b03ba 0x3d14306884510da 0x16ec067806d02aa 0x4d40ee82f10b6e)) (q (w 0x86c2fe8131025e 0x18343c980f08273 0x33c08287b7092a 0x7741788cc704ca) (w 0x47c30640cf8436 0x33c039806d117e 0x273c4de813904de 0x4bc09a81dd131e))) (q (q (w 0x363436d80b50262 0x33405a90c517f2 0x6c2d78097026a 0x32400084651a5e) (w 0x1b9c4ac4097806e 0x271406580cd93b6 0x42328d2f0dba 0x32c05a80cc8197)) (q (w 0x34bc36e8097138a 0xdc06484650002 0xdc88b8000806f 0x25e08d902e806f) (w 0x38205ac8cf128e 0x25c00040c9806e 0xdc06488dd12b2 0x258c2f240378036)))))) (q (q (q (q (q (w 0x401b90968193 0x32e1b6810c806f 0x3e3c7ef40cd8236 0x6c0c48d7f0dc2) (w 0x3a82067c001006e 0x422070cc0f034e 0x2d0c29f86110c16 0x1c346f085fb2146)) (q (w 0x3f7c39481a7048e 0x1cec2d489e701c2 0x386623887d1fc2 0x52c06783fb0115) (w 0xdc6bf80e10562 0x22a067c0010036 0x311c07080e90236 0xdc0678d7f0562))) (q (q (w 0x32fa01bc01b0002 0x33e40b89390492 0x9346c1857b0bed 0x2e7c5948f9f13d2) (w 0x20d44fc89f31412 0x2c7c1a18ad9106e 0x16f437881db00ea 0x182c19f40e18a22)) (q (w 0x15a074c31306b2 0x33c00c80e901c2 0x26541b4894f102e 0x260c4df89a712d2) (w 0x6c00086dd08ca 0x38601b80d70e2e 0x33e40b80e9019d 0x20f46f188b1128e)))) (q (q (q (w 0xd0472a8369113e 0x1c5c36e85bd00fa 0x2ca4577407d8d0e 0x1bc477786ab154a) (w 0x170c2e084530d0e 0x21ac3fd8887101a 0x16cc02b851501d3 0x26441b4894b019e)) (q (w 0x1f44bd89a912ca 0x436e846501c2 0xdc06b87170036 0x36340c1894c80af) (w 0x12c44a185790af6 0x2544378889913f2 0x395444f883d0dc2 0x89a03ec5bd0d0e))) (q (q (w 0x1f437f87030716 0x227c4fc883d1bc6 0x1bc42de8e551132 0x3adc4a586870dc2) (w 0xdc00d80570dc2 0x202bc0d70002 0x4a02bc0571d9a 0x22449c40138042)) (q (w 0x118c7734021812a 0x846c6848d204a 0xe0c36e844108c2 0x5429190d480fb) (w 0x51c49c4095837a 0x3868c289c6819f 0x35c2de8ed30001 0x4bc098810a8213))))) (q (q (q (q (w 0x283c2d840498092 0x37d4024410b8326 0xfec2888b0b0216 0x16f40ee8037073a) (w 0x267c37389468093 0x35c08480490b7a 0x19c070404980ae 0x1b744c189bf132a)) (q (w 0x19e02b80d70002 0x19c4fa80131c29 0x77400080d70092 0x327c678401380ae) (w 0x332c02382210bb6 0x3b8c3f9894d0bfa 0xe740ee8f271286 0x40a2023c5bb0b6e))) (q (q (w 0x332c13780270442 0x25440238e25129a 0x250c0758f27129e 0x4c23886e100fa) (w 0x436e846503ba 0xdc02b839d0036 0x2009c001222e 0x4e0098027a12e)) (q (w 0x2023c7310e39 0x4c43ad40499d6e 0x1bfc161855b1de2 0x17742fb87bf1c72) (w 0x15e6e485b7011e 0x27d47b385810b21 0x3a3c35b8e4d00ae 0x27cc07188751076)))) (q (q (q (w 0x20043ca87d513f2 0x20143fe87fb1006 0x144403c8b2d0ba6 0x397a02bc4530682) (w 0x395c296888308b2 0x45dc047857b0bbe 0x2e7c38087031d32 0x27e440f8871107a)) (q (w 0x227444f87950faa 0x3d3445088991136 0x15c70a40678de2 0x35c01b80010092) (w 0x16f476640578026 0x24e2047c00101ae 0x1114220846122e6 0x1b84238906f0d4e))) (q (q (w 0x67437e88cd09f6 0x19c44c83a713f2 0x3adc37d8f4d11fe 0x35c02b808f1d9a) (w 0x400d80370026 0x15e37089508027 0x445c0008e170026 0x141456d40138002)) (q (w 0x3dc8b140678b02 0x23e03c8d591b2a 0x32a009c013004d 0x62436e88d50c9e) (w 0x4dc02388ca804f 0x11e000856d0172 0x30ec23d868b1d2d 0x22345488ad71d2a))))))) (q (q (q (q (q (q (w 0x114c2ee8fad110e 0x3cba065c65d0a22 0x41cc1ee82ed004a 0x2a4420084071c12) (w 0x20143fd87ed0faa 0x1f641ce845308ee 0x3b8c3d287f30f82 0x16f42dd85b71e4e)) (q (w 0x92070c511073a 0x1da462b8fad0536 0x1fcc23b87fd13f2 0x961ce8ee30f4a) (w 0x1ec74b804317b9 0xbb410487730f52 0x11ec359843505ca 0x2a4456b8871166e))) (q (q (w 0x223444787d513e6 0x198c7d68893110e 0x3840ef85dd004a 0x384c86284530a22) (w 0x362474840258b7a 0xe742fe84531c52 0x1ee06688ce8087 0x10c21990490195)) (q (w 0x384c01285fd1c52 0x195c086402588a6 0x432021c18911be 0x32e0c488d30caa) (w 0x9c03d810b0049 0x16f402383fb0002 0x16d42328d2d0372 0x9601b801b0026)))) (q (q (q (w 0x11e242834101a5 0x34e467808512c1 0x2442d24047808e 0xd8c761811b06da) (w 0xd42bc90450312 0x11c03d839d004e 0xdc696801b0002 0x9423280130372)) (q (w 0x32c1b688d2804b 0xdb436d8042806b 0x6e42de88c90087 0x6c0098d2d0dc2) (w 0x1d42023c00108ca 0x15b437786db008a 0x9437083830026 0x11600080370df6))) (q (q (w 0x2fe48128579079d 0x1b74232809b012a 0x41c180370036 0x145c17a82c080f7) (w 0x12a403d81111146 0x37cc32e804311be 0x11c1ce807d006a 0x6e40128045004e)) (q (w 0x400d801308ca 0xd0480c4025806e 0x2148178940804f 0x40bc4a740358236) (w 0x1b7432786dd11aa 0x9c46740438312 0x9e00084651a5a 0xd0436d902f12b5))))) (q (q (q (q (w 0x34b402180270236 0x4c23281b90002 0x400980b50036 0xd476140278036) (w 0xd6000801b0026 0x442021c2671191 0x3ec43e811308fe 0x36342bc8ee71b72)) (q (w 0x25c6cf88d30882 0x11c401a8d9f0086 0x6c0008025004e 0x2552012c013006e) (w 0x9446c811b205e 0x4e00d80130002 0x2d0a012c3810ddd 0x7fc3a485fb0076))) (q (q (w 0x1d241b480250b46 0x9404e8940804b 0x96000801b0026 0x9e1ec83d7009d) (w 0x156479d8f4f1d9d 0x28248bc88710c4e 0x7bc074888f1522 0x170c2e0868708a6)) (q (w 0x13ec2158057101a 0x20340f385b50be6 0x3adc76685d90312 0x168c012839d01ae) (w 0xdc00080130036 0x3b0a012c0011c2a 0x40128035a142 0x3d1a012c0130036)))) (q (q (q (w 0x96c3ea89f90a5a 0x10409788050ffa 0x40dc65a80870ba6 0x17cc7ac84fb1272) (w 0x44344ae896b12ce 0x3c242da85c10f8e 0x624378847d101a 0x114c03c86c90b46)) (q (w 0x2a144ad403b9d6e 0x34bc70a803b0dc2 0x4c01b801b08ca 0x50201dc001004a) (w 0x22e40b180bf1d56 0x3d6449c81471826 0x168c4ca894f1366 0x1b74009801b0d92))) (q (q (w 0xec6cf839d0002 0xeb2022c025006e 0x16d42f984fb0856 0x3b34023c687101a) (w 0x38546cf85a303ce 0xdc01d80d7008a 0x401280130036 0xee0428ec2804b)) (q (w 0x4c00080250069 0x3c4c01340258036 0x256c828886114a6 0xe744a78951129a) (w 0x1f407786db1282 0x6c36e84650dc2 0x400980370df6 0x23fc4ad4027804a)))))) (q (q (q (q (q (w 0x1b842c9810f0b6a 0x1bec0ff874905f2 0x16d447f8974806b 0x22b40fe81c50e5e) (w 0x1a8442687b91ee2 0x3adc01a89670436 0x940138d8d006e 0x400d80130b46)) (q (w 0x38e45049164806b 0x45c23687e308b2 0xf6417881d91596 0x1161ce892f07ae) (w 0x14e404180df2249 0x26d40f38045116e 0x26f2022cd9f12fe 0x26844d980450db6))) (q (q (w 0x9c6c680351b3e 0x2fe401b86dd08ca 0x4c2d18001004a 0xec07a40278036) (w 0x6c00985a30002 0x37dc4694035804e 0xd41ce82931b1a 0xdc0128471004e)) (q (w 0x6c00985a30002 0x1f9a009c001212e 0x16fc27e401b8602 0x1ce43a38972804b) (w 0x74403a8e58804f 0xde0a98e88806b 0x3a24009869d0001 0x440c30440458002)))) (q (q (q (w 0x1e2c3e58f0502be 0x16f40ee8efd0fc6 0x2340408cd2809f 0x13c1ea8fb3037e) (w 0x4b445581e3018a 0x1194408867d0d1e 0x16f438b81dd0d4a 0x253c05988e508a6)) (q (w 0x25444a580010dba 0xadc022894301ae 0x101a027c01305fe 0x35d43f188431a16) (w 0x355c4a640578bfa 0x9045608f5700ae 0x2efc3b087a91f62 0xadc027810501fe))) (q (q (w 0x2cc47285af0e56 0x253c4a1801308aa 0x1140ee89510dba 0x35c4a585bd0002) (w 0x91c11c8276809f 0x8449c828705fe 0xe44858fe10eee 0x63c098803080af)) (q (w 0x253402b88e50206 0x16f402789470072 0x250c009837f0d4a 0x252c0ee895101ae) (w 0x25643d38001008a 0x1a3c035404f8002 0x3ec45580b700af 0x24e42a5804100b2))))) (q (q (q (q (w 0xe46d390450042 0xf641eb8033128e 0x293c71288e50af2 0x1a942de884f1a06) (w 0x35c4a1801306fe 0x7744a886dd129e 0x1e9c022839d0002 0x13e000894b009e)) (q (w 0x19dc66785371f25 0x4c2d08ddb1aae 0xa9c6ee857280d7 0x3ff203ac5a303ce) (w 0x7c42da88ab01aa 0x1ee08185fb0be2 0xf5c3c6863b16d9 0x2b0c3b4889307b2))) (q (q (w 0x1f6081839d15fa 0x14c400a85c70aed 0x152c6ee807b063e 0x4bc098807d0af2) (w 0x250c0a58453126a 0x1ee03a88e512a2 0x1da43f2878d05ed 0x14ac2bc831d0442)) (q (w 0x3e4c509832f1efe 0x14dc0878a4b156e 0x250c352807b128e 0x40c4a886dd129e) (w 0x35fc1ce807511ca 0x256c02280d700d6 0x4c000837f0db6 0x13c03a88e5039e)))) (q (q (q (w 0x437080450026 0x114c6ca8032809f 0x160402b8dc48067 0xf5c1ec839d1a06) (w 0x22ac64385bd149e 0x8449c804100b2 0x251c01c8da7208a 0x340c01988e50af2)) (q (w 0xdfc4a8894b0132 0x25641ce89430e5a 0x4c02787390e8a 0x3e4022800101ae) (w 0x840ee894a8043 0x4c0278745008a 0x13c396895b0002 0x437080130002))) (q (q (w 0x15e4718894c8043 0x250c009875d052a 0x11601089510002 0x25040228c632265) (w 0x16f4009895901f2 0xc8c047404581ae 0x3e4229802512a2 0x250c01080450de2)) (q (w 0x2392022c0d70b7a 0x13e0e8894118c6 0x13ec2ef8b310d8d 0x20844fc8801196a) (w 0x177c3814057903a 0x1f544008893196a 0x3bc202cc3290fa2 0x9343ad8efd0f96)))))))) (q (q (q (q (q (q (q (w 0x1641ca83a70c56 0x3a3c2ae86d7029a 0x1d1c02b821f13ba 0x25444b686850d26) (w 0x3e42298f171282 0x76c02789590de2 0x4c3528001008a 0x35c2de89430042)) (q (w 0x1140a98940808b 0x11600986a50002 0x2a342cb8bfb0029 0x252c7e980579a1a) (w 0x16600080130e8e 0x2502035c1cb00ad 0x55a022c04500b2 0x1bc4a789510066))) (q (q (w 0xce238894303ba 0x1ea02ccda11295 0x164009894b0e8a 0xdbc36e803301f2) (w 0x52c010804507f6 0x1d14035800101ae 0x436e80331296 0x8402280d70026)) (q (w 0x38941ec8cb08067 0x27fc0cc88a109b2 0x9ac1ce86f1149e 0x86c2fe89591fd6) (w 0xe452c894d0e72 0x7742de8951128e 0x406b89430026 0xfec1b7803301f2)))) (q (q (q (w 0x1be01080450296 0x1bc4a5869f128d 0x1141fd836f0066 0x4009814b0042) (w 0xce1f588e48043 0x8601087a70001 0x19443298bbb195d 0x16341eb8288808b)) (q (w 0x350459482bd13d2 0x1fb43dc89f9113e 0x1574412881d1046 0x1bc41ce845313ee) (w 0x4370802080df 0x1d63a280748043 0x213c66d81cb0059 0x9c465813711ce))) (q (q (w 0x15b400980010e8e 0x11940108d2d0b7a 0x15b405c86ef004f 0x84000801306fe) (w 0xdfc1bc8ec2805b 0x1ee01080010026 0x4c00087391afd 0x232406688e480fb)) (q (w 0x114c00085bd001a 0x256c23280211a5a 0x124016807b00fa 0x2392016c0010dc2) (w 0x84761407b826e 0x214744407d8002 0x32c2040c00100fa 0x199c3e5857b1412))))) (q (q (q (q (w 0x384c5788f250c02 0xe742328d2d0b7a 0x2072041c21b0de2 0xc6c579898116fe) (w 0x17f40cc80830dae 0xe742328d2d1c26 0x21634886930de2 0x1d6c05680f31f05)) (q (w 0x15ec4058281058e 0x20d438187010962 0x20744f987d513f2 0x15740348071104a) (w 0x384c00986a500de 0x1a4c378839d0b7a 0x114c78b80850d22 0x1802034c4651a5a))) (q (q (w 0x4cc10c878522e2 0xa02037ce1314aa 0x221c41a80ad0962 0x1514037823f1aea) (w 0x4c3528f3315e6 0x1bc41ce85bd1c26 0x3c5c04286910d26 0x11940108d2d08a6)) (q (w 0xf5c4f4406f80d2 0x27cc41180ad113e 0x16f400986a500de 0x3c5c34986f1073a) (w 0x2bca037c4651a5a 0x27cc6ba84c9015e 0x75c00e80bb07ae 0x1b7430f88e5130a)))) (q (q (q (w 0xfec2388e130002 0x34b42de804508a6 0x437084650042 0x1342bd878680e3) (w 0x215441a8afd0962 0x207441089f313f2 0x1b5c18e869115e6 0x1a40378f170daa)) (q (w 0x114038839d0de2 0xb4709804908a6 0x8469685bd0102 0x423a807d08ca) (w 0x342016c0010db6 0x34c05c88cb004e 0x4c35281530042 0x16f423a40278002))) (q (q (w 0x1162328d2d0002 0x3b0c37084ed12b1 0x400980210093 0x1b84722807a809b) (w 0x11d476186f106da 0x40138045009a 0x436d8021005a 0x1ce404586ee804f)) (q (w 0x8446788dd0c7a 0x400986a502a6 0xfc0208030809b 0x31a44558ab501f6) (w 0x23945de81d700be 0x251c4a880431bca 0x11470986e112b6 0x54c013804d1d12)))))) (q (q (q (q (q (w 0x4009802d0d4a 0x35fc23280211a5a 0x1a9401b40318002 0xfe3708042806f) (w 0x1d8c18e8133140d 0x2147ab808308b6 0xaf469189e91e62 0xe742de86f10332)) (q (w 0x17f423280211a5a 0x207444c84750e4a 0x3adc01f8c190fca 0x40188037073a) (w 0x9c010802d0026 0x15a013c0010db6 0x6e4761874503da 0x4c0008021004e))) (q (q (w 0x121c8b9846e8003 0xf0c15a830c8027 0x2022010c6950766 0x450c63085b922b6) (w 0x14bc095402783ae 0xc62c0891e805b 0x1bcc2b78e9902e9 0xde4f985b70a86)) (q (w 0x168c1af8ded0979 0x1a0c13d404183ce 0xa3a022c345041a 0x14a45c287210c6a) (w 0x30c49c404d818e 0x3b2405880ab0e42 0x1cda02fc81702fa 0x17c2eb910f16b6)))) (q (q (q (w 0x43d4142405f9dce 0xd8419c4027804e 0x1a600081210456 0x1be00083cb1b75) (w 0x266c038c73909d5 0x4038407b8002 0x1ebc030835c80e3 0x8ec0f48d7502ce)) (q (w 0xd2c00e83d5068a 0x29445e811d114e 0x42de86e91386 0x10ec47a838b003b) (w 0x1ec03889570232 0x4034805b0242 0x16c338899a80c3 0xb3c4aa405b80c2))) (q (q (w 0x16c36e86e104ce 0xfcc02dc5ff00c2 0x34b402d8ecd1a5a 0x16c62381b880b7) (w 0x25c202dc0010242 0x4344232805b1d12 0xcea02dc0010142 0x18600087130a8e)) (q (w 0x31b2034d0f521dd 0x419b407b8002 0x31848a1802680fb 0x1fac42084d90152) (w 0x1e545488a090f6a 0x9e3c587910f26 0xfec3399181194d 0x15ac4c640818002))))) (q (q (q (q (w 0x1c141db811505fe 0x69402e83af0e32 0xd044ab89d10692 0x411580551336) (w 0x3e9c6194083a0b2 0x6940f887190e0a 0x22f42da89570692 0x266c4e18e0b101a)) (q (w 0x16847ff89d100aa 0x20c4d690570002 0x11944d1805b11b6 0x20e4b883f313ae) (w 0x446c7ab86f919b9 0x45140af83df0f7e 0x21043f6879522aa 0x11541b88f87194a))) (q (q (w 0x1e44c589cb0b7a 0x23d41f9808583ba 0x1544cd867300de 0x4534659406f8002) (w 0x16f4042827108aa 0xbc40ee80791316 0x32b2043c0010a22 0x2e0c2db81010096)) (q (w 0x35641458b19166a 0x7741a1851108a6 0x1ec47a8f9d00f2 0x1bc4e8808713b2) (w 0x1544cd898b1396 0x11944d1805b11b6 0x4041897113ae 0x12c8bd89ac8097)))) (q (q (q (w 0xa74603406f93ae 0x1f9c43786ad0a36 0x203418086870b82 0x17fc37480111386) (w 0x1e478482f11316 0x11944d189570002 0x16c46d80551336 0x25c4041806f13a2)) (q (w 0xc044e140878002 0x39460386e30fce 0x276452883c70716 0x1bc4e882f1010e) (w 0x25c4041804b135a 0x1544cd898b0bfe 0x11944d1805b11b6 0x2742025c00113ae))) (q (q (w 0x1c4d680810016 0x1544cd89a30096 0x1e000846513ae 0x2e94233400b9afe) (w 0xe041fc900e8097 0x2af4377406f8002 0x20600087390c62 0x1b7446a8341007d)) (q (w 0xac41988fde807f 0x2362041c001188e 0x34bc2ff8081007e 0x1c04181b900b6) (w 0x16c54184650016 0xe041158ad0807f 0xb544a340818002 0x1b7403780810dc2))))))) (q (q (q (q (q (q (w 0x1c04184651a5e 0xedc60a406f8016 0x1e7436540818002 0x24c6ac88ab09f6) (w 0x252c2de894f00f2 0x3a241ab89470102 0x1bbc53c86e120fa 0x19cc01c87390c62)) (q (w 0x20600080830dba 0xb40e887f51155 0x1ec89784fb11ca 0x244aa844108ce) (w 0x16f43708001128e 0x2f6c85484928013 0x1e2c41a81d11f0e 0x265c6998c2f001e))) (q (q (w 0x18dc1a6899912ee 0x1b742ff800920de 0x41b400085bd0e2e 0x2604191170dba) (w 0x3adc2de880d212d 0x2040049117001f 0x34bc01f805b00de 0x2c003808308ca)) (q (w 0x7ca003c0071d9a 0x45f840098002 0xb61d080308017 0xfe24d81010ec9) (w 0x16e00081150671 0x9d448e80531271 0xa8c3b7405384fa 0x9241a48275041a)))) (q (q (q (w 0xd1c0f9406f8002 0xc5402940818002 0x4115805b075e 0x1dbc17d827280a7) (w 0x69411583e50d9a 0x19a2041c0010492 0x29447a88bd1716 0x1544cd85bd003a)) (q (w 0x47445386e91386 0xe2c4ec834b00ba 0x1b9c37589a30876 0x255c05089710242) (w 0x38740dc401d8002 0x255c090834b003a 0x169a00ec00111b6 0x274425384b90546))) (q (q (w 0x1bc04183af12e2 0x268c1c5898d08a6 0x1bac0d2805b0e32 0x1544cd822b0692) (w 0x744ab86e91386 0xc14060405b8002 0x2e2c02f8721009a 0x4b40f181270006)) (q (w 0x27c4354868511ea 0x1c5c2de8f17010a 0x1c2ec80110aa6 0x255c37489c308a6) (w 0x266c02d807918ea 0xfcc000801d00aa 0x26247a28b82809b 0x2744178828b0a22))))) (q (q (q (q (w 0xd0c033849b009a 0x262c4e580071b2a 0x114c00e805b00f2 0x270c02a899b18ea) (w 0x44ab80110dd2 0x168c47d84f0809b 0x3e9a02ec00103ce 0x1c847fb805d11f6)) (q (w 0x49c00185a31ba2 0x402689ad12ae 0x1760c288968007 0x6e177801b1a69) (w 0x7c40e1886500b9 0x161c7b1405d9fee 0x170c2e0851d13f2 0x5744f88b830f1a))) (q (q (w 0x1c8402e828e80bf 0x3ea45c380a280bb 0xabc05f80c701da 0x8c4188833b0056) (w 0x1546e8913f00ba 0x14f400e814b12ae 0x2c8a015c00103e2 0x3ccc26a8197086a)) (q (w 0x27cc54888010ec2 0x1e2c3c883d719ae 0x57c7f290af203e 0x4bc098802b01f6) (w 0x6c45e805f025a 0x17fc00188f50746 0x1e44c589cb000e 0x31d4229801d00b6)))) (q (q (q (w 0x1ba44e180551336 0x1344d689570022 0x255c7d180010d4a 0x205400188f48057) (w 0x274417883010fce 0x262c00385ff0056 0x1ba44e1899b00b6 0x7402a8c7512ae)) (q (w 0xfc3ae40038002 0x365403380651f0e 0x7442c285bd004a 0xae378845300f2) (w 0x36640148ce5013d 0x2c8c65a8fa7095a 0x16cc2e087af0ff6 0x2044e8880d1e12))) (q (q (w 0x1c2ff802b135a 0x16c03c898b1396 0x266c63a8453003a 0x23d437489c300aa) (w 0x25c41a387191026 0x3e8c00089570006 0x282438f400392ae 0x19c7a88835161a)) (q (w 0x1bc42de80251b2a 0x762c281d108a6 0x95a014c2cb0005 0x111c612867f0d76) (w 0xce430b8615024e 0xfe41c083350dde 0x1b7400386fb0456 0x139a01fc0010006)))))) (q (q (q (q (q (w 0x400180070df6 0xfe1fd803e809b 0x147a02ac0010bd9 0x110431b8467217a) (w 0xa02dc0010006 0x2294861405d9d9a 0x445c2de80a5001a 0x18c402e8d39123a)) (q (w 0x114c0908abd000e 0x1b744a785ff0086 0x3600080031192 0x2e6463482330015) (w 0x1c288874311ca 0x4842ff8043157a 0x255417880031192 0x401f8029001a))) (q (q (w 0x5c40928c688017 0x2c0dc81ed02d6 0xc4648abd0242 0x8547ab400b8002) (w 0x126c7a283a119ba 0x19c4f886931012 0x16f478b80251b2a 0x1bc4229807903ba)) (q (w 0x7c400d88aa801b 0x1d1403a805711ca 0x25444a1800d1296 0x251c3d386dd129e) (w 0xa400385ff0072 0x6e0058003007e 0x251c83784410095 0xc00386fb0bfe)))) (q (q (q (w 0xc2012c0010036 0x2b6c4c48b831e8a 0x114c14585110686 0x940ee82f100f2) (w 0xfc0148943000e 0xc36e894f12a2 0x9600d89550016 0x2a140f3804712b5)) (q (w 0x1f9c40a88e50b46 0x252c02d89470602 0x6c4aa82f1004a 0x17fc01f894f0016) (w 0x250c00186dd000e 0xac019400b8052 0x14c36d8d7b12b6 0x250c00386a50072))) (q (q (w 0x41f436e894f12a2 0x101401480031282 0x1e9a003c0010016 0x255402689470682) (w 0x1b744a78029000e 0x231c45540078006 0x256c55487a30dbe 0x1b6c3a48955128e)) (q (w 0x1c4a58d3900b6 0x253c202894120fa 0xc36e80290016 0x1b8400140078002) (w 0x357449c4003800e 0x452d81f51ada 0x2e0008334800f 0x41f200dc0010671))))) (q (q (q (q (w 0x41a340258002 0xae000833a8053 0x49a01cc0010679 0x408a403f8002) (w 0x11e00083308087 0xcca025c0010251 0x41df404d8002 0x16e0008a2680a7)) (q (w 0x2af202ec00114d9 0x41da405f8002 0x19e00086cc80cb 0x2eb2037c0011699) (w 0x438240838002 0x21e0008a02810b 0x33ea045c00119b1 0x4506408d8002))) (q (q (w 0x2460008c7e811f 0x1c5204ac0011979 0x44bc40978002 0x2760008c6a8133) (w 0x393a04fc00111ad 0x453c40a38002 0x2ae00086968153 0x1dd2056c0011cf9)) (q (w 0x475340af8002 0x5e00080168163 0x3b7a059c00114e1 0x409240b58002) (w 0x2e60008160816f 0x34ca05dc0011025 0x409040bf8002 0x30e000834a8183)))) (q (q (q (w 0x1dfa062c001157d 0x41de40cb8002 0x3460008366819b 0x282069c00107f1) (w 0x41b040a18002 0x35e000835a81ab 0x4206fc0010451 0x41a440118002)) (q (w 0x38e000822481c3 0x10ea072c00109d5 0x413440e98002 0x3b600084e481d7) (w 0x48a077c0010bd5 0x22424740018002 0x3d6012800881e7 0x35346348d511271))) (q (q (w 0x35c00440f78b9e 0x336066807c8013 0x34207cc7951601 0x26449c40ff8a52) (w 0x12c49c41018166 0x37c00d40438086 0x21408041038096 0xd14042c2450492)) (q (w 0x3ae07080eb0e42 0x37406c80630179 0x12c06f803880c7 0xfc06640399272) (w 0xe605980388097 0x26ea059c2a1046d 0x14422f40bd8006 0x91417f8cf901aa))))))))) (q (q (q (q (q (q (q (w 0x14600180c101da 0xe141a2809f0901 0x14414780970156 0x3b4074806f027e) (w 0x255c46d80d50182 0x914724405193a2 0x9247cd40ab81c2 0x38404240cd81c2)) (q (w 0x40c7d380ea810b 0x255c06ec0e101b3 0x2dc468140df93ae 0x33fc01f807d0716) (w 0x77472288f501c2 0x37c378897112ae 0x14667f85bd00a2 0x2b403e870900b5))) (q (q (w 0x12484b40ad8706 0x21543678c788093 0x2e443428e95146e 0xd427d88ab062e) (w 0x17f44a3845322b2 0x29644a1894d11ca 0x1ce45ab86e11d6e 0x16f41bf8d7f017e)) (q (w 0x425c0018cff01a6 0x105a01ac0510092 0xbfc77386d90a42 0x25c04e806f19f2) (w 0x34c0018103007e 0x1b846af837f0093 0x16f437089410df6 0x1bec024409d8de2)))) (q (q (q (w 0x27467f404986fe 0xd601a8051212e 0x16aa028c679046d 0x380c45e80b101fe) (w 0x266c074861d0126 0xf45de86430006 0x4405a806f046e 0x236c02e89570186)) (q (w 0x16f486889d112e2 0x2760018cff006a 0x3acc0648f771015 0x3d4c68240b183ba) (w 0x7742de82e7073e 0x33a41c78f02817f 0xf5c3df40c99606 0xb7461440df87b2))) (q (q (w 0x15f41c78a7d0f7e 0x7742de85831ea6 0x2fc0ee85bd0192 0x3a637c8ce28193) (w 0x1e3c41e8a950161 0x1f9c3f5912d1412 0x3a43df91450fc6 0x2fc0ee85bd1f0e)) (q (w 0x16f41b880bf01be 0x23d2058c9cb1316 0x33fc4eb80b100f6 0x27601a809d12e2) (w 0x340c002803d002d 0x2d4037828d046e 0x1744ab80110186 0x25c40018cff11b6))))) (q (q (q (q (w 0x181a00bc09d006a 0x155c03686d301e2 0x17a426982110eb6 0xac3df90a91d32) (w 0x211440f883d14de 0xe2c1c886fd0f2a 0x226444d889f0af6 0x27a462e8cdd1142)) (q (w 0x77468b85bd13fe 0xdc41a403d8de2 0x16f453e89810bca 0x262c72a8643006f) (w 0x255c0ee8d1713fe 0x1bc42de89bb1c8a 0x422c4e1405d8006 0x648a388bd1272))) (q (q (w 0x17a43b080310a06 0x20f48548e990bca 0x227c3ca881f10a6 0x205c02e88a11136) (w 0xf5c7ab87c50f32 0x345c4e5898b007a 0x23d401f895703ba 0x1bc42de89bb1c8a)) (q (w 0x3e7a00cc00308e2 0xc4011403da246 0x31541a183910742 0x644cd8079001a) (w 0x272c4dd8d17007a 0x1bc42de81dd1316 0x5c4b8800319fe 0x8da00bc09d006a)))) (q (q (q (w 0x6ac388401980de 0x380484b4023808e 0x425a02ecec3018a 0x434402e8ec300e2) (w 0x144015405d802e 0x16ac29080d10e1e 0x146001808f0a96 0x380402880230085)) (q (w 0x18f437089590e72 0x3d5c0644023a12e 0x2fc01383df1eee 0x239403c84551f0e) (w 0x250c4a38951129e 0x2a437081dd0b7a 0x2662013c6dd0e72 0x8c6bf8027001e))) (q (q (w 0x5c01a8cff00ba 0x1f2007c0171d12 0x23c11b4023818a 0x30405180230552) (w 0xd437088c90006 0x2944554023802e 0x357c4a3894f000e 0xc36e808d0dc2)) (q (w 0x16f4011805f1d86 0x1bc400b803519fe 0xb466e4007801e 0x28ca011c6f118ba) (w 0x1f143cc8031006e 0x134401183d71eae 0x352c4ff8d17002a 0x253c0c4803f1562)))))) (q (q (q (q (q (w 0x250c6af894d12a2 0x16f40ee803d0de2 0x33fc36e86e10006 0x2544006894e8047) (w 0x1b84006c943128e 0xd467f80070046 0x3a2400780170dba 0x2e40454007802e)) (q (w 0xa44eb80530e82 0x3e00389d112ae 0xb1200bc0a111b5 0x28cc62e837b0756) (w 0x23d40e885851a06 0x5c4e589570176 0xfec2de800f0de2 0x425a007ccff000e))) (q (q (w 0x8445540278d3a 0x25644a7804f0126 0x1b7437083fb0b7a 0x9c84b8747004a) (w 0x1c007803b02a6 0x248400e402199fe 0x25342fe88e51ea2 0x1b8475b80491286)) (q (w 0x54c84b80030b7a 0x7401940278076 0x9436e8943129e 0xec01386e100f2) (w 0x74479402d82a6 0x261c4aa89c10176 0x1b740138079005a 0x3c010803b02a6)))) (q (q (q (w 0x1a2003ccff000e 0x20242bc80af056e 0x1f8c41a8c610bca 0xaec617843f0a16) (w 0x190c07080110b7a 0x2a44c589cb11ea 0x1c352875313ae 0x255c4b880bd0e2e)) (q (w 0x127c4cd400f99fe 0x154c30e8341082a 0xbc32180030d4a 0x2d4061806f046e) (w 0x7600188db0182 0x275c05480b111e9 0x1d4c4b8800f003a 0x255c38b80070d4a))) (q (q (w 0x37cc321400f99fe 0x23d401f807d0716 0x25c44ab8e4501c2 0x1c67f85bd017a) (w 0x2a6a00ec00f0de2 0x3abc537868d0a02 0xbc44ff81071a2e 0x272c4b889570022)) (q (w 0x2f432e8bb11316 0x1c67f85bd003a 0x2b2007c00f0de2 0x335200ec0c101a6) (w 0xc47e40218136 0x3b0c00e8e14804f 0x22aa00ec6dd00ee 0x15e468a85170196))))) (q (q (q (q (w 0x239417881d70a96 0x3043708941129e 0x17c761807b0dba 0xaea00ed0d1003a) (w 0x1b844a888ab0042 0xd048318e150706 0x9c23c844f0d0e 0x2d5c7448eb70b7a)) (q (w 0x3c00e8d7f00f6 0x29ba010ccff000e 0x16f405f8fb90d02 0x142c1ec83d71c5e) (w 0xbc45348be11852 0x109c744807b0b7a 0x1a1c137802708f2 0x41b403d8b570b7a))) (q (q (w 0x35fc010801d0dba 0x76007800719fe 0x1bbc1c180e5119d 0x39446a402181a6) (w 0xb636e84710682 0xbc44a78b05175d 0x3a2401680210dc2 0xc36e86a50b7a)) (q (w 0x253c1a08a3c8043 0xb606986dd0dc2 0x1b744a080230019 0x1bec3a88021005a) (w 0x3c00e87170d4a 0x3c3708cff000e 0x255c0428cbe801b 0x35c4eb80530072)))) (q (q (q (w 0x1cf4043400f801a 0x35c00ecd7f00a6 0x1c352800f0006 0x13ec68c400f801a) (w 0x20d46f185e9117a 0x11e46178415089e 0xc35285bd0c3a 0x8e01482508043)) (q (w 0x270c1a080211335 0x40447a81d10046 0xa405d89d700a6 0x33fc46d80bd12ae) (w 0x3c00680a1000e 0x3c012801c801f 0xc00680070d4a 0x2ec6a188f4801f))) (q (q (w 0x5c05e865d12ae 0x340038cff0b7a 0xe200bc00f0de2 0x113c27d838301e6) (w 0x6346c388cf0716 0x19741a088ff1be6 0x1bc42de80ef090a 0x94025401d8006)) (q (w 0x9c32e8d431c5e 0x9400e86f10b7a 0x3c00b83fb0142 0x6e4006800719fe) (w 0x1c440238c46800f 0x5aa006c2b10b42 0x1c06a81ed0bce 0xfc020400f8182))))))) (q (q (q (q (q (q (w 0x205c06780aa802f 0x1bba00ec103012e 0x26ea010c0d306fe 0x1a011c00311fa) (w 0x19c01c40098012 0xb60218c46804f 0x1a017c73f0151 0x1d14010403180aa)) (q (w 0x3e00788da8043 0x255a019c0e112ad 0x23d201ad0d101b2 0xe2c1d1807d007e) (w 0x9240448044806f 0x1bc1e9809e8077 0x40c01c80431272 0x3ec33682728073))) (q (q (w 0x1c8404180e30616 0xe412480cd07aa 0x40c01b801d1f4e 0xfec37d89570022) (w 0x3e0078033006a 0x26007800912e1 0x3dc0b580b719f1 0xc06081ed02e2)) (q (w 0x8da019c0c3001f 0x6d4000802b0556 0x1a000c003007e 0xce46d89570066) (w 0x6600180190035 0x1c6c26b84e101b5 0x15fc2c3849b1d5a 0x28244fc877d0e06)))) (q (q (q (w 0x34d43f187e50fd2 0xe8c378807305de 0x292c1dd401b8f8a 0x3e9c3f69186806b) (w 0x2bf406388651126 0x7c401a85791f52 0xf641eb801b117a 0x3f4405403587aa)) (q (w 0x170433387e71c5a 0x2c4456184010b86 0x8c3788cff19ba 0x345c01a803d8746) (w 0x23d44eb86f10746 0x8c29b8017003e 0x262c4e5800919fe 0x2044b880110066))) (q (q (w 0x153a00bc957000e 0x2b5c37489c321e2 0x373468087e701f6 0x39c43748e02803f) (w 0x14f40f88305227e 0x330201ac003005e 0x3d5c3ad8c77043a 0x455201fc3d70f7e)) (q (w 0xfa020c2171592 0x8c67f8f8708aa 0x3cfc0d18062807f 0x3ab42848433014e) (w 0x3d5c3bd803f0b86 0xbbc00f83d70082 0xadc47a8035117a 0x1cfc2d080af005e))))) (q (q (q (q (w 0x444c589cb19fe 0x255c003808112e2 0x5c4cd80790046 0x25200fc0090066) (w 0x1e3c6628ddf2152 0x24c42cd87e70f66 0x14f40d9402f85de 0x1941fa802f117a)) (q (w 0x79c2d180010716 0x25c4008898b11ea 0x3ed47b740018102 0x87421b88450f6a) (w 0x3ddc3ad878d0f22 0x1eac03c8f8708aa 0x5740978f76805f 0x199c2198b2f0f1a))) (q (q (w 0xf5c3df802f1d5a 0x41d1803d07b2 0x7c4eb86f11a2e 0x8c00b899b00f2) (w 0x262c4e5800919fe 0x2044b880110066 0x84000c957000e 0x17c34f4009800e)) (q (w 0x232200bc0070002 0x43a2801701ca 0x11c3884017800e 0x1d14006401f8b42) (w 0xf641eb801a801b 0x7c447288ab007a 0x1ac68b805700ea 0x346bf86f112a2)))) (q (q (q (w 0x43a28cff0046 0x5c4a18009000e 0x407a89408013 0x43708009000e) (w 0x3e9c01d80388003 0x2742004c103003a 0x484b400d8002 0x2cc0484001801a)) (q (w 0xc01480990016 0x5e001894c801b 0x255a00dc0d312ad 0x1c00d80218562) (w 0x376441388608037 0x25444a78a5314c2 0x255c36e803118a2 0x33fc000801b21a2))) (q (q (w 0x3c464401b802e 0x3e003895700be 0xdd4623873b003d 0x1c1fd8021000e) (w 0x3e007814b0036 0x34848738b291189 0x3c7447488ff14c2 0x25444a786870bfa)) (q (w 0x197437889430dba 0xbc400790d1002e 0x255c00d8cff0002 0x253c0738058801f) (w 0x253436e80250e92 0x176400789571282 0x3e0018001000e 0x4a00bd0d101ba)))))) (q (q (q (q (q (w 0x426428f8015087a 0x154c00086a50942 0xc00385a119fe 0x311c3ca8c8e8027) (w 0x4427d8dfb10ee 0x43438007001e 0x17cc8829172802b 0x5c3528415005a)) (q (w 0x1c86885a10002 0x433c00a401b8006 0x5c4e1801b0a72 0x168402d88db00fe) (w 0x18200ac00721a2 0x1c623804d008e 0x21dc07d80f8803f 0x37541568c310056))) (q (q (w 0xbc4352865b0e0e 0x45cc00f80030002 0x540f885ef117a 0x1fc4e18013005a) (w 0x10542d0805b11b6 0x434400086a5002e 0x2c6a009c003000e 0x37ec45e887700e6)) (q (w 0x1a1c00884fb0a72 0x236c03f80011386 0x6407d85a100b6 0xb4002800f0026) (w 0x5600b800721a2 0x7e1a2876f1985 0x22f400f83d51a01 0x3ec00a801b03e2)))) (q (q (q (w 0x10540a380130032 0x16c46d800f0d4a 0x400b807f0b42 0x1c868802d000a) (w 0x1600786e90006 0x20243f686612165 0x170442c827f0fe2 0x17f4406902708a6)) (q (w 0x26ec4c589cb0d0e 0x266c26e800f0022 0x1403f801705e2 0xc67f80070002) (w 0x270c374800e800b 0x2182002c0050023 0xe44e180cd07aa 0x2400e8fa707c6))) (q (q (w 0x26ec00083fb006e 0x38408180050df6 0x2a004c003001e 0x2f4c1c588992066) (w 0x1432e86f11be6 0x2e00189bb0002 0x3e9c06680ab004d 0x40c004897107ce)) (q (w 0x3212004c00f01c2 0x227424d8829072e 0x12bc2e089f910d6 0x2c4288a9110aa) (w 0x13042fe9027047a 0x33fc00385d90d0e 0x1974378898b1396 0xc00089bb000a))))) (q (q (w 0x384004899b0c86 0x28a40064009801e 0x12bc41483a312e2 0x17046428b9d0716) (w 0x23fc26085fd1a42 0x33fc00385d90d0e 0x19744c589cb001e 0x400489bb000a)) (q (w 0x3c37080110006 0x326a001c3f30003 0x186db0002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h52 h58 h59 h64 h79 h106 h108 h122 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711946 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,Z820,(R (R Z1629 u28 28) u64 64),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z173,Z3861,Z173,Z173⟩,(R u21 Z1046 21),Z1854,Z2803⟩,⟨⟨Z470,Z3992,Z470,Z470⟩,Z1216,Z2019,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z656 79),Z4088,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u21 Z1467 21),Z2343,Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,Z1657,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z190,Z3886,Z190,Z190⟩,(R u85 Z1103 85),(R u101 Z1891 101),Z2855⟩,⟨⟨(R u106 Z501 106),Z4027,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1293,Z2043,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z704,Z4125,Z704,Z704⟩,Z1515,(R u106 Z2367 106),Z3458⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,(R Z957 u27 27),(R u106 Z1752 106),Z2692⟩,⟨⟨Z332,Z3918,Z332,Z332⟩,(R u21 Z1142 21),(R u101 Z1935 101),Z2906⟩,⟨⟨Z547,(R Z4050 u27 27),Z547,Z547⟩,Z1375,Z2061,Z3305⟩,⟨⟨(R u79 Z772 79),Z4150,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1540,Z2394,Z3522⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,(R (R Z1013 u28 28) u52 52),Z1797,Z2766⟩,⟨⟨Z392,Z3942,Z392,Z392⟩,Z1189,(R u37 Z1974 37),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z596,Z4067,Z596,Z596⟩,Z1434,(R (R Z2218 u105 105) u108 108),Z3325⟩,⟨(R u79 Z804 79),(R u79 Z1582 79),(R (R Z2456 u44 44) u64 64),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z836 1) 21),Z1635,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z177,Z3874,Z177,Z177⟩,(R u85 Z1062 85),(R Z1866 u108 108),Z2812⟩,⟨⟨(R Z481 u42 42),Z4004,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1220,Z2024,Z3200⟩,⟨⟨Z671,Z4096,Z671,Z671⟩,(R (R Z1496 u89 89) u125 125),(R Z2350 u42 42),Z3428⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,Z923,(R u37 (R u1 Z1677 1) 37),Z2676⟩,⟨⟨(R Z270 u5 5),Z3901,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),Z2875⟩,⟨⟨(R u106 Z505 106),Z4032,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1311 u28 28) u58 58),Z2047,Z3293⟩,⟨⟨Z714,Z4135,Z714,Z714⟩,Z1519,Z2371,Z3500⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3780,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,(R u106 Z1756 106),Z2696⟩,⟨⟨(R u79 Z343 79),(R Z3924 u27 27),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1157 85),(R u101 Z1939 101),Z2910⟩,⟨⟨(R u79 Z556 79),(R Z4055 u27 27),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1422,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3309⟩,⟨⟨(R u79 Z776 79),Z4154,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1544,Z2416,Z3546⟩⟩,⟨⟨⟨Z151,Z3825,Z151,Z151⟩,Z1018,Z1809,Z2771⟩,⟨⟨Z403,Z3948,Z403,Z403⟩,Z1195,(R u101 Z1987 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R Z613 u108 108),Z4072,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1438,(R u37 Z2284 37),Z3331⟩,⟨(R u79 Z808 79),Z1586,(R (R Z2460 u44 44) u64 64),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,Z883,Z1645,Z2586⟩,⟨⟨Z181,Z3878,Z181,Z181⟩,Z1076,(R Z1870 u108 108),Z2823⟩,⟨⟨Z491,(R Z4012 u60 60),Z491,Z491⟩,Z1224,Z2028,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z690,Z4105,Z690,Z690⟩,Z1504,(R Z2355 u42 42),Z3436⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3749,(R u65 Z65 65),(R u65 Z65 65)⟩,Z927,Z1712,Z2684⟩,⟨⟨Z287,Z3906,Z287,Z287⟩,(R u85 Z1111 85),(R u37 Z1908 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z521,Z4038,Z521,Z521⟩,Z1326,Z2051,Z3297⟩,⟨⟨Z720,Z4140,Z720,Z720⟩,Z1529,Z2375,Z3509⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3786,(R u65 Z116 65),(R u65 Z116 65)⟩,Z982,Z1770,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z370,Z3931,Z370,Z370⟩,(R u85 Z1168 85),Z1958,(R u57 Z2925 57)⟩,⟨⟨Z570,(R Z4059 u27 27),Z570,Z570⟩,Z1426,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3314⟩,⟨⟨Z790,(R Z4162 u60 60),Z790,Z790⟩,Z1548,(R u79 Z2424 79),Z3568⟩⟩,⟨⟨⟨Z157,Z3829,Z157,Z157⟩,Z1032,Z1818,Z2778⟩,⟨⟨(R u1 Z408 1),Z3954,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1200,(R u101 Z1997 101),(R u57 Z3106 57)⟩,⟨⟨(R Z617 u108 108),(R Z4076 u60 60),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1442,(R u101 Z2304 101),Z3351⟩,⟨(R u79 Z812 79),(R u79 Z1591 79),(R Z2482 u108 108),Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3690,Z35,Z35⟩,Z897,Z1653,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z185,Z3882,Z185,Z185⟩,(R u21 Z1081 21),(R u37 Z1882 37),Z2840⟩,⟨⟨Z497,Z4020,Z497,Z497⟩,Z1228,Z2033,Z3231⟩,⟨⟨Z694,Z4110,Z694,Z694⟩,Z1511,(R u106 Z2361 106),Z3447⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,Z934,(R Z1734 u42 42),Z2688⟩,⟨⟨(R Z296 u69 69),Z3911,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),(R u37 Z1915 37),Z2899⟩,⟨⟨(R u79 Z543 79),Z4044,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1338 u89 89) u122 122),Z2055,Z3301⟩,⟨⟨(R u79 Z755 79),Z4144,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1536,Z2385,Z3515⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3792,(R u65 Z127 65),(R u65 Z127 65)⟩,Z989,Z1782,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z377,Z3936,Z377,Z377⟩,Z1180,(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4063 u27 27),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1430,(R (R Z2193 u44 44) u59 59),Z3319⟩,⟨⟨Z794,(R Z4166 u60 60),Z794,Z794⟩,Z1562,Z2435,Z3608⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,Z1039,(R (R Z1842 u44 44) u52 52),Z2794⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3984,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1206,Z2009,(R u57 Z3118 57)⟩,⟨⟨(R u79 Z645 79),Z4080,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1447,Z2329,Z3384⟩,⟨Z816,(R u79 Z1599 79),(R Z2486 u108 108),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3658,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z821,(R Z1630 u64 64),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z174,Z3866,Z174,Z174⟩,(R u21 Z1052 21),Z1860,Z2804⟩,⟨⟨Z471,Z3994,Z471,Z471⟩,Z1217,Z2020,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z657 79),Z4089,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u85 Z1475 85),Z2344,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,Z906,Z1658,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z191,Z3895,Z191,Z191⟩,(R u85 Z1104 85),(R u101 Z1894 101),Z2858⟩,⟨⟨Z502,Z4028,Z502,Z502⟩,Z1296,Z2044,(R Z3261 u125 125)⟩,⟨⟨Z705,(R Z4130 u60 60),Z705,Z705⟩,Z1516,(R u106 Z2368 106),Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3775,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z962 u27 27),(R u106 Z1753 106),Z2693⟩,⟨⟨Z333,Z3921,Z333,Z333⟩,(R u21 Z1143 21),(R u101 Z1936 101),Z2907⟩,⟨⟨(R u79 Z550 79),(R Z4051 u27 27),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u123 Z1385 123),(R u57 Z2076 57),Z3306⟩,⟨⟨(R u79 Z773 79),(R Z4151 u60 60),(R u79 Z773 79),(R u79 Z773 79)⟩,Z1541,Z2399,Z3524⟩⟩,⟨⟨⟨Z146,Z3820,Z146,Z146⟩,(R (R Z1014 u28 28) u52 52),Z1798,Z2767⟩,⟨⟨Z400,Z3944,Z400,Z400⟩,Z1190,Z1983,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z599,Z4069,Z599,Z599⟩,Z1435,Z2276,Z3326⟩,⟨(R u79 Z805 79),Z1583,(R Z2457 u44 44),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z842 1) 21),Z1639,Z2579⟩,⟨⟨Z178,Z3875,Z178,Z178⟩,(R u85 Z1066 85),Z1867,Z2813⟩,⟨⟨(R Z484 u42 42),Z4008,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1221,Z2025,Z3204⟩,⟨⟨Z687,(R Z4097 u60 60),Z687,Z687⟩,Z1500,(R Z2351 u42 42),Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3743,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,(R u37 (R u1 Z1678 1) 37),Z2677⟩,⟨⟨Z284,(R Z3902 u27 27),Z284,Z284⟩,(R u85 Z1108 85),Z1905,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z506,Z4033,Z506,Z506⟩,(R (R Z1312 u28 28) u58 58),Z2048,Z3294⟩,⟨⟨Z715,Z4137,Z715,Z715⟩,Z1520,(R u106 Z2372 106),Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3782,(R u1 Z102 1),(R u1 Z102 1)⟩,Z971,(R u106 Z1758 106),Z2697⟩,⟨⟨(R u79 Z344 79),Z3925,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1159 85),(R u101 Z1940 101),Z2911⟩,⟨⟨Z565,(R Z4056 u27 27),Z565,Z565⟩,Z1423,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3310⟩,⟨⟨Z777,(R Z4156 u60 60),Z777,Z777⟩,Z1545,(R u79 Z2417 79),Z3563⟩⟩,⟨⟨⟨Z152,Z3826,Z152,Z152⟩,Z1027,Z1812,Z2773⟩,⟨⟨Z404,Z3949,Z404,Z404⟩,Z1196,(R u101 Z1988 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R Z614 u108 108),Z4073,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1439,(R u37 Z2285 37),Z3337⟩,⟨(R u79 Z809 79),(R u79 Z1587 79),(R (R Z2461 u44 44) u64 64),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3680,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,Z1646,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z182,Z3879,Z182,Z182⟩,(R u21 Z1077 21),(R u37 Z1874 37),Z2824⟩,⟨⟨(R u106 Z492 106),Z4017,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1225,Z2029,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z691,Z4106,Z691,Z691⟩,Z1506,(R u106 Z2356 106),Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,Z929,Z1724,Z2685⟩,⟨⟨Z288,Z3908,Z288,Z288⟩,(R u85 Z1112 85),(R u37 Z1910 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4041,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,Z1328,Z2052,Z3298⟩,⟨⟨Z721,Z4141,Z721,Z721⟩,Z1530,Z2379,Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,(R u65 Z117 65),(R u65 Z117 65)⟩,Z984,Z1773,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z371,Z3932,Z371,Z371⟩,(R u85 Z1169 85),(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨⟨Z576,(R Z4060 u27 27),Z576,Z576⟩,Z1427,Z2170,Z3315⟩,⟨⟨Z791,Z4163,Z791,Z791⟩,Z1550,(R u79 Z2426 79),Z3569⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,Z1036,Z1819,Z2790⟩,⟨⟨(R u1 Z414 1),Z3957,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1201,(R u101 Z1998 101),(R u57 Z3111 57)⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,Z1444,(R u101 Z2311 101),Z3352⟩,⟨(R u79 Z813 79),(R u79 Z1595 79),(R Z2483 u108 108),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,Z898,Z1654,(R Z2593 u122 122)⟩,⟨⟨Z186,Z3883,Z186,Z186⟩,(R u21 Z1083 21),(R u37 (R Z1888 u5 5) 37),Z2841⟩,⟨⟨(R u106 Z498 106),Z4024,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u57 Z1242 57),Z2034,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z697,(R Z4111 u60 60),Z697,Z697⟩,Z1512,(R u106 Z2362 106),Z3449⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,(R Z1737 u42 42),Z2689⟩,⟨⟨(R Z298 u69 69),Z3914,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1932 101),Z2900⟩,⟨⟨(R u79 Z544 79),Z4046,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1339 u89 89) u122 122),Z2056,Z3302⟩,⟨⟨(R u79 Z760 79),(R Z4145 u60 60),(R u79 Z760 79),(R u79 Z760 79)⟩,Z1537,Z2387,Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,Z990,Z1785,Z2753⟩,⟨⟨Z378,(R Z3937 u60 60),Z378,Z378⟩,Z1182,(R u37 Z1970 37),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4064 u27 27),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1431,(R (R Z2194 u44 44) u59 59),Z3321⟩,⟨⟨Z795,Z4167,Z795,Z795⟩,(R (R Z1574 u15 15) u27 27),Z2437,Z3609⟩⟩,⟨⟨⟨Z162,Z3835,Z162,Z162⟩,Z1040,(R (R Z1843 u44 44) u52 52),Z2796⟩,⟨⟨Z459,(R Z3985 u27 27),Z459,Z459⟩,Z1213,Z2011,Z3158⟩,⟨⟨(R u79 Z647 79),Z4085,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u21 Z1449 21),Z2332,Z3388⟩,⟨Z817,Z1606,(R Z2487 u108 108),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R u65 Z19 65),(R u65 Z19 65)⟩,Z822,(R (R Z1631 u28 28) u64 64),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,(R u21 (R Z1059 u5 5) 21),Z1863,Z2806⟩,⟨⟨Z473,Z4000,Z473,Z473⟩,Z1218,Z2022,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z660 79),Z4090,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u85 Z1481 85),Z2345,Z3424⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,Z920,(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z247,Z3896,Z247,Z247⟩,(R u85 Z1105 85),(R u101 Z1895 101),Z2859⟩,⟨⟨(R u106 Z503 106),Z4030,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1305,Z2045,Z3291⟩,⟨⟨Z706,Z4133,Z706,Z706⟩,Z1517,Z2369,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3776,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,Z1754,Z2694⟩,⟨⟨(R u79 Z334 79),Z3922,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1144 21),(R u101 Z1937 101),Z2908⟩,⟨⟨(R u79 Z551 79),(R Z4052 u27 27),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1388 u89 89),(R u57 Z2080 57),Z3307⟩,⟨⟨(R u79 Z774 79),Z4152,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1542,Z2411,Z3525⟩⟩,⟨⟨⟨Z149,Z3821,Z149,Z149⟩,(R (R Z1015 u28 28) u52 52),Z1800,Z2768⟩,⟨⟨Z401,(R Z3945 u27 27),Z401,Z401⟩,Z1191,(R u101 Z1985 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z603,Z4070,Z603,Z603⟩,Z1436,(R u37 Z2278 37),Z3327⟩,⟨(R u79 Z806 79),Z1584,(R (R Z2458 u44 44) u64 64),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z862 65) 85),Z1643,Z2580⟩,⟨⟨Z179,Z3876,Z179,Z179⟩,(R u85 Z1069 85),(R Z1868 u108 108),Z2814⟩,⟨⟨Z486,Z4010,Z486,Z486⟩,Z1222,Z2026,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z688,(R Z4098 u60 60),Z688,Z688⟩,Z1501,(R Z2352 u42 42),Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,Z925,(R u101 (R u65 Z1692 65) 101),Z2679⟩,⟨⟨Z285,Z3903,Z285,Z285⟩,(R u85 Z1109 85),(R u37 Z1906 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z512,(R Z4034 u27 27),Z512,Z512⟩,(R Z1313 u58 58),Z2049,Z3295⟩,⟨⟨Z717,(R Z4138 u60 60),Z717,Z717⟩,Z1524,(R u106 Z2373 106),Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3783,(R u1 Z103 1),(R u1 Z103 1)⟩,Z979,Z1761,Z2698⟩,⟨⟨(R u79 Z346 79),Z3927,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1166 85),(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨Z566,(R Z4057 u27 27),Z566,Z566⟩,Z1424,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3311⟩,⟨⟨Z788,(R Z4157 u60 60),Z788,Z788⟩,Z1546,(R u79 Z2418 79),Z3564⟩⟩,⟨⟨⟨Z155,Z3827,Z155,Z155⟩,Z1029,Z1815,Z2776⟩,⟨⟨Z405,Z3952,Z405,Z405⟩,Z1197,(R u101 Z1995 101),(R u123 Z3085 123)⟩,⟨⟨(R Z615 u108 108),Z4074,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1440,(R u37 Z2296 37),Z3339⟩,⟨(R u79 Z810 79),Z1588,Z2469,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,Z1648,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z183,Z3880,Z183,Z183⟩,(R u21 Z1078 21),(R u37 Z1875 37),Z2829⟩,⟨⟨(R u106 Z495 106),(R Z4018 u27 27),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1226,Z2030,(R Z3210 u122 122)⟩,⟨⟨Z692,Z4107,Z692,Z692⟩,Z1507,Z2358,Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,Z930,Z1725,Z2686⟩,⟨⟨Z289,Z3909,Z289,Z289⟩,Z1128,(R u37 Z1911 37),Z2886⟩,⟨⟨(R u79 Z539 79),Z4042,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1336 u89 89) u122 122),Z2053,Z3299⟩,⟨⟨Z723,Z4142,Z723,Z723⟩,Z1532,Z2382,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3789,(R u65 Z118 65),(R u65 Z118 65)⟩,Z985,Z1774,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z372,Z3933,Z372,Z372⟩,(R u85 Z1170 85),(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨⟨(R Z586 u28 28),(R Z4061 u27 27),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1428,Z2188,Z3317⟩,⟨⟨Z792,Z4164,Z792,Z792⟩,Z1553,(R u79 Z2428 79),Z3570⟩⟩,⟨⟨⟨Z159,Z3831,Z159,Z159⟩,Z1037,Z1831,Z2792⟩,⟨⟨(R u65 Z434 65),(R Z3958 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,(R u101 Z1999 101),(R u57 Z3112 57)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4078,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1445,(R u101 Z2317 101),Z3375⟩,⟨Z814,(R u79 Z1596 79),(R Z2484 u108 108),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,Z899,Z1655,Z2594⟩,⟨⟨Z187,Z3884,Z187,Z187⟩,(R u21 Z1085 21),(R u101 Z1889 101),Z2842⟩,⟨⟨Z499,Z4025,Z499,Z499⟩,(R u57 Z1245 57),Z2035,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z698,Z4112,Z698,Z698⟩,Z1513,Z2365,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,(R u106 Z1749 106),Z2690⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z3915 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1133 21),(R u101 Z1933 101),Z2903⟩,⟨⟨(R u79 Z545 79),(R Z4047 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1340 u122 122),Z2057,Z3303⟩,⟨⟨(R u79 Z764 79),Z4147,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1538,Z2388,Z3519⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,Z992,Z1788,Z2764⟩,⟨⟨Z379,Z3938,Z379,Z379⟩,Z1187,(R u37 Z1971 37),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4065,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1432,(R (R Z2195 u44 44) u59 59),Z3322⟩,⟨Z796,(R (R Z1579 u15 15) u27 27),Z2439,Z3610⟩⟩,⟨⟨⟨Z164,Z3841,Z164,Z164⟩,Z1041,(R (R Z1844 u44 44) u52 52),Z2797⟩,⟨⟨Z460,(R Z3986 u27 27),Z460,Z460⟩,Z1214,Z2016,Z3178⟩,⟨⟨(R u79 Z648 79),Z4086,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u21 Z1461 21),Z2333,Z3395⟩,⟨Z818,Z1608,(R u57 Z2490 57),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,Z823,(R (R Z1632 u28 28) u64 64),(R Z2566 u58 58)⟩,⟨⟨Z176,Z3873,Z176,Z176⟩,(R u85 Z1060 85),(R Z1865 u108 108),Z2811⟩,⟨⟨Z476,Z4002,Z476,Z476⟩,Z1219,Z2023,Z3199⟩,⟨⟨(R Z669 u69 69),Z4095,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1487 85),Z2349,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z262,Z3899,Z262,Z262⟩,(R u85 Z1106 85),(R u101 Z1898 101),Z2862⟩,⟨⟨(R u106 Z504 106),(R Z4031 u60 60),(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1310 u28 28) u58 58),Z2046,Z3292⟩,⟨⟨Z709,Z4134,Z709,Z709⟩,Z1518,Z2370,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3778,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,(R u106 Z1755 106),Z2695⟩,⟨⟨(R u79 Z335 79),Z3923,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1156 85),(R u101 Z1938 101),Z2909⟩,⟨⟨(R u79 Z555 79),(R Z4053 u27 27),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1421,(R u106 Z2161 106),Z3308⟩,⟨⟨(R u79 Z775 79),Z4153,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1543,(R u79 Z2412 79),Z3545⟩⟩,⟨⟨⟨Z150,Z3823,Z150,Z150⟩,Z1016,Z1801,Z2770⟩,⟨⟨Z402,Z3946,Z402,Z402⟩,Z1193,(R u101 Z1986 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z612,Z4071,Z612,Z612⟩,Z1437,(R u37 Z2281 37),Z3328⟩,⟨(R u79 Z807 79),(R u79 Z1585 79),(R Z2459 u64 64),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z868 65) 85),Z1644,Z2583⟩,⟨⟨Z180,Z3877,Z180,Z180⟩,(R u85 (R Z1075 u69 69) 85),(R Z1869 u108 108),Z2815⟩,⟨⟨(R u106 Z489 106),(R Z4011 u60 60),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1223,Z2027,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z689,Z4101,Z689,Z689⟩,Z1503,(R Z2354 u42 42),Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3747,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R u101 (R u65 Z1698 65) 101),Z2683⟩,⟨⟨Z286,Z3905,Z286,Z286⟩,(R u85 Z1110 85),(R u37 Z1907 37),(R Z2883 u64 64)⟩,⟨⟨Z516,Z4036,Z516,Z516⟩,(R (R Z1314 u28 28) u58 58),Z2050,Z3296⟩,⟨⟨Z719,Z4139,Z719,Z719⟩,Z1527,(R u106 Z2374 106),Z3508⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3784,(R u1 Z104 1),(R u1 Z104 1)⟩,Z980,Z1765,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3928,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),Z1957,(R u57 Z2924 57)⟩,⟨⟨Z567,(R Z4058 u27 27),Z567,Z567⟩,Z1425,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3312⟩,⟨⟨Z789,Z4160,Z789,Z789⟩,Z1547,(R u79 Z2421 79),Z3566⟩⟩,⟨⟨⟨Z156,Z3828,Z156,Z156⟩,Z1031,Z1817,Z2777⟩,⟨⟨Z406,Z3953,Z406,Z406⟩,Z1199,(R u101 Z1996 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z616 u108 108),Z4075,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1441,Z2299,Z3341⟩,⟨(R u79 Z811 79),(R u79 Z1589 79),Z2481,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3689,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z896,Z1649,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z184,Z3881,Z184,Z184⟩,(R u21 Z1080 21),(R u37 Z1879 37),Z2839⟩,⟨⟨Z496,Z4019,Z496,Z496⟩,Z1227,Z2031,Z3211⟩,⟨⟨Z693,Z4108,Z693,Z693⟩,Z1510,Z2359,Z3446⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,Z1728,Z2687⟩,⟨⟨Z291,Z3910,Z291,Z291⟩,Z1129,(R u37 Z1913 37),Z2898⟩,⟨⟨Z541,Z4043,Z541,Z541⟩,(R (R Z1337 u89 89) u122 122),Z2054,Z3300⟩,⟨⟨(R u79 Z753 79),Z4143,(R u79 Z753 79),(R u79 Z753 79)⟩,Z1533,Z2383,Z3514⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3791,(R u65 Z126 65),(R u65 Z126 65)⟩,Z988,Z1775,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z374,Z3935,Z374,Z374⟩,(R u85 Z1171 85),(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨⟨(R Z587 u44 44),(R (R Z4062 u27 27) u60 60),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1429,(R (R Z2191 u44 44) u59 59),Z3318⟩,⟨⟨Z793,(R Z4165 u60 60),Z793,Z793⟩,Z1557,Z2429,Z3602⟩⟩,⟨⟨⟨Z160,Z3832,Z160,Z160⟩,Z1038,(R (R Z1839 u44 44) u52 52),Z2793⟩,⟨⟨(R u65 Z437 65),Z3960,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1205,(R u101 Z2000 101),(R u57 Z3117 57)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4079,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1446,(R (R Z2325 u105 105) u125 125),Z3380⟩,⟨Z815,(R u79 Z1598 79),Z2485,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,Z1656,Z2613⟩,⟨⟨Z188,Z3885,Z188,Z188⟩,(R u21 Z1086 21),(R u101 Z1890 101),Z2854⟩,⟨⟨(R u106 Z500 106),Z4026,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1288,Z2042,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z702,Z4113,Z702,Z702⟩,Z1514,(R u106 Z2366 106),Z3456⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,Z946,Z1750,Z2691⟩,⟨⟨(R u79 Z331 79),Z3917,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1140 21),(R u101 Z1934 101),Z2905⟩,⟨⟨Z546,Z4049,Z546,Z546⟩,Z1373,Z2060,Z3304⟩,⟨⟨(R u79 Z771 79),Z4148,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1539,Z2390,Z3521⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,(R (R Z1011 u28 28) u52 52),Z1796,Z2765⟩,⟨⟨Z391,Z3939,Z391,Z391⟩,Z1188,(R u37 Z1972 37),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4066,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1433,(R Z2196 u59 59),Z3323⟩,⟨Z797,Z1580,Z2450,Z3611⟩⟩,⟨⟨⟨Z172,Z3854,Z172,Z172⟩,(R u21 Z1044 21),Z1851,Z2802⟩,⟨⟨Z462,Z3988,Z462,Z462⟩,Z1215,Z2017,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z654,Z4087,Z654,Z654⟩,(R u21 Z1462 21),Z2339,Z3399⟩,⟨Z819,(R (R Z1628 u28 28) u64 64),Z2541,Z3654⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
