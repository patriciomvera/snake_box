import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156577386536) (lf 57349) (lf 57349)) (lf 55528894275589) (lf 127007083520135) (lf 66527500755045)) (node (lf 84122371432581) (lf 12684992677) (lf 13893165199) (lf 2039929)) (node (lf 46731190509573) (lf 106115288703129) (lf 136903762026697) (lf 3326235)) (node (lf 3394471143134332141580) (lf 8523341883) (lf 69825498701903) (lf 3309923))) (node (node (node (lf 10000343173) (lf 1638472) (lf 10000343173) (lf 10000343173)) (lf 56627600613383) (lf 119311039013001) (lf 1639378441399271468)) (node (lf 918828891648401540) (lf 4058562945784431820814) (lf 15101206733) (lf 68727664771132)) (node (lf 117108525670533) (lf 8254906427) (lf 6241869851) (lf 3260715)) (node (lf 4228046863) (lf 35738154827808) (lf 140202699579599) (lf 3219847))) (node (node (node (lf 4765048839) (lf 138551351017536) (lf 4765048839) (lf 4765048839)) (lf 97318121824421) (lf 5436448837) (lf 16040911055)) (node (lf 2951695233922430500872) (lf 35737416572945) (lf 46734814781461) (lf 3162371)) (node (lf 117657878806662) (lf 68723839311925) (lf 53332555767837) (lf 3277119)) (node (lf 6509830161) (lf 46734143692805) (lf 1013431976714764448) (lf 138548129792016))) (node (node (node (lf 13745036271621) (lf 126458199326806) (lf 13745036271621) (lf 13745036271621)) (lf 1532077) (lf 1695823) (lf 1007699)) (node (lf 5570224147) (lf 3959857203) (lf 999917878962077846) (lf 3260685)) (node (lf 7969822190145161560200) (lf 106115557138605) (lf 123709890928845) (lf 3293515)) (node (lf 106113677893777) (lf 1026937276964839556) (lf 129757741613220) (lf 98966515908636)))) (node (node (node (node (lf 1106053) (lf 139649252048936) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 1035941177416278150) (lf 66527500754985)) (node (lf 92919001391241) (lf 15906218125) (lf 53331750412305) (lf 8389615675)) (node (lf 83418980732527781374738436) (lf 136902151184553) (lf 123709622395033) (lf 3227941)) (node (lf 8117414157133615939724) (lf 140200686117039) (lf 6376087639) (lf 3178861))) (node (node (node (lf 13221601413) (lf 1867876) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 972888033719779464) (lf 16980484301)) (node (lf 3154239495) (lf 16040468655) (lf 123709085524113) (lf 2089087)) (node (lf 47830433718291) (lf 12819341499) (lf 4501428942933745877018) (lf 3211569)) (node (lf 423372451980984342) (lf 106115557105825) (lf 1843297) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 125357748158536) (lf 13355786375) (lf 13355786375)) (lf 97318121808009) (lf 7315497029) (lf 140203773452495)) (node (lf 6493974569610265067656) (lf 11879702697) (lf 46734747664404) (lf 3252619)) (node (lf 18143619751945) (lf 33538661785629) (lf 68725718556749) (lf 3227973)) (node (lf 53328528777241) (lf 11953868503918762827780) (lf 6913040483) (lf 98966247473176))) (node (node (node (lf 22541666230281) (lf 125359358771296) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 5436465167) (lf 679987)) (node (lf 1220629) (lf 1482805) (lf 123709622509781) (lf 3260687)) (node (lf 10404369013426366930962) (lf 139101174472877) (lf 123709890863261) (lf 3293521)) (node (lf 123705863905425) (lf 56630687899719) (lf 56631493189671) (lf 116558702215196)))) (node (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 57729259987013) (lf 57731139051561)) (node (lf 7379382255801213173892) (lf 4228259887) (lf 12396576851988690042896) (lf 13946306041455445753914)) (node (lf 117108257235091) (lf 1116998273120764072) (lf 8265118743802991411352) (lf 3162407)) (node (lf 6375612443) (lf 35738356260913) (lf 8523604055) (lf 3162479))) (node (node (node (lf 1543577607) (lf 2080894) (lf 1543577607) (lf 1543577607)) (lf 26940786663461) (lf 745549) (lf 1957999)) (node (lf 9346855575561) (lf 16040583343) (lf 6107603027) (lf 69826371108926)) (node (lf 5838659603) (lf 35738222026805) (lf 53332555817045) (lf 3162419)) (node (lf 2214830105) (lf 869299194305118368) (lf 53332622934096) (lf 1179664))) (node (node (node (lf 13355901063) (lf 117661971955796) (lf 13355901063) (lf 13355901063)) (lf 828755251310133384) (lf 14027432133) (lf 16040960177)) (node (lf 7674638256168252850312) (lf 11879686313) (lf 52232641372183) (lf 3326211)) (node (lf 17593863929864) (lf 95507501207548606221221916) (lf 105180088500219139439820828) (lf 3211591)) (node (lf 35736342700049) (lf 125907840344261) (lf 59930162520101) (lf 116558433779736))) (node (node (node (lf 79790579942186610048679940) (lf 126459138850916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3020201997) (lf 7449862223) (lf 2040021)) (node (lf 46731190509587) (lf 33538661720085) (lf 136904298930391) (lf 3227925)) (node (lf 1286173) (lf 9298023808194401697964) (lf 9298154428528259072156) (lf 3178845)) (node (lf 1008894837687255184) (lf 56630687883271) (lf 468430992672604198) (lf 126454307012636)))) (node (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 1026919682631049348) (lf 468418346611163204) (lf 68726792429645)) (node (lf 95117487743109) (lf 3154436111) (lf 15101206735) (lf 68727731888189)) (node (lf 117108525703317) (lf 4094124083) (lf 1794139) (lf 3326247)) (node (lf 6375612431) (lf 292768064666468384) (lf 123710025162959) (lf 3309935))) (node (node (node (lf 2617368583) (lf 123158187999296) (lf 2617368583) (lf 2617368583)) (lf 468400752277372964) (lf 1794253) (lf 1648386740300070990)) (node (lf 44533509398541) (lf 35737416622097) (lf 12470404365078758055954) (lf 17114710206)) (node (lf 118207768879239) (lf 68723570860085) (lf 51133398294557) (lf 3244349)) (node (lf 2214797329) (lf 1613893) (lf 53332622835744) (lf 117657408552976))) (node (node (node (lf 22541129293831) (lf 138552693194836) (lf 22541129293831) (lf 22541129293831)) (lf 483373) (lf 15906480325) (lf 130857723101360)) (node (lf 1812111379) (lf 106114751733905) (lf 51682885550102) (lf 3227913)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 139103322218715) (lf 3162443)) (node (lf 87046201075363972785569808) (lf 125908377247941) (lf 486445941139456068) (lf 126454038577176))) (node (node (node (lf 84122371432583) (lf 139653412798566) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 14966989007) (lf 2072757)) (node (lf 29138736029701) (lf 270245118056103956) (lf 136903762043033) (lf 3227927)) (node (lf 51129505521685) (lf 69823350956091) (lf 6510338139) (lf 3342685)) (node (lf 29139809902597) (lf 118211393167559) (lf 15973802150) (lf 98967321215016))))) (node (node (node (node (node (lf 155653) (lf 125355600674856) (lf 155653) (lf 155653)) (lf 10773132750418941878276) (lf 127008023109831) (lf 57731273498697)) (node (lf 92919001325701) (lf 11611185293) (lf 16040845519) (lf 16711876792)) (node (lf 46732801187861) (lf 136902151184565) (lf 119311307448473) (lf 3244321)) (node (lf 103914386137229) (lf 8523341871) (lf 6510338127) (lf 3342691))) (node (node (node (lf 11074084997) (lf 1736788) (lf 11074084997) (lf 11074084997)) (lf 1324083581899038726) (lf 972891882211819716) (lf 16980484325)) (node (lf 918828892453707908) (lf 11879702695) (lf 123709085556881) (lf 563017030879117372)) (node (lf 7822122132367603810436) (lf 3959840795) (lf 6376087635) (lf 3309867)) (node (lf 6375858199) (lf 106115691421881) (lf 9371954918371161194702) (lf 3277179))) (node (node (node (lf 9597689991) (lf 139650862661696) (lf 9597689991) (lf 9597689991)) (lf 101716705222823) (lf 6241787981) (lf 16040911023)) (node (lf 2951695242168969052172) (lf 11215841098488869093392) (lf 51132995510293) (lf 3187075)) (node (lf 1253401) (lf 35738221912093) (lf 68725987057741) (lf 3350935)) (node (lf 6510092321) (lf 55530236715013) (lf 1013431976714698912) (lf 139647641436176))) (node (node (node (lf 22541666164741) (lf 136353804124246) (lf 22541666164741) (lf 22541666164741)) (lf 1532079) (lf 5436465223) (lf 1007667)) (node (lf 3025491222364862709779) (lf 3557187603) (lf 122060287959190) (lf 3326221)) (node (lf 3959660571) (lf 106115557138589) (lf 139103322218709) (lf 3342667)) (node (lf 123705863938193) (lf 1630279) (lf 1892455) (lf 1277980)))) (node (node (node (node (lf 1204357) (lf 1474612) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 1035945575865442438) (lf 57731273269289)) (node (lf 110511187435657) (lf 8707709976289488437388) (lf 53331750395977) (lf 8523833435)) (node (lf 83418980840616371454885892) (lf 136902151184537) (lf 136904298930329) (lf 3260709)) (node (lf 8117414157133615890572) (lf 105565935583406) (lf 8523604059) (lf 3195245))) (node (node (node (lf 13221798021) (lf 1884262) (lf 13221798021) (lf 13221798021)) (lf 95668787273862) (lf 972891882211819656) (lf 16980484269)) (node (lf 9961593105863934074886) (lf 12819226791) (lf 14027399313) (lf 69827176546398)) (node (lf 1677910023) (lf 12685107355) (lf 14967087323) (lf 3244337)) (node (lf 423372451980984334) (lf 106115288670369) (lf 53332690051153) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 126457259802696) (lf 10134610055) (lf 10134610055)) (lf 6789194545579406164104) (lf 5167947789) (lf 140203773452463)) (node (lf 7674566190327676371080) (lf 106114751783057) (lf 50583239688212) (lf 3260675)) (node (lf 17593863946260) (lf 68723570810925) (lf 51132995575837) (lf 3260741)) (node (lf 35736342732817) (lf 11953940561512800755716) (lf 194620404039779) (lf 1245208))) (node (node (node (lf 40133852274697) (lf 126458870415456) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 6375989319) (lf 67076786634802)) (node (lf 15944596496403) (lf 33538661834789) (lf 119311441764553) (lf 3293455)) (node (lf 120407060603027) (lf 139101174472861) (lf 139103322218653) (lf 3342673)) (node (lf 123708011454617) (lf 47833655336967) (lf 61029808136231) (lf 117658213859356)))) (node (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 40136939708425) (lf 66527500509225)) (node (lf 24740957921293) (lf 3288719375) (lf 12396644407632502292496) (lf 2072701)) (node (lf 117108525670547) (lf 1116994424494424216) (lf 9150593986187843240088) (lf 3211559)) (node (lf 2214780943) (lf 35738356260897) (lf 8523604047) (lf 3211631))) (node (node (node (lf 2617319431) (lf 109964048269376) (lf 2617319431) (lf 2617319431)) (lf 22542605918217) (lf 745551) (lf 69826438291535)) (node (lf 26939175854089) (lf 1450033) (lf 5704933395) (lf 572024230268092478)) (node (lf 5838659591) (lf 35738222026781) (lf 68725987057755) (lf 3309875)) (node (lf 2214830097) (lf 869299194305052832) (lf 436900847076114464) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (lf 828759099802173576) (lf 14832771277) (lf 15973843152)) (node (lf 7674638256168252833928) (lf 106114751766673) (lf 51682885648454) (lf 3350935)) (node (lf 101715631349911) (lf 95509714830349899919622172) (lf 105181121531399715726917660) (lf 3227975)) (node (lf 53328528744465) (lf 125908377215173) (lf 55531981545509) (lf 117657945423896))) (node (node (node (lf 79791760533807327459983364) (lf 138553766936676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234853) (lf 7449731087) (lf 2039989)) (node (lf 46732801122323) (lf 32988906012708) (lf 123709622509721) (lf 3277077)) (node (lf 33537051025429) (lf 9298010295745849426076) (lf 1826911) (lf 3244381)) (node (lf 1351717) (lf 12027664488512367419398) (lf 495453140528185382) (lf 136349911810076)))) (node (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 468414498119122952) (lf 68726792429613)) (node (lf 112709673787525) (lf 7449468967) (lf 123709085556937) (lf 68726792364093)) (node (lf 99516071190661) (lf 4094124059) (lf 6376104027) (lf 3162411)) (node (lf 6375858209) (lf 35738289143856) (lf 140202833862871) (lf 3342703))) (node (node (node (lf 4764852231) (lf 125357211287616) (lf 4764852231) (lf 4764852231)) (lf 468396903785332744) (lf 1794255) (lf 1648378493358686254)) (node (lf 26940249612297) (lf 35737416605737) (lf 1744981) (lf 17114579134)) (node (lf 83573018345606) (lf 68723570860061) (lf 68725718605853) (lf 3277117)) (node (lf 4362346521) (lf 46734412161093) (lf 53332488618016) (lf 123154966773776))) (node (node (node (lf 22541666164743) (lf 139652204838996) (lf 22541666164743) (lf 22541666164743)) (lf 483375) (lf 13758931085) (lf 15973613744)) (node (lf 3422724115) (lf 12953460905) (lf 122610110881991) (lf 3293449)) (node (lf 7969822190145161576596) (lf 139101174472891) (lf 123709890977949) (lf 3195211)) (node (lf 88521223381137) (lf 117111747289221) (lf 486445941139456036) (lf 138548666662936))) (node (node (node (lf 92919001325703) (lf 139654889193596) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 14027448463) (lf 1876181)) (node (lf 46730922074117) (lf 32988905898004) (lf 123709622493385) (lf 3244315)) (node (lf 51131384602653) (lf 4362592303) (lf 53332690001999) (lf 3318163)) (node (lf 55528894308389) (lf 127007486189767) (lf 130857387475110) (lf 1376296))))) (node (node (node (node (node (lf 155655) (lf 126455112319016) (lf 155655) (lf 155655)) (lf 10773348923201055662084) (lf 118211393151111) (lf 57731273498665)) (node (lf 110511187370117) (lf 15906218149) (lf 1712209) (lf 8523849851)) (node (lf 46732801122309) (lf 101716973658265) (lf 136903762026649) (lf 3326241)) (node (lf 8117288054694580748428) (lf 11732696719620923932718) (lf 8523620447) (lf 3211625))) (node (node (node (lf 13221568645) (lf 1753174) (lf 13221568645) (lf 13221568645)) (lf 1324114368627269638) (lf 7969930299079227113608) (lf 15906676941)) (node (lf 3154255887) (lf 12819243183) (lf 14027432081) (lf 68726725247036)) (node (lf 1237015) (lf 8254873627) (lf 8255168603) (lf 3326251)) (node (lf 279240770828025870) (lf 106115691389105) (lf 1008928926708973774) (lf 3309947))) (node (node (node (lf 10134560903) (lf 116561655005256) (lf 10134560903) (lf 10134560903)) (lf 97318121824393) (lf 7315529805) (lf 17114718415)) (node (lf 2951695242168969052168) (lf 11215908654132681342992) (lf 50583239802948) (lf 3195139)) (node (lf 18143619768341) (lf 68723839311917) (lf 53332555702301) (lf 3178821)) (node (lf 18143888220177) (lf 55531042086981) (lf 1013431976446263456) (lf 85772107743256))) (node (node (node (lf 40133852209157) (lf 138552827412566) (lf 40133852209157) (lf 40133852209157)) (lf 12483674284) (lf 6376005711) (lf 811091)) (node (lf 10134659219) (lf 3959840787) (lf 118761685827734) (lf 3162383)) (node (lf 6107144219) (lf 139101174472885) (lf 123709890928797) (lf 3178833)) (node (lf 123708011454621) (lf 47834058006599) (lf 61029942616135) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 1646665) (lf 66527500738633)) (node (lf 110512261177481) (lf 1433647) (lf 53331750363153) (lf 8523833403)) (node (lf 86321931657363) (lf 136901614182553) (lf 136903761928345) (lf 3309861)) (node (lf 2214813719) (lf 139650796044462) (lf 69825364418639) (lf 3309933))) (node (node (node (lf 1105927) (lf 2031736) (lf 1105927) (lf 1105927)) (lf 126455515504774) (lf 972891882211803272) (lf 15906480301)) (node (lf 113809185431687) (lf 16040452263) (lf 15101206673) (lf 69827176546366)) (node (lf 5838675991) (lf 12819325083) (lf 122060556427418) (lf 3260721)) (node (lf 423372451980951566) (lf 7121298999747529801888) (lf 53332690051105) (lf 92368640737296))) (node (node (node (lf 13355835527) (lf 138551887888456) (lf 13355835527) (lf 13355835527)) (lf 828759099802173604) (lf 7315628109) (lf 1144045712428351662)) (node (lf 7674638247921714299016) (lf 12953460911) (lf 990910679573102740) (lf 3285391)) (node (lf 13745371906056) (lf 68723570810909) (lf 68725718556701) (lf 3293509)) (node (lf 53328528777233) (lf 11953940565911115702276) (lf 1876069) (lf 105563317338136))) (node (node (node (lf 40134926016521) (lf 138553498501216) (lf 40134926016521) (lf 40134926016521)) (lf 7315267629) (lf 7449731143) (lf 2072825)) (node (lf 29138736029715) (lf 33538661834773) (lf 119311441764505) (lf 3326223)) (node (lf 120409073885339) (lf 103915996946589) (lf 121510330736797) (lf 3162451)) (node (lf 123708011454609) (lf 56629748359175) (lf 495453140528414790) (lf 123155772080156)))) (node (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 44535120453641) (lf 13282128667113555558440)) (node (lf 9887797121271134789636) (lf 7449485359) (lf 123709085573321) (lf 68727732019293)) (node (lf 86321931657349) (lf 1531963) (lf 9150562459341049888920) (lf 3227943)) (node (lf 4228128791) (lf 35738356162593) (lf 123710025195735) (lf 3244399))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (lf 26940786647049) (lf 181425459019852) (lf 69826438291503)) (node (lf 44533509398543) (lf 35737416622121) (lf 6107619411) (lf 140203773386943)) (node (lf 10256777027746147745798) (lf 68723839311931) (lf 53332555816989) (lf 3178813)) (node (lf 4362346525) (lf 869299194036617376) (lf 53332622934048) (lf 109960827043856))) (node (node (node (lf 1122313) (lf 125358553464916) (lf 1122313) (lf 1122313)) (lf 828759099802157192) (lf 15906513101) (lf 15973843120)) (node (lf 1204243) (lf 12953460909) (lf 51682885648406) (lf 3178761)) (node (lf 101715094462601) (lf 95509714816837451367415836) (lf 105181121517887267174711324) (lf 3293511)) (node (lf 53330676293657) (lf 117111478853765) (lf 59930430971973) (lf 123155503644696))) (node (node (node (lf 79791760605864921497911300) (lf 139653278580836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 4058707078566841466894) (lf 2072805)) (node (lf 29139004497941) (lf 32988906012692) (lf 136903762043081) (lf 3293461)) (node (lf 51129237069845) (lf 1564735) (lf 53332690034775) (lf 3277149)) (node (lf 29140078370853) (lf 12027736546106405347334) (lf 131407143297191) (lf 138548935098396)))) (node (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 25841275035655) (lf 468418346611163144) (lf 1639378441399468108)) (node (lf 95118293082253) (lf 7449600047) (lf 14027432137) (lf 68727664902236)) (node (lf 117108257235077) (lf 8254890043) (lf 6241869907) (lf 3195179)) (node (lf 1812127759) (lf 35738289143840) (lf 140202833862863) (lf 3252619))) (node (node (node (lf 2617434119) (lf 126456722931776) (lf 2617434119) (lf 2617434119)) (lf 468400752277372936) (lf 14631420108) (lf 1648386740299874350)) (node (lf 44533509529617) (lf 26941055115281) (lf 51132995625029) (lf 140203706269886)) (node (lf 117657945956498) (lf 35738221977645) (lf 53332555767885) (lf 3326269)) (node (lf 6509830169) (lf 55530505183301) (lf 1013431976714764496) (lf 125353990062096))) (node (node (node (lf 40133852209159) (lf 123159664394326) (lf 40133852209159) (lf 40133852209159)) (lf 163831125229612) (lf 15906611405) (lf 15839396016)) (node (lf 5570207763) (lf 11879653521) (lf 122609976533143) (lf 3326217)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 121510733455517) (lf 3244363)) (node (lf 106113677893785) (lf 954875284611965060) (lf 468429893160960036) (lf 139648178307096))) (node (node (lf 110511187370119) (lf 11879686285) (lf 14966972615) (lf 1876149)) (node (lf 46732801155093) (lf 846777897163456660) (lf 136904298930389) (lf 3277083)) (node (lf 51129237020685) (lf 69823350956079) (lf 69825498701911) (lf 3162467)) (node (lf 55528088969221) (lf 127008023060679) (lf 15503769766) (lf 105564391079976))))) (node (node (node (node (node (lf 141838207991812) (lf 138549740404776) (lf 141838207991812) (lf 141838207991812)) (lf 10773348927599370608644) (lf 963883583378350214) (lf 66527500755017)) (node (lf 110512261111941) (lf 15906349229) (lf 53331750412361) (lf 8389615707)) (node (lf 83417800140907063963435012) (lf 106115288604825) (lf 136904298930377) (lf 3178789)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 69825364451415) (lf 3228009))) (node (node (node (lf 11074117765) (lf 1835104) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 936859236700815496) (lf 15906676909)) (node (lf 5301739535) (lf 11879702671) (lf 15101206729) (lf 139104060407996)) (node (lf 1677910035) (lf 4501284810151336230938) (lf 8255135771) (lf 3178801)) (node (lf 423355958903881742) (lf 106115691389089) (lf 1144037465621479630) (lf 3342715))) (node (node (node (lf 11208302727) (lf 117661166649416) (lf 11208302727) (lf 11208302727)) (lf 101716168335497) (lf 6241755205) (lf 17114718383)) (node (lf 2951695242168969035784) (lf 106114751783081) (lf 50583239802900) (lf 3227907)) (node (lf 13745439023113) (lf 68723839311901) (lf 68725987057693) (lf 3195205)) (node (lf 35736342732825) (lf 55531042021381) (lf 1013430876934635680) (lf 92369177608216))) (node (node (node (lf 40134925950981) (lf 139652339056726) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 7449747535) (lf 811059)) (node (lf 10403111059) (lf 1378133375302656018) (lf 122060220711062) (lf 3244303)) (node (lf 6107389979) (lf 106115557073053) (lf 139103322218701) (lf 3211601)) (node (lf 106113677861009) (lf 56630151028807) (lf 61029808365639) (lf 109961632350236)))) (node (node (node (node (lf 9798992004) (lf 109963242962996) (lf 9798992004) (lf 9798992004)) (lf 99517145063557) (lf 44535120453701) (lf 66527500738601)) (node (lf 110512261243017) (lf 3288719399) (lf 12396644407632502292552) (lf 8255135803)) (node (lf 99516071190675) (lf 864792845361676440) (lf 9150593986187843240136) (lf 3326245)) (node (lf 4228128795) (lf 1581121) (lf 6376054863) (lf 3342701))) (node (node (node (lf 1006706695) (lf 2064508) (lf 1006706695) (lf 1006706695)) (lf 1384489) (lf 647245) (lf 1135037413527748780)) (node (lf 113261375774854) (lf 12819226767) (lf 5839167571) (lf 69827176415294)) (node (lf 47830433718279) (lf 1548349) (lf 1810525) (lf 3326257)) (node (lf 1318945) (lf 869299194305118384) (lf 53332689952801) (lf 98965710602256))) (node (node (node (lf 11208417415) (lf 139651399532616) (lf 11208417415) (lf 11208417415)) (lf 792726454291169416) (lf 6241755149) (lf 16040960209)) (node (lf 7674638256168252850316) (lf 106114751766697) (lf 1761367) (lf 3293443)) (node (lf 17593863946248) (lf 68723570745373) (lf 68725718491165) (lf 3342661)) (node (lf 53330676293661) (lf 117111747322053) (lf 59930162520133) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 139653010145376) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 5302181903) (lf 2040037)) (node (lf 46730922074131) (lf 29140480991253) (lf 123709622509769) (lf 3178773)) (node (lf 119859250946194) (lf 139100905906333) (lf 139103053652125) (lf 3277139)) (node (lf 864779649611399312) (lf 56630687948871) (lf 495453140528414758) (lf 125354795368476)))) (node (node (node (node (lf 1409392645) (lf 125356405981236) (lf 1409392645) (lf 1409392645)) (lf 1026915284316102788) (lf 44535120437257) (lf 1941613)) (node (lf 86321394720901) (lf 4228243495) (lf 14027448521) (lf 68727732019261)) (node (lf 99516339658901) (lf 4228358203) (lf 9150593986187708924056) (lf 3309863)) (node (lf 6375612439) (lf 35738221944865) (lf 140202833862875) (lf 3285391))) (node (node (node (lf 1543626759) (lf 117660629778496) (lf 1543626759) (lf 1543626759)) (lf 216195324652584968) (lf 1695949) (lf 69826438094895)) (node (lf 18143082815497) (lf 26941189333009) (lf 5839151123) (lf 17114710238)) (node (lf 118207768879251) (lf 33539064504349) (lf 68725718605909) (lf 3195197)) (node (lf 6509830173) (lf 869298094524989600) (lf 436900847076114464) (lf 116557896908816))) (node (node (node (lf 13745036271623) (lf 126458065109076) (lf 13745036271623) (lf 13745036271623)) (lf 385069) (lf 14832738501) (lf 130857723101360)) (node (lf 1543675923) (lf 11879686289) (lf 47834259308566) (lf 3211529)) (node (lf 6789122479188201341064) (lf 106115557187765) (lf 123709890978005) (lf 3342663)) (node (lf 53330676293649) (lf 125907571875973) (lf 59930162274341) (lf 125354526933016))) (node (node (node (lf 79791760605869319544422404) (lf 138553901154406) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 3984766962290204639244) (lf 14027448519) (lf 2072789)) (node (lf 46731190542357) (lf 29140413874196) (lf 119311441666201) (lf 3326229)) (node (lf 33537319477269) (lf 4362592315) (lf 69825498701915) (lf 3293533)) (node (lf 55528357437477) (lf 12027736550504854511622) (lf 15973802182) (lf 139648446742556)))) (node (node (node (node (lf 2508919334607006007301) (lf 1572928) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 56628003282983) (lf 468418346611146760) (lf 1639370194458083372)) (node (lf 112710479126669) (lf 7449468943) (lf 114912724066449) (lf 68727664902204)) (node (lf 117110136316053) (lf 4228341811) (lf 8255152219) (lf 3244331)) (node (lf 4228079639) (lf 35738289045536) (lf 140202699612375) (lf 3187075))) (node (node (node (lf 4764917767) (lf 136352327729216) (lf 4764917767) (lf 4764917767)) (lf 468400752277356552) (lf 1679437) (lf 17114718439)) (node (lf 2951623176328392572936) (lf 35737416605713) (lf 51132995624981) (lf 140203706269886)) (node (lf 117657945956486) (lf 35738221977629) (lf 68725987057749) (lf 3244351)) (node (lf 4362346513) (lf 55531042054213) (lf 8302034753247350751392) (lf 126453501706256))) (node (node (node (lf 40134925950983) (lf 125358687682646) (lf 40134925950983) (lf 40134925950983)) (lf 1433773) (lf 15906480269) (lf 1007715)) (node (lf 3422740499) (lf 12953460881) (lf 122060287959238) (lf 3244301)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 139103053766813) (lf 3260747)) (node (lf 123705863938201) (lf 1026932878649892996) (lf 486445941139210276) (lf 92369446043676))) (node (node (lf 110512261111943) (lf 15906250925) (lf 16040714439) (lf 1745077)) (node (lf 29139004465157) (lf 106115288703145) (lf 123709622493337) (lf 3293467)) (node (lf 51131384569877) (lf 8523358271) (lf 6510338135) (lf 3228003)) (node (lf 55528894341157) (lf 118210990497927) (lf 130857387475110) (lf 109962437656616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a43ec3e909a5 0x1aba43fc3ef0af6 0x12bc26a48818d0a 0x1a7433084c49107) (w 0xe1c1c48264910b 0x221e33086ae870f 0xbd2444c57f09b1 0x168426f488b81fa)) (q (w 0x62c195816e911b 0x19a426a416f830a 0x2246089800e911f 0x3a449c4af098d) (w 0x1a8244ac10f0236 0xfe427048978d0a 0x3d417a48998b32 0x222609688889137))) (q (q (w 0x1ff244ec2ab0459 0x17b244fc3050602 0x1e843ad48a18b92 0x229625385bc9147) (w 0x1fea453c6650bb9 0x22ae40f88a9860e 0xff427248ad8f96 0x22c633086aa915f)) (q (w 0x142441c48b389a6 0x140c41148b59066 0x1b3437448b79042 0x1f8408f87e88d9b) (w 0x22e616782648dd3 0x22ee3f283070fbd 0xeda45ec3cf0999 0x129c2e348bf85b6)))) (q (q (q (w 0x1f9c28487ec9183 0x202c08f88229187 0x231e31186a6918b 0x227c40683070ff1) (w 0x207408f885a9193 0x1c8c3bd87609197 0x22ca466c25d086a 0x3a239c46f08e6)) (q (w 0x1b4c39248b387fe 0x199c2ee472584ba 0x23461ba839e919f 0x204237cc79d0df1) (w 0x1ba637481170232 0x20462ae856d0879 0x234e40583050ff5 0x235621484510855))) (q (q (w 0x1a9a46bc27904c9 0x236e2b788d98c52 0xf3c2b681130999 0x20540f5880c91bb) (w 0x238616d825491bf 0x238e0ef81dd1071 0x1322472c6170d4d 0x1a2c35748e7895e)) (q (w 0x23ae2b385bc91d3 0x1322476c55f0879 0x1c8c12e48ef8cd2 0xca4155838c8e47) (w 0x14ac22b843c91e3 0x23ce2e285c708fa 0x13520b5c16b0a59 0x4dc00748f5910e))))) (q (q (q (q (w 0x58247cc13911ef 0x94a47dc1dd022e 0xdac1db48fd85b6 0x151c35048ff83ba) (w 0x240e2b688bc9203 0x562482c111001d 0x15421649078116 0x242e08a81609213)) (q (w 0xf3c486c49d0859 0x244633482f4921f 0x1e4a489c1c30b69 0x18ec451c4351146) (w 0x245e1bf839e922b 0x1b1a48cc06d0f51 0x1c38f891b8f3a 0x1c48d875c923b))) (q (q (w 0x1e743ae491b886a 0x248632f85da923f 0x992491c57d09a5 0x23b21afc35f06de) (w 0x7ec2ee436f8ade 0x1b4636986d08adf 0x1314369c6650bb1 0x2496029822a91db)) (q (w 0x131a493c1fb0471 0x202a494c5410206 0xefc419492b8ce6 0xefc265492d9076) (w 0x24c64148821125f 0x24ac07e83fd0a7e 0x131c25788249267 0x24ca49ac0fd0a7e)))) (q (q (q (w 0x1f2c49589350cde 0x196c13f86529267 0x1a0c26d86b684ff 0x24d6338882289b7) (w 0x24de329827f0c5d 0x90e15182430455 0xe82499c9331269 0x11dc32d49398682)) (q (w 0x6f4096814e9277 0x24fe092814e927b 0x1a724a0c3bf0989 0xd0435049438d0a) (w 0x207c4a3c685128b 0x1b2436380069293 0x1b2633484c68d8f 0x252e3f783bf0fcd))) (q (q (w 0x18ba4a6c6c905ed 0x253e32a865b08aa 0x16d24a8c6110835 0xefc20d49538b0a) (w 0x255e257892292ab 0x205a4a8c06f12a1 0x1e6a4acc80f077e 0x4940a5495b8e4a)) (q (w 0x20a41df882092bb 0x2586224869c92bf 0x9924b1c0fd1015 0x247412e4965844e) (w 0x3f433182f4923b 0x9724a2c9450682 0x198434e471f8e3e 0x197c2ec4967898e)))))) (q (q (q (q (q (w 0x25ae037841a92d3 0x9923aec75d0869 0xd74132435786ae 0x1984350435d86da) (w 0xe2a4b6c4c506db 0x23bc17b496f84c2 0x25ce07e82f692e3 0x1aba4bac0f70995)) (q (w 0x1b0400349778cc6 0x4b40a546c18d86 0x25e62a085b48d87 0x53a4bdc5410fc5) (w 0x3e40a8497d80de 0x7ec308823a92ff 0x260e33186a09303 0x15cc271498585ea))) (q (q (w 0xb5e16b80ce930f 0x20ba4c0c06f1301 0x20ba499c66d1266 0x40c17a49898cda) (w 0x263607484c69317 0x18ea4c7c1b70b69 0x119c14e899192b6 0x26562bf89129327)) (q (w 0x582195c32b06e1 0x49426b4371811e 0x266616083a0932f 0xd5a4cdc34d0fc9) (w 0x11dc49b435786c2 0x13e42868407086e 0x8ac18686830cde 0x1a4c49985f500a6)))) (q (q (q (w 0x19bc4a749339312 0x24cc12f82a30d26 0x1ae2499c9890bea 0x2676029822b0556) (w 0x19b43378261129d 0x89c18486b90716 0x14c2fa8243133a 0x101c28388268487)) (q (w 0x1a0c26d86b708fa 0x24cc2fa80530486 0xee426642439062 0x16441bf86ae89b7) (w 0xbdc33385da8beb 0x267e2a68892933b 0x115432a49a18206 0x164426c49a38cb6))) (q (q (w 0x19942f649a587d2 0xb2c1ab49a789ae 0x1f8a4d4c3b50762 0x3dc4cf49ab81ee) (w 0xedc1698386935b 0xb341da49af8762 0x26ce2a684c69363 0x137a4dac09d0315)) (q (w 0x165426f49b78b32 0xedc13c82fc9373 0x1bc03487b49377 0xd641b38264937b) (w 0x26fe16a83b686b3 0xeda3a3c7a10e8d 0x18d446649c183ca 0x129c21649c38c66))))) (q (q (q (q (w 0x271e2838682938b 0x26fa4e4c52f0b79 0x126c2e349bf86c2 0x17124e6c5671397) (w 0x16642e249cf8932 0x156c2e049d18932 0x142c34149d38b2a 0x275e1f484d893ab)) (q (w 0xbf24ecc54d112d 0x212a4edc0210046 0x22024eec6130c12 0xfa426b49df8b22) (w 0x235e15288d693c3 0x26c24f1c0490bf9 0x18fc35b49b1870e 0x115622a85c693cb))) (q (q (w 0x1a4f3c4a70cb5 0x165427046d18da2 0xed4158865893d3 0x1b420f49eb859a) (w 0x27be2a686a093db 0x138a4f8c5c90bdd 0x240a049f38b36 0x12b406949f58016)) (q (w 0x27e62e485f093ef 0x1a142fa49fb87d2 0x27f6253842a8beb 0x4f609f800d0279) (w 0x48e00680090245 0x4fe1b4835b04c9 0xdca4d9c1031365 0x1ab2131c25f04c6)))) (q (q (q (w 0xd1c3f149ff8d0a 0x247c3a44a01905e 0x21ca48fc3cb086a 0x85a501c84d077e) (w 0x2262013c0270506 0xc0447d428389de 0x23ee30189fa9133 0x11ca4fdc12d1349)) (q (w 0x151c4c744738b1a 0x1b3e3678006940b 0x1a362c6c5000d 0x1c6c12e40078d96) (w 0x1c6e38e825c8d97 0xb9a12ec72104b9 0x1cc4173471d8e66 0x1c863ac843485cf))) (q (q (w 0x10d2398c75b0869 0x1d8421a47338ebe 0x10d63b184348eb3 0x12e23adc76f0971) (w 0x1dfc2e544b98eda 0x1d863c185ca8ebf 0x172a3b1c7810b95 0x1e8c34845cb8efa)) (q (w 0x1dbe3d386908edb 0x1b92348c7a50d21 0x1e7c38846e58f3e 0x1df63cf87908e23) (w 0xb9a365c79f0d95 0x1e7c39042e78f3e 0x12e63cf84b88e43 0x1cda2e5c79f0b95))))))) (q (q (q (q (q (q (w 0x1e843c547378f42 0x1b163d086c48eff 0x1cc238dc7a10e35 0x1e7436c47318f42) (w 0x1bc63ce86f08db3 0x1c52384c79d0e11 0x1e743a447158f3a 0x1d4e3ce87528e93)) (q (w 0x1d7a3c0c79d0f0d 0x1e5c385475f8f3a 0x1d2e3cb874a8e17 0x1cb2370c7970dc1) (w 0x1e5c003472d8f2e 0x9763cb825c800f 0x1b6a399c7970e65 0x1dec37546db8ef6))) (q (q (w 0x1bd63bd86f48dd7 0x1d3237fc77b0dfd 0x1dec3aa474d8ef6 0x1da63bd87688eab) (w 0x1b3a3bbc77b0eed 0x1dec3ac46cf8ef6 0x1bb63a186ec8eb3 0x1c02387c7430e1d)) (q (w 0x1d0c38c47018e86 0x1b763a186dc8e33 0x1cf237bc7430ded 0x1d0c371473d8e86) (w 0x1c163a187048dc7 0x2672397c7430e5d 0x7ec2ef474383f6 0x7ec46782f28ef7)))) (q (q (q (w 0x1e1e2ce843c8f07 0x21223c5c3d5001d 0x24723c8c6130c1e 0x7e43cbc2e305c2) (w 0x1e1a3cec2fb05ea 0xdfc1ce479f8b2e 0x1e8e19f83a08f43 0x1e823d2c11d001d)) (q (w 0x18fc32a47a7867e 0x1aec158838a933b 0xfac3634a078d6e 0x135426c84b71413) (w 0x163c2c487589417 0x283e1bf8830941b 0x2846427860d10e9 0x284e414860d1041))) (q (q (w 0x167450ac4990b79 0x28661c483b4942f 0x9e17e80270315 0x286e2ed865f0d39) (w 0x287625984b11235 0x199417e81f30bb9 0x287e26584c501d2 0xbd2510c05b1439)) (q (w 0x88448e4a2391de 0xb2c1324a25843e 0xdd41d642cb85a6 0x23a62bb88e8944f) (w 0x2882514c5790b69 0x3dc0a884c700c6 0x6bc4ae4a218a82 0x28ae29884c492bb))))) (q (q (q (q (w 0x14c42bbc5770b69 0x28be1128238945b 0x28a2472c52f11c9 0x49c0a54a318a62) (w 0x97439d4a3381de 0x28de00386f2946b 0x85a29ac5350aed 0x116c051421784f2)) (q (w 0x15de1fc888c84f3 0x1bc51cc3bf083d 0x28f61c086ae9477 0x18c07d83c7003d) (w 0x4ac0a7401f83fa 0x14fc2dd4a3f80b6 0x290e39a83509483 0xf7a522c5c90449))) (q (q (w 0x1a821efc45b0052 0x292619d8a478d12 0x292e14882950d59 0x293614882950d61) (w 0x246a527c6310cb1 0x3bc5188a518256 0x2956398876694a7 0x16c0a7803d0475)) (q (w 0x1c843c4862094af 0x296e136844514b3 0x1aaa52ec26d14b1 0x1b2c3934a5f8c76) (w 0x6c2ef4a61858a 0x299652a849094c7 0x1882533c3fd09bd 0xfe421e4a6984da)))) (q (q (q (w 0xf24368874e94d7 0x13ac2714a6d8036 0x29c600d815094df 0x20ba539c63b0d59) (w 0x9ac3524a758cf2 0x23b253cc61b14ef 0x25b253dc619078a 0x124412d83bf06a2)) (q (w 0x1c9c39a8765058a 0x29e45108a310e42 0x288653d85bb08ca 0x233253ec335148d) (w 0x29f42dd84651462 0x29ec53c8a21056a 0x53c00f8a529443 0x288403480b902a2))) (q (q (w 0x7e2dd846514f6 0x1a7430c85790e61 0xb1453087290d12 0x2e62dd846514f2) (w 0x49c09581fd0d8d 0x1244037814f0476 0x15e4390875d0eca 0x1a72510c5bb08ca)) (q (w 0x294e30c844112d2 0x294c05c828f1441 0x233205cc1bd0b76 0x294c2328a218af2) (w 0x2e415a8a7d0b76 0x19aa05cc1bd14f2 0x28dc0854a798ba2 0x8ec52285dc946f)))))) (q (q (q (q (q (w 0x1d64528871703fa 0x35c2bc812b14da 0x123415b8151029e 0x7c52980b900d2) (w 0xba40de85bb08ca 0x6f42da401f94ea 0x17c200fc01f0173 0xa3c4f84a45807e)) (q (w 0x3ec0a84a7f852a 0x17242ed4a8180c6 0x132c1e28a1c9507 0x11c42f64a85898e) (w 0x29c2544c46b150f 0xd8c3fa4a7180c6 0xf45224a8b86ca 0x2a3631f865a948b))) (q (q (w 0x6aa547c5c90bb1 0x7f45314a9182d2 0x6b423480aa94c7 0x1cac1628259070a) (w 0xe120d6c73f0dce 0x1c9c3a082c504b2 0x11a405586e50d9a 0x1b1c06c81a9034e)) (q (w 0x53c0a58063035a 0x11342ef41a9947e 0x3ac2aa41ad888e 0x1ccc363877501de) (w 0x37425c40eb8eba 0x29ca25fc4bf0a3a 0x233439883790f26 0x6b42ed8a830cbe)))) (q (q (q (w 0x1b36392878e8aab 0x197c35546e594d2 0xde434686ae94e7 0x2a560958a369527) (w 0x1af254bc44d0bb1 0xff42fb4a998c7e 0x291254ec63f1537 0xc6c0d54a9f8b92)) (q (w 0x1b1c38f8377073a 0x12ac2134aa1947e 0x1e2438882249547 0x12fc070814c8e23) (w 0x1a7c2e8866b0972 0x1c9c530831f062e 0x74c2d682c51102 0x1a1452585330a7e))) (q (q (w 0x122452f44bf84d2 0x25416280bf0b56 0x1bcc3be86e10e5a 0x42c01b8a9f0dde) (w 0x53c0a880d7146e 0x9a411a81fd097e 0x292c2a385430a7e 0x1bc20e44bf8d0a)) (q (w 0x16041c088808ba3 0x89438987310e36 0x298c2ee826d0b92 0x54406b8a3714e2) (w 0x1a14525823b029e 0x186c2ef477d94ae 0x1c9c3a282c50792 0x16e423386aa94bf))))) (q (q (q (q (w 0x9ac34f4aa58b02 0x1a43be4aa78c36 0x2a943908727058a 0x14fc17484bf037a) (w 0x292c2a385330a86 0x1bba25fc685154e 0x35c085877d8e42 0x8d40fe814f02a2)) (q (w 0x2aae1bc839c9553 0x2aa42aa88cd0d36 0xba425f81d5154a 0x151c29985430a7e) (w 0x12fe3428aa71496 0x155605f84890e41 0x1a7a53cc69514f1 0xf2453c8aa592d2))) (q (q (w 0x2aa4243841c9553 0x96c39082e706a2 0x1ce404a8555058a 0x12e43a586e10e5a) (w 0x1bcc378803f006e 0x35c0858a370dde 0xba40de814f02a2 0x14fc2a385330a86)) (q (w 0xde0fe823504d2 0x53c0a880d71529 0x8d40fe803703aa 0xde29f854705d2) (w 0x16e2085c0d7146d 0x10d42c18aa108d2 0x3a25cc1d50da2 0x1a6c2ef402b8056)))) (q (q (q (w 0x1b862e4866a8aab 0x14cc2a181270971 0x1c6a25cc1d514ae 0x8941ce871306ee) (w 0x17742ef85c90d36 0x1cb60318a710476 0x12e254ac06f02a1 0x12e60ea8a570e5a)) (q (w 0xe72396c67f1045 0x69a550c33506ee 0x23342c185b908d2 0x18c51b80d91542) (w 0xba425c814f0296 0x14fc2a385330a86 0xad415d81d514ae 0x12e600f8a75006e))) (q (q (w 0xa44548c2931521 0x10d452f858304b6 0x1c36886c10dfa 0x42c0a8806f024e) (w 0x1c54395410b85d2 0x17241368225058a 0x8ec2ee85df051e 0x42e085806314e2)) (q (w 0x1cc424480a7017d 0x17742e482250e26 0x35c51b801714e2 0x1a415b823b02a2) (w 0x16e200bc2e90216 0x297c39085830352 0x53c034806300de 0xa4414981a4814f)))))))) (q (q (q (q (q (q (q (w 0x28dc06c80a70217 0x5c0a7814b00c6 0x5e17481bd14ae 0x29e30d8921154d) (w 0x12fc01b84b9002d 0x14fc2a185330a8e 0x5e414801f14ea 0x8fa00fc26d14ed)) (q (w 0xe7a01bc1fd00c6 0x161444041a986f6 0x12fe31f85fe8973 0x1cb437ec53f14e9) (w 0x295e2c2885a946f 0x23b6220844511d9 0x18ea52fc2df0f61 0x1c541124a718f2a))) (q (q (w 0x2a9e0348a6494ef 0x53c528c12714a1 0xdc5298579154e 0x294e2dd85b508ca) (w 0x29d2553c68d0d59 0x15e421a4a5394a6 0x8f401e80d70da2 0x1bc245814f02a2)) (q (w 0x16ec2da846514a6 0x5e51b8017006e 0x5a01bc6450d6d 0x11144424017837a) (w 0x1e3430f4a378882 0x5c4144a538eb2 0x28fc519891c802f 0x185c32e4aa99502)))) (q (q (q (w 0x2abe29f85b4955b 0x16d2558c63f0bed 0x254c43a4ab38ae6 0x14fc33c8872956b) (w 0x2adc54e8ab4956f 0x1824438867f10aa 0x6f400b87910c1e 0x1e4619a8aaa802f)) (q (w 0x2aae15a82bb0e45 0x5e41680171049 0x14a255aca931199 0x12c42624ab782e6) (w 0x2aee1c386ba9573 0x2af616a83870d71 0x293a55fc3c30835 0x18fc4d14a4f8c2e))) (q (q (w 0x299a560c63f157a 0x340574ac389d6 0x2b1e1fe842a958b 0x125c564c49d0879) (w 0x2b362ea869c9597 0x17fa567c4650b69 0x2a0436345ff8c86 0x5a51fca3f1466)) (q (w 0x151c2da40178ce6 0x28aa569c7e315a3 0x68c0a74a2b8962 0x4941f184e695ab) (w 0x2b6629f882e95af 0x287e50f832f12d9 0x2b6e46a83e10851 0x17f42fb82ad0455))))) (q (q (q (q (w 0x10ac0128422855b 0x2b761f08422804b 0x1aaa56fc0450849 0x191449b4ae18d0a) (w 0x2b9604f818a95c7 0x12e2573c6470d71 0xae40d44ae986ea 0x2bae2ea84c48353)) (q (w 0x1762576ca7f073d 0x16e21dec3bd0c32 0x16e2577c4870b06 0x1d343c64a899512) (w 0x6c578c61f0796 0x2212579c4c704ea 0x16ea442c619078a 0x118c2f64acf959e))) (q (q (w 0x2a265448af588ce 0x20aa57bc7930c79 0x167c26f4af98c02 0x2bf6139820295f7) (w 0x2bfe1e380fb0995 0x197c35f86310bdd 0x90c2fc4b018d42 0x1a7a121c6a90bee)) (q (w 0x13742034b038682 0x1a0a582c05108fa 0x73c4bc4b078a02 0x2c2e24a85c49613) (w 0x26ea586c47d0815 0x134a4ddc38706c2 0x18fc55e4b0f8ae6 0x25561f489549623)))) (q (q (q (w 0x278a589c4a10879 0x189432e4047808e 0x28162c28a0493c7 0x58258ac62b0d4d) (w 0xec258bc1150102 0x2c6e4df8b19870e 0x2c760ad804502c1 0x2c7e36087450795)) (q (w 0x24ce2fb89330bf1 0x2c860e1857f0b71 0x25d23bec4870ef9 0x9cc52c4975877e) (w 0x4a409786d09647 0x1d7421a8a0b164b 0x11ce2398474964f 0x177223ac7090eb9))) (q (q (w 0xb341d74b29877e 0x2cb6253865c9657 0x2cbe29985750b69 0x2cc61a2801f0741) (w 0x13bc599c4a70b89 0x146c29184c6966b 0x22fe17f88be966f 0xedc1d8832d11ad)) (q (w 0x2ce6073813a91af 0x16f259dc0f50295 0x133259ec4a709de 0x170a59fc12107aa) (w 0xfec2fb4b41895a 0x84417e4b438c92 0x12142df4b45860a 0x2d261b586a6968f)))))) (q (q (q (q (q (w 0xbf25a5c2db11fd 0xbfc17e48d791ae 0x9456e4b4d8422 0x129c277862915bb) (w 0x11f42724b4f965a 0xb041cf4b5189c6 0x2d5631885ec96a7 0x1a0a5abc32d0d75)) (q (w 0x2d6e2858b598616 0x53a5aec1e50b85 0x1442714b5f8376 0x10142704b6189be) (w 0x2d8e0e1839e880b 0x2d9602784f509c9 0x171a5b3c04f09c9 0x11c56d4b698942))) (q (q (w 0x2420086710cde 0x90e31f8242808f 0x94a200c2dd0cb5 0x1a9a5b5c07b060e) (w 0x7ac2e0445588aa 0x2cd62cd8b3496db 0xe725a6c3631699 0xd9445f4b6f8376)) (q (w 0x2dce2cd85bc96e3 0x10162cc81390809 0x14b25bac0e902b1 0x165c2964b778b2a) (w 0x2dee0f585c496f3 0xff41568b650bf9 0x2df604f80d296cb 0x125c32d4b7f894a)))) (q (q (q (w 0xf4e1e984229703 0x196a5c1c1f30bc1 0x15fc2da4b858c8a 0x137a5c4c1b7170f) (w 0x45c0c34b8b8812 0x14fc2624b8d83ba 0x2e460eb83a0971f 0x1e9a5c9c29b0c79)) (q (w 0x23c0af4b95836a 0x167401b4b978a12 0x2e6e190839a9733 0x2e7624987690e2d) (w 0x108c012845907c1 0x10dc24c8ae2804b 0x22e616388b895c7 0x10d25cfc4af09ad))) (q (q (w 0x88a5d0c44d0a36 0x2e8e2f685f10536 0x2e9607981050da1 0x2dda5d3c53f12d9) (w 0x6c459d4b778ab2 0x1e5e3cb82f49753 0x1a14480c34d1201 0x2eb61a586a09757)) (q (w 0x12345d7c1c10b71 0xbcc13986a49763 0x118c1fa4bb38696 0x16441bf88f4976b) (w 0x24f6037893c91eb 0xd1c5dbc1b50739 0x23d609688f49773 0x13525ddc3fd0bf9))))) (q (q (q (q (w 0x1a40a84bbd9162 0x2f0631f86b8977f 0x1d6a5e1c4490831 0x7ac1da4bc58e66) (w 0x1a142be86aa978f 0x2f2e29f88929793 0x287a5e6c61f0d3d 0x16ea5e7c3bf0c1a)) (q (w 0x89c2ff4bd1891a 0x7160e281508bff 0xd5a5e9c40f0b61 0x26c658d89bf1362) (w 0x13ec2b281e50b8d 0x6f45c349bf894e 0x2e063228b809637 0x23024cbc3e3132d))) (q (q (w 0x14241b848c18a12 0x55c047850e86e3 0x1d2c39d450f82b6 0x136a39dc3530796) (w 0x191c09f44db81d2 0x2f5e047815897ab 0x16e25ecc4790b8d 0x12142dc4bdb837a)) (q (w 0x239619788e497bb 0x19725efc137115d 0x22ba5f0c6290942 0x159c22a4be389ee) (w 0x7a425685c488ab 0x2f9e1b588da97cb 0x62c266867b07bd 0x2f7e27b8bde87bf)))) (q (q (q (w 0x2a7a4fcc60113f1 0xd8c5c64be98c02 0x2fae3008a82971b 0x6a2442c5491109) (w 0x184451d41a9837e 0x2fb624c8b129477 0x29ea053c269014d 0x110c4764a7b8a92)) (q (w 0x28de2a48a3691db 0x2fbe304860f10e1 0x2fc6298853d0869 0x1f3a2b7c5c90add) (w 0x15ba48cc9bd1232 0x23943bd49bd8c02 0x2fce30687831282 0x2fd6324859d0d6d))) (q (q (w 0x8ea5fbc20105ed 0x25025fcc22100b6 0x11643534bfb895e 0x2ffe25485c697fb) (w 0x25042648ba517e1 0x12dc09484d69803 0x129c28a4c0387d2 0x17b228ac5c10b86)) (q (w 0x301e2e48c0587d2 0x30262ac85670879 0x302e25384fb0b79 0x30362cd84f317c9) (w 0x1352607c0330445 0x6841934c118252 0x20220b3c68f02ce 0xfbc48d4c138c1e))))))) (q (q (q (q (q (q (w 0x220c2698129182b 0x10d429b84c4982f 0x306e3688b1f1833 0x30762a489610989) (w 0x307e36086ef020d 0x81a610c3050a1d 0x43c0ad4c2384d2 0x7ac0b04c25826e)) (q (w 0x151c4a94c2789fe 0x12340e685ba92a7 0x15fc43341cd8a8e 0x151c3f14c298b0a) (w 0x30b661485b49857 0x30be0db81c10f55 0x170a5eccbd90b81 0x170a618c4a10ad2))) (q (q (w 0x1d0a619c4950b3a 0x148c3ad4c3581fa 0x11402484e08a47 0x30de1fe89b88eb7) (w 0x30e634585870d55 0x30ee09685911779 0x30f6096858909a9 0x106261fc75707e9)) (q (w 0xb844454c418c1a 0x2d7e0968b5e9117 0x310e2dc84430b69 0x2dba622c4871199) (w 0x2be44144b6f86fe 0x312629585a6988f 0x2332625c3ed0be1 0x6aa626ca65057e)))) (q (q (q (w 0x4cc26a4c4f8156 0x314e0e1839c98a3 0x11243104c5586fe 0x7ec2e4856f0bb6) (w 0x316636086d498af 0x1b3c3864c5b80ea 0x1bec5484c5d840a 0x2a4636786c70e46)) (q (w 0x317e38f87150445 0x16d2630c58d0d61 0x15f43584c638afa 0x246a3b6c66b0eda) (w 0xd644e04c6588c6 0x319e0f083b29383 0x31a625386230cb9 0xbda5fec45717f9))) (q (q (w 0x2f5435c4c6b83f6 0x94c011824c97ab 0x3f407a87e88047 0x7ac27985c698db) (w 0xa24143818a98df 0x31ce4b285fa98e3 0x31d609c875b02b1 0x154639087710aa1)) (q (w 0xbcc17a801918b9 0xb2c04c80c898bb 0xf9426942cb8102 0x2e943b04c778b1a) (w 0x1b0a63cc3e907d6 0x4ac3634c7b8376 0x31fe06b8c1e98fb 0x32062bd85750eb9))))) (q (q (q (q (w 0x2612641c2950c75 0x262a642c54d0206 0xeec48d498b867e 0x322629f8912990f) (w 0xf5408e85030999 0x164409684d49917 0x323e0248406991b 0x32463ae875307e9)) (q (w 0x270a649c1b902a1 0x325635688810b16 0x53264bc1b9029d 0x7ec17d4c9981fa) (w 0x47608e8c269937 0x30fa613c1ed0b8d 0x4540ab4c3f8da2 0x4dc088815c993b))) (q (q (w 0x32860dd8916993f 0x101a651c5650b85 0x1b42652c4f10a0e 0x9d42ed4ca78262) (w 0xb8c5124ca984de 0x14fc4a24cab85c2 0x32be0ea839e995b 0x15ba658cb611715)) (q (w 0x7e411f4cb3877e 0x316662c8072996b 0x1a7265bc26f0741 0x220a65cc6870a6e) (w 0x32f62b98cbb825a 0x220c263812516e9 0x1bc11f4b75895e 0x33065128238997f)))) (q (q (q (w 0x2d9e116805316cd 0x1a7a661c2f10741 0xd0462a4cc58d0a 0x2e8c3678716998f) (w 0x332e2be85b09993 0x288a666c4af0989 0x19a443e4ccf81fa 0x1e603c815e99a3)) (q (w 0x1022669c1fb05e5 0xefc264404d809a 0x335e29f8bce99ab 0x2bf62ee8afd0bb1) (w 0xbca66cc0ed1235 0x18cc3554cdb85c2 0xefc5114cdd8b02 0xd045b74cdf81fa))) (q (q (w 0x338e29b8ab899c3 0x161c2694ce5877e 0x8fa673c3e9096a 0x124a674c1f70576) (w 0x3f417d4a5594aa 0x4a4077814c99d7 0x7f41e385dc99db 0x8841f889f899df)) (q (w 0x33ce2c6843499e3 0x107a67ac32f16dd 0x146c34e4cf780de 0xce434f4cf98d0e) (w 0xcbc3534cfb8d12 0x33fe1dc88e699fb 0x1c8a680c53d0b75 0x3072681c37d06f2)))))) (q (q (q (q (q (w 0x11b421a4d05895e 0x34262b58b489a0f 0x27f2685c0290315 0x45c6104d0d811e) (w 0x343e1df87829843 0x2332688c65f0bdd 0x1b420e4d1388ce 0xa5c14e85ee9a2b)) (q (w 0x312e1108c4a9a2f 0x229a68cc1b712f1 0x75c5a948a7877e 0x262c33489289a37) (w 0x347e08286c69a3b 0x348602d812f0299 0xd4691c0410479 0xd0c6814d2587ea))) (q (q (w 0xfc63f4d278742 0x12bc44184d31a53 0x349406b8b9e9a57 0x1d7437b8753020e) (w 0x7f411f4d2d886a 0x5dc1cd4d2f8022 0x9bc3914d31873e 0x8fc3678297062e)) (q (w 0x4bc1cf83a1047a 0x81a699c145028e 0x8f411c8149196e 0x1b441f884d6996f) (w 0xc45cf4d35964a 0x34de11083f1047a 0x247c3a68d0318c1 0xc641cd4d398796)))) (q (q (q (w 0x176269dc71d063e 0x1d741e284c51742 0x220c26b846b0a4a 0x3bc07d84af1a66) (w 0x1b3c3638d3b0cd6 0x3bc07d84af1a6a 0x14a269bc5c91a6e 0x2a5c26243238646)) (q (w 0x11b431e4a97878a 0x2fac11889f113f2 0x29fc3c7879b14d2 0x10d42c38a929a7b) (w 0x8c44f886330e46 0x1e3c69e8a6917d6 0xad415d8d350d9e 0x3bc07d8d3f99e2))) (q (q (w 0x350625785c9152e 0x305c118847113e1 0x130c29b85dd0eba 0xaec257872314fa) (w 0x1b1c36785c9056a 0x35046a1c0ef01f6 0x12bc2e48cf1152e 0x1d3c1e58c189a83)) (q (w 0x351631e85ee9833 0x2a1a6a3c51f0cd5 0x270a543cc1707de 0x305e4f8823903ee) (w 0x134c6a4c46d15c1 0x2a1c3ae4d4b8b1a 0x154a543c4af0d8e 0x154a6a6c7330eea))))) (q (q (q (q (w 0x134c5928b370ef2 0x131c264844709ae 0x129c2894d4f895e 0x154a289c429084e) (w 0x10cc1fa4d518866 0x71c3ab87790aa6 0x5340a8812f164a 0x133c1f1851300aa)) (q (w 0x2ed42694d538286 0xba469b8c7a9aab 0x255603789549aaf 0x350663d8d411aad) (w 0x1b4426b805b1a45 0xd541cc4d23964a 0x8f4112825b052e 0x355e0a2814719d2))) (q (q (w 0x356626b846b07e9 0x220c26b846b1a49 0x348c3ab8d33095e 0x34ce07780fb095e) (w 0x14dc28d8d571105 0x1b1421a87390e26 0x25441f583e50d8e 0x28ec1df894111da)) (q (w 0xba42578d231a66 0x34ce07780fb01ee 0x1d5c65d812d1ab1 0x3bc07d84af0da2) (w 0x355c02d8b5e9aaf 0x14dc34386a09aaf 0x1b443b584929ab3 0x23b44a883eb07ca)))) (q (q (q (w 0x3ec6ab8a3b077e 0x254669982c101de 0xfac476851b01d5 0x3ec2578a3b1282) (w 0x35044a840eb88d6 0x350c69f495198f6 0x17246788d37152e 0x34ce07780fb095e)) (q (w 0x16d423185310eb9 0x12bc2dc84d31886 0x2fc447685ba9a6f 0x1b1c69b857b1902) (w 0x34fe0ea812f164a 0x15ec02d806f187d 0x34fc44184d7029e 0x254469981d5095e))) (q (q (w 0x31ec07780fb05d2 0xfbc61e843492a3 0x34d454b812d09ae 0xfd2699c4af0b92) (w 0x34fe3ab843519ca 0x186c34f4d418da2 0x350401a8b5e9a87 0x11ac33c880714f6)) (q (w 0x34cc096888309ae 0x31ec07780fb095e 0x23b46a0495192a2 0x11ac61f8a3b01d6) (w 0x1c72075c0ef01f6 0x1c72191c6630646 0xa3c112431f863e 0x10f2476c23b047e))))))))) (q (q (q (q (q (q (q (q (w 0x35062ad8d338ad2 0x209c6abc4a90b85 0x15cc6adc8210f62 0x1a42d681af0a5e) (w 0x2a1c0948ced0296 0x33c465d84c7166e 0x172454b8cef12aa 0x30f45434955895e)) (q (w 0x33bc54b895501de 0x255625785c919e2 0x353c3b8846b0e41 0x13242238b370aa6) (w 0x532543c4af098e 0x33b659286d100b6 0x1d4426b800507e9 0x10d43988b2519da))) (q (q (w 0x131c2238b370b1e 0x12bc26483c7077e 0x35761ba89fe9a9f 0x135c6afc0410475) (w 0x23b26b0c12f00b6 0x1b1426b8713028e 0x3ec2578d6101d6 0xb9c52140eb81de)) (q (w 0x174c351866b0632 0x146c29284c50bae 0xc5c53c869e85cf 0x1c8c31d8aa7063e) (w 0x290e0fb86851496 0x154a6b1c57f104d 0x348c3b887931486 0x10d439087310eb2)))) (q (q (q (w 0x3dc25785870b1a 0x290e07580ef01f6 0x290c26285d71285 0x290e53d80eb095e) (w 0x53c0dc81af1ab5 0x1b4426b823507d6 0x15cc21a8b251a46 0x156c5fa843c9ab7)) (q (w 0x1f8c41388310ad2 0x290c2c78d5b1056 0x20bc1738a7b01f6 0x3bc07581f70cf2) (w 0x12bc1748d4f01ee 0x1a7434483509487 0x10d42eb873d0d4a 0x290c29f857b098a))) (q (q (w 0x19e44178a7b05ce 0x3dc07780eb03ee 0x12bc65d89551a9e 0x3ae3fd895105d2) (w 0x20a2173c7710aa5 0x1a245e649518cea 0x1c84466878912ab 0x1a2434f4a438a6e)) (q (w 0x8f412b822497eb 0x353e4768c23040e 0x10d46adc71911d9 0x10d26b2c5eb08da) (w 0x2c9458f85d108ca 0xb9a094c4d10252 0x247a173c7211486 0x534235806f00c6))))) (q (q (q (q (w 0x2cdc223812d09ae 0x3ac25784c70992 0xcd44aa44d19976 0x1b446118d6092ab) (w 0x19aa691c70f1a46 0x19f441d4d618632 0xe7418d81a49acf 0xad455580ab06ee)) (q (w 0x35ae348866a9ad3 0x32dc69d83170bd2 0x1c346b483a1073e 0x1a437386cf187e) (w 0x6ec5af8a3f00b6 0x15242218cf71ace 0x3bc69184d7086a 0x130c25782e901f6))) (q (q (w 0x135c235851b0b22 0x3ac268812d1976 0x1c346a74cf7895e 0x35b636286cf0e26) (w 0x28943358b310edd 0x32dc69d83170bd2 0x30f46b483a1073e 0x6ec51f86e700d2)) (q (w 0x30fc367870d1a46 0x3ec25784d700b6 0x2d7c03782e901de 0x3ac67b85911ace) (w 0x4b426b846b09a2 0x29d265bccbb095e 0xba469184350a92 0x3bc07d84af187a)))) (q (q (q (w 0x8ec611823c99ef 0x35be5c0843c9acf 0x1540a781b914be 0x79428a85130ab6) (w 0x1f8c41388211062 0x50c26784bb0d02 0x13141dc84d707c6 0x1d3c1e5843f095e)) (q (w 0x12bc26282e91a46 0x35c41dd84349ae3 0x164461e8cf7098a 0x135c23580f70ae6) (w 0xba407d80ef1a46 0x25444174cf7895e 0x32dc2bf8cf69a47 0x3ac65d84d1025a))) (q (q (w 0x542098b1e81d7 0x54209891e89a3 0x32de26b814d08d6 0x13242238883166e) (w 0x1fea67bc4af098e 0x1a6c17d40eb81d6 0x8f26b8cc3503f6 0x349c1cf4d738536)) (q (w 0xbea693ca931556 0x35de0fd8d75867e 0x1ac251aca3506a5 0x9d43104d798bd6) (w 0x23326bec2fb1af7 0x1b0a6bfcae108da 0x7ec17d8a8702f6 0x20326c0c4af098e)))))) (q (q (q (q (q (w 0x36066c08d8398f6 0x4a66908129196d 0x13242238b371b02 0x360a65bc4af098e) (w 0x32dc25784c71ae2 0x4a265bc0eb1976 0x131c2648447166e 0x355c3d74129895e)) (q (w 0x52c03481af1a43 0x20544ac812d029a 0x131c264852f0ae6 0x355e09485cd095e) (w 0x32a4676878f0c41 0x173c4b982fb05c6 0x111c6ab8c3503f6 0x4a425784c70992))) (q (q (w 0x5340348d20986b 0x20544ac81e5025a 0x30d44cf8d710fc2 0x14bc09485cd196e) (w 0x3ac25784c70992 0x1c72094ccbb0ae6 0x3ac4b147e18d9e 0x125421e40eb8252)) (q (w 0x1c4c2f688ec8253 0xa3c466871b08e2 0x53261ac23b047e 0x3ec0318a81032e) (w 0x16ea075ccbb01d6 0x15fc65d4a8183aa 0x7fc17d40eb81d6 0x147c6834cb7867a)))) (q (q (q (w 0x33b668186af0d62 0x1542894d078d9e 0x220414e8d7e8a27 0x3ac3fd4d2195c2) (w 0x350e1a28d429aaf 0x2aac11281f70471 0x33b6549871719da 0x1b3c3688d3d1a75)) (q (w 0x35c62e4866b01be 0x95c14b83550735 0xb0411c822504b6 0x1b742e988ed00e6) (w 0x1d5c33587370e32 0x30fc1fa80df0ea2 0x10f22e9c03f1ae2 0x329c21a4737939a))) (q (q (w 0x35fe6ab87ca9ae3 0x18f45f5823113e1 0x129c2114a5d94ba 0x257c6c1c5091b03) (w 0x134c1f183b91b0b 0x13246bf85cd095e 0x9a6c3c827095e 0x9e180811706c6)) (q (w 0x165c21e4d898fc6 0x36362f3866a9b17 0x1d7438387151a9d 0x17ac1124d8f8e42) (w 0x4c458f4d918472 0x1c1c38c8d4e9b27 0x364a6cac5cb0ec2 0x363a6c9c03f088e))))) (q (q (q (q (w 0x37c6ca866b0a3e 0x104c1f48d8f9ada 0x205a6c9cd9307ca 0x1d8240dc81b0cea) (w 0x356e11d85e91ab6 0x365643784bf10d5 0x14dc466833505cd 0x365e19a8bf485cf)) (q (w 0x1c4c3bf89550e35 0xaec17383ef11da 0x7411f823b051e 0x207c6c98447002a) (w 0x1dfe01f8447095e 0x25561e083e51235 0x1324691899f0efd 0x220c25784d3098e))) (q (q (w 0x29d4405477f9b0e 0x2e341b188d69b0f 0x1f8c47188d7822e 0x2e36405838f0602) (w 0x1dfc6c3899f0a5e 0x12bc2638d570f96 0x341e3688d068eff 0x11b42dc839518c1)) (q (w 0x2a4c15a88cd08c6 0xfbc10f88cc872b 0xdf453b871e9b27 0x364c648846d18c2) (w 0x2a4c6748395047a 0x12bc269803f103e 0xe5253bc5311106 0x2e4403943958576)))) (q (q (q (w 0x2fc46c986dd1952 0x14c42e483ef182e 0x1b7436d8cec9723 0x31840eb837d00e6) (w 0x3244231846d0b72 0x207c54983951722 0x220c25784d3007e 0xf1c2238a770a62)) (q (w 0x1e6452e4395877e 0x1b6e15a87591922 0x1b6c36ec4631641 0x1a4418e8b9a8db7) (w 0x1b6c36e87590ba6 0x19aa2e9c03f103e 0x111c2e94691863a 0x14c444184af09a6))) (q (q (w 0xefc1e385410a7e 0x363a1cacd57072a 0x21f41e083e50826 0x174e01f8447095e) (w 0x1b6e41d86751081 0x2c8411f82c10921 0x247c3b28015003a 0x297629884470e42)) (q (w 0xe542e986db0dba 0x14fc44184af09a6 0xfc6538bf0872b 0x16e40d78d888ba7) (w 0x12bc26985d308c6 0x202c2e685410a5e 0x174e4418d570f96 0x174a013c1dd004d))))))) (q (q (q (q (q (q (w 0x1f8a1cac395078e 0x1bf440d45d383ba 0x13243bf853f072a 0x2fc21cac4af098e) (w 0x152c48d46db8da2 0x8fa37ec1010a72 0x20a23bfc0110032 0xdfc6bc4a77918e)) (q (w 0xaec38f871511da 0x643bf823b056a 0x107a5c8c03f0022 0x20845cdc3e514aa) (w 0x209c3f181df1182 0x1f2c41785490a6e 0x443bf82c10cf2 0x134c261852f1a56))) (q (q (w 0x30c0394c17895e 0xddc1128aab047a 0xf941f781ab06f6 0x1c4c37e846308de) (w 0x5d436286cf0dae 0x305c080817902fa 0x12bc269803f01ae 0x355c40f81759106)) (q (w 0x298c4a8417d872a 0x20bc590846314b6 0x1f8c18088fe94b7 0x1c4c4764c178f96) (w 0x14dc6b28ae0994f 0x8ec01f882f0a92 0xe5469580110032 0x220c25784d305d2)))) (q (q (q (w 0x1dfc1598c171aae 0x5f41ca8d571a56 0x14244264c1785d2 0xc0437e815b07ca) (w 0x19e443687db03d6 0x134c01f8c170a9a 0x220c0be812501ae 0xe540748d57095e)) (q (w 0x6d4693417d85d2 0xfc367881f182f 0x22d45ba4ce989a6 0x134c26280550826) (w 0x35c67448b5895e 0x5f4262801b18fe 0x220c25784d3007e 0x2dd66ab82e9072a))) (q (q (w 0xd3c674c29d0e3d 0x276457088811492 0x349e15b871e99db 0x21326b2cced0fb5) (w 0x23b41f485eb15c2 0x250c5014d798462 0x8ec6b385cd0bae 0x55c28480551af2)) (q (w 0x131409281eb02b6 0x220c25784d3007e 0x292400f8ce89407 0x280c4368ae11102) (w 0xcbc4ec882e9407 0x15411f81f305fa 0xc0409281eb02ae 0x33a4676886c99d3))))) (q (q (q (q (w 0x1b1438982e91406 0x359418086cf0e1a 0x12bc269803f0d8e 0x31fc5ba86791106) (w 0x1314269801b007e 0x355c257888301ae 0x5f4174839501d2 0x7d419e82fa82fb)) (q (w 0x8fc1c889769407 0x5400e82f705f6 0xcbc46387d696eb 0xbdc17a81fb19d3) (w 0x280c5ba8d0705c6 0x134c01f84c9088e 0x14bc3e48883095e 0x8e414d871e99db))) (q (q (w 0xe6c35882f1067a 0x1b1c3678aab06fe 0x131a6b2c10501e6 0x134c01f8d6519da) (w 0x2a4c3e48883095e 0x111c5ba8d0699db 0x1f325bac4c91406 0x33b60be8d5719da)) (q (w 0x2e4463f86cf182d 0x203454980d7007e 0x134c0be8d57072a 0xbea406c883095e) (w 0x28f25c8c1f504d6 0x293438f4a3d8d1a 0x1a2c21a4c179722 0x341e35886af08da)))) (q (q (q (w 0x8fc3338ca909a1 0x1c7c0fa82f705f6 0x28f460b8d070706 0x35e6136823e982f) (w 0x131c2648447182d 0x134c01f86d10d8e 0x20ea60bc883095e 0x1c946834d89918e)) (q (w 0x35326c7c2b50722 0x1abc358868b08da 0xfa4112823c9b33 0x1d3438a83cb0826) (w 0x36641be8d030e3e 0x363e549898b1b1e 0x7ec0fa832f1b12 0x305c17182f705ea))) (q (q (w 0x1a4c44184d3007e 0x131c26484470a5e 0xcbc4634d89895e 0x2dd417d883b1b33) (w 0x362400181f9078e 0xfc26384c90a5e 0x362644184af09a6 0x1c7c146835f118d)) (q (w 0x15ac0fd81f51076 0x1e0c13a8352851b 0xe0c4bb4d9b8bbe 0x1ce41a9871f05e6) (w 0x12b431186589b3b 0x364415982bd0f66 0xbca6c8c2570c62 0x364435586631b32)))))) (q (q (q (q (q (w 0xa346cd883b1b3a 0x134c01f84c3147a 0x1ce43498883095e 0x364608187e50ad6) (w 0x23b41f488c11065 0x364445a8a3d051a 0xfc3f288e30ad6 0x40c44184af09a6)) (q (w 0x22d65498d64851b 0x1b1438986c7051a 0x12bc269803f01e6 0xa366c481051106) (w 0x255463c868b0cd5 0x3cc25783bf0776 0xa3445a88389acb 0xfc676880d1b12))) (q (q (w 0xa3644184af09a6 0x203600d83bf1ad9 0x1d0a0bec17d1015 0x1f1245ac1fb1afa) (w 0x231c4aa836b0a72 0x1e3c45a87d70796 0x134c01f86d10e9e 0x111c29786931106)) (q (w 0x33b625784c70992 0x7e41e38ce905f5 0x1324441813119da 0x33a625784c70a5e) (w 0x2fac3e7851311d9 0x12ec34081fb1282 0x7ec2ef83b90986 0x15ac1b588c70fae)))) (q (q (q (w 0x3cc08286c50e26 0x40c3e28d090c2e 0xf8c6ab84cf19d2 0x220c25784d3007e) (w 0x1acc14a8d728a27 0x19ac170871f0706 0x23b43b0851f03ea 0x2c7c26883e912aa)) (q (w 0x131c2648447116a 0x1c4c368878f0d8e 0x12bc269803f0d8a 0xcbc53b46b39106) (w 0xbdc17a81fb0ec3 0x14bc34986b305c6 0xbea674c4af098e 0x33a40fc83c70ec2))) (q (q (w 0x12bc263852f0992 0x564284895e8ec3 0x29a45f54ce983d6 0x33a402a88ed047e) (w 0x33b62e6878f078a 0x13143bd88e50f05 0x12bc0fd8ced11cb 0x360c3f34ced8d26)) (q (w 0xdac2b58a769adb 0xee46b28d6d9ada 0x1f8a6b9c10307c6 0x13142978a7706d6) (w 0x40c1778d7314ef 0x414362871319da 0xfc0748ba501e6 0x220c09284af09a6))))) (q (q (q (q (w 0x104c1f488ec9ae7 0xf8c1dc8d6d1afb 0x1b143898ced0206 0x3a45d280f3020a) (w 0x49425784d3007e 0x33b46b98a771106 0x2e9408180e9024a 0xfc08286c50e26)) (q (w 0x3cc44184af09a6 0x30c62c47618ec2 0x2fce1df8bf294ef 0x5f414687610a25) (w 0xbdc17186b2851b 0x12bc26481fb078e 0xa3614688268a27 0x134c01f8d8f1081))) (q (q (w 0x131c26484471106 0x3482359c2f5095e 0xbd435985370672 0x7ec0fa8c1705c6) (w 0x132422384d303f2 0x3482359c4af098e 0x2dd442085370696 0xbdc17d82e305c2)) (q (w 0x220c269803f0d66 0x12bc26384c9088e 0x1d8609888828d67 0x364c570853906a5) (w 0x1c5439a88ed0bd6 0xa3c5c8871f0d96 0xbec11d823f05c2 0xfc0fc801505ee)))) (q (q (q (w 0x1324223888309a6 0x305a676c4af098e 0x1acc1c78ced0ec2 0x1d7429b85288d67) (w 0x2b8460e819f08da 0x1b1c41786851102 0xfc359810501e6 0x5f444184af09a6)) (q (w 0x11b43ac417d851a 0x198c4bb86ab063e 0x364c38a88ec851b 0x16e218fc23b0e3e) (w 0x299435886b3832a 0x1d8643f887d0bd6 0x1ace68384630d65 0x23b438987190e62))) (q (q (w 0x28f418f82bd0ec2 0x13145158a4d0a7a 0x6c00c877f0476 0xfc68c8d2b0022) (w 0xe5444184af09a6 0x247a3b0c17d1aae 0x1aba4bbc87f10fa 0x1ac2690c68d062e)) (q (w 0xd4c11e8d030536 0x233439e8413149a 0x14c45f88c910eb2 0x35b6690853f0a7a) (w 0x11b41f28d390e75 0xbd44bb8d211ada 0x7e40fa8c1705c6 0x24a444184d3007e)))))))) (q (q (q (q (q (q (q (w 0x144c29e85310992 0x144e25784c70a7e 0xb8c5ba8ced182d 0xfc263851305ee) (w 0x144e44184af09a6 0x1ace29e86b317e1 0x16c40ca84411a0d 0x2e9435984c50b6a)) (q (w 0x12bc269803f0a26 0x5f60be87611106 0xe6a289c67512bd 0xbac38f8aab06f6) (w 0x1d8c28f866b05c2 0x1b3c58f83e912aa 0x12bc0fc81fb0d8e 0x8fa359c03f088e))) (q (q (w 0x2aac0d48d7d18b2 0x1b14367871f0e26 0x313a39dc03f0d8e 0xc7c37584330a42) (w 0x2aac1608391072e 0x5411d823f051e 0xbdc17d82e10e76 0xfc2238a030d66)) (q (w 0x1ace289882e8723 0x2c7c20689550a6e 0x1bae22381f903f6 0x1d0c654869b0c41) (w 0x1e3c3898d7d163e 0x132422386d10d8a 0x12bc269803f098e 0xbdc33382fb1106)))) (q (q (q (w 0x14e429b83528ec3 0xa3c365831f0e6a 0x5411d823f1722 0xbdc17d82e10ec2) (w 0x132422383910dd6 0x12bc269803f098e 0xf941e546eb9106 0x1dc43ba87210e96)) (q (w 0x1d8a3b0c4470aa6 0xf941f487718eb2 0x1d141f785ca96eb 0x19ac5ba83cb123e) (w 0x1d8622387610d32 0x8f4039848f0185 0x2dd43ac8d6a982f 0x4c43754ced87ca))) (q (q (w 0x1bae6ab83951106 0xdec62c81bf0731 0x1b1c555871f047a 0xddc1934d398d9e) (w 0x31e43b185e91a72 0x12bc28f85210cd6 0x7ec08280f30d9e 0x35ae17882ef03ea)) (q (w 0x230269cca251a71 0x147c3b74d6d83be 0x35ce179866b0662 0x207a6bdcd7b0f05) (w 0x1d726c4c7e306d6 0x349a6c7c5490a6e 0x9dc69c42bd857a 0x1b3c17082ed1556))))) (q (q (q (q (w 0x1f5c674883a9a4f 0x7646274d9190d2 0x209c674881e9b33 0x316411d4ce98f96) (w 0x1b1c38f82bd051e 0x336e19c8cda9b3b 0x96c18e86e10449 0x367e62c88ec8dc3)) (q (w 0x36861bb837b0e3d 0x29414c8c590479 0xccc0b9871f0356 0x1b1c6d081b50732) (w 0x1f346c188329b47 0x360c4104da59072 0xfa4209880c9b4f 0xd3c19d871e901b))) (q (q (w 0x6cc061819d0302 0x8fc11c8c59043e 0x3614413433b8d8e 0x107a6c2c7cb0772) (w 0x154c1cd8443046a 0x7d41788d6b1b42 0x130c5d287790206 0xe6c1bd82249b53)) (q (w 0xb841768aab0472 0x12bc6d48d731b57 0x35ce63c83e9174a 0x36a631e8d11064d) (w 0xad4555818d187e 0xe6c1ce842f0462 0xbc46b58da10aa6 0x1b3c36381f505de)))) (q (q (q (w 0x1de43cd80d7020a 0x35ae081803f174a 0xe826a8c42f1aa1 0x17a40df866b05da) (w 0x36b611f823918b2 0x368419882e1064d 0x14846d682bb1556 0x36be36786c70a3e)) (q (w 0xcf41988aab1981 0x113c2268d2705e6 0x30fc3678daf0aa6 0x12bc6b98d6b1aa2) (w 0x1de436786c70206 0x4143628713174a 0x2aaa660c0d7007e 0x368430f839b17ea))) (q (q (w 0x7d46d582f29ad7 0x152421a83ef1ad6 0x1b1c66083411ab2 0x1c4c5d2878f0d9e) (w 0x35c01f81050d8a 0xd0419e86209983 0x7ec3bd8783035a 0x2e943c784c31982)) (q (w 0x2aac1cd4cc1807e 0x19ac4aa8da10d1e 0x35f40fa82ef05e2 0x1b1c2578c790776) (w 0x41436287130d9e 0x8c40c68da89ad7 0x34e41cd839d04b6 0x7d417782f11b42)))))) (q (q (q (q (q (w 0x1cea69cc0d70d8e 0xbcc39dc33d0662 0x112c61f8d391a4e 0x35ac58f842f0892) (w 0x2e943cd80d7020a 0x2aac6d64d27807e 0xbcc33182e11b56 0x349c0fd89410e76)) (q (w 0x1b3c2578cc1098a 0xfc08286c50e26 0x1b46cc473b81ae 0x96c1908443083e) (w 0x147c3b783250aa6 0xa640d54cc18ef2 0xa440d54d27852e 0x34e669382390526))) (q (q (w 0x313e69c8385189d 0x764627852102d1 0xb8417788ed00da 0x31e46c78cc10cd6) (w 0x12bc26983e507d2 0x1bec373873f174a 0x1b1438986c70e06 0x33062618103020a)) (q (w 0x29460b81950541 0x1b1436b823d18b2 0xa440ec81aa9ad7 0x35ac149c2bd0526) (w 0x1b7c04a87030e3e 0x2fc1624d6b8d8e 0x65460b8235091e 0x35ac12d8167064e)))) (q (q (q (w 0x148433585e90bce 0x1b7c2a980950a3e 0x1b1436b86c70e56 0x59e01f8d51187e) (w 0x29415081950185 0xa4c052c23d18b2 0x1c7c0b4866b0bce 0x1c0c37d876f144a)) (q (w 0x8f260bc03f0d8e 0x17a40ce818d14ee 0x29de01f866b064e 0x3060ec81930181) (w 0x3040d580c70155 0x197c19285ef0466 0x1b1c38186e714ee 0x31e12d803f187e))) (q (q (w 0x19ac62c85e90479 0x6540d083210186 0xfc61f863d018e 0x96c6a240c784b6) (w 0x6540c683268327 0x6840ce8326831b 0x197c162818d017e 0x31c11882350326)) (q (w 0x110c05fcc1704b6 0xbc40b38431089e 0x1e6c3b581f505de 0x354461f86c70e56) (w 0x31e06b803f0ef2 0x59e5128d9d0471 0x2dc0c6c61d04ed 0x6ac058818c816f))))) (q (q (q (q (w 0x2c611f8c59016e 0x2de15e81d9189d 0x59c12b83850162 0x1b9c39f82e105da) (w 0x2c661f86c70e06 0x2cc15e83170355 0x17a462c82390176 0x2c4179866b1ab6)) (q (w 0x1b1c2a9851f0a42 0x9da058cd51187e 0xbb40b48167016e 0x1bec373873f05c2) (w 0x8e205bc6c70e06 0x1dbc135866b0bd2 0x2cc0d5418d86a6 0x316411c80bb8176))) (q (q (w 0xc6c3358d5b0bd2 0x6340c9c31d062e 0x113c22680b705e6 0x30fc06380b10862) (w 0x1ce43c787791aa2 0x2c601f80d70d8e 0x8cc060c0c11a4d 0x2963638703014a)) (q (w 0xaf414881d91521 0x1a240b4871f014a 0x7d417780950cd6 0x1b1c38186fb0dbe) (w 0x12fc3ec40a581ae 0x36540d788211182 0x8e410d82251a4e 0x1bec1f18169057a)))) (q (q (q (w 0x23b462c88310d8e 0x134c01f86c50e26 0x29466d8883095e 0x118c23683ef0ec6) (w 0x2c42a485371b1e 0x1b1c5d2852f1982 0xfc06b81050d9e 0x220c25784d30e76)) (q (w 0x30411e40a58206 0x149c347871f0526 0x7d417780950cd6 0x31e41dd8d7d12aa) (w 0x40c2578413081e 0x1c4c36387030dbe 0x35c01f81050d8a 0xbc435280be8163))) (q (q (w 0x1cac3cd81f505de 0x35c01f8c3f0d8e 0x59c1a5818c817f 0xbcc0c986c70e72) (w 0x112c61f80bf016e 0x10bc21884410892 0x29426280b1163e 0x35c01f8105174a)) (q (w 0x220c25784d30e76 0xc5c6cc40a58206 0x366c036852104b6 0x363c47681ad0aa6) (w 0xfa41df89411a1e 0x1c0c37384af07ca 0x3542058c1fb0e72 0x15bc3c18c3f0d36))))))) (q (q (q (q (q (q (w 0x41408184c30ef6 0x33a205bcba50ef2 0x173447680bf80aa 0x1314074812503f6) (w 0x1c4c39d80b1016e 0x1b1c5d287790d8a 0x5f40528103020a 0x220c06b84d3007e)) (q (w 0x3062578d570dd6 0x59c13680bf047d 0x4940fd85cd17d6 0x2c405b84c501d2) (w 0x1de436287130e76 0x40c08286c7174a 0x134c01f817d014a 0x355c375888301ae))) (q (q (w 0x316205bc0c1095e 0xc6c493823b0176 0xb8417986e1062e 0x2940fd80b1016e) (w 0x1b143bc87130e76 0x40c0828ba50d8e 0x1bac06b817d1aae 0x220c25784d3007e)) (q (w 0xb042218b9c814b 0x643bf841f11da 0x131437e8d2b0022 0x12bc1f283e9101a) (w 0x2aac199839c8163 0x1b3c3638da31b42 0xd0c1d040b7836a 0x34ac0da80b70576)))) (q (q (q (w 0x12bc269803f01ae 0x7a448340b79106 0x1f2440787af0a12 0x13141608175102a) (w 0x2c405b801b0efe 0x35c09280e91aae 0x12bc269803f0dd6 0x1312058c0a51106)) (q (w 0x12bc1f2880d0dfa 0x34ac2a68d86816f 0x30c0ce81808177 0x17a411e8c590366) (w 0x1a9461f876f0cd6 0x10bc21884410e3a 0x964137827304e2 0x1c343688207163e))) (q (q (w 0x6aa05fc03f0d9e 0x316414e829f0366 0x30fc512823d13e2 0x1b1c38f843302ca) (w 0x17341f18d848183 0x20ba05fc4af017e 0x30fc19d80c78cea 0x364421784410896)) (q (w 0xfc11f8055163e 0x17346744175824a 0x2fc11f805502ea 0x17346c240bf824a) (w 0x1c341f18c2302eb 0x356c335418d8d9e 0xaf400f8c590ede 0x1b1c368871d1b3a))))) (q (q (q (q (w 0x1cac16241938d9e 0x2cc6ad419d8d8e 0xc6418e81ab0cd6 0x6740d98181062e) (w 0x64c12c825b02c6 0x5d458f84310896 0x2ec26280bf031a 0x35c0748d2b016e)) (q (w 0x12bc269803f07c6 0x1c6411240b39106 0x2de1f283e9086a 0x207c05dcb8d0f95) (w 0x40400d84c50a5e 0x1bac0be8d570166 0x29605880a5095e 0x131c2648447163d))) (q (q (w 0x2ce22486a48163 0x12bc6ac8687156d 0x2f4c26240bf8a9a 0x33b434882f482c7) (w 0x12bc5ba895505c6 0x2fc45d284c902eb 0xf9425785310a7a 0x134c01f8163031b)) (q (w 0x58a0c9c4af1106 0x12bc26981930a7e 0xe4c2e5876c82c7 0x16e43a2874b0662) (w 0x118c23683cb05ea 0x297400182e310fe 0x220c25784d30722 0x58c261853d0a62)))) (q (q (q (w 0x2c7c2688cb48327 0x19ac4bb8762833b 0x7d439e8353063a 0xbd417b874f0e9a) (w 0x68600182e30796 0x8ec170828f063d 0x6740fc8b9105ee 0x64c0d08b1f09a2)) (q (w 0x134c01f89290986 0x14c40b18883095e 0x70c69b41938a7a 0x35c082819d8d8e) (w 0x68625784d3007e 0x12bc0c984c91106 0x8e469c82248437 0x8c617082ef02d2))) (q (q (w 0x1dbc19283210355 0x1db2118c2310cd6 0x8fc11282ef04b6 0x6540e08c59047a) (w 0x1b1c37d80070462 0x1d8c06b86c50e26 0x1b3c43f846d08de 0x8c6269803f01ae)) (q (w 0xb8417782bd1b3d 0x95e36287130d8e 0x96c0d581c10589 0x1dbc192832104b2) (w 0x1b1c39582570cd6 0x8c406b86cf0ec6 0x86c5f8887f08de 0x64c2648105174a)))))) (q (q (q (q (w 0x134c01f89290a62 0x64e0b18883095e 0x41458f84410b61 0x64c26384c501ae) (w 0x220c25784d3007e 0x355c0be80a502c6 0x118c2208c188327 0x13142d88105174a)) (q (w 0x58c0c9853f098e 0x12bc44184d3007e 0x134a0b1c0a502fa 0x4400c823f14b6) (w 0x14c46ab84af1a56 0xe5405285410a7e 0x7743fa419382c6 0x1f2c18083b70cf2))) (q (q (w 0xacc40d881f1516 0x34ac0088019047e 0x64c0b183951aae 0x64e05285410a7e) (w 0x2c7c0db84410b65 0xfc00d80d7101a 0x1314269801b1a56 0x2946ab84af1106)) (q (w 0x58e0c98163072a 0x1314269801b1a51 0x22d20c9c4af1106 0xf1c17186d10f1e) (w 0xbdc29e853f0357 0x86e0fd84c70992 0x12bc269803f0339 0x35ec3bd419d9106)))) (q (q (w 0x2e943c7853d0986 0x134c441803f0436 0x34f44764231895e 0x191435c4257847e) (w 0x1f8c5f3843d070e 0x99c40f8831105e 0x2ed421a8c570a32 0x31640e085b308c6)) (q (w 0x1e3c3ab81fb04ae 0x5f401f86c50e26 0x3cc0ce8ba51252 0x220c01f821b020a) (w 0x13141e2894109a6 0x12bc6ab80a50462 0x19d82c6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,8412530502476195242009),(15,68725651152941),(17,828759099802173573),(18,71637267500358471861739718),(19,68916889154720540321357977),(21,108312969494662),(27,17114579151),(35,1121523315305422983),(38,1035941177416278159),(60,65288783381669163635449991),(82,415984427043286279477340577833),(83,563007134804353069),(88,247613700556333164107648778244),(89,563000536124137532),(91,222855504012178968678792224774),(92,53332622934041),(93,8117436639940333240344),(95,37782400260718419656286229),(96,637593730760216321967486048235667473291444879228936437764),(99,1876092),(117,50779349004302458756079641),(133,220702222412103702),(142,68009936535594184767242373),(145,954848893111279751),(148,1013429776953213129),(158,14362542231),(159,139101174472878),(177,415984427043304293875850059817),(179,141574579910033237399801658761354114285572),(181,999920078253432979),(183,66498963579883003948712076),(186,11510708176311071727596867257751602416709156372486),(190,415986241059241028724246356009),(198,171522917990568800625094639678160122585094),(201,232760535889618931535023636501),(206,3407751859117066795027376753778729),(208,240188780588241027647509028885),(212,4362461201),(213,168797336005464524531815244322292694679558),(214,468429892825489444),(226,130618134431408136),(230,563003284634443793),(267,1026918033095172228),(269,2109620691987296812377641121382406),(289,17114800359),(302,220455974060076),(305,1135011022027219100),(316,887303695062114436),(319,15973613741),(321,1013428127551529110),(326,314465183056003779485535461394),(342,127006881939590),(357,477901076598062975933941399685),(363,7674624745369370738828),(371,170157800757758147670517743929882518585372),(399,1159761266432580034302558510024558872509874182),(401,1000283964893958988116212998162),(405,9298023808193998979227),(427,106115557138606),(428,106115557081245),(430,103915996954781),(431,139100905914525),(438,68725651431484),(439,139103053660317),(440,68009493773195773224362132),(451,140200686117036),(458,3407744426338527382975780057587732),(478,4612154448320548937801),(489,8449581680390435315910),(495,544758907139040309621623595156),(512,130855843733649),(514,8302007728900203028615),(538,224306412503116),(554,9335065929974206136480),(569,38387453479846891496267846),(570,161084493905996),(604,69827377766462),(607,140203236311206),(616,30225949715258441121996806),(621,990910679572062229),(647,41210611658986026705938331489403060372),(649,139101643382853),(650,614086269754247217548077826200),(657,14757823148216879308818),(666,572010485097168925),(680,29017651170518961356374044),(682,37782769240639187515318308),(695,3837386693623106936873),(699,1148536666665377993),(744,3837283095438648746009),(745,106113677860892),(762,69827377684545),(767,127006881996969),(857,109959484973125),(864,213856219611140),(865,47830903496724),(866,216055242866692),(867,218254266122244),(868,50583239548948),(869,213858904293420),(870,200664764760108),(871,222652312633348),(872,224851335888900),(873,486445941139333188),(876,3252489),(877,29319882602901317951209476),(878,436896997912928321),(880,727939271502289651131931222022),(881,3350797),(882,37480722140567033904218156),(884,689132662241525788),(886,3350799),(888,3252501),(890,3318037),(891,3350805),(892,3252503),(894,28110661603829374198628358),(895,3318043),(896,3350811),(898,3350817),(900,3252517),(901,3285285),(903,3350821),(904,1643869942170574854),(906,3252519),(908,3350823),(909,216057927548972),(910,1819486138784964626),(911,217707194990636),(912,213861052039244),(913,222105241501740),(914,224854020571180),(918,1482836),(919,3350833),(920,216060075294796),(921,220458121805900),(923,76472860107361944447033504),(926,3350845),(929,3984965149811403989012),(931,3219781),(932,3252549),(934,3318085),(937,3252551),(938,3318087),(940,222657145061452),(941,999917878961578119),(942,217709342736460),(943,218259904036963),(944,1115167943809529880737083957033292312701272068),(945,222108194734179),(948,3318097),(952,3763586205431351590988),(955,3318109),(957,3984965149812410720297),(958,10219933115482406223945),(959,468400752277233669),(960,3252585),(961,3837377668281373466665),(963,1148541615004664012),(965,959377234770149510),(968,572025876515348512),(971,18135842856281024290144260),(974,18135842856281025699545094),(975,140202833862860),(976,69823350931488),(977,292763116058705949),(978,959350843269857414),(979,571992890360987677),(1008,2140056527769685770244),(1032,121510330744989),(1086,463922444504809545),(1087,463924093772251215),(1088,69827377741886),(1089,51682885672982),(1090,68726255427661),(1091,69825297276990),(1092,53332152991769),(1093,382838957635182617),(1094,1148536666665377990),(1095,51682885394454),(1096,959353042293014660),(1097,50583374045204),(1098,99516071190662),(1099,69827377725500),(1100,7969862734086948462728),(1101,270245118056046617),(1102,126456656355462),(1103,833265447134036008),(1104,495453140528439366),(1105,201766424133708),(1106,1013431976714764489),(1107,3837377677628765970468),(1108,106115288473640),(1109,101715093749800),(1110,101709120864280),(1111,1040450275608436886),(1112,69826371108947),(1113,968384434159108228),(1115,119307279958088),(1116,106115355779241),(1117,6825997952931338715164),(1118,8117540287063462060180),(1119,869298094323605664),(1120,1013430875927609497),(1121,8006589573650897764380),(1122,84122639433780),(1123,139103590645948),(1124,833250047998459944),(1125,9371635122109512581172),(1126,3320765255823988736044),(1127,468429891147554852),(1128,105007722922016),(1129,101715093651496),(1130,972890232944377992),(1131,66498041350778904472952985),(1132,139102986543292),(1133,139101979771037),(1134,7969952819276588228755),(1135,6641553030194527731764),(1136,869295894495002760),(1137,725165861937872960),(1138,626429095676337553399695712297),(1139,47834460618772),(1140,69825498669118),(1141,9335065933273479381197),(1142,88859885123832280323784710),(1143,46733808001044),(1144,139650796069031),(1145,8302007725051375820960),(1146,69824827367449),(1147,968358042658717828),(1148,118207768879236),(1149,463926292795432998),(1150,869295894495019144),(1151,9334921797191997825177),(1152,563017030140600349),(1153,7969952819276588228756),(1154,959350843269759108),(1155,65289410570967669760229521),(1156,972891882211803145),(1157,65288783381671362859958405),(1158,972890232944361608),(1159,972894631259349128),(1160,45633759518740),(1161,53332622934081),(1162,4095636601008770613294),(1163,69823350833184),(1164,900803498021822473),(1165,3320765255821304053764),(1166,2140029502323630850052),(1167,30226466255621554296102916),(1168,554002134774620196),(1169,572010484829143110),(1170,109413085282471),(1171,3837377660034230853670),(1172,436895898602479645),(1173,2039860),(1174,8412616123095850721344),(1175,454914145604149268),(1176,1026930672377962516),(1177,136905171460193),(1178,2039892),(1179,1135037963283595468),(1180,562985691106377760),(1181,130855776870576),(1182,436896997510029337),(1183,83015275585544),(1184,454914145604223049),(1185,69827377856604),(1186,4612100396326712680473),(1187,572025878327337013),(1188,864760955832860725),(1189,8412616103304641421340),(1190,414377898519330836),(1191,1135037963283333292),(1192,2072676),(1193,572025878662610973),(1194,1825632291587963895034968969199622),(1195,572010484829167686),(1196,8412616116498780954676),(1197,201764276387884),(1198,88520819679252),(1199,125357748035653),(1200,563017029805252677),(1201,98961750958101),(1202,1040433780048076967),(1203,563009333223923732),(1204,554002134774620228),(1205,3837251568591855493145),(1206,563000536661000252),(1207,105565935485101),(1208,382843355278901268),(1209,382835108740366361),(1210,3726656680789190877209),(1212,436900846605959197),(1213,85768417288277),(1214,328785314934104086),(1215,238708374114467845),(1216,3726571094801937383449),(1217,68725651243059),(1218,563000534983155732),(1219,118761685434463),(1220,2039932),(1221,382841706011574301),(1222,81919790981202),(1223,53332622934045),(1224,4095636594410358423596),(1225,4095636596059961507884),(1226,53332488675393),(1227,109411541114962),(1228,292766963879641105),(1229,7084252354570109820981),(1230,140203572125872),(1231,562997787881611284),(1232,562997787881807901),(1233,15973589168),(1234,572013783363952662),(1235,4058752127208035762198),(1236,7121298997548305088657),(1237,85767611424789),(1238,562997787881611289),(1239,9408708775686396182673),(1240,1148524020201070752),(1241,562996688168853533),(1242,66497856833787026402869393),(1243,1013428677844263110),(1244,1013430327178879174),(1245,77076142303933757819977876),(1246,4464575992129231691817),(1247,1013427027637182621),(1248,8301904129064263073949),(1249,38387490413869084560539692),(1250,1013428676904648840),(1251,136904298799288),(1252,1013431976446263389),(1253,8302025743848334500000),(1254,9335065929974206242976),(1255,1013431976446255264),(1256,1013428677844263072),(1257,8302021240249377882269),(1258,136904298659993),(1259,463922444504735766),(1260,572025877857533981),(1261,846777897163235461),(1262,1035937873579024425),(1263,69827377684542),(1264,463918595878494230),(1265,125908041703600),(1266,17114652894),(1267,130856984846512),(1268,8302021240249378193558),(1269,8707800057628622971040),(1270,3837283095438514528273),(1271,563017029335351325),(1272,495453140528439334),(1273,1148541614534877334),(1274,14362534021),(1275,8301827554674377588872),(1276,544992186539229222),(1277,572013783363952665),(1278,1013428676904665224),(1279,69827377872958),(1280,138548934615101),(1281,292763115857453076),(1282,69827377766429),(1283,140202632282298),(1284,14647106647829904506884),(1285,14647138180724011745284),(1286,222657480679500),(1287,17046183999),(1288,9371972920119112179817),(1289,125357748330601),(1290,1013431976714764495),(1291,1148541614803321039),(1292,9408708773486836179104),(1293,4612172464368527310884),(1294,3136320334185749331972),(1295,455616642962511951453179519044),(1296,29319956358351318570876972),(1297,382843355748802580),(1298,31131979875570177766735876),(1299,7121289990348714803263),(1300,53332488708128),(1301,53332421550148),(1302,572010485097603104),(1303,727940178934465571109608914950),(1304,53332421550112),(1305,46731391868947),(1306,37479061866046405432672284),(1307,68725181653069),(1308,3837377677628564643848),(1309,3726625152843020312601),(1310,8523595835),(1311,1787975784061992985),(1312,563003285440167968),(1313,2535548816574977482903601574953004),(1314,468430992672219143),(1315,68725651243067),(1316,68725651234845),(1317,69827176046639),(1318,69825296998447),(1319,114361021358189),(1320,3320765255821773955076),(1321,4021840617514677665836),(1322,3542180230654153293840),(1323,1144030860094988372),(1324,4575283472122610548780),(1327,12953460752),(1328,2361444477154332344336),(1329,3984965149810598518789),(1330,3320778767723590647824),(1331,1040453574210543817),(1332,1639378441399271473),(1333,981902929958609095),(1334,25390246441303524251942918),(1335,999917329072070806),(1336,1783486482179801134),(1337,69826371149918),(1338,1482876),(1340,37782953708079925550268453),(1341,563007134804648013),(1342,68725651284027),(1343,468430992873758767),(1344,436899746759057433),(1345,486445941273698340),(1346,30528771529027799841030148),(1347,2515256504055548257719871319736324),(1348,3837386691975785865248),(1350,140203236393136),(1351,486445941273698372),(1353,69825297129531),(1354,328785314934104084),(1355,3837377684775725842509),(1356,140203236507838),(1357,130857387614409),(1358,140203236450505),(1359,468430992873545735),(1360,68723839295520),(1361,905332389907144840),(1362,4612172464368527114300),(1363,69826370846779),(1364,25691813696313195137073177),(1365,1819489987478298665),(1366,13960085613),(1367,563003286044188704),(1368,17114652870),(1369,122602056810528),(1370,314465183056012789434441646124),(1372,50583642480708),(1373,140202632290476),(1374,140203706032305),(1375,3837377671030823256069),(1376,140203236368577),(1377,1040453574143418569),(1378,113261375807631),(1379,8523368657784785150088),(1380,119860794867913),(1381,14631444681),(1382,4612235515313066311749),(1383,53332488609824),(1384,563003286043754525),(1385,702630267856863264),(1386,427876601364160520),(1387,122060219670551),(1388,138544975421525),(1389,68916741666347340694356100),(1390,68916741666351189388239046),(1391,65289669010057028514799751),(1392,69827377872990),(1393,1148556458747240655),(1394,66498484090639526938181777),(1395,17114316975),(1396,105011884302433),(1397,4021863141561068068946),(1398,31435871794158843363450912),(1399,53331616145440),(1400,32946918275626545650696196),(1401,2211030262614319319231187575676989),(1402,468430992672694351),(1403,1765480330611507246),(1404,126451958227045),(1405,1148538315999994054),(1406,722988418740655753939327975428),(1407,454914145603756037),(1408,5172564151737207253092909745405990),(1409,563017030878896181),(1410,122608969900183),(1411,136903493492920),(1412,436900846606229533),(1413,8302034751047723458720),(1414,1035950524204638342),(1415,122601385640006),(1416,140203236270257),(1417,123709689569486),(1418,139102986404013),(1419,65288783381671362860032133),(1420,9408708775686396280992),(1421,53332488675353),(1422,7969822190145161560199),(1424,53332153073729),(1425,4575283472122610548773),(1426,1842020078028251140),(1427,232759931426677612220204130308),(1428,3837377684775725768740),(1429,869299194305118383),(1430,129757473218736),(1431,563003285842878496),(1432,563000535318634528),(1433,1013431976446206112),(1434,1148541614467653792),(1435,52232909922324),(1436,85222352937094),(1437,238708374383042582),(1438,1013431976714756297),(1439,8117540287063193264261),(1440,1013431976714305681),(1441,140203236384969),(1442,8449455562006065258644),(1443,8302034753247350358097),(1444,1139540462862344349),(1445,9334921797191528063129),(1446,8449478080004202143892),(1447,626466576952123676612821041328),(1448,118761685901462),(1449,292768063391268881),(1450,1076417492459208774),(1451,140202632241307),(1452,136903694753945),(1453,136904298733721),(1454,8302034753246813757597),(1455,47833118089224),(1456,122060287959175),(1457,53330676531248),(1458,1121523315238314152),(1459,1035946675980845223),(1460,1013430876934611104),(1461,7121235938906178003079),(1462,8302034753247350628505),(1463,69823350931481),(1464,1139516820744904864),(1465,9408852908468806017232),(1466,30226798351064124178899015),(1467,1139534415481462938),(1468,1148541614803345562),(1469,8302034751047790502041),(1470,62871706577752443885592712),(1471,7563957791726800871560),(1472,140201625723056),(1473,129757741613093),(1474,140201692881072),(1475,53332488675360),(1476,53332488675357),(1477,69521425955105635424600198),(1479,563003285440184388),(1481,1648386740299874343),(1482,69823350874141),(1483,68009493773195773224362134),(1484,17114603727),(1485,17281911279381360920289159400036368392),(1487,47834460635158),(1488,1837528577726980174),(1489,88859885128367218314510342),(1490,1842018980395655174),(1491,563003285440069692),(1492,29139004497942),(1493,572025878662783005),(1494,563017029805056045),(1495,53332622835729),(1496,53332622778385),(1497,563000534513369133),(1498,12027736547755672788998),(1499,35738289143837),(1500,68723839320093),(1501,127008023060646),(1502,572017632124526614),(1503,184665178586120209),(1504,17114652862),(1505,4021858626415561875526),(1506,27204004159657838140555282),(1507,8301904132363334844569),(1508,572025879535558743),(1509,563003285574426644),(1510,110016861820443817507520556),(1511,455616642962588512646844817481),(1512,436899746289025041),(1514,1148557006153957565),(1515,65289410611503914898604180),(1516,1013430876934627488),(1517,53332622835737),(1518,114905475432480),(1519,1040449724912705683),(1520,139103322087600),(1521,1040449724912705686),(1522,1013431976445812881),(1523,139101979811997),(1524,544992186538844167),(1526,15101280465),(1527,1035953266741813289),(1528,1837521980522930254),(1529,626434233611070915574023757865),(1530,68726724984891),(1531,454892702778163205),(1532,3837386660635610390535),(1533,454914145738465353),(1534,139101979844796),(1535,8302025743848065728657),(1536,2048763556029139360751868812107782),(1537,463918595274121235),(1538,4058752127208774099017),(1539,4058752127208975425609),(1540,139103322218702),(1541,1013431976714739913),(1542,1148541614467260561),(1543,1324083581899038729),(1544,423386199231766547),(1545,9371702663459204046949),(1546,255042852133805447216663412740),(1549,20771215885574268217015515326938398724),(1550,563017029335531597),(1551,15717068780756244143063044),(1552,41210611658986026595257867047414210710),(1554,65289927187903518518485139),(1555,8302025743848535761041),(1556,139652338819167),(1557,85770296369245),(1558,1144031959606591520),(1559,85771571437601),(1560,1013431975707672733),(1561,9408852908468201922720),(1562,1159772156797833466235783947336243416435589126),(1563,8523409192380991725769),(1564,69826371084375),(1565,69826371051545),(1566,50033618206745),(1567,30830486416546749686530052),(1568,4464566973385440542788),(1569,53332622811168),(1570,240187571441019956135555612716),(1571,126459139006569),(1572,1144037465621504206),(1573,3837386691974174941191),(1574,1825617434191872281639170223775790),(1576,51682885648391),(1577,53330676531260),(1578,69825498456124),(1581,21762140573662811898560516),(1582,247606143699950350403966746630),(1583,2140029502325107515398),(1584,572017631654699070),(1585,572010485164728352),(1586,27203819656181702929203204),(1587,7121298999746992775313),(1588,1139536614907257008),(1589,454892702778335252),(1590,954848886466486293),(1591,8302025743298779947161),(1592,8744747577974843482260),(1593,8781690619463803961513),(1594,67103352950413652806238343),(1595,572004986935435337),(1597,47833118089236),(1598,1787942797505085444),(1599,15717068780757343856017412),(1600,1783478785128718412),(1601,1648378493358686257),(1602,562996686692458525),(1603,222854899623056136557652131844),(1604,563003286044188737),(1605,990909029500002437),(1606,69824827506713),(1607,963883583378350217),(1608,30830929165428868883472390),(1609,13745237663752),(1610,314474553411819013518439956524),(1611,13745371881480),(1612,382835107062530056),(1613,454896551270359060),(1614,55616491367525793297137797),(1615,65289927318509556509859976),(1616,69823350833177),(1617,8302034749398522790045),(1618,9187491977934352736390),(1619,118478567704390695104086022),(1620,468429893160902701),(1621,31131795439656287464644612),(1622,4612122914324849532953),(1623,436884902143983641),(1624,8486502191785355886792),(1625,31435871794169839217975337),(1627,454899300049461268),(1628,68726725238869),(1629,51682885672985),(1630,122601385664537),(1631,3837251556495415607321),(1633,2398315446753254703125),(1634,69827377856572),(1635,572025878662881333),(1636,257522661627091286292695138308),(1637,572010485164728400),(1638,50583374045252),(1639,382843355748802585),(1640,463922444504735795),(1641,454896551270432809),(1642,454910297112125460),(1643,455616642962588512647180361801),(1644,222852783928994738480156295172),(1645,68723436593188),(1646,572024229798355023),(1647,3726625148993857298457),(1648,572025876515299353),(1649,68725584339012),(1650,563005484866117705),(1651,572013783632502857),(1653,382838957232390169),(1655,3837377684775725506565),(1656,4464575992130506661895),(1657,15053115173532513001548),(1658,103912372183065),(1659,3689740674640413638676),(1660,68726725271643),(1661,68726724976693),(1662,139104060407869),(1663,108307734503444),(1664,436895898468458528),(1665,1819524072808636460),(1666,563017029469773901),(1667,15053115172981817532478),(1668,1139540463197888669),(1669,66498188942734347585355909),(1670,8302007721203017785497),(1671,31435797935129352399659049),(1672,554003234286264358),(1673,33551012273072582468943916),(1674,3837283095438648746001),(1675,468430992672546863),(1676,53332622876701),(1677,436884902143926289),(1678,436895897461628957),(1679,14647097629632178044934),(1680,69825297096763),(1681,1015908),(1682,807168341448865030987638505513),(1685,232759024658408804971605827588),(1686,637594478683634642262503897253005851622718884990014365700),(1687,3837377657284981858309),(1688,292768063861006357),(1689,1013431426824650909),(1690,123616465476733266517180420),(1693,14905261974123822055442),(1694,67793183675686473214771921759121055785),(1695,8275532634131037903363990971015174),(1696,123709890871453),(1697,563017030409134125),(1699,441403896880578610),(1700,572025878461669447),(1701,572025877991931983),(1702,37480242601799905253621788),(1703,48855051566222284086320996748709904388),(1704,12839492374438441771036),(1705,12455069549649790188042332240073448880410427297340474030981124),(1706,807167736690847856388574085126),(1707,6198651001501764984857),(1708,68725584339004),(1710,105011884302446),(1711,3837242545447534395399),(1712,549493036112388155),(1713,15033163863),(1714,21103259213192929372145870189560504326),(1715,722988418703555085364703068164),(1716,67131490230869530513710367312277798918),(1718,1013430875927584921),(1719,1148537765438759088),(1720,27204041026120535813177348),(1722,292763115253374996),(1723,3726535066004918345748),(1724,4021858607171692167176),(1727,6198790622437203173461),(1728,1013428676904665284),(1729,1013420430366113945),(1731,1015860),(1732,139100905013276),(1733,1148541615004565708),(1734,4501505510174121058354),(1735,1783494178157273166),(1737,2089311044680134223620899460161575),(1739,68726725025851),(1742,141569428867573553478963633728785825710084),(1744,217707664891948),(1746,59849060059344948137820184),(1747,1013418780964102216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59c21a83391ab1 0x16c430d8463176a 0x14fc4428a1b1282 0x2e940798757033a) (w 0x134c01f821b020a 0x355c25781fb1106 0x29a20cec163014a 0x1724147803f0e22)) (q (w 0x34bc6778a630476 0x150469580110032 0x58c0528d570a7a 0x134c441819d072a) (w 0x32a40c0421b895e 0x19ac34780c10126 0x172469e832302ca 0x118c5da84350922))) (q (q (w 0x1d5c36781b70b66 0x24e01f86d10ed6 0x24a060c30105f9 0xf14052894102fa) (w 0x86c26283c71a56 0x355c25784d302c6 0x6741ca888301ae 0xf1c05f8c648127)) (q (w 0x221426281930b62 0x134c01f80930a7e 0x355c257888301ae 0x6741ca8163014a) (w 0x7e46ba85528127 0x10d439986d10eea 0x2962c781310266 0x1f0442684851a29)))) (q (q (q (w 0x2fe5a088c10b86 0x58e42683eb02e9 0x254443687db1b06 0x2cdc05284d707c6) (w 0x13241dc84c7088e 0x2552052c57f095e 0x2e920b2c3bb07d6 0x59421a84d70266)) (q (w 0x5d607984af0776 0x5d20bec5091665 0x27b20bac58f0b12 0x2d042e187c1090a) (w 0x21340ba84c50a5e 0x15cc25781df02fa 0x21b20c0c1030fea 0x6063ed81810afe))) (q (q (w 0x24c052819d92a2 0x1ddc6a840a59aae 0x296419f878d0af6 0x280c17d81ad0c42) (w 0x12bc2638743166e 0x15ac6b6421b83f6 0x135c01a8d5e8463 0x10d45d282578266)) (q (w 0x99e257858f0b12 0x12bc47281fb078a 0x24c10d81818302 0x24a052c0a51aae) (w 0x2fa052c0a50b22 0x21b40f5817d02c6 0x15fc4a888410fb6 0x132459b852f088e))))) (q (q (q (q (w 0x6742b984af098e 0x6b40d540bf8b22 0x7ec26384c905ee 0x2fc0fd82570302) (w 0x12bc6ab8093014a 0x2fe09984d6814b 0x58e0fa834905f5 0xf1c5d082e30da1)) (q (w 0x131c264874305ee 0x606257858f03f6 0x10d20cec58719e5 0xb8c36881ab8b1e) (w 0x8d411982a08437 0x135c2c78d7084e3 0x26cc10d82f50ec2 0x2cdc26385490a7e))) (q (q (w 0x124a10dc4af0992 0x87420e823d056e 0x23341f5805f0ece 0x2f3213bc91f0e62) (w 0x10741e5874d0f1a 0x11ac23284d70062 0x198c17082eb04ee 0x1d8a149c25703ea)) (q (w 0x10742f983cb0e9a 0x11942388031007a 0x1d8413b866b09ae 0xa4c17a83390d32) (w 0x26cc10d825703ea 0x2cdc26385490a7e 0x30d210dc4af0992 0xb841a5828f063e)))) (q (q (q (w 0xbec11d823f0cce 0x40fc801505ee 0x132459b85490436 0x99a10dc4af098e) (w 0x198c26186a30892 0x99a13bc2ef05da 0x9dc26282938a92 0x9de10d84af05de)) (q (w 0x1a94150c4490c3d 0xbae31f85f8857b 0x30a177c2f10d49 0x1cc26b8299032e) (w 0x367447683f50472 0xce41a5872302ce 0x1b5436782ef05e6 0x112c36287130d82))) (q (q (w 0xf2c21784410892 0x2e943a7875702ea 0x12bc13b80f3020a 0x247a0b3c21b0986) (w 0x1a92177c10502ea 0xf2c3a6878d0c3e 0x119426b8031083a 0x130c08282ef08d6)) (q (w 0x12bc12b82f103ea 0x95c1788d590166 0x86c25784c302ce 0x59e6ab8093014a) (w 0x290a0d5cba50355 0xe82177c549056a 0xbbc18cc39b0336 0x69218dc58f05df)))))) (q (q (q (q (q (w 0x5a415b829103b2 0x1d7c3358689119a 0x1041f8803b047a 0x1c0409984d7006a) (w 0x12bc6c784350e0a 0x163c2a4851b0a7e 0x7d417881ab0636 0x131428d85490526)) (q (w 0x86c079827702ce 0x2944d980931aae 0x99c0c0403b895e 0xec0fd8a7b04ae) (w 0xee0528093095e 0x353a052c58f1b1d 0x59e26b89e10826 0x6061e586d101be))) (q (q (w 0x361a10dc5150fa9 0xfac05f42678076 0x9de000891f017f 0x359c1e5874d0e19) (w 0x135c018803d083a 0xa4e000846b08ca 0x17c6b3803d09ad 0x1d6448f870d07d6)) (q (w 0x246c149c0010526 0x59a15bc5890b1e 0x247c06b870d0e2e 0x6c15b8a0d0526) (w 0x20820b3c5890b1e 0x3c437e431b82fa 0xc7e32586b6863b 0xc040f589bb0761)))) (q (q (q (w 0x5fc0bc839c8643 0xc8e33c881c82ff 0xc96117857f0125 0x135c01e80311acd) (w 0x5cc0bb81a48667 0xcee18087ca82e7 0x1c84385846b0665 0x408386ef0de6)) (q (w 0xaa41ab4333800a 0xc040f58321076a 0x209c0f5831a8553 0x59c1dd881f0f96) (w 0x24c2b980eb0076 0x15342628325045e 0x7ac3f6431b895e 0xaa435e434383ba))) (q (q (w 0x1f2c1a182a99376 0x207c19d8831104e 0x3ac18d85911016 0x8bc04985730076) (w 0x8bc133832501d2 0xcee08b87e28637 0x131c4cf852f0175 0x8bc01d80eb095e)) (q (w 0x99c18d8bcb103e 0x11240b340bb845e 0x15341a384c50d4a 0x8bc01d8093095e) (w 0x4cc63f431b8176 0x1f2c6d3882686a7 0xd4c26b83e30772 0xec04981670776))))) (q (q (q (q (w 0x6c18d832501d6 0x59e257822f098a 0xbbe17782bb0631 0x19ac11c85e90ec5) (w 0xd1434c8aab040e 0x1d6438482ef066a 0x36c26b846b1b1e 0xec2578c1f18fe)) (q (w 0x24c28d80bb01d6 0xb9a103c549045e 0xb9e15a82bb0b1e 0x152419982070efe) (w 0x24c25781670a36 0x2ec11780eb0076 0x135a0b3c31b064a 0x4c43a481810ec2))) (q (q (w 0x1d7421a870d0e2e 0xa4c2c78a0d056e 0x6042c782ee8303 0x24c59b84c90076) (w 0x131c2a4899f1796 0x8bc05d84af02ce 0x54173823e8303 0x13244cf8bcb003a)) (q (w 0x2ec0b384c70a92 0x604257822f0126 0x135a05dc22f04ce 0x34920b3c23d0062) (w 0x4cc0b984d70522 0x1d4c36380a919e2 0x19aa054c75d119a 0x175c2e782570fc2)))) (q (q (q (w 0x1a920b9c52519f2 0x95c0fb85d70152 0x163c524875d0d8e 0x8bc049803b02e6) (w 0x250453d810101e2 0x292425784c50176 0x256446f817c8153 0x32a41a841738f92)) (q (w 0x81e53f82388303 0x81a149cd93119a 0xa4c64842079b26 0x95c63f84d708d6) (w 0x1a9434485d70c36 0xec0498d590d42 0x250453d822f01d6 0x2ec25784c5078e))) (q (q (w 0x19ac34481808527 0x1406d8c910b92 0x1bc439e84d7020e 0xade3ae843506a6) (w 0x95c33580db183d 0x149467c85d70b9e 0xb9c2c782b685cf 0x24c01d80eb0526)) (q (w 0x250453d80a9045e 0x2ec25784c5078e 0x1fb2054c4af098e 0x1f5440a8839004e) (w 0xa6414b81a4856f 0x28ba085c10b0472 0x1b40ec810b058a 0x29e42e488ed1922))))))) (q (q (q (q (q (q (w 0x1406d80d90cd6 0x1c1439784d7020e 0x10d41a986f10e2a 0x186c34a851b0eba) (w 0x283438b410b8b1e 0x6467785c911da 0x2a9408580010022 0x15342a48093095e)) (q (w 0x3ac01d80bb0a7e 0x42e05484c3045e 0x2ae0ec80ab0349 0x8f405a80bd0349) (w 0x1b8405589ed00da 0x1c141a8825b062e 0x324437687190e7a 0x36426b846b1a7e))) (q (q (w 0x146c257800501ae 0x172433385490126 0x1a6c2ef81f70bb2 0x2a429f854d0986) (w 0x2ec11780eb0076 0x1bbc2c787208157 0x1a6c53180ab020e 0x1524049851b0216)) (q (w 0x3ac01d80bb0a9a 0x23b2055c0a9045e 0x4400c8cef0b92 0x1c8a05ac1070002) (w 0x186c33582e5040e 0x2f62e485db0d2a 0x123c07181910185 0x1a7c039829f0cc6)))) (q (q (q (w 0x87c0c0823d13e2 0x1724002825b14fe 0x1a246b08bf48187 0x175c04a80c3119a) (w 0x32442e480bd03ee 0x1cf4371876509ae 0x1d6439081310db2 0x1428d875d086a)) (q (w 0xf1c2a480930b1e 0x12bc05584c9077e 0xec054853f0a9a 0x25605d822f01d6) (w 0xd0c0be80270fcd 0xadc6d281730f96 0xf8c1df83b90b9a 0x1d74363813309ae))) (q (q (w 0xec0498573095e 0x2ec1e3822f01d6 0x24c28d80950b1e 0x12bc05584c90a92) (w 0x2a4297853f0a9a 0x346c0394027845e 0x87c4f8823d053a 0x41c6968725000a)) (q (w 0x1b643788aab068a 0x250453e83c70526 0x2f2c64084350eb2 0x15ec2ba853f171e) (w 0x3ac01d8093095e 0x25611780bb14f6 0x2aac0d480730479 0x1d743ac88cd0db2))))) (q (q (q (q (w 0x11ac039cc911b26 0x2a600280d709ae 0x2aac235821d02cd 0x1bbc37a87210d96) (w 0xb9c0548107183e 0x29f414983c7068a 0x12bc4498941098a 0x29ec01d809301d6)) (q (w 0x1ca054c22f0176 0x2f40fb85d71b2e 0x1d6409884d71922 0x12bc2c780050a36) (w 0x8bc53d809301d6 0xefc1e380270152 0x365c55540738176 0x95c26b85d71a4a))) (q (q (w 0x1d4c363813319e2 0x1cc2c7875d0eb2 0x29ec25783c7077e 0x9c054851b0176) (w 0x1762039c22f0126 0x2ae2e480bd14f2 0x8e41cd8297016d 0x2aac0cd8326817b)) (q (w 0x1a6c03680bd1ad2 0x1d642ef88ed0d2a 0x10d4376875d0e2a 0x2f628d846b1922) (w 0x6645cd863904e1 0x2aac1bd81a9073e 0x29e45528335119a 0x2ac64880bd03ee)))) (q (q (q (w 0x135c23587590f32 0x1406b80db01b2 0x1c5405a40058a36 0x132400280a50de2) (w 0x3ac01d84af00e6 0x2a404a80bb14f6 0x16441178093004e 0x1c7a002c22f0126)) (q (w 0x1b1c6988239052e 0x175c30d82571b3a 0x131435280f10202 0xd1c524899f1282) (w 0x3ac25780050a9a 0x1611780270176 0x1a92013c6630d3d 0x19e4405403b8a9a))) (q (q (w 0x14117826680e7 0x24e18e84c8800b 0x2561b181e5117d 0x2543f180f7098d) (w 0x35fc3e584af104e 0x10f2052c57f103e 0x30c432280a98ab6 0x131a055c7d50436)) (q (w 0x20743ee80b581fa 0x1f2c4b184c68177 0x29625780a5017b 0x1ffa061c2a91001) (w 0x250442740d982fa 0xc1c25780e906e2 0x38e26380051012 0x20040f5898d0185)))))) (q (q (q (q (q (w 0x209a061c005095e 0x1444f89b103d6 0x3c61b0838681d7 0x2c62085c3b5076e) (w 0x42c16382cf06ae 0x59e00287fa8217 0x12bc46f89b30685 0xd9c1c341738afe)) (q (w 0x60616d83b5076e 0x205426381030fda 0x25043f34199895e 0x12bc4e0880b0206) (w 0xb6c1da838905b6 0x66407483710332 0x15fc2578173098e 0xdc44a0884c82e7))) (q (q (w 0x7ac263886d01d2 0x59c257817310da 0xc1c052857f01d6 0x38a075c0a502ce) (w 0x12bc075886f03d6 0x2712052c57f014a 0x265c0ae40e3811e 0x3ae284808f13fa)) (q (w 0x1fb2052c0a5103d 0x1f5407b8869169a 0x19f43eb417381d2 0x3dc33e87ee8333) (w 0x35fc0b980950332 0x12bc263857f014a 0x19543138386812b 0x79405582db0d7a)))) (q (q (q (w 0x1f2408187c50faa 0x1a0426784bb0fae 0x2ec2bf8d7f0ae6 0x2ae0528095095e) (w 0xec41db82cf070d 0x2544b180aa8177 0x30a04ac4af098e 0x142b9889f0afe)) (q (w 0x5d406c88008157 0x1f7c0ee85730afe 0x131405587f90206 0x142578809098e) (w 0x19f443440ab812a 0x15fc18389b103d6 0x237c08183428187 0x267403d822c81b3))) (q (q (w 0x8343138255049a 0xc1c40b838702e7 0x1fba0bac38905b6 0xc1c1ac838702e6) (w 0x5d4081838905b6 0x15fc06c83b7076a 0x2ac061830705b6 0x30a204ac0a5012a)) (q (w 0x25441840a5899e 0x25640f84af098e 0x224c3e5867912c5 0x156409440ab812a) (w 0x14245b689cd0b8a 0x20040f589410ffe 0xed2061c005095e 0xda41ad83871172))))) (q (q (q (q (w 0x19e406c80bb8176 0x30c06cc4c7060e 0x25405584af0afe 0x19d440140c38ae6) (w 0x15fc06c80050253 0x2ac04a84af0186 0x61c19688b88187 0xdac2b588ff0762)) (q (w 0x3a419181030fee 0x131c43781eb060e 0x2ac0618809014a 0x207c04a8005095e) (w 0x1a9c32786b6812b 0x3f43e540a58b86 0x1c8a061c80b0157 0x2e8a06cca7d1662))) (q (q (w 0x2245514173948a 0x5d61dc87b112be 0xe720ccc5d70409 0x36606c83a10522) (w 0x20bc0d2c3410d49 0xd426b41d99016 0x19f441441f78da2 0x86e33182f2840f)) (q (w 0x3bc09681f716bd 0x10d43e581f7895e 0x254262801b0b1e 0x8762c48893095e) (w 0x81c2e680eb12bd 0x3a400287fb104e 0x3ae25784c51126 0x3aa12dc0890f69)))) (q (q (q (w 0x81a075c21d0afe 0x12bc2628207878a 0x234c10e40eb81d6 0x81c07582e9000a) (w 0x20a2075c4af098a 0xbcc0f985d70bc2 0xd0430b86a10cc6 0x13141dc880b03b2)) (q (w 0x256257809501d6 0x1c8a0ecc50917ad 0x20ba103c331067a 0x7dc21a4095812a) (w 0x87610d86a083ef 0x27e2133c5091a19 0x38a138c8a11726 0x17242ee40e38a12))) (q (q (w 0x12bc07580bc8527 0x17042848512817b 0x40c3f181df0ad6 0x13142b9880b104e) (w 0x2f425780eb098e 0x7da04ac57f012a 0x25428d8c7b01f6 0x79408540bd8b1e)) (q (w 0x209c05e881f05fe 0x2542a48d7f0f96 0x52a05ec82f0fc6 0x153441740eb8362) (w 0x2f633c8095017a 0x2f20fbc3c70991 0xcb41c540bd8afe 0x18fc1ae86bd030e)))))))) (q (q (q (q (q (q (q (w 0x27841f1882b0bfe 0x2084257812509ae 0x143fd811706e2 0x170a0c3c1df11ae) (w 0x19f44af841f090a 0x20840c3815700aa 0x1f8c08b81df06e2 0x153400287fb11a6)) (q (w 0x2f404a852f0ae6 0x57205eca751ac6 0x2920c3c08f0a12 0x15c0a740a586be) (w 0x2f605e880a8533 0xefc1e3803500e9 0x33dc26b814d0372 0x363c36c812d0296))) (q (q (w 0x9da03ac4af0992 0x4b45d442778bae 0x9a41bd88cc853f 0xbec1d0839d05c2) (w 0x6d419f81031316 0x1d40fb8a868553 0x12bc07e812d19ee 0x16a405e8095000a)) (q (w 0x1d63e5858f1ac6 0x40c3e5812d01d5 0x207a03ac0bd00ea 0x238c3fd87e30302) (w 0x60645585a90fc6 0x7de0f581df0fc9 0x358c0c0c0050301 0x77c3f142b780ea)))) (q (q (q (w 0x39c5bc843c85cb 0x10ac0a088d5092a 0x2084047850903b2 0x4cc26b83e307d6) (w 0x133c07481ab005a 0x9dc3684141895e 0x198c171801d0d3e 0x50426482f505f6)) (q (w 0x15241a0858f086a 0xb9428d852f095e 0x2f46b18075056e 0x50600287fb012a) (w 0xfa4052831f1055 0x121441086b30832 0x20bc2e085c30a12 0xb9429785730282))) (q (q (w 0x1f8c04a8d6300ea 0x5060f5881e814b 0xaa20d5c0751ac6 0x146c0d582778b1e) (w 0x254052854b017a 0x207c05d882e8357 0x1445587fb0553 0x254052854d00ea)) (q (w 0x2942a582770356 0x1d605e80950a36 0x20c204ac5c91745 0x32ec3e5407580ea) (w 0x63205ec075014b 0x73c0c941ab877e 0x73e25784c70b6a 0x143a04ac7130129))))) (q (q (q (q (w 0x224c07485b5035e 0x16a434084cf0976 0x220c092816704ef 0xade0a18005115a) (w 0x22b441785d30175 0x207c00287fb0286 0x2f415b853f0a82 0x49413b40bb80ea)) (q (w 0x6ac60042779106 0x14fc257818d07ca 0x103c3b58490831b 0x75c5d2844108c6) (w 0x224c2d884c5039e 0x12bc269803f0b6a 0x14fc6c341ab9106 0x2f40a180bb0356))) (q (q (w 0x2b640d541cf80ea 0x2f40a180750176 0x109c0eb8bdc856f 0x19d404783b902ea) (w 0xf8c0d084c91042 0xfc0c684af09a6 0x73c25784d31106 0x50c03a80bb0356)) (q (w 0x2ee0b382b7017a 0x42a0bac9ab0f95 0x209c40f880b03d6 0x2f400288c902ce) (w 0x1a1c294410b8176 0x1b3c0da80d8831b 0x131c1a380d70202 0x50c2638193095e)))) (q (q (q (w 0x220c25784d3007e 0x12fc122865a81b3 0x20ac24281570c7e 0x1f8c1f4841f03be) (w 0x1fec0c383e31042 0x3a42618c7f0022 0x234c2a6803f0286 0x17da080c125000a)) (q (w 0x2d14415835d0c96 0x20844af87e307d2 0x143fd83e3030e 0x234c08084c90676) (w 0x15340928005095e 0x64e15988d08203 0x12bc2698101104d 0x36640580d91106))) (q (q (w 0x29d2080c3b901c5 0x1d405d810b01b2 0x59404940d9817a 0x24e29c84af07ca) (w 0x2c206cc0d91015 0x740b2869f0bae 0xbec264866305c6 0x42e6ac84af05ea)) (q (w 0x60205dc0bb104d 0x2ec06c84af1366 0x5041544181817a 0x60400288ab0ff6) (w 0x13120a0c0bd0176 0xf940b281819b1e 0xafc6d041ab895e 0x73e0df83a1073a)))))) (q (q (q (q (q (w 0x1eb40ef8509120d 0x1eaa122c7df0ffe 0x2082154c1df03d2 0x73c12282a903b2) (w 0x1b1c0d580e9024a 0x356408580f3020a 0x1425789b30682 0x81c0e7410b807e)) (q (w 0x2ac441541ab8352 0x7641f1882107d2 0x49400287fb05ca 0x12bc269810301d2) (w 0x2ec05e80751106 0xae406241cf81b2 0x1dc231846f0e46 0x2c436b875d196e))) (q (q (w 0x7436286cf0d8e 0x14e404982e105f6 0x1eb4098898b067e 0x131c223803f0fbe) (w 0x252a03bc4af0992 0xee43fa867501c6 0x24e0ef84af0992 0xe6415c80e30f69)) (q (w 0x2c465b87231b42 0x59400e86cf0d8e 0x14e417182e105f6 0x1dc049898b067e) (w 0x140d781df03d2 0x131c085803f0286 0x1de25784c90772 0x30cc2e089cd1b15)))) (q (q (q (w 0x14bc41788210a12 0x1aca049c4af098e 0x12bc2648093081a 0x220c269810b00ee) (w 0x73c05d80bd00ea 0x1d606c8141095e 0x1fda03bc53f04ed 0x1d441840938a82)) (q (w 0x29405dc59100eb 0x19ac2f38c90817b 0xfc098828d02ca 0x12bc26986ab08da) (w 0x220c2a485370992 0x1d425786851126 0x3665ba866a818b 0x209c0ee897b04ed))) (q (q (w 0x14464816703d6 0x1fd2085c0bb017a 0x15040928c210cf2 0x16a413b80771106) (w 0x1de34084cf0976 0x50617e82490759 0x230c29b83e91229 0xcbc1b189d9112e)) (q (w 0x2b84236829d0282 0x34140ab815b09a6 0x22044418375024a 0x1dc03a84af0d0a) (w 0x1446480bb0216 0x20ba03bc167017a 0x42c03b80bd96e2 0x31405e407782ce))))) (q (q (q (q (w 0x59c085807701d2 0x1de405881f0176 0x1b4205ec3c1190d 0x18ea062c0ef01f6) (w 0x110c20f410b853a 0x1a1429b80d88283 0x2e5c41040d9895e 0x1d42fa8a7482cf)) (q (w 0x172454b407780ee 0x1de03b880a839f 0xe6a0f4c27305e5 0x1322122c6ad1906) (w 0x292c1cd42498186 0x59417180d8851b 0x740cc40d9877e 0xd0434f82fb04e6))) (q (q (w 0x4143638d8e82cb 0x66626484c501e6 0x1f2c1a18167104d 0x59409688ad1b4a) (w 0x363c29f80d90e12 0x341409284c30a6e 0xee41f189b30d0a 0xfc570846d0332)) (q (w 0x247206cc4af09a6 0x2eb469080f3020a 0xa7406c8897098e 0x220c2698ae1007e) (w 0x1425786851102 0x36605d807700ea 0x110c0ab841f04b5 0x6ac68380710552)))) (q (q (q (w 0x5960c3814306fe 0x62c22f8c710141 0x22440f8d891a12 0x14bc0ab81650106) (w 0x502050c7e303be 0xdfc0d58d0700e2 0x76441080a11156 0x1b1c36881df0dae)) (q (w 0xfc3f186c50d9e 0x3a40798103020a 0x220c09284c909a6 0x1dc03a8005095e) (w 0x36441781430176 0x207c0ee850e80e3 0x13240d080e9115a 0x150444187e3024a))) (q (q (w 0x12ec0a18071104e 0x1434084af099e 0x12bc12480bb00ee 0x1ac2038c07705d2) (w 0x3152050cd031386 0x35343ac80a1067a 0x3242050c3ef088e 0x144a050c0a10dba)) (q (w 0x3644178071081a 0x59638a875c8283 0x504410810100e1 0x111c54980a08203) (w 0x28601f85410a62 0x22ac40f8b4b105d 0x220c3f184d30142 0x50408088270a82))))))) (q (q (q (q (q (q (w 0x1dc03a8005095e 0x29403880d90176 0x67c29440718176 0x359405e8d070cc6) (w 0x3cc26283bb18ee 0x131c269803f174a 0x1b3c0d540a1895e 0x238c01f87bb0d8e)) (q (w 0x143c3f684d303b6 0x3a40798103020a 0x220c4498277024a 0x1dc34084cf0976) (w 0x125c32640a5895e 0x4060ef81d881b3 0x209c05289131155 0x1f8c05088210202))) (q (q (w 0x224c09280e90206 0x2ec03a80051106 0x1dc03880b50f96 0x1600287fb095e) (w 0x1c617a826f0409 0x353203ac4430831 0x14fc2634077888e 0x29632185f88143)) (q (w 0x171a05ac1d717a1 0x1441640bb895a 0x59e0f083ac8283 0x33520ccc53f143d) (w 0x754557419f895e 0x6ae0f18b408343 0x75e31283d10bc1 0xa320ecc57f1105)))) (q (q (q (w 0xf8c269424986fa 0x9de31885fa84b7 0x20c2146c01d1445 0xcc2f842b7912e) (w 0xa8c11642bf8836 0x152429b88cc85cb 0xbbe1978a2685cf 0x38a18cc6cd0c3d)) (q (w 0xc6e253826711e6 0x16c218ec6c71b41 0x127432e431f9aaa 0xc9618689d48647) (w 0x2cca199c5f5103d 0x6ec0a5433b8a0e 0xd460128b2c8687 0x20a21aec0fd0d85))) (q (q (w 0x15343e243718cde 0xe4e18486828723 0x20ac1cac2431061 0x7741ac83b68733) (w 0x12bc29f8940878b 0x20844e3882687eb 0x12bc07e80a0881f 0x10be0de814a8827)) (q (w 0x9da219c3f11829 0xcf4102427787c6 0x131a221c2f505ee 0xbea225c4c900ee) (w 0x9bc51a444f8026 0x1712247c31708df 0x19b40a044bf8a16 0x135e08187f68283))))) (q (q (q (q (w 0xc2c341850d1041 0x144e4e388208a1f 0x202a28acb5b104d 0x4b4217436586ca) (w 0x74c5df442f81fa 0x20a466a88208a3f 0x149609689e08a43 0xe1a1f0c3e1084d)) (q (w 0x141c41045278c56 0xc243fd4529904e 0x15d60428c9c8aa7 0x19522c4c66d1059) (w 0x2c4431f8bc10a4e 0x13e02785fc8a4f 0x131c18f8ba50ead 0x19442fb431f895e))) (q (q (w 0x16e41ba81af0766 0x3244236846318c2 0x14bc29e85310d4e 0x220c1f1803f063e) (w 0x163e257857d1246 0x19d4414860f0ff5 0x1f8a2d9c1410b12 0x163c41345cb9252)) (q (w 0xc1c16d83b703d6 0x195431182188b1f 0x2594321824d0046 0x163c1b4835b027e) (w 0x16cc18382e905b6 0x21d2011c82b0f96 0x149c418458f9826 0x8e01185cf9056)))) (q (q (q (w 0x1ca2e9c60f0fad 0x172c43440238046 0xc1c47f83b703d6 0x12bc16d86750fae) (w 0x19d433c8816860f 0x184c3068129060e 0x1f5c5b58406860f 0x1954639862308ee)) (q (w 0xb6c09f86430cb6 0x133c1ad836912ca 0x183409483071056 0x504011840d0c26) (w 0x18044a840238b12 0x8c2c480050253 0xba411783128047 0xc1e17180b08283))) (q (q (w 0x173a189c4990879 0x32ea1adc0050c02 0x16241ad85cb8b22 0x2542011c9510046) (w 0x8c40f435b8c1a 0x173e3028a828047 0x53a2ecc6111a1d 0x77c2e345dd80b6)) (q (w 0x7d417945e78a16 0x17e02f823c8bfb 0x30da13cc02904f1 0x167c27345ff89de) (w 0x15be302856e8c3b 0x1b92302c4ed193d 0x12d461e462184da 0x18e63088cb28c47)))))) (q (q (q (q (q (w 0xc6a1a9c12d06a5 0x31a45a7431b8a12 0x2de1f580b68c97 0x301a1f5ca1d1835) (w 0xd426846518c06 0xb2e0f382ca89a3 0x1492347c34d1909 0xc343e54525895e)) (q (w 0x1a5603581508d23 0x7e417b469983a2 0x1ace08187e28d47 0x135c40e46c39016) (w 0x206408187f089af 0x174e2e987c68d9b 0x1b56404860910f1 0x1b5e25786dd1245))) (q (q (w 0xc7c29e85311921 0xc7e25784d5007e 0x12bc2be89230dae 0x1b661bf86b08daf) (w 0x12bc2be89230bca 0x191c32946dd800a 0x15cc12d85f68dbf 0x134c231831e84b7)) (q (w 0x2074614860d1642 0x1425784cf10ea 0x96c4f2431f90de 0x12bc18f825b8c7e) (w 0xc7e2c485e30046 0x135c07e82310fb9 0x38c3ee4231903a 0x8c44738c7b0772)))) (q (q (q (w 0x16cc01180051422 0x12bc18f825b0b12 0x205c30088188463 0x310c2318c9084b7) (w 0x2c8451884d318a2 0x1804435857f0386 0xc7e00284af0c1a 0x20a42c48af90009)) (q (w 0x2c940ce42318462 0xf1c6a98b9f09a6 0x239c26383b9088e 0x1a0425784bb01fa) (w 0x209a0cec0050c1a 0x1430685e30dae 0x8c118880b1052 0x15cc4e444d78b12))) (q (q (w 0xf8c1dc84d3098a 0x1f2c284826701c6 0x16a425784a7033a 0x202c0cec0051426) (w 0x8c11885b30d26 0x20a426b85e30b12 0x21c436e886889af 0x8c11884d7063e)) (q (w 0x18040ce431f8b12 0x8c2d980050d26 0x96c18f88290b12 0x1624002823109ae) (w 0x179426940238cea 0x8e33c8022833b 0x8c630686011095 0x8c4424860710e1))))) (q (q (q (q (w 0x96e19f8c548463 0x196a18fc4150b71 0xcc455544d78c86 0x179630787428b67) (w 0x2ffa36bc1f911d9 0x19dc41146dd89f6 0x992371c0230dc3 0x15ac3f442a5854a)) (q (w 0xa0413246e58ac6 0xcdc1a487228dcf 0xbec0ff87968dd7 0x2fdc1e188ce8ddb) (w 0xb8417a42018402 0x10b6254842c8de3 0xcf417d82690741 0x1bce47a881e8953))) (q (q (w 0x2ef4505846d14e1 0x1b1465346f589b2 0x5260a4841e8df7 0x106a37ec7450799) (w 0x4bc2ee47018882 0x135414e88868bbb 0x8fa37ac6f5177a 0xde455547039986)) (q (w 0x16921bcc3a1073a 0x4222d2c4370872 0x282a377c6c10dde 0x1f8a099c6c70266) (w 0x136c17d4705972a 0xb8c53644db8f06 0x1994269470b85f6 0x97c130838c8e23)))) (q (q (q (w 0xda41c38bd48e33 0x1cce0fd85ce8e57 0x1ce640f833f0fc5 0x2d6239dc25f12dd) (w 0xa3c53045058a0a 0x1cfe1dc877a8e7b 0x3323a5c59713c9 0x12542de40cd84f2)) (q (w 0xf2622483c884f3 0x16ea18dc1eb0635 0xe7a24ac48b0a8a 0x1fda2a2c37d056a) (w 0x6dc3f24753836e 0x97612e87408eaf 0x4c650581310265 0x4ce0bd817905f5))) (q (q (w 0x7ec669870b0f05 0x1d060318b248e17 0x1aaa3b0c06312fd 0xfc648410b8216) (w 0x133226ac4d309aa 0x184c41047638232 0x3fe07f82008ecb 0x4fa3b5c3830d61)) (q (w 0x3441db83b5055e 0x1db60db87e2827f 0x23ec398829b15ed 0x541e6476f8ca2) (w 0x32023bac41d0832 0xe723bcc7750e92 0x3b4368477b867e 0x113c0a846d181f2))))))))) (q (q (q (q (q (q (q (q (w 0x1dfe1f4896a889f 0x1d3a3b1c5030ec5 0x232c3ee47ad964a 0x1ed64d288208f5f) (w 0x1dea3e3c33f176d 0x19455f477b838e 0x1f8625b8c108fbf 0x1fe61f48c031991)) (q (w 0x1bba3ffc37d0735 0x13bc26f480181ae 0x184459448038b36 0x14fc350480983f6) (w 0x203e0de8a94901b 0x131a320c6410bed 0x3f40a548159222 0x206630b8b02902f))) (q (q (w 0x1d746c7853b0ddd 0x1194388453b8d8e 0x24942fb471195ea 0x1564452481b8bf2) (w 0xefc3018a8e903b 0x21d633b88508c07 0x202a43ccb610811 0x106239cc7a10e72)) (q (w 0x20c439c8833125a 0x137c1f186791426 0x12140d78cb113ca 0x170433a81df16da) (w 0x20742ac843b0b7a 0x40c19f8a228e73 0x221c33c8812910f 0x211c3f5885f077e)))) (q (q (q (w 0x77c33a8739106e 0x8c2ac85c116da 0x2d8459c4739903a 0x1f4c409cb7709c6) (w 0x28e244fc7390046 0x217c423806b0c1a 0x12b444f88130f72 0x15642de84850cea)) (q (w 0x1ce640e87390046 0x8c409866d10c5 0x1a0c41647b98e72 0x1ee441284e302a6) (w 0x15642e080230e72 0x2b5c20e47398dc2 0x25fc52847b9829e 0x6e43d94813829e))) (q (q (w 0xda458a481d8376 0x218e1fc84de86d3 0x1ab213cc59904f1 0x13bc431489f9a22) (w 0x166458548638b32 0x1a464b48a589de 0x7ac4e8843c9157 0x15662ac856709e6)) (q (w 0x16545ec8b1318dd 0x2f6458948b58b82 0x2f642ca8b129173 0x156445a48bf8b82) (w 0x10f22acc4f303d6 0x128463748b593d2 0x1ce62ca87389187 0x2326452895d0505))))) (q (q (q (q (w 0x17da2b1c5631045 0x134a2fbc6490806 0x52a13bcae104ee 0x1c7a324c14f0022) (w 0x1aea465cb3114fa 0xc454248cf8b36 0x235657f814b02a2 0x14e558805305d5)) (q (w 0x28722fec34b0bf9 0x132c2638031002a 0x17c246bc14b02a2 0x2fa40a78033006a) (w 0xae615c8a6491bf 0x238e41280231045 0xec2472c005106d 0x2662476c1e506b2))) (q (q (w 0x13c4341490783a2 0x198c40c85e09223 0xd0417d82f503e6 0x20243328cd49033) (w 0x244e27985c49013 0x154203ac44700e9 0x166c35b491b889a 0x2bd41f38418924b)) (q (w 0x2332496c8cd1253 0x3cc68f494b88d6 0x256625984c692ab 0x66c2dd495d81e6) (w 0x11dc20449638b62 0x25ae2b089ca92cb 0x16c24b7c36d098d 0x11ac53949778b06)))) (q (q (q (w 0x166c489498b8bde 0x202607e88089227 0x13324c6c309138d 0x7445df49978aca) (w 0x2676019814c9333 0x269607780fb0d9d 0x26ae25a8cf909a5 0x2d824cbc4ff132d)) (q (w 0x16545b049c78b32 0x27362568c269397 0x2bb24ecc0ed0d89 0x2b724f4c5c91a2e) (w 0x260c17c49ed87f6 0x282e4c18cd285f3 0x1fe2508c8a70989 0x16ea3fcc06500ba))) (q (q (w 0x190250fc48b0a86 0x11ec0644a278806 0x12fa064c1e101a6 0x6c454a4a2f8932) (w 0x13e02782ac9473 0x15b42ae80c90879 0x290e20189b68193 0x1584524c5570879)) (q (w 0x7260e48b3a94b3 0x2da252dc59509c5 0x9b41d04a5d8ac2 0xd3417d4a6384ea) (w 0xa641614a6981ea 0x1c6c3678729025e 0xe841ce82910e46 0x29b63098cbe8533)))))) (q (q (q (q (q (w 0x16ec2da84650921 0x614195818a94e3 0x62e22083cc830b 0x72e1a381cb0741) (w 0x265a195c3fd1b01 0x9a417d49978232 0x6fc5a94a7384d6 0x14fc51b85ba94eb)) (q (w 0xc8e316832294ef 0x9921c6c3290719 0x2a42e04a838562 0x16545f640a99862) (w 0x2a0a542c5c10b8e 0xca432e865b050e 0x274452e8a48850f 0x2202524c4e9150a))) (q (q (w 0xb343264a83832e 0xd641d942cd8ca6 0x77450c83c48c9b 0x2a1627a86829433) (w 0x2b82166c2cd0cb9 0x68c5704a878c62 0x12744f14a8b93fe 0x21e643c8afa93c7)) (q (w 0x2a46032805d0d8d 0x16ea54bc4ed09bd 0x14c2034aa3836e 0x11dc4464aa59562) (w 0x16de2c285b688ef 0x25e236cc5850db1 0x6c48f488d8b0a 0x263e2c2898e9563)))) (q (q (q (w 0x1cda55bc58517b5 0x1ce42b581e504f2 0x12ac200427989de 0x1cde4b486ae8803) (w 0x1ada4b4c2df18cd 0x1aba55fc6450b42 0x11b420c410b8216 0x16062c084870d56)) (q (w 0xfda56bc1d50741 0xfde20c841f006a 0x34a576c53f1635 0x177a57ac1e705be) (w 0x161405c426f84de 0x177e0f185be8173 0x4ac3638aef0eb9 0xabc0574af7824e))) (q (q (w 0x29fc46f891c855f 0x116c1ee491d8b92 0x3e44ec40298052 0x116e231871087bb) (w 0x9ee194827b0549 0x42c690829d12b5 0x1a142c38c391102 0x134c3328172854b)) (q (w 0x4ac18e417389b2 0xe840a782bb024e 0x31f218ec1bb073a 0xddc3654711824e) (w 0x159436e495b86f6 0x23d442046dd83c6 0x1bc309841a93b3 0x21064cd884094ff))))) (q (q (q (q (w 0x63625885370319 0xa54238851b1229 0x11341cd86af0d5a 0xd0444b86851606) (w 0x72e16081ca95f3 0x1a9414884451199 0x2cc453e83a1073a 0x2c5607a81c49617)) (q (w 0x1a7c122844d1145 0x1a8428d8685112e 0x27fc44084710d0a 0x16e42998c44848b) (w 0x1afa451cc430b6a 0x1a7a35fc65f16aa 0x2c6e1a2839b04da 0x1d44a184451785))) (q (q (w 0x220414e8ae0963f 0x98613082ca964b 0x2382165c1eb1225 0x14041e948e18612) (w 0xcae277832a87a7 0xa1a305c60b0efd 0x10dc4f6427b84f6 0x1dfe1df8a10850f)) (q (w 0x31323fcc06f0ff1 0x70c2db42b98572 0xc76037831c8b6f 0x247246fc60111bd) (w 0x44c45e49138c02 0x32c15380ae8227 0x181c43b42a781a6 0x1804439491d909a)))) (q (q (q (w 0x181c41549ed90ee 0x13445cf4a119042 0x12bc2638447029a 0x8c4174b2991ce) (w 0x2cde67f88189667 0x185c5c14b3981fa 0xee426181a5043a 0x363c4174b418682)) (q (w 0xee426284d30b1a 0x8c13380e307c6 0x2d2e3e58b45895e 0x173411786150f02) (w 0x2d36002840d0bc6 0x2d3e4f28b431b15 0x1d2c4184b538fba 0x99c1fd843d16ab))) (q (q (w 0x2d360eb8b4d16a6 0x1f725a2cb451061 0xbaa5a2cb451696 0x2d14120ca8d0482) (w 0x18543c084a7169a 0x17342068005045e 0x4b45944b458bc6 0x3a594c0fd0b9a)) (q (w 0x8a44058b2901aa 0x84e1098b450cfa 0x25346c7858d04ed 0x8c40580fd105e) (w 0x18543c08277895e 0x103400285cd045e 0x90410988310bc6 0x2d1433e84a703e6))))))) (q (q (q (q (q (q (w 0x75c5a788308427 0x163426942418426 0x1a1428c8d050e62 0xf8c1fd882f087a) (w 0x109a1fdc4af0046 0xee416d89c1048e 0x1a3c473881f0fc6 0x129c011882f1672)) (q (w 0x202c1fd822701fa 0x84c0eb82410cfa 0x8bc30a8785168a 0x178c20680050b9a) (w 0x341400e83ca8427 0x9dc417868511ce 0x8c40580fd0426 0x18543c287470f02))) (q (q (w 0x103400285cd045e 0x9045a2867d0bc6 0x9060f5817c8427 0x91e2628ab1098d) (w 0x239a13bc59109a9 0x36e00180db123e 0x34142f1840d04ed 0xfee2578d4b0d0a)) (q (w 0x356465c82750549 0x12bc5998d4b07f6 0x2bcc55c42a58bc6 0x10c429b8d591972) (w 0x2d0c41843fb895e 0x206a218c2a5087a 0xa8e32b85f90546 0x1894151863f1061)))) (q (q (q (w 0xa9410984a70862 0xcca109c2a516aa 0x20ac30487fb0636 0x8c00287cb105e) (w 0xa8e41885cb0426 0x1f22152c55b16b9 0xa943e289b30cfa 0xc6e2cb84a70482)) (q (w 0x1efc0ef81cb0fe1 0x1f642848be502fa 0x1b1c0c041cb8c12 0x1842138a330772) (w 0x1ec440e814f00aa 0x1f8c2ad8b5d0356 0x20bc25384af135a 0x165c5cf83e30046))) (q (q (w 0xa8c5cf83ef07e2 0x60609682131056 0xee42978a0112d9 0x5f407185bd03be) (w 0xc6c3e5881f0a12 0x20ac30487fb0302 0x141518597105e 0x84c25384af0046)) (q (w 0x20f430487fc82fb 0x6760ce8ae08303 0x30c4058b37103d 0xa8e0eb821105b6) (w 0x278c0be8d6f1061 0x74446886bc8637 0x10f43d886450b3a 0x109e0be8831103e))))) (q (q (q (q (w 0x1af41ba81bf073d 0x1f343d486450b3a 0xa8c21387dd087a 0xc6c15982db05ba) (w 0xa8e3fd8b3302fa 0xb6c2c88a8713cd 0x1f2c59987fb0de6 0x182441542a38546)) (q (w 0x84c00282a30637 0xf8c1dc8d828547 0x15cc29784d3098a 0x12bc0f582411182) (w 0x10f42978a168483 0x1b541dc83d1098a 0x6741f182671b06 0x5f410984af09a6))) (q (q (w 0x1415185091666 0x142425389c8884f 0xd4a218c5730546 0x91c22486a5068e) (w 0x2d045cf840b08c2 0x27140c083e300fa 0xee400d80e31b06 0x109c21884c7098a)) (q (w 0x12bc26783fb0482 0x2ccc10985cd081a 0x60600282a30a12 0x4040c383050d99) (w 0x2e7c473812501d2 0x99c07183e30772 0xd4e0c082a30426 0x50c00285730395)))) (q (q (q (w 0x6041a988050546 0x13520e5cb330426 0x131421e854908c2 0xf8c6c183b907a2) (w 0x12bc1fd81cb09a6 0x2ccc0be85cd081a 0x20f20bec1810546 0xa8c0c0817d0482)) (q (w 0x311c002417d8426 0x175455c418182fa 0x1429b8cb907f6 0x61c18286c28397) (w 0x239c09280e90202 0x38c1f183b9173e 0x234435c40e384ce 0x2c443d487cd037e))) (q (q (w 0x18fc54684010566 0x178c13b4101894e 0x5f43eb88850396 0x60408087dd1a96) (w 0x38c25780230fb6 0x2bac4a140e3881a 0x341413b4101848e 0x72c0c3c6851a96)) (q (w 0x178c20684af037f 0x183c40342138302 0x2c3c2de424190e6 0x194c012845d07c6) (w 0x84c2c7863f126e 0x38c2e985090482 0x1425780230976 0x960c0817d094e)))))) (q (q (q (q (q (w 0x30ea071cb111519 0x9416d89e70c62 0x84c0df82408427 0x10342578023000a) (w 0x6fe0c085e302fa 0x331458183350e39 0x33ac69d42138d0a 0x1a6c30f826d04e6)) (q (w 0x1e2433580db0426 0x363c39087590ebe 0x1a1468281011076 0x1425781cb1a96) (w 0x352c442827681b7 0x178c20684af0396 0x9401189d90302 0x36c4394101837e))) (q (q (w 0x103401181bf0202 0x940c085e302fa 0x9465e89e481b7 0x36c41840258302) (w 0x28440024025804a 0x1674552802501b7 0x2842080c025099e 0x94002810113ca)) (q (w 0x5f63b8866a8203 0x1e3c4a18bad0c3d 0x4140798ba50a76 0x37c05e41818d0a) (w 0x104429b8b9f02fa 0x341425788e7098e 0x42a0bec0050c1a 0x6fe3cd84350b0e)))) (q (q (q (w 0x94109ca130009 0x2fe25780be8483 0x61e42783fb030d 0x9408084af017e) (w 0x2fe12085cd0bc6 0x178c08084af030d 0x91e01282410b9a 0x12bc6a5868502f9)) (q (w 0x5f406281be82fb 0x34142578d4b0bc6 0x20c412380bf0d0a 0x40441841bf8202) (w 0x99e33e880a848f 0x17342f1817d0302 0x1a1468284af1a96 0x9040df80bf048e))) (q (q (w 0x9408084af030e 0x20bc12085cd0bc6 0x940028a110046 0x17fc1e8843c804b) (w 0x1a8205fc32b144e 0x3402080c6870a36 0x9441b417d8916 0x264a0c0c83f106a)) (q (w 0x220457085b11386 0x6fe1a6889a830f 0x2d82120c11b0181 0x78c05d42478b36) (w 0xa8e2cc8a1484ef 0x225a182c46b1a91 0x2b820bbc17702f2 0x1fd20bcc46708ca))))) (q (q (q (q (w 0xa742f943538dc6 0x62c20d4297852e 0x115c56e418b883a 0x23cc4e243fb8846) (w 0x101e20382ac8803 0x24ca205c5a5126d 0xdfc53a44118c7e 0x10c62c18758884f)) (q (w 0x131c25884b30179 0xc044d840bd8996 0x134e2c1875c88af 0x1356279813713e5) (w 0x146e29b854914a9 0x14de0a5874102a1 0x18ba29dc11902c1 0x3312144c28908be))) (q (q (w 0x2c9222fc61b1952 0x1c0420e45878afa 0x1e4c3ca87311522 0x1e24150458f8c7a) (w 0x29540dc8a3e8543 0x4b426c45a58eba 0xf6e1ed84cc8ba7 0x2aa22eac12509c5)) (q (w 0x14fc66645f98a8a 0x10d430f8cb88c2b 0x15f455746578f1e 0x174630985d08cfb) (w 0x31216bc09d05ad 0x2a440a8814f0256 0x31651984350eba 0xa3c14a8d110d39)))) (q (q (q (w 0xdec4f4839f0c3e 0x1e345508b31119a 0x2bbc06246878eb2 0x10d2062ca3102fa) (w 0x2c2c2dd46bd88b6 0xa3c14a85f28d87 0x10ce32484328d9b 0x150c2d884450d39)) (q (w 0x4b43f08432888b 0x10ce2bf81bd1112 0x8fa062c1bd0189 0x107a36ac015003a) (w 0x6e43dc470180ca 0x1d063188d5c8e3b 0x325a3a3c4510999 0x2874264475f80d6))) (q (q (w 0x136240804c8ee3 0x310c2dc826b1a25 0x1b6452688e9147a 0xdfc0e1839f0f42) (w 0x1b662ce89ce8903 0x2db222bc4571015 0x1e162ab87818b2e 0x21821abc3571015)) (q (w 0x129c071478f9782 0x1efe223896081c7 0x20ba3e4c5570625 0x271c21e47dd8dc6) (w 0x2bb441147f19396 0x19e44178827104a 0x141c27a85010f96 0x202c18188210d06)))))))) (q (q (q (q (q (q (q (w 0xff415646798a1e 0x11e283898d008e 0x1b9a3fec3091509 0x108447e88e10556) (w 0xed41db832904f6 0x9ee18482db0d06 0x1086412842f1045 0x10be34184f5160e)) (q (w 0x108633c86710841 0x195432e82b101b1 0x147c52f40d9874a 0x1a7430b80d90766) (w 0x14fc3428985065e 0x1aa4411882f01fa 0xac607e851e81b3 0x197232ac82314be))) (q (q (w 0x1aec2cf86551592 0x195627a85770ce2 0x12ac41182b10f61 0x19c432a83a50cba) (w 0x185c39988288563 0x19b406c88310562 0x10bc5b2866f0ce2 0x9ec5b2882b04f6)) (q (w 0x19e413d84210ff6 0x36628787cb1042 0xb3213dc2f1046d 0x1244e242b188ba) (w 0xfec25388f3161a 0x38c33785c70b36 0x209c29484a70676 0x36433888211062)))) (q (q (q (w 0x11c158843c8093 0xcec29584a7114a 0x158465d8822808f 0xf4c49b42b18b8e) (w 0x6e41ae88230ac6 0x120c23e865b14be 0x11c41282b1087a 0xcec2e385730a56)) (q (w 0x1aa44138529094e 0x36428787cb0092 0x238a023c8210cf2 0x15343f140498976) (w 0x209c26381e501b3 0x208c07e84af0826 0x11c336882f104a 0x79453487e28563))) (q (q (w 0x147c3d8433b83f6 0x1ccc30b865d0956 0x20ac07e833b104e 0xeac4148823105e) (w 0xac45b284f50d06 0x19bc02388210cda 0x103a023c6710ff6 0x208c096830903b2)) (q (w 0xc2458387fd104a 0x143c3e58821008e 0x766318894e808f 0x22ca023c0471255) (w 0x291a0b5c59f02d6 0x15942e042b18672 0x1124578433b83ca 0x1a6c39f84cc874b))))) (q (q (q (q (w 0x167c27143ab8a5e 0xfee2b088bc87a7 0x260a207cacf11a9 0x6fe0df834d0a8e) (w 0x118c01a8433187d 0x2cbc44485b91886 0x6f4324814f0afe 0x108622e862e8827)) (q (w 0xc8a217c34d1989 0x14ac2e3443385aa 0x3f44a644638b8a 0x185c1dc8b8288fb) (w 0x1fac01287e88907 0x14ae2ca8b3c8a53 0x6321fdc4fb07f5 0x16d42228187031e))) (q (q (w 0x1a142c288811a42 0x61e29f894304ea 0x33140c6c27305f5 0x854120418f8696) (w 0x22041778896842b 0x14fc2a387e88483 0xbbe371886084e7 0x131a2b1c6e310b9)) (q (w 0x32b43e5462f9162 0x195607c8cd88c93 0xde233cc3311115 0x32921bcc545040e) (w 0x27043f1447f88fe 0x1b4c06185208a8b 0xeaa290c82912be 0x7ec50d874301d2)))) (q (q (q (w 0x1b4e1a287248757 0x20ec41a88091065 0x136e0fd84da8dcf 0x136e26d852f1415) (w 0xe8415d82b51145 0x1cce2bf81c31542 0x24da00bc0171015 0x1cfe65284370932)) (q (w 0x1cfa373c6e70f99 0x40c17d447f88fe 0x11a39fc1fb069a 0x8bc3e5830f1012) (w 0x129c20047439016 0x1f8c24c8d408803 0x2c1439f84bf0b82 0x1d0c0aa81530802))) (q (q (w 0x202c156847f0d06 0x19bc41488230ce6 0x1a4c11780090ce2 0xc9409d42ad9312) (w 0x2400582ad0ff6 0xc0c3a187fa8017 0xd0c40f42ad8612 0x19cc34180c3055a)) (q (w 0x4943e5813d09e2 0x20a441386711046 0x2c14517413d8cde 0x3c2008137080e) (w 0x5540a9804f00a2 0x4f4192850b13aa 0x171a005c8270016 0x2092027c4631a66)))))) (q (q (q (q (q (w 0x207c41888af0bea 0x141c023882f0486 0x209c005840d0cda 0x19b4670882e8017) (w 0x50c156881f1016 0xe5441486711046 0x67c41240518cde 0x20a406180511222)) (q (w 0x2c41081430cde 0x19cc41386711046 0x2c2ec882080a3 0x202c40f882f0682) (w 0x19cc5ad87fb0cda 0x208c02887cb064a 0x19bc41386711052 0x202c18589488017))) (q (q (w 0x14fc34186730e86 0x14633788290016 0x5a061c3f51045 0x209427c87cb1012) (w 0x20a402880c31052 0xe5400588230cde 0x30e1a084da80a3 0x24aa028c67100a1)) (q (w 0x26843f1413d998e 0x202c3218825078a 0xb6c339893309f2 0x208c09e881f0726) (w 0x1f2c34886710732 0x1443fd800b0bc6 0xefc07e84ca80a3 0x202c411853f027b)))) (q (q (q (w 0x19bc41486730ce2 0x20c2028c00b00a2 0x1cb440541558822 0x2b7424285b6833f) (w 0x208c29f83fd0872 0x2b2c14385a6855b 0x2c2d4866f055a 0x90c4188047103e)) (q (w 0x144410882509ea 0x13d41fe84df0ce2 0xab60288821104a 0x108c1dc86151269) (w 0x14441082ad1596 0x255c49a43038016 0x2794418830307c6 0x1f2a181c00b055a))) (q (q (w 0x140428688230342 0x15f4023881f1042 0x2b742428cca8343 0x208c29f895707c6) (w 0x10e433883099042 0x279441881a10606 0xab400580510cde 0x90c14385a28607)) (q (w 0xa1e00585a90cde 0x684418863f0815 0x19bc2d48acb050e 0x2c02888210d26) (w 0x19c418182ad099e 0x1440d08154850f 0x20c20aac2ad0016 0x10e40aa82430612))))) (q (q (q (q (w 0x1441568671050e 0x2e4c4800b0cde 0x5a028c46d1321 0x2f2c4174155995a) (w 0x20441ed41a18046 0x7dc0544243887a 0x19fc40540a98fca 0x26bc07889a8850f)) (q (w 0xab64908b0281e3 0xc0e41b83470fd5 0x344065827d0145 0x32e25185de8147) (w 0x9f641a8023106d 0x1bf2024c049105d 0x7a434f43098e42 0x283c1ce41e98696))) (q (q (w 0x77c2b8430b8682 0x10ec21b85bd0b8a 0x8c4cf882e8687 0xd8e1b1880a8727) (w 0x240a1cac5471711 0xb7c5be43998232 0x13ac08943c583c2 0x4b420941138ada)) (q (w 0x3e40a643db8fc2 0x61c44b43f580ca 0x1ce421e41878a7e 0x102e2c28480880f) (w 0x23aa1edc57f07b5 0x202a208c43d0942 0xd044c24117822e 0x10ec2cf88788827)))) (q (q (q (w 0x11b629985b48873 0x202a0f4c66903d1 0x3d425443018602 0x9a410d447f838e) (w 0xcf453183a11606 0x120623b82ca8437 0x202a104c2091015 0x47c405436186c2)) (q (w 0xbf617e880a823f 0x202a087c10f1015 0xbfc405411b8236 0x83e107880a85ff) (w 0x202a1b9c2e906e5 0xba418742118422 0xc461748310861f 0x202a10cc2e90431))) (q (q (w 0x276c40544a39132 0x14064d4880a897f 0x202a131c2e904c5 0x26c440545079376) (w 0x15c644a880a8a1b 0x202a2d1cc251015 0x335c40545a7979e 0xc86190880a8b6f)) (q (w 0x612060c0c11015 0x854405418585d2 0xba61748520842b 0x202a078c0f11015) (w 0x23bc5fb41998332 0x19a44b943c7878e 0x5600a80130992 0xeca290c4f30871))))))) (q (q (q (q (q (w 0xa3417d45bd870e 0x3dc075428d820a 0x17662a6896e81d7 0x17822efc06b1629) (w 0x1146312865d08a2 0x2b1a312c0f90d45 0xcd4369467389de 0x1a4659f88908cff)) (q (w 0x1a8e2cb855b0355 0x302a369c4eb0aed 0x17fc41546fd8b36 0x13bc521882a8bff) (w 0x1cb42ff843c8e5b 0xf3c195882a8bff 0x2b7c27245ff8bfe 0x185c166472d87fe))) (q (q (w 0x6c43d3842f103e 0x20bc41887e30f96 0x322c48242cd8bc6 0x1cb434883fa885f) (w 0x1a46277849b079e 0xa1c33b84370599 0xf3c396842f0dfa 0x17fc1fd84ef0936)) (q (w 0x29ac27242cd8d22 0x1fc409d83fb94b6 0xa0c45a413b89de 0x4ea141c3ff09de) (w 0x3941fd413b859a 0x39609d82cd09de 0x44400781390505 0x39607282cd1916)))) (q (q (q (w 0x3943f8878b0999 0x14b2072c4ef059a 0x10f42ca84e301ce 0x13bc166886301ca) (w 0x39e3428c9481cb 0x10f42778a6b136d 0x39607285610aae 0x87209dc87d1089)) (q (w 0x167c35b4283869a 0x8e41368cc4859b 0x1d72136c1f50696 0x3e40a286c71886) (w 0xfee05f883a828b 0x1fca217c34d13dd 0x7d46bc449b8a52 0xb2c2298b6c8a53))) (q (q (w 0x30242e342cb8b36 0x15543bf445393a2 0x113430f4555877e 0xbe60f982f88ac3) (w 0x104c1a08b41174d 0x19d442f44138a7e 0x187e08b81608bff 0x336c67d81fb0ac1)) (q (w 0xd34417456184b2 0x39441346918fc6 0x1cb609688248dfb 0x14de29b85dd0da1) (w 0x8ce1198cab05ed 0x1c9c46684890585 0x11b4550895b0522 0x86c49c839d1886))))) (w 0x15fc1a081c31642 0x8db 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,220453289377796),(5,2040039),(10,3136185197056112009221),(11,8412152194057900466201),(15,68725651152941),(17,16979255381),(18,123703179010133),(19,68726724984883),(20,116561655931021),(21,108312969494662),(27,17114579151),(29,563009332753956893),(35,16711688264),(36,14362312789),(38,126457260597391),(39,8302007725051845279901),(40,4095636590562067726380),(41,17114652807),(47,3837251556495415623687),(56,722987208043732520057752944644),(57,2072628),(58,468425493705203782),(59,37480242601799905253564444),(60,65288783381669163635449991),(73,9371648620262064889941),(74,118478567708927282362253318),(80,563003285440184340),(81,515044717463179285298995593348),(82,15503581350),(83,563007134804353069),(84,557140121031331022552951160860),(85,83568588398613),(88,247613700556333164107648778244),(89,563000536124137532),(90,436899746289295377),(91,27204041017111690512547879),(92,69825498677273),(93,1013430876934242449),(94,3394583758416736583686),(95,1040457423105220809),(96,7121289979352054923316),(97,534854476883333206078308917289),(98,53332018798617),(99,1876092),(100,547233879785268492816664854664),(101,68010268698602297154052241),(102,515042602433362833698198765704),(108,85770296336469),(109,1035937873578877013),(113,1148544913673625793),(114,123709488275657),(115,38388006922695450907066412),(117,46731190542358),(120,9408708773485762191412),(127,3837377671029682577413),(128,68725852823612),(133,13503588686185123004494),(135,84122639949876),(137,7933059331129169125523),(139,86321931657268),(141,84122639835188),(142,68009936535594184767242373),(143,117108257234996),(145,954848893111279751),(148,139096341946471),(152,1787980734951661572),(153,418863904819781661),(157,64080447601127274584899666),(158,3726656680789191073817),(159,626460531142294351367126524040),(160,1116994422614433833),(162,16118796218247631296296920847959080966),(164,31435023117832310478807061),(170,564538440425052069116923682841),(177,238715522013962260),(178,162184005533772),(179,58337681405931764137042065),(181,631415919036265033522105000068),(183,66498963579883003948712076),(185,88859885128365020432351272),(186,85772108210197),(187,572025874367619093),(188,69827377635407),(190,436895898267099168),(191,418870503634346005),(192,9150598488138068787264),(194,5111711971772292256281481385705525),(195,69827377766485),(197,802216581217963555740656402436),(198,490925348289355796),(199,572025875709927444),(201,105015239254048),(204,455599717226260582550557196340),(206,38388006931717495716503634),(207,688180),(208,53332153114644),(210,563009333223759925),(212,4362461201),(213,1013431976714281105),(214,468429892825489444),(223,563003283292266521),(226,130618134431408136),(228,436878302859436054),(229,4612231004015917965384),(230,563003284634443793),(231,3837386693624248025165),(235,125907840344228),(236,1135032462235500655),(244,563017029201076269),(251,1013398437112578076),(256,3837377671029682503685),(259,1819489987679658030),(260,95119098552372),(263,92919806599220),(264,125905424130100),(265,1026930674324136021),(266,7121289984299857125428),(267,1026918033095172228),(268,1026915284114505781),(269,562985691106353184),(270,563000534983155748),(280,1035953272043544681),(281,255031667983396377978766172164),(288,477900472245833618766617624668),(289,65894427121817113412665477),(290,4686036000755103023164),(291,1148541614534877319),(292,572024227247915055),(299,3837314625581896466439),(301,572010483352510493),(302,175375997321260),(304,7121222419309793493125),(305,1135011021691519029),(307,1876020),(310,38388006927186405009727526),(311,3984965149812410785837),(312,906210194384796718875747663942),(313,954848891298914397),(315,1013430876934217873),(316,9335065929424181928093),(317,18438074320190232779202568),(318,1139528367697559616),(319,15973613741),(321,563000534513254429),(323,1744948),(324,138554371768461),(326,46733271146501),(329,468430992873914404),(331,468430990793498671),(332,14456672959355533238530143528209760260),(335,47832312815641),(336,1747456585514917932),(337,1013430876934693071),(338,8302034752697057943709),(339,62871743399174749788635270),(340,1013398437112283152),(342,37782916828106973918961700),(343,113262516625542),(344,68725651234869),(347,139646366089276),(348,222853690697250034379781521457),(350,110016861721360227189096492),(351,31435871780652443064893447),(357,77077323008161509956657305),(358,140203706245335),(363,7674624745370176069774),(370,126455716831366),(371,37782363340203724858834988),(372,68916151100269870747131957),(373,17114652838),(375,139103657705574),(380,6087988544859135189012),(382,846777896022474804),(383,106115288604724),(384,106115288473652),(385,7896071240446439505981),(386,69827377619015),(387,2028451434957481429006789376000004),(388,30226466282644251840389124),(389,1143983029191352352),(391,864792844556238901),(392,1116998273120665653),(393,123709689569484),(396,4021840609816753848364),(397,126451958226985),(398,2693517401725474119684),(399,3579091728801565245449),(400,77077322904563871630131252),(401,112713432170669),(402,136904298537113),(405,1040455223410761924),(409,105561640116311),(413,8302034751048126046365),(417,623989790068512244248981659801),(424,564568667961435045571306504368),(425,85770229178396),(427,106115557081140),(428,106115557081245),(429,139096341946441),(430,391859900382445593),(431,139100905914525),(432,106115557072948),(433,106115556941876),(434,139101174472756),(436,139102986444973),(438,68725651431484),(439,139103053660317),(440,2039908),(441,9298010295745312423989),(444,14905541204447678767136),(451,140200686117036),(454,139650796069038),(456,5756068766866458976280),(457,47834460299284),(458,68725987008541),(460,7969952819276588228761),(466,4021840607618468773892),(469,4381527874628413211676686955225129),(478,4612154448320548937801),(482,7674768878700193783944),(483,454910295165534213),(484,11953981098307493601284),(489,1148538315999994006),(493,563003285574320153),(494,1769943792292634630),(495,544758907139040309621623595156),(496,564564738657337360201624387716),(501,2535548814156867580247910194921476),(506,328791911534084101),(507,807168341448901064183173947460),(509,69823768085962437826478144),(512,8302007721203084820616),(514,8302007728900203028615),(515,9335065929974877372620),(517,8523620417),(519,30528956027997583424299028),(520,9335065933273613664462),(521,8449171789044414685237),(528,1135037413527888044),(531,69823350775825),(534,8302007721202883371144),(535,563017029335293981),(536,1824011181775077452),(537,112713432309933),(538,224306412503116),(540,9408875425917187055816),(545,722987208486467894123423760388),(546,563017030140936269),(549,307038147283241843596432998420),(551,2213847997219260760069),(552,125907840139428),(553,9335065929974877388960),(554,9335065929974206136480),(555,1148524018590228532),(557,468430991934496847),(559,4686036001857030864941),(561,1013430327178821792),(566,4612122915424361160744),(567,37479061866046405432614940),(569,38387453479846891496267846),(570,161084493905996),(571,1148536666665394383),(574,414377898519330841),(575,292763115857354777),(576,77077323008161510090875033),(577,125901396811813),(583,37479061875055253954797596),(586,436891499951816733),(589,9150598488138068492316),(593,7969862720892540354612),(596,292763115857379348),(604,69827377766462),(607,846777894210412596),(616,3689691127350883926025),(617,1783478785128742988),(618,1148541614467260563),(619,127007553093807),(621,534854476883333206077973372969),(640,7121298997546895679540),(642,136903493427353),(643,77076142303933756410593332),(646,1148524020200898612),(647,136902150922312),(649,136904298659912),(650,136902150922336),(653,37782474056700813969571856),(655,436871705521192977),(656,77077507516136843392909465),(657,14757823148216879308818),(658,463918596079820825),(659,140204712976577),(660,4021858611570007154696),(661,1013430877136019657),(666,572010485097168925),(667,15089828494601804316697),(669,65289853400915678606860424),(674,8301904129064263073820),(680,29017651170518961356374044),(681,136902151184424),(682,37782769240634789804351524),(684,1139534415212847257),(688,13429792686745225437225),(689,139103255052384),(695,463926291520200745),(696,84122639843380),(698,60755311558116503454924933),(699,1148536666665377993),(704,38387896246746154290192452),(707,572025878663061551),(708,2072696),(711,20937592538597162213973322437239185426),(721,65289927187891973176582196),(722,237711691510045668923557617689),(723,455599717853449878307902922804),(729,14905261979071758606377),(731,455599717853449881056681992244),(734,9408708775685859410080),(741,69824827531289),(743,486445391383175204),(744,4464472393944773500953),(745,51682885550105),(746,122060287959063),(748,562996686692261908),(751,328791911802544145),(754,4464598510126361813012),(755,9187491979583754051737),(762,69827377684545),(763,140203236450511),(764,314462462050491363246976794649),(766,562979093835259945),(767,139102583029846),(769,486445391383535689),(770,7933059319581075726472),(773,3800421132488487018521),(778,563003285574426692),(782,1148538315932745878),(783,65288783381671362859958324),(784,4575283464424686755886),(785,6107619353),(786,238718270792998917),(791,4685968442364458082324),(796,3800484189480675614761),(800,15503843526),(804,5608373201693143736373),(805,76472860093848946206097584),(806,7121298993149788815517),(808,495452590638293065),(810,27203708975707365537128454),(811,123315045737117300424278060),(825,8523409190181431484552),(828,382841706414252057),(830,4686035998007800537120),(831,1842040971433844782),(835,2535558723117864623443701752406048),(839,68725181423645),(840,138548934582325),(842,328780366661976081),(844,328798508603834385),(849,1148541614735728785),(857,85767611654165),(862,123314270987379752888311884),(863,77077212210552893074104390),(864,213856219611140),(865,309514329667076999896604573728),(866,216055242866692),(867,218254266122244),(868,50583239548948),(869,213858904293420),(870,468430990793383983),(871,222652312633348),(872,1842001386330562566),(873,1148536116775346377),(874,468412297619251205),(875,727940178934488086356751859717),(876,1148541614534811808),(877,29319882602901317951209476),(878,1013427027636887697),(879,140203571937455),(880,2072660),(881,2072663),(882,1139534415614607388),(883,564564738362135384879714967593),(884,689132662241525788),(885,1819487788119474205),(886,30527590793274302167826436),(887,25388475337673277540712452),(888,32989308690452),(889,105561639804953),(890,38387158331941711673212932),(891,3350805),(892,3252503),(893,257522357292554423749882986500),(894,118211795820640),(895,3318043),(896,3837283095438514397189),(897,257511175171498902040569094152),(898,85770430324789),(900,3252517),(901,2109620688057955812204622354128902),(903,3350821),(904,218254736023556),(906,3252519),(908,17047216301),(909,216057927548972),(910,549710361042796223808980262920),(911,217707194990636),(912,213861052039244),(913,222105241501740),(914,224854020571180),(917,140204712665277),(918,14361501719),(919,3350833),(920,216060075294796),(921,37782510923160765480796201),(923,38387379737914290452594750),(924,1139534415481471191),(925,12886466733),(926,2361444477154198085648),(928,131404458352765),(931,8117540287063730528404),(932,3252549),(933,140203236532443),(934,3318085),(937,1144000075715584033),(938,3318087),(939,864776896872185889),(940,222657145061452),(941,999917878961578119),(942,217709342736460),(943,40133852315665),(944,238713322386694149),(945,8117526769666905841817),(946,109959283810345),(948,3318097),(949,69826371108911),(950,10469777441),(951,311992023466418580665611681865),(952,25692551701197325070286852),(954,802216581217963559589350285382),(955,3318109),(956,17281992426353354334483322461829537862),(957,292768064196550681),(958,10219933115482406223945),(959,3837377681477190885412),(960,77077323026178108227592345),(961,3837377668281373466665),(962,77077323021672859131453593),(963,1148541615004664012),(967,1148535565475168342),(968,572025876515348512),(971,18135842856281024290144260),(974,18135842856281025699545094),(975,140202833862860),(976,69823350931488),(977,292763116058705949),(978,959350843269857414),(982,1463717709329129476),(983,9371617095063800545304),(986,900789751375388694),(988,549710361042796223809450090504),(991,68727664648261),(995,35738289086493),(996,1013431426489131212),(1006,1015895),(1007,3837377671030823395333),(1020,31435871780660139847262217),(1023,571992890830880815),(1024,25388475337674377253666820),(1025,1148541614467653830),(1030,563017030140862524),(1031,436889298781020180),(1032,121510330744989),(1033,27203708975707366006923272),(1034,414377898989232148),(1035,382835107532316694),(1036,8449491560009778503700),(1038,105562780213273),(1056,9298023790044271583285),(1073,123709488226505),(1082,139102582915156),(1086,463922444504809545),(1087,463924093772251215),(1088,69827377741886),(1089,51682885672982),(1090,68726255427661),(1091,382843356084346909),(1092,53332152991769),(1094,572010484694515741),(1095,51682885394454),(1097,50583374045204),(1099,69827377725500),(1102,126456656355462),(1103,4685968447862754230310),(1104,495453140528439366),(1105,309514329740787404001386004512),(1106,1013428127551529120),(1107,3837377677628765970468),(1108,106115288473640),(1109,22541666271249),(1110,101709120864280),(1113,968384434159108228),(1115,119307279958088),(1116,8302025744948584390816),(1117,6825997952931338715164),(1119,8302025743849005654176),(1120,1013430875927609497),(1121,8302025743298578620569),(1122,84122639433780),(1123,139103590645948),(1124,8302003220902125445140),(1125,14610384306913283522592),(1126,3320765255823988736044),(1127,140202833797310),(1129,101715093651496),(1131,27808430148951556166459412),(1132,139102986543292),(1133,139101979771037),(1134,7969952819276588228755),(1135,36573806527539157284364295),(1137,16980295892),(1138,7896071221203576725568),(1142,8301904132363334828189),(1144,139650796069031),(1146,69824827367449),(1147,968358042658717828),(1148,118207768879236),(1149,463926292795432998),(1151,9334921797191997825177),(1152,563017030140600349),(1154,959350843269759108),(1155,292766963879583761),(1156,972891882211803145),(1157,65288783381671362859958405),(1158,972890232944361608),(1159,972894631259349128),(1161,20106662774517447867734071207283277828),(1162,4095636601008770613294),(1163,69823350833184),(1164,900803498021822473),(1165,32946770778245046251143196),(1166,9298194951023394496617),(1167,30226466255621554296102916),(1169,572010484829143110),(1170,140203706294487),(1171,3837377660034230853670),(1172,3837386691974577856580),(1173,2039860),(1174,17282053276056533804912920751124103212),(1175,454914145604149268),(1176,1026930672377962516),(1178,2039892),(1180,562985691106377760),(1181,130855776870576),(1182,436896997510029337),(1183,83015275585544),(1184,454914145604223049),(1185,69827377856604),(1186,4612100396326712680473),(1187,572025878327337013),(1189,28715308972093318854197292),(1190,414377898519330836),(1192,2072676),(1193,572025878662610973),(1194,1787975784867209222),(1196,50583239294995),(1197,213859374194732),(1198,50583239565331),(1199,125357748035653),(1201,53332488618047),(1202,1035942826683719814),(1203,563009333223923732),(1204,869299194304897169),(1205,8302007727800557576352),(1207,563000536660934676),(1208,382843355278901268),(1209,382835108740366361),(1210,3726656680789190877209),(1211,53332488618063),(1212,436900846605959197),(1213,85768417288277),(1214,328785314934104086),(1215,238708374114467845),(1216,3726571094801937383449),(1218,563000534983155732),(1219,118761685434463),(1220,2039932),(1221,38387453524891683795820582),(1223,69825498677277),(1224,4095636594410358423596),(1226,53332488675393),(1227,1013427027301343385),(1228,292756517445337105),(1229,7084252354570109820981),(1230,175654130839355399),(1233,15973589168),(1234,1824004580007124998),(1235,4058752127208035762198),(1237,563009333156831302),(1242,66497856833787026402869393),(1244,1013430327178879174),(1246,4464575992129231691817),(1247,1013427027637182621),(1248,8301904129064263073949),(1249,38387490413869084560539692),(1250,1013428676904648840),(1253,1013430327178879111),(1254,1013430876934512785),(1256,1013428677844263072),(1257,8302021240249377882269),(1259,463922444504735766),(1262,1035937873579024425),(1263,69827377684542),(1264,463918595878494230),(1266,17114652894),(1267,130856984846512),(1268,3837386693622905561120),(1269,8707800057628622971040),(1270,9298194966416557285481),(1272,495453140528439334),(1273,1148541614534877334),(1274,14362534021),(1275,8301827554674377588872),(1276,544992186539229222),(1277,572013783363952665),(1278,1013428676904665224),(1279,69827377872958),(1280,138548934615101),(1281,292763115857453076),(1282,69827377766429),(1283,140202632282298),(1284,14647106647829904506884),(1285,4612140932571314167849),(1286,222657480679500),(1287,17046183999),(1288,126457259958377),(1289,125357748330601),(1291,1148541614803321039),(1292,9408708773486836031641),(1293,4612172464368527310884),(1295,563003284903239712),(1296,29319956358351318570876972),(1297,382843355748802580),(1298,31131979875570177766735876),(1300,53332488708128),(1301,53332421550148),(1302,572010485097603104),(1304,53332421550112),(1305,46731391868947),(1306,37479061866046405432672284),(1307,68725181653069),(1308,328785314732777492),(1309,3726625152843020312601),(1310,8523595835),(1311,1787975784061992985),(1312,563003285440167968),(1314,468430992672219143),(1316,123709488275616),(1317,69827176046639),(1318,69825296998447),(1319,114361021358189),(1320,3320765255821773955076),(1321,4021840617514677665836),(1322,3542180230654153293840),(1323,1144030860094988372),(1324,123709890928846),(1326,1013428677710028960),(1327,12953460752),(1328,2361444477154332344336),(1329,59927746158624),(1330,3320778767723590647824),(1331,1040453574210543817),(1332,562979092895604761),(1333,981902929958609095),(1334,4464440855001540362265),(1335,999917329072070806),(1336,101553347930352102320373776),(1337,29140346839060),(1338,35738288988177),(1339,563003285440143392),(1340,37782953708079925550268453),(1341,563007134804648013),(1342,68725651284027),(1343,4464440867097980248089),(1344,436899746759057433),(1345,572025876313808919),(1348,3837386691975785865248),(1349,69827377872919),(1350,140203236393136),(1351,486445941273698372),(1352,1787969185918369801),(1353,69825297129531),(1354,328785314934104084),(1355,999917329072046233),(1356,140203236507838),(1357,130857387614409),(1358,140203236450505),(1359,468430992873545735),(1360,68723839295520),(1361,53332488618013),(1363,69826370846779),(1365,1819489987478298665),(1366,13960085613),(1367,563003286044188704),(1369,122602056810528),(1370,314465183056012789434441646124),(1371,69825498578969),(1373,140202632290476),(1374,140203706032305),(1375,17114521807),(1376,140203236368577),(1377,1040453574143418569),(1378,113261375807631),(1379,8523368657784785150088),(1382,4612235515313066311749),(1384,563003286043754525),(1385,702630267856863264),(1386,427876601364160520),(1387,436884902009765913),(1388,138544975421525),(1389,68916741666347340694356100),(1392,69827377872990),(1393,1148556458747240655),(1394,66498484090639526938181777),(1395,17114316975),(1396,105011884302433),(1399,53331616145440),(1402,7674714813513627435144),(1403,240187571256538982057374834692),(1404,4686036000755103023157),(1405,1148538315999994054),(1406,722988418740655753939327975428),(1407,454914145603756037),(1408,5172564151737207253092909745405990),(1409,563017030878896181),(1412,436900846606229533),(1417,123709689569486),(1418,238706724847099912),(1419,65288783381671362860032133),(1420,9408708775686396280992),(1421,563017027993190445),(1422,7969822190145161560199),(1423,4686036001855420047430),(1424,53332153073729),(1425,4575283472122610548773),(1426,69827377741871),(1427,232759931426677612220204130308),(1429,869299194305118383),(1430,129757473218736),(1432,563000535318634528),(1433,8322211925),(1434,1148541614467653792),(1437,238708374383042582),(1438,1013431976714756297),(1439,8117540287063193264261),(1443,8302034753247350358097),(1444,1139540462862344349),(1448,118761685901462),(1451,140202632241307),(1452,136903694753945),(1456,122060287959175),(1457,53330676531248),(1459,1035946675980845223),(1462,8302034753247350628505),(1463,69823350931481),(1465,9408852908468806017232),(1467,1139534415481462938),(1468,1148541614803345562),(1469,8302034751047790502041),(1471,7563957791726800871560),(1472,140201625723056),(1474,140201692881072),(1475,53332488675360),(1477,69521425955105635424600198),(1482,69823350874141),(1484,17114603727),(1489,88859885128367218314510342),(1490,1842018980395655174),(1491,563003285440069692),(1493,572025878662783005),(1494,563017029805056045),(1495,53332622835729),(1496,53332622778385),(1497,563000534513369133),(1500,68723839320093),(1501,127008023060646),(1503,184665178586120209),(1504,17114652862),(1506,27204004159657838140555282),(1507,8301904132363334844569),(1508,572025879535558743),(1519,1040449724912705683),(1520,139103322087600),(1521,1040449724912705686),(1523,139101979811997),(1524,544992186538844167),(1526,15101280465),(1527,1035953266741813289),(1528,1837521980522930254),(1529,626434233611070915574023757865),(1532,3837386660635610390535),(1533,454914145738465353),(1534,139101979844796),(1537,463918595274121235),(1538,4058752127208774099017),(1540,139103322218702),(1541,1013431976714739913),(1542,1148541614467260561),(1543,1324083581899038729),(1550,563017029335531597),(1551,15717068780756244143063044),(1556,139652338819167),(1557,85770296369245),(1558,1144031959606591520),(1559,85771571437601),(1560,1013431975707672733),(1565,69826371051545),(1568,4464566973385440542788),(1569,53332622811168),(1571,126459139006569),(1572,1144037465621504206),(1573,3837386691974174941191),(1577,53330676531260),(1581,21762140573662811898560516),(1582,247606143699950350403966746630),(1583,2140029502325107515398),(1585,572010485164728352),(1589,454892702778335252),(1590,954848886466486293),(1594,67103352950413652806238343),(1595,572004986935435337),(1597,47833118089236),(1602,562996686692458525),(1604,563003286044188737),(1605,990909029500002437),(1606,69824827506713),(1607,963883583378350217),(1609,13745237663752),(1612,382835107062530056),(1613,454896551270359060),(1616,69823350833177),(1617,8302034749398522790045),(1620,468429893160902701),(1621,31131795439656287464644612),(1623,436884902143983641),(1627,454899300049461268),(1628,68726725238869),(1631,3837251556495415607321),(1634,69827377856572),(1639,382843355748802585),(1640,463922444504735795),(1641,454896551270432809),(1645,68723436593188),(1646,572024229798355023),(1647,3726625148993857298457),(1648,572025876515299353),(1649,68725584339012),(1650,563005484866117705),(1651,572013783632502857),(1655,3837377684775725506565),(1658,103912372183065),(1661,68726724976693),(1662,139104060407869),(1665,1819524072808636460),(1669,66498188942734347585355909),(1672,554003234286264358),(1675,468430992672546863),(1676,53332622876701),(1678,436895897461628957),(1680,69825297096763),(1681,1015908),(1689,1013431426824650909),(1690,123616465476733266517180420),(1696,123709890871453),(1697,563017030409134125),(1699,441403896880578610),(1704,12839492374438441771036),(1708,68725584339004),(1723,3726535066004918345748),(1731,1015860),(1732,139100905013276),(1734,4501505510174121058354),(1735,1783494178157273166),(1739,68726725025851),(1744,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bda2eec5851479 0x317a24ac4950a6a 0xcc437840418082 0x1c9e67a88c68a6b) (w 0x10221fbc75107ed 0x1cfe27889b91396 0x1d0e2c585930869 0x1e2e525828f1a21)) (q (w 0x1cfa343c1c30d0d 0x11d221dc00b0876 0x7410284b10776 0x3f423e84c70996) (w 0x11d63318bb28777 0x12c62bc85830d0d 0x15e6265844111ad 0x6945d385d70439))) (q (q (w 0xd7a2c1c53f0682 0x127431488db0dbe 0x281a2ebcabf087a 0x157c2cf852d02da) (w 0x1cc41fb416d8bae 0xf1e08283c687ef 0x132a137c27504dd 0x184c02f452d8d36)) (q (w 0x159e2b388d880bf 0x18a459683a917f9 0x13bc203432b8656 0x1d8436783788753) (w 0x29543a4877486f3 0x163423944078eba 0x1bc2239c1790c66 0x163619a8a7d0986)))) (q (q (q (w 0x28822ebc53f1329 0x307a314c8a315de 0x107c20c8011006a 0x107e29f89668023) (w 0x208a39fcad91045 0x8c43347a792f6 0x9441247e190b6 0x209c3f8c8230fd7)) (q (w 0x1ff627980a88fe7 0x2016297834d0d41 0x1fea308c61109b5 0x141c35d425584aa) (w 0x36415b45078b36 0x141c25f8363065e 0x13cc0b0882f1046 0x46c41381eb00e6))) (q (q (w 0x36614388250602 0xc040f585a3001d 0x209406c882709e6 0xade16d87fa81b3) (w 0x27aa108c2110ff5 0xd5c5f685c708ba 0xdd44408830897f 0x166421e84bf0762)) (q (w 0x1d6c2b985950b36 0x13cc417813902be 0x209c18081eb0ab2 0x3a06cc82501b2) (w 0x99c41443b197be 0xa1c41184bf8b6e 0x25e2283c8210602 0x6bc0ee87e3130e))))) (q (q (q (q (w 0x3c41181370b46 0x21414384f70602 0x364412850700fa 0xffc55984e080fb) (w 0x57408d810f001e 0xd8410a410f89ee 0x20c44bc85731576 0x3c1438823030e)) (q (w 0x6dc08781370272 0x13dc25187e30a8e 0x364412807d0602 0x1b04150869c80fb) (w 0x24bc1e086610966 0x25bc1a784cb098e 0x9cc074802d0fc6 0x208406c8117023e))) (q (q (w 0x263c3d7410f8ae2 0x1edc0f3814308ae 0x9cc3748845039a 0x3640878117023e) (w 0xa1432e407d80fa 0x2aec1b082d505fa 0x16d42dd8573090a 0x14fc1808457035e)) (q (w 0x61c418410f833e 0x36403e819f021e 0x1f9c446884e80fb 0x1f603e8d8681b3) (w 0x20b2087cae90759 0x1e203ec92b00fa 0x1854599407983ce 0x8560d78aae8237)))) (q (q (q (w 0x209a150c57d1101 0xc8422b81af170e 0x115c0ee8c2b00fa 0xc844138073105e) (w 0xd3e2bf88528643 0x20b42d484cf0fe5 0x115e495828700fa 0x99c41682131045)) (q (w 0xa82109c07d050e 0x84a251c3ad06ea 0x8541d642139256 0xa1c411888106ea) (w 0x133c614830105b6 0xb6e190882700fa 0x99c10b89f50ae9 0x133c18082df185e))) (q (q (w 0xdd4357421780fa 0x85433e8217075a 0x67c342830100fa 0x209c61480c105b6) (w 0x1f426783210426 0x115c6c383211062 0xe1c57383568183 0x1eea0cfc0c106c2)) (q (w 0x6ce61787ed0366 0x22043fb875315a1 0x140441383751852 0xd8c03e84cf0602) (w 0x115c0608365105e 0x318a109c1e7033e 0xd9441783631856 0x67c413883100fa)))))) (q (q (q (q (q (w 0xd8c22b82130366 0x67e46280c18182 0x6ce59982731125 0x3a40d983930fd9) (w 0x67c060811f022e 0x1fea03ec07d08ae 0x2c415407b80f6 0x19bc5fd88288017)) (q (w 0x1fea060c50f0a7e 0x30428a411f864a 0x34c23d80ae8183 0x79c12f82d304c2) (w 0x15a446140818102 0x209427c8b58833f 0x208a060c9890182 0x20a2060c0c10a0a))) (q (q (w 0x28143f141b38cf6 0x85633b882e8427 0x1ec410bcbb11041 0x13942b988b3104e) (w 0x57c03c81eb16c2 0x1e6302800f0272 0x10f2128c2510ff5 0x64c4d142618bee)) (q (w 0x7ec15641938d72 0xab618b8aa684e7 0x28d417b86671951 0xb5414542d388de) (w 0xb6e27984808517 0x1e5a180c4711321 0xc41ce847f0522 0xcfc0a8814b0742)))) (q (q (q (w 0x117421e431781ea 0x6600c88008643 0xc960e181bb0fa9 0x1c621b2c6e31049) (w 0xeb62ab84ff0f02 0x207a22bca810f95 0x12c157445d8816 0xabe03e87ca8097)) (q (w 0x25aa090c1210485 0x15a4065424389f6 0xf1625283c48197 0x2caa165c4f30595) (w 0xe24573447b8712 0x12065578b3288ff 0x192a040c0090101 0x72c59944e181ca))) (q (q (w 0x140614a878a8397 0x146a138c60104e1 0x1a1412445058a7e 0xfbe1f784728493) (w 0x237a00ac0fb0029 0xeac26d44738b92 0x1a0c18687fa8757 0xb3e16787fa861b)) (q (w 0x1fea168c2d10ff5 0x8243fd420b8416 0xb1e16387fa8413 0x1fea16cc2d90ff5) (w 0xb743fd42ff85fe 0xb2616487fa85bb 0x1fea044c0890ff5 0x23c3fd408d811a))))) (q (q (q (q (w 0x20e04187fa811f 0x1fea03fc07f0ff5 0x89c3fd420f841e 0x8a611487fa844f) (w 0x1fea106c20d0ff5 0x9343fd4087810e 0x92e12587fa849b 0x1fea129c2530ff5)) (q (w 0x8bc115424f849e 0xc3e117830e8457 0x3312117c22f0621 0x28a2188c34b0a52) (w 0x49c54845078a66 0x13dc04784288a1f 0x3f400b82028a2b 0x9bc57f892f0e1e))) (q (q (w 0x2e9c29f84350aaa 0x18342e68ce314f6 0x20ec33d88348407 0x146e4548a1884df) (w 0xaac1154555856e 0xaae33285da8457 0xd1c083877d0021 0x25045d381fd01ba)) (q (w 0xefc3bf8ce5125e 0x337a008c8850a7e 0x3f41df86030a5a 0x8ec053873c81bb) (w 0x19a412b40a7847e 0x1b0a083c2f30e16 0x7f62dd84650202 0x11cc4f486c71195)))) (q (q (q (w 0x12d469a879a868f 0x300c1f4876f04e2 0xb740f189f68a5b 0x4c17b41e3812e) (w 0xc1a009c0f9029a 0x111c1e543078cd2 0x129c33944478992 0x2fa40198c988ae3)) (q (w 0x1ac42c9844a8aeb 0x712225c6610d16 0x113c18b41c581ee 0x71e0e380f5067e) (w 0xc5e4d289590d9d 0xeba227c045001d 0xaac263459985fe 0x16de31988a08557))) (q (q (w 0x26f425e84c11299 0xb2413244bd83f6 0x14fc0d244c185a2 0x1856047842a8bef) (w 0x1c8a325c4f10545 0x10c0674673941a 0x20c08e404381a6 0x403386d6823b)) (q (w 0x2be2033c7150262 0x1ec03c467d86fe 0x32ac01e86fa80f3 0x31ac100814d05c6) (w 0x8064c0806f03f6 0x1a2e07682e305ed 0xd601a803f0299 0x2cfa01fc4970849))))))) (q (q (q (q (q (q (w 0x15740b5469d9022 0x5ae369869d15f6 0x214a061c60f0185 0x13322aec0fd0cf6) (w 0x3212357c56d07b2 0x22a403c433f867e 0x40c6bb40798012 0xf461e8890c8d73)) (q (w 0x94612a82e504a1 0x249a172c44114a9 0x26404046c38c1e 0x26619c86f08103) (w 0x21f40d181970739 0x18d44ff46d793c2 0x300c548437d86fa 0x2b8468b894a8dd3))) (q (q (w 0x17244e186ad1142 0x7fc2ed46f18d0a 0x1a40e246fb8c36 0xadc45488fe838b) (w 0x191c5ab838a8e17 0x40c2a0894c8717 0x82c127410383f6 0x21e0438abb056e)) (q (w 0x180c14989291645 0x8241c3420b8b92 0x11431383e0849f 0x10f42cf861d1576) (w 0x193c00680091166 0x3614082188013 0x11632284770cb5 0xbfc2cc824f05f9)))) (q (q (q (w 0x7ec4538bf28433 0x29611380a48503 0x337a17ec6651489 0xba4414861719fa) (w 0xba641087cb0cea 0x53426382fd0179 0xeea17ec60700de 0xf8640a89750692)) (q (w 0x14845b98a171625 0xb4432e447789e6 0x12641a142d18c4e 0x166c1238b8a8687) (w 0x118417e83ba848f 0xd2c06e87e51a82 0x14bc07e8815069a 0x138c0a9825085fb))) (q (q (w 0x23c1ff89c50056 0x129c277859b0c2a 0x29ac401402b89aa 0x166c59e85690ab6) (w 0x107422d852c82a7 0xfa43fc83bd0fbe 0x2421ddc5c90c0e 0x7b407840218042)) (q (w 0x22a40f583b68123 0x13564548bc681e3 0x208c41580dd1051 0x14b60f28c3089c7) (w 0xb6e16d85210879 0xa4511832f0515 0x83431385e10772 0xa641180ab09c6))))) (q (q (q (q (w 0x1c722a0c2cb05b5 0x1a8c15287b1090a 0x12645c242a58b36 0xeb436c843c8933) (w 0x135452e832906e6 0x22a40f58a1901e2 0xdce15b84ff00fa 0x10f21d6c1e50c99)) (q (w 0x13fc0f58a5d0f0a 0x155c2cb85c28bc3 0x2a344d183128aaf 0xc4e31f874b056e) (w 0x19622e1c59b13c9 0x13fc5bd46038c5a 0x29743e485c08c2b 0x185627f81eb0c2a))) (q (q (w 0x19a425a8625164d 0x67c21e461d90fa 0x67e0f589d113a6 0x3c412688f109a9) (w 0x1712312c2b71152 0x90c25385570f0e 0xc842e3424389f6 0xc8627788a508c6)) (q (w 0x233c11683a70499 0x2aec21982850012 0x2e0459680e30b36 0x129c15b865b0c8e) (w 0x5d45df87b08013 0x3a071c7cb1046 0x1ee03d80838106 0x212c42b80c50fb1)))) (q (q (q (w 0x211c0628850850b 0x10ce4728834874f 0x118e41180051049 0x84416e808904a9) (w 0x82a2abc8290f62 0x19d4414895f1456 0x5f4105c6931056 0x7f42da462d9042)) (q (w 0x18b441783410a7e 0x155e46985568c5b 0x2d42ab83bf0331 0x212a05ac53f11a6) (w 0x29dc2da80b50962 0x18b4039882f0a7e 0x82a05aca110386 0x10e421e8821087e))) (q (q (w 0xe9c3e94199957e 0x1a0428b80050332 0x12c41424199816a 0x82e29f85b514ee) (w 0x20bc10581d50f95 0x3ec1a383a48417 0x3be6718cb901de 0x284405a81990415)) (q (w 0x66628e8d46816b 0x2d640f80b51045 0x132a105c48712ed 0xa1623e841f0906) (w 0xba205ac0b5104d 0xdd43bd87e30ad6 0xd1e41787cb119e 0x10e63ed81c70fe9)))))) (q (q (q (q (q (w 0x269212ec25d0709 0x2a440a8814f0256 0xdec6d087231466 0x148420843858376) (w 0x20bc1a38b9909e6 0x24721a3c0b50b36 0x20941a382310cea 0x1a9a118c0b5004a)) (q (w 0xd1e55f862b1812 0x10f4132832d16ed 0x2afc2b383470c8e 0x34ca132c8cf124a) (w 0x13cc29084770686 0x99441743478b36 0xee440c4411865e 0x1f2c0558ccf09c6))) (q (q (w 0x1a4c05a87e3068e 0x2084118868f0682 0x8c605a85a90fe6 0x361a1a3c3770709) (w 0x28042ec43858462 0xd0c123447d8fc6 0x1a4c05a859b09e6 0xdd435d4483870a)) (q (w 0x12c62cd81bb073a 0x156c166838b16f1 0x126421e438b8b36 0x24b2108c21108a2) (w 0x221467285c913d2 0xe2c108882912be 0xd1c1cf82b3119e 0xd143498a010376)))) (q (q (q (w 0x20ac3e584b1066a 0x120c05a83850462 0x2d43f88a111042 0xa6c62f40b59046) (w 0x2d605a881e8423 0x6ac3d9881d0d29 0x1a3c07e82fd0fca 0xbf61678b188463)) (q (w 0x1acc33a892f1051 0x1e9c50c807d105e 0x2d415b88a91432 0x1f8a1a3c8271042) (w 0x22a450c807d0d1e 0xd1e1a380b5056e 0xd1c41080c50f95 0xbf41db4347904e))) (q (q (w 0xbf617f81e506c6 0x20ba132c72b04c9 0x166c55d87cb0052 0x2d41a3854104ca) (w 0x2274010824a8053 0x2441d782190246 0xbfc17e83610412 0x8605a82b700fa)) (q (w 0x2aec01080291041 0x208c05a83470b36 0xa60ee890a8043 0x24601080db1049) (w 0x5cc62184b502c9 0xd3c0db8aef0276 0xfa4429851b0fd2 0x1f4206dc8450c0e))))) (q (q (q (q (w 0xfa415b80db1112 0x211442b885110a6 0x24601080b50122 0xb3c163838711d9) (w 0x24205ac8a91432 0x20a2010c0210fe2 0x20ba048c5830826 0x34743f1809102da)) (q (w 0x36e010881f104e 0x209c6238413018d 0x543884123903e 0x316c0d4871e8277) (w 0x54519812b0e22 0x59607e84a90cf2 0x166c253802b0b89 0x8406d802b89de))) (q (q (w 0x82655f8c088353 0x2cf410481530871 0x25143e542198b36 0x166c59e852f0432) (w 0x86601080db0352 0x2052125c8631a81 0x14bc104824b1082 0x6a43e680fd167a)) (q (w 0x36c2cd80210432 0x6a619f87e281b7 0x7f206dc0db1045 0x209459984810a7e) (w 0x17fc41741fd8386 0x18040fe83411666 0x160c209887083fb 0x209c0fe82ef10ee)))) (q (q (q (w 0x36c3f580db08c6 0x28dc2bf85b083fb 0x68443f801b123e 0x12bc20681cb0236) (w 0x20e4300882f0a7e 0x604219827d106e 0x8434081fd107a 0x2e8a00dc82301b6)) (q (w 0x36e2e4847307e6 0x3a08dc01b1b0d 0x4e409b8251041e 0x28044b741a191a6) (w 0x6840ae80e9022e 0x1a4c04784f711a6 0x15e4077868682bb 0x2abc2328a371662))) (q (q (w 0x5743e5845703aa 0x1a4c20688270e7e 0x20ac00d80210236 0x3be0028825103e) (w 0x1ca08dc17508f9 0xac3e5415d8036 0x46c6c3402b8042 0x50c0a9811b903e)) (q (w 0x6c010815d0056 0xc0c01d402b81de 0x187a01dc6810936 0xac23140ef83be) (w 0x6c1338c468057 0xa1200dc8230056 0x19d4015c82f0e7e 0x59a055c0ab0f96)))))))) (q (q (q (q (q (q (q (w 0xb1c476415d85b2 0x2aea0b3c1e5076a 0xf44106843d0b3e 0xaaa0d0c2b71702) (w 0x20a42dd8485155a 0x7cc0db81a1188e 0x95435987e30f4e 0x22b4047851b09ee)) (q (w 0x841c787cb104e 0xbe20d0c01b056e 0x146c12a86b30d22 0x209c456873f011e) (w 0x2ccc011838f0f96 0xadc01081a1104a 0x11cc36d40238036 0x17241e38a89081e))) (q (q (w 0x311c41481bd1466 0x20ac07e81430156 0x1fc11640ab904e 0xadc23d8255049a) (w 0x8e055802280ff 0x8c3f580091669 0x27f2004c01b0042 0x23c28481eb0802)) (q (w 0x2600488228047 0xadc2cc824f00fd 0x12ac0f8407f85fe 0xd5c323865b13ce) (w 0x1fc1b1807d0a1a 0x6c00482b705fe 0xf5c1d840098042 0x2eec11483fd0a2a)))) (q (q (q (w 0xb340c9843c8037 0x18fc41381c3157e 0x209a010c81f0012 0x244413407d8c92) (w 0x8640f80210092 0x84024c5c30fd5 0xb3413040218012 0x15cc4f2407f8c7e)) (q (w 0x1214417853f0b62 0xadc4138a8d0a4e 0x324a048c0210012 0x242055c7b100d6) (w 0x8600480210626 0x2a7441384bf1041 0x84039882f11a6 0x121c10140918012))) (q (q (w 0x99c4af882908ae 0x209c3e588210e7e 0x20bc0488a9d103e 0x133c010800900e6) (w 0xb2411382528123 0x72e1b2882e8343 0x175c41241f18122 0x209c40f81f10122)) (q (w 0x1fe4d1807e8123 0x29020f8c2b70c7e 0x2a340d7882f090a 0xadc413850d00e6) (w 0x84004809105fe 0x6bc0c4803a8123 0x9434081810326 0xca425086530c2e))))) (q (q (q (q (w 0x10845e08289065a 0x268c13f86530982 0x99c571843d0942 0x1d2c2e18073105e) (w 0x24401080090c7e 0x208c00480910626 0xe7c2d9839c8043 0x17e110805e8077)) (q (w 0x2b92048c1b50f45 0x25543cb418183b6 0xce4344880c8313 0x1b1c158871e83fb) (w 0x368401d420392ba 0x18c36386cf0952 0x52c0a881270256 0x2c5c3d8403b837a))) (q (q (w 0x28e2106c22f0fc6 0x5d641087e302ea 0x3b4381805b0d8d 0x1d84657803b1b42) (w 0xee56b833d03aa 0x1d620eaca1f0c51 0x83e518817d15de 0x37c2648c6b0795)) (q (w 0x4d44aa80030966 0x1be40d1803d1886 0x14f41e540df8e92 0x257417184c918d6) (w 0xe00180f30966 0x3ce0d385730d75 0x25c201cc6cf0072 0x4160fc81050daa)))) (q (q (q (w 0x83c1ba80df0071 0xbc07940399666 0xdd401c823d0062 0x1bfc0488a3102d2) (w 0x83c00181050d9e 0xddc1bd87230386 0x209c0108da10e92 0xe40008224805f)) (q (w 0x2fba01cc7150e46 0x118421e81d717c6 0x16d411b8bf103e6 0x4940d1803107a6) (w 0x69c09a84f70042 0x16d42dc8bf108d2 0x5a401c86bb0ae6 0x34740018a311042))) (q (q (w 0x1be439283750386 0x1c8c37f8da10e92 0x1824599837706f6 0x21aa001c0210c26) (w 0xc41240399782 0xdd401786090072 0x2772001c0211666 0xd52017c0211782)) (q (w 0x209c0e183a11612 0x1f2a01cc6bb0ae6 0x256c39a80390006 0xe82001c37706ea) (w 0x361c19e88270386 0xec41340038006 0x2a7409140398042 0xe4304802f0f1e)))))) (q (q (q (q (q (w 0xbe010838f1666 0x2ccc0638017104d 0xdd4001802f0042 0x207c5f387e28007) (w 0x15cc2cf8d19087a 0x209435d8abf005f 0xe6413882f1666 0x10c2001c3750006)) (q (w 0x1c8c53b8c890a0e 0xee0e183a1068a 0x37e4108a9d1055 0xea079c6090c26) (w 0x209c001837706f6 0x7d468b825c8077 0x48e350821d0cbe 0x122402c86c307d5))) (q (q (w 0x28943d8823d091a 0x48c197834b12d2 0x4140fe8963146e 0x1f8c40f83751056) (w 0x2f0429f895d0d1e 0x3cc01083750d52 0x82c52940598042 0x87422481f5074a)) (q (w 0xa345d38d590d4a 0x141c26940f38a7e 0x6f451f8aaf14ee 0x4d6157881e8247) (w 0x5a601081238246 0xe001803b00b2 0x15fc44181950901 0xe4138003104a)))) (q (q (q (w 0x2e9a01dc4490631 0x132a02cc53f057a 0x68e29f841f074a 0x1a8434f85490631) (w 0xc1ba88ce834f 0xe0018025104a 0x209a0ebc8cf1049 0x83e001820b96c6)) (q (w 0x19943df84d10be1 0xbc426384cb0cc2 0x1b0c11c823d1602 0x257408281fd144a) (w 0x2a64010882b0a7e 0x83c01c882702d2 0x132c20b81a28433 0x8e411e80f305e2))) (q (q (w 0x4140fe8a250d86 0x20ac0d1c53f12ba 0x842b9853f0b62 0x86441381691782) (w 0xda201cc20f0072 0x40c55d87e306de 0x2afc33a8829103e 0x2afc0178d870042)) (q (w 0x866413802f905e 0x2741454221841e 0x20a40f987b10c4e 0x16ec36182390382) (w 0x4140fe81a3144a 0xd9c29f895d1056 0x2aec4f2868f0fc6 0x840918021103e))))) (q (q (q (q (w 0xe1c55e8602820b 0x15cc2d88485103e 0x167c2d0843d0d6a 0x82c413853f020a) (w 0xe601c80030442 0x14e17580530455 0xe600280391049 0xbe002802f1049)) (q (w 0xbc29f834b0439 0xbc0b4802103ea 0xbe01c820f104e 0xbc00184110735) (w 0x10f201cc005104a 0x233c1c58105806e 0xe6c0d78a011862 0x166c349838f073e))) (q (q (w 0x1fcc001802f0072 0x1ca001c02f0b52 0x19d459e84770dce 0x166c132820913ca) (w 0x48e010882f0073 0x68e2cd82cb0ff9 0x1f940a982311065 0x8260a1813483e7)) (q (w 0x75a105c003103d 0xb6a0ebc02f000a 0x68c0fb80a9166a 0x2a62cd84f30686) (w 0x166c41e81f30f99 0xb540a085448347 0x2a40d183870712 0x48c01080390d02)))) (q (q (q (w 0xe6091868f0b86 0x126403782a50879 0x166c0a9852d1042 0x13bc2ea40a985aa) (w 0x2a43f1817501d6 0x166c1058387055e 0x75c01080390412 0xbc0018005104a)) (q (w 0xbe18d80208007 0xbc01080531781 0x2e9a001c00300a7 0xd040fe85f70076) (w 0x17344138675105e 0x8d41f3841a8077 0x163466d844d14a6 0x356415d8d9714fa))) (q (q (w 0x197c62541418682 0x50438f81a70312 0xd0414682bb056a 0xaec15a803a8283) (w 0xee6c380210006 0x16ec53884870cad 0x1e2402c839714ee 0x1c8c36587250ed2)) (q (w 0x209c02cc53f14fa 0xb0415a82bb0076 0xee2e680030042 0x131417884d10475) (w 0x1b3433280a1183a 0x14fc4ae85ef1a22 0x1d62050c295051e 0x29dc2dd8a310912))))))) (q (q (q (q (q (q (w 0x2843918a610382 0xc00f882b01e6 0x7e29f80210562 0xec10c85cd02d2) (w 0x5b4410403b904e 0x20a441787e30c72 0xe3c68e80a19056 0xec4138d870042)) (q (w 0x1da40e18a7081e7 0x160c44280111556 0x14fc0aa805914fa 0xaec15a82c1000a) (w 0x16626182fa8023 0x840798011104d 0x19aa008c03b0006 0xbb441585c9097a))) (q (q (w 0x286c10e894d0d2e 0x14fc010801f03f6 0x7c00b8134803f 0x86441380050042) (w 0xbc231803b0022 0xc159807e8023 0x118c008801f8c7e 0x282c02c87828023)) (q (w 0x37a017c34103f6 0x209401086130bc6 0x4602980108077 0xe3c6c386b90141) (w 0x170c69180210b9a 0x2092029c4630022 0x16600880250246 0xec43b867510e1)))) (q (q (q (w 0x16402986090c1e 0xee00880250042 0x6a40a081531041 0x4401d80031056) (w 0x189c59640538042 0x1a8c2b4810480b3 0x1ec4606811b0356 0x14c03fc59b0d26)) (q (w 0xc160838f0076 0x1fa029c0110042 0xb041c7803b005e 0x14c00880030042) (w 0x170c415401f803e 0x44010801f0c12 0x233a00fc0110fe2 0x2a40ba402f8072))) (q (q (w 0x4d4104881f1576 0x166c010802f081a 0x7c0088025104a 0x6bc0f680e28073) (w 0x207c4108153166a 0x9400f88250042 0xbc10480390022 0x44012801f104a)) (q (w 0xe60248010805f 0x277441e80591575 0xe4017860917de 0x9400f88250b36) (w 0x8400182b30022 0xddc31440039046 0x7e0fd81068023 0x25f45778a1f14a1))))) (q (q (q (q (w 0x25fc010c1bd0a0e 0x139a017c1bd00de 0xe61f18415127e 0x19436782070f2d) (w 0x52c0a8812b024e 0x287c008403b8952 0x86c1ce88210522 0x20bc0e183411272)) (q (w 0xc14380030cee 0xa008c81f104e 0xa024c82f0cee 0x1e42044053850e) (w 0x1f8a02cc4ed152e 0x21ca03fc827037e 0x106a050c8771142 0x86c0ea40a99522))) (q (q (w 0x22cc46e8a6a81bf 0x1b4c275869d02d6 0x1a8435f882a81c7 0xd340e1839d06ea) (w 0x209c3f1881f0a8e 0x137c1f180e3105e 0xc33b801109d6 0x1dd424282d08023)) (q (w 0x12ec35482711052 0x3b40a540f38006 0x139c3dc81251522 0x1e4c07983e30072) (w 0x287c3ae87310e92 0x1f2c0de8aef0a0e 0x20bc01cc82b1042 0xadc00186770a36)))) (q (q (q (w 0x20405140f39576 0x259421b808903ce 0x1e402c87b1009a 0xe40e684ed152e) (w 0x20bc55d88210fc6 0xe6001867701e6 0x284026c07f0f95 0xb344598631026e)) (q (w 0x29ac1f180e3010e 0x29bc19184df16ce 0x97c01c84eb0cf6 0x4415b8abb104e) (w 0x37a008c0030cee 0x70c629837706f6 0x208440f83410073 0x7c433b882f00b3))) (q (q (w 0x4441380031586 0x311a008c003050e 0x20600180110cf6 0xc561867b1425) (w 0x33ea008c0110102 0x91a040c25914a6 0x39427485c3006e 0x122008c0030022)) (q (w 0x114204403780b2 0xdc55d82d513ca 0xc2768a9716c2 0xbc00840378f96) (w 0xde02480371042 0x18c441588a11051 0x137c5f783e30d6e 0xdc2758ac30cf6)))))) (q (q (q (q (q (w 0x1f9201bc0030022 0x1f5a022c7ef0186 0xdc41340878186 0x1bdc3a7403780a6) (w 0xe7c1bd867e80a7 0x10d43ac8aab0742 0x287c2838aa115de 0xd0419d881e8143)) (q (w 0x19ec41486110d22 0xc01b869309d2 0xc14380110092 0xc01b80e51042) (w 0xde08c81808023 0x28e30287a502c1 0x442cd8059104d 0x28a02cc049081a))) (q (q (w 0x13b40d78c2f0112 0x1e428d8ad30147 0xc3e588ad09da 0x166c413838f0ae6) (w 0x15440940df8022 0x6f41e28aef0a0e 0x85c3d880df00fe 0x10fc2cd8573104e)) (q (w 0x442d0859f087a 0x16415b8049081a 0xddc10d862880b3 0x1fe1a08c5306f6) (w 0x1fe03f8ad10fc9 0x53c076812b0289 0xa1a06fc1bd02a2 0x20ea02cc00300b2)))) (q (q (q (w 0xdc33d832f09b6 0x10fc050807f0f66 0x16d429785b9091a 0x10f402c86130ae6) (w 0x13b400885a10b3e 0x2aac1d040378006 0xdc3e6407f8682 0x1d643c4856100fe)) (q (w 0x167c21e843f0e42 0x14cc2dc84870b42 0x442b980590b6a 0x1b7c1ac40378092) (w 0x77426683df08b2 0x13b43f1807f8232 0x16842cf843d0006 0x16e42428ad1081a))) (q (q (w 0x442b985b50a5e 0x10c23f80ae8143 0x784021c09f019e 0x2843e287a905be) (w 0x2b44242848d006e 0x167c21e85730b72 0xde02480110b42 0x5bc12f8ac505ad)) (q (w 0x27c2b68119030a 0x70c3d987e5094a 0x6bc21e8bb1036e 0xc943e6409f8ae6) (w 0x1fa04fc09f0143 0x1fe2b681190e8e 0x10f400184ed0eda 0x2be00885a10b3e))))) (q (q (q (q (w 0xb7c02140cf881a 0x6dc3d487c5094a 0x6bc04f80cf1762 0x19dc2cd8573006e) (w 0x442d0859f087a 0xde00182870006 0xdc3b080210091 0x19ec00b402180b2)) (q (w 0x133c01b81bd0042 0x166c41380590006 0x19dc3ed40178022 0xde047890e8043) (w 0x10e010884d09da 0xdc02cc0171041 0x16842cf843d09da 0x13204fc0030022))) (q (q (w 0xf3c24e842301c6 0x10c04f87cf09d6 0x10f42cd80030cee 0x5c00885a10b3e) (w 0x1abc06188488087 0x2b443f3404d8232 0x10f42b9804d013f 0x5c00885a10b3e)) (q (w 0x5c419800309da 0xd044cd404d8092 0xaec18c81a4819f 0xe741d0837b06ee) (w 0x10fc02285470186 0x1341cc80cf0cf6 0x16842cf843d09da 0x11602480030022)))) (q (q (q (w 0x1f940fd85470505 0xe6425d804504de 0x167c21e84ed009a 0x12400180110b42) (w 0x8433d8086808b 0xc00b87cf09d6 0x8602180450f9a 0x10f42b9807f013d)) (q (w 0x5c00885a10b3e 0x20a2022c00309da 0x19ec1cc869109b6 0x19dc0218049008a) (w 0x167c21e802109da 0x11600180110b42 0x11433d8ac117dd 0x16842cf843d0006))) (q (q (w 0x1f2c01080430022 0x10e0e187568043 0x282022c1c31065 0x10c02284eb0732) (w 0x56404d89048087 0x10941ff84dd054e 0xe64617808b093e 0xc27680af079e)) (q (w 0x442d0859f087a 0x113c2124045835e 0x38c089812109ca 0xf3c3d487c5093e) (w 0x1f3c0e081b709d6 0xc0108043008a 0x16842cf843d0b36 0xc14380170022))))))))) (q (q (q (q (q (q (q (q (w 0x3a44848150802f 0x16e42978485099a 0x13ac00b85730b6a 0x16842cf843d079e) (w 0x6f402c80030022 0x442cd8827002e 0x5e049885a8023 0x16e424384170ee1)) (q (w 0x10e00888308043 0x29341cf40458b0a 0x1263ac8ab51a06 0x199c08583ed057d) (w 0x130c13482f30cc6 0xcf425483a1174a 0x1e6421a85b50092 0x28b42dc84870eb2))) (q (q (w 0x60c1db404982fa 0x2bd404b88f902ae 0x77438587c10112 0x207c026c8a9056e) (w 0x1cda02cc5b9090a 0x185c3eb8375077e 0xdac5a488c712d2 0x1643e687a90fb6)) (q (w 0x121c29785050092 0x1142dc85b5091a 0x60c0ab40598086 0x22041ba88f902ba) (w 0x20d4454870b10b2 0xb7406980970816 0x12343db808903b6 0x1f442c285b9090a)))) (q (q (q (w 0x8202cc04300b2 0x31441140218b0a 0x1614427405980b2 0x164410407f8022) (w 0x21e0f3813e80b3 0x22ec3fa808905ba 0x14143e287ab0fca 0x124242848d090e)) (q (w 0x1142dc89790b6a 0x16ea022c0590086 0x8400b80bd090e 0x544032805d02fa) (w 0x164008804518da 0x860088a56802f 0x4442d825b0fd1 0x20d44548086808b))) (q (q (w 0x1edc04482dd008a 0x842dc8485091a 0x4442d8bab10b2 0x19424a40218fd2) (w 0x1f4463681c902a2 0x5c42d87e90042 0x211200bc0590022 0x4402c801701b2)) (q (w 0x1cfa010c1c3002f 0x116010881f0e16 0x207c15b82410099 0x16142d88485091a) (w 0x11402181af115a 0x863e58021002e 0x20cc29f870b1099 0x1c2c120884c808b))))) (q (q (q (q (w 0x22a4022807f056e 0x213c3e781c31066 0x5c0d780110042 0x1db44118017037a) (w 0x102c0214017802e 0x2941ac810e8043 0xadc38581dd105e 0x1f2c00b8a11103e)) (q (w 0x1160218021115a 0xaa024c0c71425 0x5c50980490d26 0x31a015c04501fa) (w 0x10c50987e31756 0x5e41180170056 0x20a2015c2ad1469 0x61c41780c70502))) (q (q (w 0x2332022c043002e 0x2082024c9c30ed6 0x123c17b4045808a 0xf342c0404d85ea) (w 0x1e340fc8a530e9a 0xce42b08cdb19a6 0x1a1412c82e119f6 0x1cfa02cc5330a86)) (q (w 0x1fe41685890ce2 0x209a043c52b0875 0x6bc185407f80fe 0x10f42508b730b8e) (w 0x1fc278864b010e 0x20b4297866d105e 0x24e45f84528113 0x195204bc5530d05)))) (q (q (q (w 0xf3204dc3e707da 0xf04380409f803a 0x2be1c887d08143 0x103448c81af02a1) (w 0x31b44e68097008e 0x19c4336882f015e 0x10f425085c703ca 0x1fc278864b010e)) (q (w 0x22440f852f105a 0x21e279819e80ff 0x20b4057c0c1103d 0x31aa03fc08900fe) (w 0x298411e40898d92 0x2f8453584e0817b 0x1ea062c4ef0e72 0x43403d40cf8222))) (q (q (w 0xa2069c15f02b6 0x34c09b88f900f6 0x34e279840480f7 0x36610f85010479) (w 0x208a071c08d0859 0x19bc3e58829027a 0x1fc40f8671008e 0x251c41740f3905a)) (q (w 0x20ba082c66d1062 0x41203ec82300fa 0x41641680f300fe 0x19bc41180fd1261) (w 0x1f2c416807f0ce2 0x43e023881e820f 0x19b42d4807d01e5 0x38a079c82d0ce2)))))) (q (q (q (q (q (w 0x1cec04682dd019a 0x1aec0f7830f0096 0x129c2cd8b3513e6 0x1a0c206804702a6) (w 0x209a025c4f50aee 0x41c082804b01e6 0xd04505404b905a 0xc3440f882f1052)) (q (w 0x13e4060866d0cde 0x12e03f882d0096 0x1a7a03fc4d70759 0x23634288971236) (w 0x26d2060c5030a75 0x59a066c3870746 0xb3c4e040e38aa6 0x154c07183870712))) (q (q (w 0x3ce025882481c7 0x19c441a8511012d 0x20b40a1804b081a 0x11c3388834820b) (w 0x208a082c82d020a 0x207c416809709fa 0x172c0794105820a 0x44607e8392820f)) (q (w 0x44441880e30fc5 0x25c2068511020e 0x20b40a1804b008e 0x41440f80f30976) (w 0x38e338882c812f 0xd74082c9351059 0x25e04b81bb01e6 0x25a005c00b1059)))) (q (q (q (w 0x2ea083c0f3127a 0x6e43f187b10aca 0x2ee0d784fd0362 0x209c05d872d029d) (w 0x2ec29288228177 0x20b402581070016 0x2e04b806f01e6 0x1f205dc82d021e)) (q (w 0x2ec0a1804b11c6 0x11c187851301c6 0x25c0a1882d0016 0x11e124879c8017) (w 0x1f2a03ec29b0be1 0x20b4057800b8016 0x2be2d58778812f 0x2ee28588b90bcd))) (q (q (w 0x41459985f5012d 0x38e418804b104a 0x142c2e085970175 0x77c36c8d4103be) (w 0x3ce2c18b328177 0x209c07983711059 0x25c0258825020a 0x2ee28580ba81e7)) (q (w 0x2ec1b886b31935 0x47c04b834101c6 0x414599800b01e6 0x2e0258825105a) (w 0x12e1f6805d0839 0x5440a5850f0e3d 0x64419340978132 0xce41708a3d0702))))) (q (q (q (q (w 0x1042f740bb8d0a 0x282420d40418bda 0x62a071c3090eba 0x177c3d840f38f5a) (w 0x9c17a41058fc6 0x3ce0a380f2820f 0x534087c1951505 0x140401d411182a2)) (q (w 0x233414b89fe8077 0x339c58f818f1386 0x2641f4860707de 0x2ecc37841138016) (w 0x154407186690562 0x3e407a86e91a6a 0x2c7c089875d086a 0xfa430383ef19ce))) (q (q (w 0x1ab2071c00b1806 0x19dc00b411b8896 0x14bc33a8930823f 0x19dc41180fd05d2) (w 0x2092090c40d105e 0xd6c00540438086 0x2192090c121105e 0x1bd2091c87b0022)) (q (w 0xa7448a412787ea 0x2b84440853302f2 0x161405c8ab7088a 0x2f1453c413d8d0a) (w 0xd2c30d8cc4827f 0x48409e88268283 0x51e2428c40828b 0x412022c0451045)))) (q (q (q (w 0x1fa082c1e503da 0x2aa03fc65b0e82 0x1a3c3f1807f095a 0x414524882301fa) (w 0x19f440f40ab856e 0x484412882b0156 0x292441140ab828a 0x207c082c10501fa)) (q (w 0x51409088250222 0x48467080ab00de 0x4b42c881268157 0x33ec48d82b08243) (w 0x2ae09080aa824f 0x4864218011106d 0x2ac0a2c0430015 0x6f418f814e82a7))) (q (q (w 0x55609688890afe 0x10f41f2843f164d 0x27942b9859d09b2 0x554413882b0e96) (w 0x188c09683f51062 0x29a055c1530156 0x5c1d340a783f6 0x209c20682150016)) (q (w 0x1f8c23083e082a7 0xba4297856b1812 0x103433b882301fa 0x20bc00580ab0c0e) (w 0x287c024415382a6 0x33740de85850a0e 0x63c04c81558d0a 0x5660a980ab02af))))))) (q (q (q (q (q (q (w 0x122c50f87bf0291 0x14cc09f80808293 0xb8466d8cfb0562 0x1d7418480a8827f) (w 0x5045d685330136 0x3b407c80fd19ba 0x2c30386850292 0x3f466e813f02aa)) (q (w 0x181c342814901da 0x54c0ac809b8016 0xe0c4ff40a98156 0x5e4249413f8c6a) (w 0xfb4025875f163e 0x1c7c3b486cf0e22 0x2c09f86070e46 0x4042c981268097))) (q (q (w 0x209a080c339147a 0x37441140a98152 0x6bc3458a49040a 0x44403280971522) (w 0x26409f871f0e12 0x2a44128105031e 0x1bc2054c1530156 0x17241de843d0a32)) (q (w 0x3440078205015a 0x78c06a868b16fe 0x2a443f282dd095a 0x6bc0d8881d0e12) (w 0x25c38f805500ca 0x55c41c813f0222 0x2c3038099031e 0x20ec0a0804a812f)))) (q (q (q (w 0x26c41a867b0202 0x3f407c80f501da 0x54c05580a9012e 0x25e0f28a488097) (w 0x3282025c04b0289 0x2c30381bb0076 0x62a01dc0ab0096 0x1b3c54883ed08e6)) (q (w 0x62a04dc71f0e9a 0x2a63a686cf07da 0x26e303809b0e45 0x26c2808383073d) (w 0x2dbc198800b0c0e 0x3b407c80fd0376 0x34619e8b6e815b 0x2ac025803b015a))) (q (q (w 0x1b8c436403b828a 0x1d3402e818a8097 0x176383870d0d82 0x17c44f0803d0421) (w 0xbdc3338669180a 0x2c1f48607040a 0x301410885f0815b 0xbec17b834b0cce)) (q (w 0x4032841b003a 0x2c04c83e90c0e 0xd2c0c68106803b 0x7402e80ad00cb) (w 0x141f480990776 0x1f740058c030c0e 0x1f42c7401d93f6 0x269c33284b508e2))))) (q (q (q (q (w 0xfa430389d713c2 0x25202ec00b1806 0x17409780f307ba 0xfa44fd801d01f2) (w 0xec0058607000a 0x29cc65f401d8156 0x65c690403b83ea 0x2a5451c807d946a)) (q (w 0xec1f6879d029a 0x2c303806f01b2 0x291204aca950376 0x2b63ce82f50cce) (w 0x17c36a8317013d 0x5ec530874d14da 0x2a542ef83370dd6 0x1bc0a6803b015a))) (q (q (w 0x29fc2e884410c0e 0x80454a807d0016 0x53401d80d9015a 0x2c04a860700de) (w 0x124c6a8895c80fb 0x17c36a86c70316 0x1c7c3a687690eee 0x1a6429a8207072e)) (q (w 0x29fc220807d038e 0x80454a80950ba2 0xec06c80ad101e 0x2c303806f029a) (w 0x2c021806f0222 0x26a01dc01d0156 0x181c03780d90bba 0x289405e407d8016)))) (q (q (q (w 0x1aac291866a812b 0xb1411e85eb0bd2 0xfb41ee80070e52 0x25434682e101fa) (w 0x1bc07c80ed01b2 0x17a04fc00b0c0e 0x1d3c360872f058a 0x3484669818b0e8a)) (q (w 0xb8404f85d10b5e 0x3f403e81d3012a 0x1bc06c80ed01f2 0x363202fc00b0c0e) (w 0xe0451e8aa70a46 0x1a3417083ed000e 0x28f43688742800f 0x174453f84410256))) (q (q (w 0x3f40a7809b000e 0x1bc06c80ed01f2 0x2a2003c00b0c0e 0x181c51287231302) (w 0x3e407e806f0016 0xb9453f407d81da 0x27c2c585930ba2 0x17c00381b9147a)) (q (w 0x181c03780d900fa 0x66c56a40078016 0x62c2f586ad0d56 0x1b44179874f0cc6) (w 0x2fe411d85cf04d6 0x1c0fa8529197e 0x181c03780f901fa 0xcc45b740078016)))))) (q (q (q (q (q (w 0x7d415d8cbe80bf 0x364003805f00fa 0x1e037800b0c0e 0x4442d86770245) (w 0x17e07e800b104a 0x216c04b886f005e 0x209409080110fee 0x2c00380f501fa)) (q (w 0x289415a823c805f 0x1bc005860700fa 0xc7203ec0ed01f2 0x3e4017807d0662) (w 0x17c01382f2805f 0x7d42948cbf04d6 0x181c01d8007005e 0x74037800b0156))) (q (q (w 0x208c6518352800f 0x14dc0258b15035e 0x15f421a80e314aa 0x1214002806f19ce) (w 0x182c220861d0ae6 0xfa430385d108b6 0x4b402e40278016 0x2ac00e8007004e)) (q (w 0x16b43c840078f96 0x33742998ab5119a 0x172437d401d8d0a 0x340c0bf808c804f) (w 0xdf40898759003a 0xfbc58f8ce7112e 0x2c303800507d2 0x1d4057401d8682)))) (q (q (q (w 0xfa44eb89e106da 0xbe0058607000a 0xbd401dc0af19a1 0x181c00283e9130a) (w 0xec10e404b8016 0x141f4801918ba 0x12c06b800b0c0e 0x2cc20c405d805e)) (q (w 0x248a02fc48b0a86 0x232037c68503d2 0xfbc673811302ee 0xd040058607000a) (w 0x184c02c82b080eb 0x43c26c40598016 0x1644518991060a 0x142c3857d1792))) (q (q (w 0x1c8a03ec00b0c26 0x184c002858700b2 0x36446640598016 0x2c7c203808100da) (w 0x1bc2040c00b0c26 0x16404081fb19b6 0x339c1f78b1f0eb2 0xfa40058613000a)) (q (w 0x1dd44d586bc80b3 0xfa400580050632 0x101a040c7250e9e 0x9c188806f00da) (w 0x339c1f78b1f00b2 0xfa40058613000a 0x1662c2876a804f 0x1b6170833705e9))))) (q (q (q (q (w 0x2360a5803102a1 0x1c7a04ac6e1105d 0x17740a581510276 0x1b6a04bc0fd037a) (w 0x5440468637002a 0x6f405c8a3300b2 0x25e04a80fd012e 0x207c05f82b706a1)) (q (w 0x209c27780e5094e 0x2094415882107fa 0x2c0218007012e 0x52c0b28150812f) (w 0x19dc42280fd0376 0x314413409b909a 0x26c4178ca10566 0x25c003840b104a))) (q (q (w 0x198c0264097828a 0x18c435586b100b2 0x25a026ca9b0b0a 0x1c41040978fba) (w 0xbec0ff89508137 0x20ac026809f8692 0x207c13c87e2809b 0x13604f804d104e)) (q (w 0x34402680fd1045 0x10c04b809b0cee 0x72c417800b099e 0xf601e827a809b) (w 0x25e07e808912a1 0x299423380590e3d 0x6f42ee8ab7147e 0x147c04b853d0a62)))) (q (q (q (w 0x166003882301fa 0x129c1d4832b0b8d 0x25c277852f1192 0x208c07e881f104e) (w 0x102c02cc67700b2 0x25e415809b009a 0x1edc27786e504ed 0x17e204fc7e910a6)) (q (w 0x14d404f80a98376 0x2ae33b81c71332 0x241c0a7803d06f1 0x27c03481d10582) (w 0x25c05580fd01da 0x26c02c8677038e 0x27a01ec04d1056 0x1661bf8a750f8e))) (q (q (w 0x133c005803d0085 0x9d42f28828807b 0x208c07e867505f6 0x1340fa800b0cee) (w 0x2a201ec82f007a 0x72a026c6791406 0x14f4528403d807a 0x2e451888171512)) (q (w 0x311c2e483c7037a 0x2c2f186751052 0x10c01e86771046 0x1f8204bc6e30016) (w 0x1bf4410409b8006 0xc1c0388972813f 0xe0c111407181fa 0x18cc2c989f10d62)))))))) (q (q (q (q (q (q (w 0x1c5c3a8807101b6 0x28cc36786c50e1a 0x3f40a8808d002a 0x208c26781b10016) (w 0x4a400540a9813e 0xc5c07084468157 0x1c1c38686c10e9a 0x11ba038c0fd00e2)) (q (w 0x270c2db846b0ed6 0x7fc0cc80770d1a 0xbd426481cf0cd6 0xb8c070868b12ba) (w 0x18ba03bc5c901fa 0x36c3198d510b26 0x1b1438b87730ea2 0x1c403b86cf0d8e))) (q (q (w 0x52c0a8808d002a 0x27e203bc00b01fa 0x2c07e80350aea 0x196c25587ba815b) (w 0x18c418a84c1018a 0x1bb4654802b05a6 0x46a015c5c91042 0x2b401586350706)) (q (w 0x1dc0dc8951078e 0x3f426780ab0152 0xae1b2809f1046 0x270c48f898b0be5) (w 0x257426485390a96 0x18d42f7407781c2 0x2c436786650e46 0x2343b0823300ee)))) (q (q (q (w 0x1b40b18b3b02a2 0x6c4005860901fa 0xac1b2809f1046 0x32ac48986c280ef) (w 0x224635868b0266 0x1dc0fd85c919de 0x208c07e816300da 0xac3048365013e)) (q (w 0xe0c44f406d8016 0x1de3048635043e 0x31ac17d82e105a5 0x3f4036895103f6) (w 0x1dc1b2809f1046 0x10c005802b0c12 0xae0058365099e 0x54403082c31941))) (q (q (w 0x2e8c31983f280c3 0x6ec030406d8082 0x18629a871b0e52 0xd4522899d0be1) (w 0x110c33382e30d9e 0x1c8c365870700c2 0x29cc65040618a6a 0x1d54036406180c2)) (q (w 0x1b638d87130e46 0x21a203bc0610055 0x1c9c42a40898aba 0x1dc04486e50cee) (w 0x27e203bc02b172a 0x2a7c01a814d0066 0x133c29a8cb700da 0xce2e4800b0056))))) (q (q (q (q (w 0x1d3414983c90bb5 0x2dbc2e4820705e2 0xac03b803301f2 0xce003803d012e) (w 0x1b201ac5011941 0x1842e480ad196e 0xcc07e80618cf2 0x25c01584cf006a)) (q (w 0x21d2019c03d000e 0x182036c02b11ea 0x1b401280fd006a 0xac00580330ac6) (w 0xce003803d012e 0x180433b867510a9 0xd601e800b0066 0x54400a803100e1))) (q (q (w 0x6ec030c0fd0296 0x1c04b802b006a 0xf400580330c02 0x208407280588067) (w 0x13201ac02b104e 0xd6015803501fa 0xac01a88f51049 0x1c01e80970066)) (q (w 0x21bc072885a8067 0x26a01ac011109e 0xd600580350cee 0x1ddc3cd8d510c79) (w 0x1c8c3928041062e 0x17241e380ad13d2 0x6ec03084a90c02 0x3f40058535038e)))) (q (q (q (w 0x9da020c02b006a 0x21bc2b587c309de 0x1f843fb8999109e 0x3f40e380410006) (w 0xac01980350976 0x2c01e8007012e 0x87c68886aa8057 0xac41740338c6a)) (q (w 0x2c021813d0057 0xf6001885a806b 0xd4015800707b5 0x63c02b86d0806b) (w 0x12406f843514ca 0x2adc2ee85070a86 0x33740de80b90b0a 0x1c01580350d0a))) (q (q (w 0x16e201ac00b0086 0x4a020c57b08b6 0x11d45d64013911e 0xac1ed8034809b) (w 0x18645474035800e 0xadc32d40578f7e 0x2094072882280b3 0x1a3c03f87e280c3)) (q (w 0x207c15b882b00c2 0x1c4108827094e 0xc82036c0350056 0xadc3f1865d03ca) (w 0x27e41024071894e 0x10ac1dc83e312e2 0x15400a8c0f138a 0x44400580fd094e)))))) (q (q (q (q (q (w 0x26438f87090e2a 0x194412813f09de 0x209c410806101fa 0xd4015800700da) (w 0x1b61fe8350802b 0x5600580150085 0x1e6c36783f10215 0x1de3928723060a)) (q (w 0x207c03fc9bf0fc5 0x208426788270fe6 0x1c00a829f0016 0x86c14c4015806a) (w 0x3e41a081bb1542 0x31ec015801501da 0x338400a4035802a 0x2b8c52c40158056))) (q (q (w 0x512044c67b1816 0x18200ac035002a 0xfec41e40358d1e 0x17ca046c6090c1e) (w 0x80c17383050c66 0x2b1c41e813f0466 0x44402a806300b6 0x26403284ef011a)) (q (w 0x16e253800b01fa 0x1f8c46481e5009d 0x3f427784a700b6 0x338401a882500c2) (w 0x1c410802b002a 0x299403480de806b 0x2e42a185330b0a 0x1c4138ab702f2)))) (q (q (q (w 0xd60158035002a 0x1da023c341008d 0xe041c185d30bfa 0x1644009888f096e) (w 0x1a140968c8d13be 0x4e01a80150056 0x1b743f24035828a 0x4b4455807f0f66)) (q (w 0x13ec0fd80c314d2 0x16e0058025007a 0x19ec3f786dd0f79 0xf4096829f1156) (w 0x16e02d800b004a 0x9cc505844d003d 0xd402d882080c7 0x1c01580150026))) (q (q (w 0x2c30780628027 0x6b400f40158682 0x2c30781fb1416 0x1c1ed8826803f) (w 0x1f2c01a80130056 0x794452804e800f 0xa8c2b3843c8027 0xae39c856b06be)) (q (w 0x2ccc00284af0339 0x2a842a182b8800b 0x2c8402085070742 0xd61a081c3132a) (w 0x2c0088a0f15f1 0x13541c680f08083 0x34312404f856e 0x3615b811d01e2))))) (q (q (w 0x1f8a02dc08f0ae1 0xefc44380a50056 0x2084414882f1046 0x854003805b09e6) (w 0xae00580430082 0xadc027826301e1 0x1c0058011010e 0x16e349804f903e)) (w 0x18e4178559103d 0x2094015805b000e 0x2b9056 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17114497145),(2,4686017986908295716949),(3,1245237),(4,1148544363044741160),(5,983093),(6,5152296607995374956682140593856552),(8,17114521721),(9,68010047315151016187928733),(10,309515538408402148892384600105),(11,64987585124560023427915816),(12,25388807397082652425232390),(13,8523427204579470811176),(14,314474552710770679474372911148),(15,309515538408402148892049055785),(16,118205620953153),(17,1013420430030217256),(18,123703179010133),(19,38388006922701498959175721),(20,65289115531151080688779397),(21,8412728663608578711592),(23,2535556246331276141899368433623062),(25,4685941425714630090793),(26,309516445693121225264934166581),(27,7969952819276588195880),(28,4612122907727779823669),(29,141574580478037280436151297228681058500659),(30,116556689252436),(31,7969925795479599743112),(32,7932671977574105620533),(33,8456708182),(34,64987585124560023898038325),(35,314474551308664991540586905606),(36,314467903286734919235539517484),(37,20771276769945814154453144154417831956),(38,68725651185709),(39,9298172441267567763496),(40,4095636590562067726380),(41,2662677),(43,4612235514763444789325),(44,130855843930152),(46,93545514321137408394364344763781650603933852649062406),(47,37782769222615993248432188),(48,123708547711060),(49,1013428123927019584),(51,982955827027461095863823540265),(54,4685801187111497316490384728727728),(55,38388006895679900993626157),(56,8302003217603053813788),(57,2072628),(58,2576175535806965510702183295131681),(60,65289927318514504312086568),(61,534855083855360527829352783912),(62,2576175535504770949286672615178281),(64,170158465513750239118954993441265051615276),(65,689131016531525672),(67,1013428126611644569),(68,9408974508407926726857),(71,110511187370024),(72,35737685065757),(73,9335065932173967810720),(74,1015892),(80,3837305617285277491205),(81,4361245482858188488694122246635553),(83,2535558722512368551839325109747720),(90,9408852893621439111208),(91,27204041017111690512547879),(93,572025876112646177),(96,64382716314346937696592008),(97,534854476883409767271974215721),(99,1876092),(100,547233879785268492816664854664),(101,8302034751047588880529),(102,5172559200886179811323421951950993),(103,959350843269783592),(105,1013428127551135879),(114,123709488275657),(115,38388006922695450907066412),(117,46731190542358),(119,68010047175511386971242548),(127,3837377671029682577413),(129,3726679198785985650717),(136,572025873830674440),(139,86321931657268),(142,68009936535594184767217704),(143,76472491091363442844934184),(152,1787980734951661572),(154,4295393304),(160,572025878931218477),(163,7711284013895741128772),(185,88859885128365020432351272),(188,69827377635407),(195,69827377766485),(197,802216581217963555740656402436),(201,1148548760621031456),(208,1040432680737505320),(217,1744996),(226,382828510261223441),(229,1753212),(236,1135032462235500655),(262,41210449345224118584502896648593309712),(265,85770430816353),(266,1745020),(269,562985691106353184),(275,127005338427432),(279,1116998273119723561),(289,1148541614333436064),(290,4686036000755103023164),(299,3837314625581896466439),(307,1876020),(310,38388006927186405009727526),(323,1744948),(336,572025878663061566),(340,1013398437112283152),(347,12953460776),(383,106115287646248),(384,4095636603756207259692),(386,69827377619015),(397,126451958226985),(409,105561640116311),(428,106115557081245),(432,106115557072948),(438,68725651431484),(439,139103053660317),(441,77078319172872786601517096),(446,572025879065534511),(458,68725987008541),(469,534854476883351222128501760041),(472,8523364146484884848772),(478,4612154448320548937801),(503,572025879065714767),(507,2109623165751792083307284272848964),(517,8523620417),(531,69823350775825),(535,563017029335293981),(546,563017030140936269),(554,9335065929974206136480),(558,12885942369),(559,4686036001857030864941),(561,117661972242536),(566,4612122915424361160744),(593,3914970574576625371637837124608087),(604,69827377766462),(621,534854476883333206077973372969),(650,7933005284085014405160),(682,1148524018388901928),(684,1139534415212847257),(695,463926291520200745),(707,572025878663061551),(716,7121298999746991915048),(721,65289927187891973176582196),(722,237711691510045668923557617689),(723,455599717853449878307902922804),(734,9408708775685859410080),(743,486445391383175204),(745,51682885550105),(750,8523620411),(752,9408852904619844051097),(762,69827377684545),(766,562979093835259945),(778,1013431976244813977),(784,4575283464424686755886),(785,6107619353),(800,15503843526),(808,495452590638293065),(825,3505273228957730586668),(839,68725181423645),(840,138548934582325),(857,85767611654165),(875,3800421137436625084476),(876,1148541614534811808),(880,2072660),(881,2072663),(887,25388475337673277540712452),(889,105561639804953),(893,4612154448320548741165),(898,85770430324789),(900,3252517),(904,218254736023556),(908,17047216301),(911,217707194990636),(913,222105241501740),(914,224854020571180),(920,216060075294796),(921,37782510923160765480796201),(929,224308895670348),(933,140203236532443),(941,999917878961578119),(943,40133852315665),(945,8117526769666905841817),(946,109959283810345),(948,3318097),(961,3837377668281373466665),(968,572025876515348512),(974,18135842856281025699545094),(975,140202833862860),(976,69823350931488),(979,116558702321757),(986,900789751375388694),(995,35738289086493),(1006,1015895),(1017,117661972242528),(1023,571992890830880815),(1026,995364245313331229),(1032,121510330744989),(1088,69827377741886),(1099,69827377725500),(1108,106115288473640),(1110,101709120864280),(1115,119307279958088),(1120,1013430875927609497),(1126,3320765255823988736044),(1129,101715093651496),(1137,16980295892),(1147,968358042658717828),(1148,118207768879236),(1149,463926292795432998),(1152,563017030140600349),(1163,69823350833184),(1173,2039860),(1181,130855776870576),(1185,69827377856604),(1193,572025878662610973),(1201,53332488618047),(1204,869299194304897169),(1212,436900846605959197),(1227,1013427027301343385),(1247,1013427027637182621),(1259,463922444504735766),(1264,463918595878494230),(1270,9298194966416557285481),(1279,69827377872958),(1281,292763115857453076),(1282,69827377766429),(1288,126457259958377),(1292,9408708773486836031641),(1309,3726625152843020312601),(1310,8523595835),(1316,123709488275616),(1317,69827176046639),(1319,114361021358189),(1326,1013428677710028960),(1327,12953460752),(1329,59927746158624),(1331,1040453574210543817),(1333,981902929958609095),(1338,35738288988177),(1341,563007134804648013),(1342,68725651284027),(1349,69827377872919),(1350,140203236393136),(1353,69825297129531),(1360,68723839295520),(1361,53332488618013),(1377,1040453574143418569),(1379,8523368657784785150088),(1382,4612235515313066311749),(1389,68916741666347340694356100),(1392,69827377872990),(1393,1148556458747240655),(1402,7674714813513627435144),(1406,722988418740655753939327975428),(1409,563017030878896181),(1421,563017027993190445),(1422,7969822190145161560199),(1423,4686036001855420047430),(1426,69827377741871),(1443,8302034753247350358097),(1444,1139540462862344349),(1448,118761685901462),(1462,8302034753247350628505),(1482,69823350874141),(1493,572025878662783005),(1494,563017029805056045),(1495,53332622835729),(1496,53332622778385),(1500,68723839320093),(1519,1040449724912705683),(1523,139101979811997),(1558,1144031959606591520),(1565,69826371051545),(1568,4464566973385440542788),(1571,126459139006569),(1572,1144037465621504206),(1594,67103352950413652806238343),(1595,572004986935435337),(1605,990909029500002437),(1606,69824827506713),(1607,963883583378350217),(1634,69827377856572),(1641,454896551270432809),(1645,68723436593188),(1650,563005484866117705),(1651,572013783632502857),(1669,66498188942734347585355909),(1676,53332622876701),(1697,563017030409134125),(1732,139100905013276),(1735,1783494178157273166),(1744,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2712254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x16e18281791881 0x1ea015c02b104d 0x10402740659152 0x209401580c70d26) (w 0x1a015c00b0086 0xac413404180ca 0x1b8c41785f50057 0x3440f404f8056)) (q (w 0x50c45686a9104e 0x133c02787f3000e 0x64a006c00b0056 0x2b8c21e8a5d035e) (w 0x13fc418874b0c7e 0x1b8c0058007007a 0xac4138025001a 0xdcc418404f8016))) (q (q (w 0x2c01e8007103e 0x2c012800d0dc6 0x36027802b104e 0x32012c1eb0485) (w 0x33c0af400d8cf6 0x2a01ec00702b6 0xac267800d0fe6 0x13e3398130801b)) (q (w 0x10a006c00d1055 0x178c006800b0816 0x133c23681ca80cb 0x19603285e3001a) (w 0x50c179801905e9 0x7740604019800e 0x1de032881e80d3 0x1dc00385551061)))) (q (q (q (w 0x2a342428aa280f7 0x178c00682b71062 0x1dc03d87e30a8e 0x1b8c41785e3001a) (w 0x128c03dc00b0086 0x19445685e3001a 0x1c0ee82b70286 0x24ec647407f80ee)) (q (w 0x68432182270bf6 0x133c3f1807f06b2 0x1c0a18065115a 0x1ec5028077056e) (w 0x84a03fc5e3001a 0x1ec03f808f00d2 0x19445685e3001a 0x20bc03b80070286))) (q (q (w 0x77402040778dc6 0x1de03b88248083 0x13b450280410fc5 0x1ec2f1800d00ee) (w 0x8540038065103e 0x1de0c3882e80cb 0x3403fc8e31046 0x1ee03d80650bc6)) (q (w 0xa43d386b30995 0x14541dc845d1152 0xff456d88230086 0x5c27b801b011e) (w 0x34032807b099e 0x6e003800b0bc6 0x212a011c023104d 0xd0400d800d0072))))) (q (q (q (q (w 0x62c02981088053 0x606b80010062 0x17400c803b0099 0xbc02f804b0002) (w 0x6003814307d2 0x171a00cc46d103d 0x77c2b283b9028e 0x1c27f800b132e)) (q (w 0x36841bb804e805f 0xbc3f180ff0f8e 0x194447d83bd0536 0xbe1f485c90df6) (w 0xf6420c879f168d 0x265c0ef85650772 0x153c040403189fe 0x2a84148836d0436))) (q (q (w 0x2443e386d7036a 0x20a401887e30682 0xbc1f480071062 0x644138a111042) (w 0x2c00d881f0052 0x103401a40198396 0x209c3cf8088805f 0x311c4188037005e)) (q (w 0x2c371801b1056 0x1c00c867b0a06 0x1f8a00cc1cb103e 0xbe0038555072a) (w 0x15cc1b6852f16d9 0x1a4409289d713c2 0x7ac27f80b5007a 0x20c4410802f104e)))) (q (q (q (w 0x22a4371801b1056 0xbe0e580070032 0x94018c395104d 0x1a400388310fc6) (w 0x64454802f011e 0x6641281cb000e 0xfbc30d8ce71199 0x2a4c50888210002)) (q (w 0x207c1a080291606 0x15f44808587088a 0x1a1400584bb0036 0x1d453140018032) (w 0xd044108cc5003a 0x64000800d103e 0x1cc2000c6e3105e 0x2c7c0b9871319ce))) (q (q (w 0x208457083e90c66 0x2c2be882b1422 0x4943da401d8036 0x209c0f584ff007a) (w 0x22a400c801d001a 0x1b8c41780070002 0x3619980188003 0x22a403482130045)) (q (w 0x40478019001a 0x641281cb000e 0x6c00080091061 0x1441140098016) (w 0x400d857d1056 0x43f980090016 0x2c6c39240018016 0xdfc3d087430176)))))) (q (q (q (q (q (w 0x2092002c3410d0a 0x1444040018002 0x2c0c44b844d06fe 0xac342837d0682) (w 0x2002c001099e 0x2640f800b0042 0x15ac0ef8093104d 0x209c2798b950fc6)) (q (w 0x2441780070002 0x133c0058043103e 0x1440f400d8002 0x133c021800d0012) (w 0x1a002c00b0002 0x1b82004c0010082 0x1f8c0db858512f2 0x1c00284f70012))) (q (q (w 0x2c00080111062 0x360058001023e 0x13dc0048bab0fc5 0x444188007000a) (w 0x34417800b0002 0x28c4a987e28033 0x5c27680790012 0x22a4006882f0032)) (q (w 0x444188007000a 0xf2006c00b0002 0x22a403c811d11ee 0x209c279800503d6) (w 0x5e0038001001a 0x1f8c00b842f1045 0x13cc03180090d0a 0xe3c418800d104e)))) (q (q (q (w 0x40088007000a 0x11e462440018016 0x2b0c1ea8c8b084a 0x1174021400587fa) (w 0x26413800b099e 0x1e7400082b50ffd 0x832006c0011406 0x43408007084e)) (q (w 0x4dc00780430016 0x1a04117815b163a 0x13cc00584cf0002 0x1c00481df02e2) (w 0x10f422a882e802f 0x8bc0af875b0b2a 0x34c0ef84f30d02 0x11c006832f0272))) (q (q (w 0x4501800f005a 0x1c08681150016 0x10c004801701d2 0x20c4382800b099e) (w 0x2640f800b0022 0x1f0a006c0850761 0x139200bc011175e 0x61c06340198272)) (q (w 0x23e200dc67b1046 0x125c5a88425010a 0x13dc3b1881107f2 0x29ac01f401d800e) (w 0x8fc2af836f00aa 0x20bc3108be71692 0x2400e8823030e 0x42ee800709ee))))) (q (q (q (q (w 0x40c04a401d8c2e 0x112400e87e31756 0x15bc2e780330772 0x6c414858503f6) (w 0x2c26780430002 0x6200dc8271056 0x342a00cc3fd09ee 0x454320842906de)) (q (w 0x20bc3f18d8903ba 0x208c2c281871a32 0xff4004838f104e 0x345ef800f000a) (w 0x4427b801b0032 0x299a002c0070016 0x121425580170ae6 0x34002886f158e))) (q (q (w 0x1c27b801b0032 0x1f8a002c00b0022 0x7ac04388c1100a 0x1a140038009000a) (w 0x1c0028559105e 0x2c26780430012 0x2c000831b000b 0x10a41eb8828802f)) (q (w 0xff400c800f001a 0x1c27b801717be 0x2c00080050c1e 0x14022800a800b) (w 0x20bc4138677001b 0x241c7800700c6 0x209c04387e2801f 0x1c411800d0d1e)))) (q (q (q (w 0xcbc4b440178012 0x1ec433d882909b6 0x2ec427687e306ea 0x345d584b90b0a) (w 0x20c40008009000e 0x14410800b0022 0x292400b400d801e 0x1c00481eb001e)) (q (w 0x143b2800d104e 0x72c002c00b0002 0x400a81b28013 0x1ccc00288250976) (w 0x1441280090682 0x95c377400d8002 0xbec33482e30786 0x50c0fd8cd30f06))) (q (q (w 0x207a007c001000e 0x30c0d9400d801a 0x3441384ff103e 0x240058001000e) (w 0x4636c85e0801b 0x9b45d68533016d 0x4013807d00de 0x124200ac5870d0a)) (q (w 0x30b43b481790382 0x336c34d872312c6 0x7ec00f81410756 0x111400a81b3116e) (w 0x209c2c382a10afa 0x209425d8001000e 0x2434286a9000a 0x17f43348c76802b))))))) (q (q (q (q (q (w 0x19c3ca871f0c76 0xe045708b25004e 0x136a00bc0011102 0x20840d989bf0d22) (w 0x13fc30a8573002e 0x1a4c0008007002a 0x14412800d0012 0x16f404e8af4802b)) (q (w 0x7043d88a5f0116 0x15fc2d885b5090a 0xcbc348869b03ba 0x208445b801f0756) (w 0x2434984bb0002 0x544188825001a 0x6cc0028007104e 0x33404e80c8802f))) (q (q (w 0x286419783b30b7a 0x12ec3f1800f0232 0x5c00a8831104a 0x1c3d881e714be) (w 0x7ec66d80a700aa 0x14006838f0366 0x2ec401880090002 0x209c41280090afe)) (q (w 0x42004c017000a 0x20c400481eb09fe 0x118c0068007002a 0x6ca003c00b000a) (w 0x400580070c1e 0x20c4002807f0003 0x1fcc00580010006 0x60058001000a)))) (q (q (q (w 0x44954005850e 0x99a004c82d000f 0x409a400b8002 0x3e0008360801b) (w 0x168a008c00100e5 0x42d340158002 0x660008afc802f 0x234a00dc001022d)) (q (w 0x417f401d8002 0x860008598803f 0xc02000c00101dd 0x22044ff8335068a) (w 0x444174023848a 0x9e0028822804b 0x1da014cacd0995 0xae41380270022))) (q (q (w 0x1c42016c00b1051 0x180402b402f81f6 0x31d400a80828063 0x7400d81df0002) (w 0x22042b987e309e6 0x94015837f1772 0x8c01888cc8003 0x220452584710b16)) (q (w 0x1e441bf891713fe 0x5601686851a86 0xac2d480010fe5 0x100c26f4001800a) (w 0x10f430c80e71056 0x14bc2ad894314fa 0x1ec425680cb0b7e 0x220415487e30ae6))))) (q (q (q (q (w 0x350c1bf8a751772 0xac279802d0d0a 0x16a43f98001004a 0x243e580050056) (w 0x2625380588003 0x3e00787190041 0x52000c0010019 0x3601280010376)) (q (w 0x207c4f682b700d9 0x208427784a70022 0x172400c40118016 0x207a00ac0a107ee) (w 0x16c2d24019801a 0x2a2a00dcce51476 0x1c400480eb0c62 0x6401280010056))) (q (q (w 0xbc0884009804e 0x54249806b0ebe 0x363c39887090ece 0xefc672801700b6) (w 0x16a400f80091042 0x40128a7b0056 0x260138019005a 0x2a2a009c4ef0025)) (q (w 0x3ac4a18a5f149e 0x4c3f1854d038a 0x6a009c02b094e 0x240098821077e) (w 0x9c0128a7b0032 0xb4000802b0b52 0x153434280288013 0x207c038801101ee)))) (q (q (q (w 0x183c41080e500c2 0xac00680090c1a 0x20b4412802d0002 0x363798009800e) (w 0x2434981d91875 0x1aa400682b7001e 0x28f4024400b8016 0x117c00485910c46)) (q (w 0x1a142e4803107de 0x142006c009005a 0x30ec2e98a3d164a 0x117a007c0090b22) (w 0x34646800f0cca 0x1f72006c02d0012 0x2e00080090016 0x32004c7dd0011))) (q (w 0x24000802d0c1e 0x20c4003882d0016 0x400280028003 0x7105a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h116 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4025,(R u1 Z3 1),(R u1 Z3 1)⟩,Z903,Z1801,Z2649⟩,⟨Z178,(R u85 Z1107 85),(R u101 Z1997 101),Z3052⟩,⟨Z477,Z1432,Z2263,Z3449⟩,⟨(R Z695 u142 142),(R u15 Z1569 15),Z2390,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4053 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,Z946,Z1862,(R (R Z2777 u53 53) u56 56)⟩,⟨(R Z296 u69 69),(R Z1154 u151 151),(R u120 Z2051 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z503,(R u21 Z1462 21),(R u37 Z2285 37),Z3522⟩,⟨(R u15 Z741 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2425,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4077,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1016,(R u37 Z1906 37),(R u120 Z2838 120)⟩,⟨(R Z376 u136 136),Z1199,Z2126,Z3317⟩,⟨(R (R Z564 u79 79) u91 91),Z1513,Z2342,Z3610⟩,⟨(R u15 Z786 15),Z1727,(R Z2484 u128 128),Z3916⟩⟩,⟨⟨⟨Z152,Z4126,Z152,Z152⟩,(R u85 Z1062 85),Z1958,(R u57 Z2924 57)⟩,⟨(R u1 Z421 1),(R u57 Z1242 57),(R Z2218 u105 105),Z3376⟩,⟨Z617,Z1537,Z2366,Z3668⟩,⟨Z817,(R Z1763 u97 97),(R (R Z2590 u113 113) u116 116),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4033,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,(R Z1814 u97 97),Z2656⟩,⟨Z184,(R u85 Z1112 85),Z2020,(R u57 Z3112 57)⟩,⟨Z481,Z1438,Z2267,Z3491⟩,⟨Z721,Z1588,(R u15 Z2395 15),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4057 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,(R Z1868 u116 116),(R u120 Z2793 120)⟩,⟨(R u15 Z317 15),(R u85 Z1159 85),Z2055,Z3211⟩,⟨Z516,(R u85 Z1475 85),(R Z2299 u173 173),Z3546⟩,⟨(R (R u15 Z747 15) u143 143),Z1646,Z2435,Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4106,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,(R u37 Z1911 37),Z2849⟩,⟨Z400,(R u120 Z1215 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3322⟩,⟨Z576,Z1517,Z2346,Z3635⟩,⟨Z790,(R Z1734 u33 33),(R u57 Z2490 57),Z3923⟩⟩,⟨⟨⟨Z158,Z4133,Z158,Z158⟩,(R u21 Z1077 21),(R u37 Z1962 37),(R u57 Z2928 57)⟩,⟨Z459,Z1288,Z2250,Z3386⟩,⟨(R Z643 u5 5),Z1541,Z2370,Z3694⟩,⟨Z821,Z1773,Z2610,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,Z1821,Z2663⟩,⟨Z189,(R u21 Z1131 21),(R Z2034 u56 56),(R Z3129 u53 53)⟩,⟨Z489,(R Z1442 u91 91),Z2271,Z3498⟩,⟨(R u15 Z728 15),Z1608,(R u15 Z2401 15),Z3818⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4064 u27 27) u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,Z990,(R u37 Z1875 37),Z2806⟩,⟨Z354,(R u85 Z1170 85),(R u57 Z2070 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z525 15),Z1501,Z2330,Z3553⟩,⟨(R u15 Z778 15),(R Z1655 u128 128),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1039 u116 116),(R u101 Z1932 101),(R u120 Z2889 120)⟩,⟨Z404,(R u120 Z1221 120),Z2188,Z3327⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1521,Z2351,Z3644⟩,⟨Z794,Z1750,Z2548,Z3929⟩⟩,⟨⟨⟨Z162,Z4141,Z162,Z162⟩,(R u21 Z1082 21),(R u37 Z1972 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z466,Z1305,Z2255,Z3415⟩,⟨Z671,Z1548,Z2380,Z3742⟩,⟨(R Z825 u79 79),Z1785,(R (R Z2618 u59 59) u179 179),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z934 u81 81),(R (R Z1839 u44 44) u164 164),Z2770⟩,⟨Z285,(R u21 Z1141 21),(R u120 Z2045 120),Z3168⟩,⟨Z498,(R u21 Z1452 21),Z2276,Z3506⟩,⟨(R u15 Z733 15),(R (R Z1627 u28 28) u160 160),Z2413,Z3824⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4070,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1891 101),(R (R Z2827 u53 53) u56 56)⟩,⟨Z369,Z1190,(R Z2086 u33 33),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z547,Z1507,Z2336,Z3601⟩,⟨(R u15 Z782 15),Z1712,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908⟩⟩,⟨⟨⟨Z147,Z4122,Z147,Z147⟩,(R u21 Z1046 21),(R u101 Z1937 101),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u1 Z411 1),Z1225,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3353⟩,⟨Z613,Z1529,Z2358,Z3661⟩,⟨Z803,Z1755,(R (R Z2562 u58 58) u178 178),Z3933⟩⟩,⟨⟨⟨Z172,Z4153,Z172,Z172⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z473,(R (R Z1313 u58 58) u154 154),Z2259,Z3425⟩,⟨Z684,Z1557,(R u15 Z2386 15),Z3749⟩,⟨Z897,Z1796,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4026,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z904 u17 17),Z1808,Z2650⟩,⟨Z181,(R u85 Z1108 85),(R u101 Z1998 101),(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨Z478,Z1433,Z2264,Z3471⟩,⟨Z714,(R u15 Z1573 15),(R u15 Z2391 15),Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4054 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z957 u17 17) u27 27),(R Z1865 u116 116),(R u120 Z2790 120)⟩,⟨(R Z298 u69 69),(R u85 Z1156 85),Z2052,(R (R Z3183 u58 58) u190 190)⟩,⟨Z507,(R u21 Z1464 21),(R u37 Z2287 37),Z3524⟩,⟨(R u15 Z743 15),Z1633,Z2429,Z3870⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4078,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1020,(R u37 Z1907 37),(R u120 Z2839 120)⟩,⟨(R Z377 u136 136),(R Z1205 u56 56),Z2135,Z3318⟩,⟨Z565,Z1514,Z2343,Z3613⟩,⟨(R u15 Z787 15),Z1728,(R Z2485 u128 128),Z3917⟩⟩,⟨⟨⟨Z155,Z4130,Z155,Z155⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨(R Z429 u137 137),(R u57 Z1245 57),(R (R Z2219 u105 105) u123 123),Z3380⟩,⟨(R u15 Z621 15),Z1538,Z2367,Z3670⟩,⟨Z818,Z1765,Z2594,(R (R Z3945 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4034 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R Z1817 u97 97),Z2657⟩,⟨Z185,Z1128,Z2022,(R u57 Z3117 57)⟩,⟨Z484,Z1439,Z2268,Z3493⟩,⟨Z723,(R (R Z1600 u79 79) u91 91),(R u15 Z2398 15),Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4058 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z983 u81 81) u91 91),(R Z1869 u116 116),(R u120 Z2794 120)⟩,⟨(R Z323 u5 5),(R u85 Z1166 85),(R u120 Z2056 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z517 15),(R u85 Z1481 85),(R u101 Z2304 101),Z3547⟩,⟨(R (R u15 Z748 15) u143 143),Z1649,Z2437,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4107,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1036,(R u37 Z1912 37),Z2850⟩,⟨Z401,Z1216,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3323⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1518,Z2347,Z3637⟩,⟨Z791,(R Z1735 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3924 u27 27) u91 91)⟩⟩,⟨⟨⟨Z159,Z4134,Z159,Z159⟩,(R u21 Z1078 21),(R u37 Z1969 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z460,Z1293,Z2251,Z3388⟩,⟨Z651,Z1542,Z2371,Z3696⟩,⟨Z822,Z1774,Z2613,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,Z925,Z1822,Z2667⟩,⟨Z261,(R u21 Z1132 21),(R Z2035 u56 56),Z3158⟩,⟨Z492,(R Z1444 u91 91),Z2272,Z3500⟩,⟨(R u15 Z729 15),Z1609,(R u15 Z2402 15),Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4067,(R u1 Z91 1),(R u1 Z91 1)⟩,Z992,(R u37 Z1879 37),Z2823⟩,⟨Z359,Z1182,(R u57 Z2074 57),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u15 Z530 15),Z1503,Z2332,Z3560⟩,⟨(R u15 Z779 15),(R Z1656 u128 128),(R (R Z2457 u44 44) u176 176),Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1040 u116 116),(R u101 Z1933 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z405,Z1222,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328⟩,⟨Z597,Z1524,Z2353,Z3645⟩,⟨Z795,Z1752,Z2551,Z3930⟩⟩,⟨⟨⟨Z163,Z4146,Z163,Z163⟩,(R u21 Z1083 21),(R u37 Z1974 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z469,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2256,Z3417⟩,⟨Z677,Z1551,Z2382,Z3745⟩,⟨Z883,(R Z1787 u33 33),(R (R Z2619 u59 59) u179 179),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4048,(R u1 Z44 1),(R u1 Z44 1)⟩,Z936,(R (R Z1842 u44 44) u164 164),Z2771⟩,⟨Z286,(R u21 Z1142 21),Z2048,Z3178⟩,⟨Z499,(R u21 Z1455 21),(R u37 Z2278 37),Z3517⟩,⟨(R u15 Z734 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2414,Z3825⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4071,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1895 101),(R (R Z2829 u53 53) u56 56)⟩,⟨Z370,Z1193,Z2117,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R (R Z559 u79 79) u91 91),Z1510,Z2339,Z3602⟩,⟨(R u15 Z783 15),Z1723,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3909⟩⟩,⟨⟨⟨Z149,Z4123,Z149,Z149⟩,(R u21 Z1050 21),(R u101 Z1938 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R u1 Z414 1),(R u120 Z1226 120),Z2201,Z3357⟩,⟨Z614,Z1530,Z2359,Z3663⟩,⟨Z814,Z1756,(R (R Z2563 u58 58) u178 178),Z3938⟩⟩,⟨⟨⟨Z175,Z4167,Z175,Z175⟩,(R u85 Z1104 85),(R u101 Z1988 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z474,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2260,Z3445⟩,⟨Z687,(R u15 Z1561 15),Z2387,Z3756⟩,⟨Z898,Z1797,(R (R Z2643 u113 113) u116 116),(R (R Z4018 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4027,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z906 u17 17),Z1809,Z2651⟩,⟨Z182,(R u85 Z1109 85),Z2011,(R u57 Z3106 57)⟩,⟨Z479,Z1434,Z2265,Z3475⟩,⟨Z719,(R Z1575 u27 27),(R u15 Z2392 15),Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4055 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z962 u17 17) u27 27),Z1866,(R u120 Z2791 120)⟩,⟨(R u15 Z308 15),(R u85 Z1157 85),(R u120 Z2053 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z512,(R u21 Z1467 21),(R u37 Z2290 37),Z3525⟩,⟨(R (R u15 Z745 15) u143 143),Z1637,(R Z2430 u79 79),Z3871⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4103,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,(R u37 Z1908 37),(R u120 Z2840 120)⟩,⟨(R Z378 u136 136),(R Z1206 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3319⟩,⟨Z566,Z1515,Z2344,Z3632⟩,⟨Z788,Z1729,(R Z2486 u128 128),Z3918⟩⟩,⟨⟨⟨Z156,Z4131,Z156,Z156⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1960 37),(R u57 Z2926 57)⟩,⟨(R u65 Z434 65),(R u57 Z1254 57),(R (R Z2220 u105 105) u123 123),Z3382⟩,⟨(R u15 Z622 15),Z1539,Z2368,Z3689⟩,⟨Z819,Z1770,Z2600,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1818,Z2661⟩,⟨Z186,Z1129,Z2029,(R u57 Z3118 57)⟩,⟨Z486,Z1440,Z2269,Z3495⟩,⟨(R u15 Z725 15),(R (R Z1605 u79 79) u91 91),Z2399,Z3816⟩⟩,⟨⟨⟨Z88,(R (R Z4062 u27 27) u91 91),Z88,Z88⟩,(R (R Z988 u81 81) u91 91),(R Z1870 u116 116),(R u120 Z2795 120)⟩,⟨Z333,(R u85 Z1168 85),(R u120 Z2057 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z519 15),(R u85 Z1487 85),(R (R Z2325 u105 105) u125 125),Z3548⟩,⟨(R (R u15 Z749 15) u143 143),Z1653,Z2439,Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1037 u116 116),(R u37 Z1913 37),(R Z2858 u117 117)⟩,⟨Z402,(R u120 Z1217 120),(R Z2165 u105 105),Z3324⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1519,Z2348,Z3639⟩,⟨Z792,(R Z1737 u33 33),Z2541,Z3925⟩⟩,⟨⟨⟨Z160,Z4139,Z160,Z160⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z462,Z1294,Z2253,Z3390⟩,⟨Z654,Z1543,Z2373,Z3697⟩,⟨Z823,Z1775,(R (R Z2615 u59 59) u179 179),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,Z1825,(R Z2670 u56 56)⟩,⟨(R Z272 u5 5),(R u21 Z1133 21),Z2042,Z3166⟩,⟨Z496,Z1447,Z2273,Z3501⟩,⟨(R u15 Z730 15),Z1614,Z2409,Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1001,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824⟩,⟨Z363,Z1187,(R u57 Z2076 57),Z3257⟩,⟨(R Z536 u27 27),Z1504,Z2333,Z3598⟩,⟨(R u15 Z780 15),(R Z1657 u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3906⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,(R Z1041 u116 116),(R u101 Z1934 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨Z406,(R u120 Z1223 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351⟩,⟨Z599,Z1525,Z2354,Z3649⟩,⟨Z796,Z1753,Z2553,Z3931⟩⟩,⟨⟨⟨Z164,Z4147,Z164,Z164⟩,(R u21 Z1085 21),(R Z1983 u167 167),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z471,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2257,Z3418⟩,⟨Z678,Z1553,Z2383,Z3746⟩,⟨Z894,(R Z1788 u33 33),Z2639,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,Z942,(R (R Z1843 u44 44) u164 164),(R (R Z2774 u53 53) u56 56)⟩,⟨Z287,(R u21 Z1144 21),(R u120 Z2049 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z500,(R u21 Z1456 21),(R u37 Z2281 37),Z3519⟩,⟨(R u15 Z735 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2416,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4072,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1014 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2830 u53 53) u56 56)⟩,⟨Z373,Z1194,Z2122,(R (R Z3261 u125 125) u128 128)⟩,⟨(R (R Z561 u79 79) u91 91),Z1511,Z2340,Z3604⟩,⟨(R u15 Z784 15),Z1724,(R Z2482 u128 128),Z3910⟩⟩,⟨⟨⟨Z150,Z4124,Z150,Z150⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1939 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨(R u1 Z415 1),(R u120 Z1227 120),Z2214,Z3359⟩,⟨Z615,Z1532,Z2362,Z3665⟩,⟨Z815,(R Z1760 u97 97),(R (R Z2565 u58 58) u178 178),Z3939⟩⟩,⟨⟨Z176,(R u85 Z1105 85),(R u101 Z1995 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z475,(R Z1335 u89 89),Z2261,Z3446⟩,⟨Z689,Z1562,Z2388,Z3765⟩,⟨Z899,Z1799,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4032,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z908 u17 17),(R Z1813 u97 97),Z2655⟩,⟨Z183,(R u85 Z1111 85),Z2016,(R u57 Z3111 57)⟩,⟨Z480,Z1437,Z2266,Z3488⟩,⟨Z720,Z1583,Z2394,Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4056 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R Z1867 u116 116),(R u120 Z2792 120)⟩,⟨(R u15 Z309 15),(R u85 Z1158 85),(R u120 Z2054 120),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u15 Z513 15),(R Z1470 u157 157),(R u37 Z2296 37),Z3545⟩,⟨(R (R u15 Z746 15) u143 143),Z1638,(R Z2432 u79 79),Z3872⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u37 Z1910 37),(R u120 Z2841 120)⟩,⟨(R Z379 u136 136),Z1213,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3321⟩,⟨Z567,Z1516,Z2345,Z3633⟩,⟨Z789,Z1732,(R Z2487 u128 128),Z3922⟩⟩,⟨⟨⟨Z157,Z4132,Z157,Z157⟩,Z1076,(R u37 Z1961 37),(R u57 Z2927 57)⟩,⟨(R u65 Z443 65),(R (R Z1256 u17 17) u27 27),(R (R Z2222 u105 105) u123 123),Z3385⟩,⟨(R u15 Z634 15),Z1540,Z2369,Z3690⟩,⟨Z820,Z1771,Z2606,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4038,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z923,Z1819,Z2662⟩,⟨Z187,(R u21 Z1130 21),(R Z2032 u56 56),(R u57 Z3124 57)⟩,⟨Z488,(R Z1441 u91 91),Z2270,Z3496⟩,⟨(R u15 Z727 15),Z1606,(R u15 Z2400 15),Z3817⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4063 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,Z989,(R u37 Z1873 37),(R Z2804 u117 117)⟩,⟨(R (R Z352 u69 69) u79 79),(R u85 Z1169 85),(R u57 Z2067 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z521,Z1500,Z2329,Z3551⟩,⟨Z777,(R Z1654 u128 128),Z2444,Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4113,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1038 u116 116),(R u37 Z1914 37),(R u120 Z2888 120)⟩,⟨Z403,Z1219,Z2170,Z3325⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1520,Z2349,Z3641⟩,⟨Z793,Z1749,Z2547,Z3928⟩⟩,⟨⟨⟨Z161,Z4140,Z161,Z161⟩,(R u21 Z1081 21),(R u37 Z1971 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨Z463,Z1296,Z2254,Z3412⟩,⟨(R (R Z670 u69 69) u79 79),Z1546,Z2375,Z3703⟩,⟨(R Z824 u79 79),Z1782,(R (R Z2616 u59 59) u179 179),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z932 u81 81),Z1831,Z2753⟩,⟨Z284,(R u21 Z1140 21),(R u120 Z2043 120),Z3167⟩,⟨Z497,(R u21 Z1449 21),Z2275,Z3505⟩,⟨(R u15 Z731 15),Z1620,Z2411,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1889 101),Z2826⟩,⟨Z364,Z1188,(R u57 Z2080 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z542,Z1506,Z2335,Z3599⟩,⟨(R u15 Z781 15),(R Z1658 u128 128),(R (R Z2459 u64 64) u176 176),Z3907⟩⟩,⟨⟨⟨Z146,Z4117,Z146,Z146⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u1 Z408 1),(R u120 Z1224 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3352⟩,⟨Z612,Z1527,Z2356,Z3651⟩,⟨Z797,Z1754,Z2560,Z3932⟩⟩,⟨⟨⟨Z165,Z4152,Z165,Z165⟩,(R Z1102 u150 150),(R u101 Z1985 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z472,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2258,Z3420⟩,⟨Z683,(R u15 Z1556 15),Z2385,Z3747⟩,⟨Z896,(R Z1791 u33 33),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3960⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R (R Z4050 u27 27) u91 91),(R Z61 u130 130),(R Z61 u130 130)⟩,Z943,(R (R Z1844 u44 44) u164 164),(R (R Z2776 u53 53) u56 56)⟩,⟨Z288,(R u21 Z1145 21),Z2050,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z501,(R u21 Z1458 21),(R u37 Z2284 37),Z3521⟩,⟨(R u15 Z736 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2420,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4076,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1015 u28 28) u148 148),Z1905,(R u120 Z2837 120)⟩,⟨(R Z375 u136 136),Z1196,Z2124,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z563 u79 79) u91 91),Z1512,Z2341,Z3609⟩,⟨(R u15 Z785 15),Z1726,Z2483,Z3911⟩⟩,⟨⟨⟨Z151,Z4125,Z151,Z151⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨(R u1 Z420 1),(R u120 Z1228 120),(R (R Z2217 u105 105) u123 123),Z3375⟩,⟨Z616,Z1536,Z2365,Z3666⟩,⟨Z816,(R Z1761 u97 97),(R (R Z2567 u58 58) u178 178),Z3943⟩⟩,⟨⟨Z177,(R u85 Z1106 85),(R u101 Z1996 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z476,Z1431,Z2262,Z3447⟩,⟨Z690,(R u15 Z1563 15),(R u15 Z2389 15),Z3769⟩,⟨Z901,Z1800,(R (R Z2645 u116 116) u123 123),Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
