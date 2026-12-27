import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2687887 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11363464594523139899412) (lf 1540282755446358086) (lf 9445872513900345131228)) (node (lf 10134659219) (lf 34638576148511) (lf 122610245099679) (lf 3326251)) (node (lf 53330676293649) (lf 127007083520135) (lf 128108474212521) (lf 3228003)) (node (lf 7315365933) (lf 16040714383) (lf 9445818463007429755056) (lf 1753174))) (node (node (lf 11074117765) (lf 12282388647) (lf 14832853147) (lf 141304224686305)) (node (lf 117110136283283) (lf 11806208975238779502624) (lf 1153045214564942032) (lf 3440961)) (node (lf 125906229436549) (lf 1477224663142137864) (lf 13429788193594314162220) (lf 3211631)) (node (lf 11879702695) (lf 123709085573265) (lf 2023603) (lf 109963377180726))) (node (node (lf 11208417415) (lf 12685107355) (lf 68725987057741) (lf 3350935)) (node (lf 118209782210711) (lf 55530236715013) (lf 9003074085041039229124) (lf 3162443)) (node (lf 127005338427527) (lf 6241787981) (lf 62129856897071) (lf 3449251)) (node (lf 62126769446957) (lf 6107603027) (lf 16443547829) (lf 126457259802696))) (node (node (lf 112161729912964) (lf 68723570810925) (lf 1135030266232471756) (lf 3178789)) (node (lf 86441664369572614550798358) (lf 1026937276964839556) (lf 9076870068535266394278) (lf 3424599)) (node (lf 11342749833) (lf 6376005711) (lf 1657386792662171696) (lf 3539327)) (node (lf 3691421747) (lf 1531274456545771588) (lf 8255135803) (lf 3691421747)))) (node (node (node (lf 9798992004) (lf 12685058197) (lf 12617996332616565440534) (lf 9445872510601273245884)) (node (lf 10403111059) (lf 4228309023) (lf 1843297) (lf 3424565)) (node (lf 123708011454609) (lf 1035941177416278150) (lf 15638012073) (lf 3424613)) (node (lf 12684992677) (lf 62127843434569) (lf 811091) (lf 1966192))) (node (node (lf 13221798021) (lf 9076653868811560468630) (lf 16846119067) (lf 17248952513)) (node (lf 116560313360516) (lf 1441187619047604256) (lf 1859683) (lf 3547567)) (node (lf 30239724216359) (lf 936859236700815496) (lf 132507057823917) (lf 3408241)) (node (lf 11745419407) (lf 132506252353741) (lf 1859795) (lf 126456051843126))) (node (node (lf 40134925950983) (lf 1548349) (lf 6241820749) (lf 3514795)) (node (lf 6107127827) (lf 11953940561512800755716) (lf 9003074083391570215076) (lf 3293515)) (node (lf 1384489) (lf 5167947789) (lf 7449927727) (lf 3391869)) (node (lf 62126769446929) (lf 6107586579) (lf 2023607) (lf 131955623329876))) (node (node (lf 113811198828687) (lf 139101174472877) (lf 6510338135) (lf 3227943)) (node (lf 7010483411371519295630) (lf 56630687899719) (lf 132506789404901) (lf 3359067)) (node (lf 483373) (lf 5302181903) (lf 132507192107241) (lf 109960827043856)) (node (lf 3691405331) (lf 12544200348022960848916) (lf 138555311210682) (lf 3691405331)))) (node (node (node (lf 4630585349) (lf 34638307680279) (lf 1108007568553951382) (lf 210014909087838)) (node (lf 1220629) (lf 105015642808479) (lf 1585320401457348688) (lf 3359031)) (node (lf 55528357437477) (lf 40136939708425) (lf 62129722662989) (lf 3408231)) (node (lf 15906218125) (lf 44535388905489) (lf 2023669) (lf 116558836432926))) (node (node (lf 1543626759) (lf 1581237) (lf 68725987057755) (lf 3187075)) (node (lf 47832446984199) (lf 12953559201) (lf 15436906723) (lf 3211591)) (node (lf 56627600613383) (lf 1044949476249731208) (lf 139104127590605) (lf 3506545)) (node (lf 1450033) (lf 123709085524113) (lf 2072821) (lf 117660629778496))) (node (node (lf 9740061023700435124228) (lf 68723570860085) (lf 139103322218715) (lf 3490067)) (node (lf 6241345557) (lf 125908377215173) (lf 1612349146651181126) (lf 3375445)) (node (lf 10920688686960707141640) (lf 15906513101) (lf 132507191861423) (lf 3506557)) (node (lf 132503030849681) (lf 14295916691) (lf 2105589) (lf 131955757547606))) (node (node (lf 7674638256168252850316) (lf 1564735) (lf 6376087639) (lf 3424553)) (node (lf 8191210140077751713934) (lf 56630687883271) (lf 132506789404873) (lf 3318163)) (node (lf 1532079) (lf 14027448519) (lf 132507057856721) (lf 131951059927056)) (node (lf 837769598330101906) (lf 990909030104334484) (lf 1711436586065690684) (lf 837769598330101906)))) (node (node (node (lf 9463472261) (lf 1396149973036711958) (lf 6376087635) (lf 1720442135247568958)) (node (lf 3556941829) (lf 864796144030826654) (lf 1585320401323032608) (lf 3506487)) (node (lf 55528894341157) (lf 12101424440460528091144) (lf 62129722466349) (lf 3539303)) (node (lf 7449485359) (lf 62127843385361) (lf 2007219) (lf 117659019165736))) (node (node (lf 10134560903) (lf 4228358203) (lf 8389369947) (lf 3252619)) (node (lf 118208171532435) (lf 46734412161093) (lf 1603336999258325028) (lf 3424585)) (node (lf 10847144912193109417990) (lf 1794253) (lf 1135037413527748780) (lf 3424627)) (node (lf 62126769446959) (lf 8265082710607389065360) (lf 16980549861) (lf 131954281152576))) (node (node (lf 110512261177481) (lf 4362575917) (lf 139103322218701) (lf 3522845)) (node (lf 6241624097) (lf 125907840311429) (lf 128108608413863) (lf 3490133)) (node (lf 1333091880732491784) (lf 15906611405) (lf 1974385) (lf 3408255)) (node (lf 132504104607889) (lf 981902380739747986) (lf 8389615707) (lf 126459138850916))) (node (node (lf 1812111379) (lf 35738356211743) (lf 123710025195679) (lf 3162411)) (node (lf 53330676293663) (lf 127007486189767) (lf 132506789388489) (lf 3473761)) (node (lf 4094042157) (lf 16040714439) (lf 9445818464107210014896) (lf 1490998)) (node (lf 33538661720085) (lf 1098999269653250196) (lf 141304224768237) (lf 33538661720085))))) (node (node (node (node (lf 1106053) (lf 1387141674136010772) (lf 1540282755446358038) (lf 9445872513900345131196)) (node (lf 10403094675) (lf 4228341815) (lf 122609976598687) (lf 3178801)) (node (lf 106113677910161) (lf 127008023109831) (lf 16175145161) (lf 3342691)) (node (lf 11879686309) (lf 8781650092566125265038) (lf 1007715) (lf 1835104))) (node (node (lf 13221601413) (lf 12282388631) (lf 16846151899) (lf 141304224686273)) (node (lf 117110136283269) (lf 1441187619047702576) (lf 1153045214564941984) (lf 3473729)) (node (lf 810742502202318980) (lf 114912455614661) (lf 13429788191944442740780) (lf 3285391)) (node (lf 11879702671) (lf 123709085556937) (lf 2056419) (lf 116560447045686))) (node (node (lf 13355901063) (lf 12819325083) (lf 6510321741) (lf 3416479)) (node (lf 118209782145159) (lf 55531042086981) (lf 9003074085041039229092) (lf 3195211)) (node (lf 127005875298439) (lf 7315529805) (lf 7584211023) (lf 3187075)) (node (lf 35737416572945) (lf 5704933395) (lf 16443416757) (lf 131954818023496))) (node (node (lf 96217938927759) (lf 8389107765) (lf 1826911) (lf 3227941)) (node (lf 86441664369572614550798350) (lf 1630279) (lf 8781695141208057757862) (lf 3473751)) (node (lf 11879653513) (lf 7449747535) (lf 13577312605488510795824) (lf 1179664)) (node (lf 3959857203) (lf 12544200348022960848916) (lf 16980599003) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 12148056213) (lf 118211661586583) (lf 8255299647)) (node (lf 12013723795) (lf 106115691405471) (lf 53332690051105) (lf 3473717)) (node (lf 105563922088080) (lf 1035945575865442438) (lf 8855486620552901755048) (lf 3457381)) (node (lf 11611185293) (lf 62128917192783) (lf 811059) (lf 2064508))) (node (node (lf 1543577607) (lf 1499317) (lf 9224371956933029675162) (lf 17248821441)) (node (lf 1237015) (lf 1441187618913386528) (lf 6913040483) (lf 3178821)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 139104396091597) (lf 3441009)) (node (lf 16040452263) (lf 123709085556881) (lf 1859763) (lf 131953610063926))) (node (node (lf 22541129293829) (lf 35738222026805) (lf 8389369941) (lf 3547567)) (node (lf 102265185853586) (lf 117111747322053) (lf 9003074085041038983332) (lf 3342667)) (node (lf 26940786663461) (lf 7315628109) (lf 13503521126143398363182) (lf 3416479)) (node (lf 91882494649641645491191824) (lf 12470404365078758055954) (lf 16577781975) (lf 138552693194836))) (node (node (lf 927837191354310790) (lf 139100905971885) (lf 53332690001951) (lf 3309863)) (node (lf 8191075032088930599054) (lf 47833655336967) (lf 15638257893) (lf 3391835)) (node (lf 163831125229612) (lf 7449862223) (lf 141303419363565) (lf 116557896908816)) (node (lf 12148170899) (lf 1531274456545656852) (lf 2072701) (lf 12148170899)))) (node (node (node (lf 2483200005) (lf 34638307581975) (lf 1108003719927611542) (lf 210014909087806)) (node (lf 3556941843) (lf 864796144299327662) (lf 1585320401457348640) (lf 3408183)) (node (lf 29139809902597) (lf 44535120453641) (lf 62129722662957) (lf 3424615)) (node (lf 1433647) (lf 62128917192781) (lf 2056437) (lf 100066832859176))) (node (node (lf 2617434119) (lf 1482921) (lf 6510321755) (lf 3195139)) (node (lf 10256632915856606773254) (lf 12953460897) (lf 1876069) (lf 3342663)) (node (lf 56628540203047) (lf 745551) (lf 139104127590573) (lf 3539313)) (node (lf 35737416622121) (lf 132505178546321) (lf 2007269) (lf 123158187999296))) (node (node (lf 9740205138888510980100) (lf 35738221977645) (lf 139103053766869) (lf 3211543)) (node (lf 6241624091) (lf 117111478853765) (lf 1612349146651181094) (lf 3391829)) (node (lf 1333091880732508196) (lf 14832738501) (lf 131407143362735) (lf 3539325)) (node (lf 132504104607917) (lf 14698602707) (lf 140753999134952) (lf 125359358771296))) (node (node (lf 7674638256168252850312) (lf 35738356244535) (lf 6376054863) (lf 3457321)) (node (lf 1318945) (lf 12027664488512367419398) (lf 15638257865) (lf 3375457)) (node (lf 12483674284) (lf 14966989007) (lf 132507057856689) (lf 1294366)) (node (lf 1482805) (lf 1098999269653364884) (lf 1711436586065559612) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 1396146124410372118) (lf 104576584825608357357961242) (lf 17249050865)) (node (lf 5704425477) (lf 1581121) (lf 141302345490653) (lf 3522871)) (node (lf 55528894275589) (lf 12101424440460528091144) (lf 68726792429645) (lf 3178861)) (node (lf 4228243495) (lf 123709085573321) (lf 2056439) (lf 123156577386536))) (node (node (lf 11208302727) (lf 8254906427) (lf 53332555767885) (lf 3260675)) (node (lf 118209782145171) (lf 55530505183301) (lf 1603340847750348836) (lf 3457353)) (node (lf 127005875314855) (lf 1794255) (lf 1957999) (lf 3506547)) (node (lf 35737416605737) (lf 8855378520966094717072) (lf 16980549845) (lf 138551351017536))) (node (node (lf 756683911430455428) (lf 68723839311917) (lf 139103053717709) (lf 3359007)) (node (lf 6241624085) (lf 125908377182341) (lf 127008828350631) (lf 3539285)) (node (lf 11879653543) (lf 15906480269) (lf 62129856946257) (lf 3441023)) (node (lf 7084346957107568115856) (lf 1744981) (lf 8389615675) (lf 131956697071716))) (node (node (lf 3422724115) (lf 4362592311) (lf 123710025162959) (lf 3195179)) (node (lf 4362346513) (lf 113812943986823) (lf 132506789388457) (lf 3490145)) (node (lf 7315267629) (lf 13893165199) (lf 8892402629997261095088) (lf 1572928)) (node (lf 1387141674136125476) (lf 1761367) (lf 141304224768221) (lf 1387141674136125476))))) (node (node (node (node (lf 1204357) (lf 12148170901) (lf 1540278906820018198) (lf 9445872513900345000124)) (node (lf 12013707411) (lf 34638307647519) (lf 1008928926708973774) (lf 3375413)) (node (lf 123705863954577) (lf 127008023044231) (lf 16175145129) (lf 3375461)) (node (lf 12685025453) (lf 1712209) (lf 1007699) (lf 1867876))) (node (node (lf 11074183301) (lf 12819292327) (lf 14967070875) (lf 141304224555201)) (node (lf 98966046916740) (lf 1441187619047702560) (lf 1153045214564843680) (lf 3506497)) (node (lf 1026915284316102788) (lf 114912455614601) (lf 139104396091621) (lf 3342703)) (node (lf 16040468655) (lf 132505178579145) (lf 2056403) (lf 117659958689846))) (node (node (lf 13356032135) (lf 16845889723) (lf 8389402717) (lf 3449251)) (node (lf 819742003734659206) (lf 55531042021381) (lf 8707908163813707907236) (lf 3244363)) (node (lf 819750800968704134) (lf 6241755205) (lf 7584210991) (lf 3219847)) (node (lf 62126769446953) (lf 6107619411) (lf 2023655) (lf 117661971955796))) (node (node (lf 113810124972175) (lf 139101174472891) (lf 6510338139) (lf 3309861)) (node (lf 88521357615255) (lf 47834058006599) (lf 9076843046387410583718) (lf 3490135)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 1657386792661942320) (lf 100065222246416)) (node (lf 3557187603) (lf 1531274456545771540) (lf 16980598971) (lf 3557187603)))) (node (node (node (lf 1409359877) (lf 9002857884217955877012) (lf 1108007568553951430) (lf 8255168575)) (node (lf 14161240211) (lf 106115691307167) (lf 53332689952801) (lf 3506485)) (node (lf 1351717) (lf 1646665) (lf 1941613) (lf 3539301)) (node (lf 15906218149) (lf 53331750395977) (lf 679987) (lf 92369580261406))) (node (node (lf 2617319431) (lf 1581239) (lf 1810525) (lf 1157563658807279808)) (node (lf 47832446984211) (lf 12953575601) (lf 194620404039779) (lf 3227973)) (node (lf 30239321546759) (lf 1044945627757707400) (lf 139104396091565) (lf 3457393)) (node (lf 16040583343) (lf 132505178579089) (lf 1728691) (lf 109964048269376))) (node (node (lf 40134925950981) (lf 4362575931) (lf 8389369933) (lf 3383707)) (node (lf 119857371898002) (lf 125907840344261) (lf 1892455) (lf 3359055)) (node (lf 22542605918217) (lf 14027432133) (lf 132507192058063) (lf 3441021)) (node (lf 132503030849705) (lf 14430150867) (lf 16577781943) (lf 123159664394326))) (node (node (lf 7674566190327676371080) (lf 864795044787683500) (lf 6510338127) (lf 3375401)) (node (lf 8191210140627843104910) (lf 56629748359175) (lf 128108608659657) (lf 3440987)) (node (lf 1433773) (lf 7449731087) (lf 132507192107217) (lf 117657408552976)) (node (lf 12550856883) (lf 121510330671253) (lf 68726792364093) (lf 12550856883)))) (node (node (node (lf 4630683653) (lf 11437260579116744491030) (lf 1108007568553853078) (lf 210014908956734)) (node (lf 5704425491) (lf 864796144299327646) (lf 12986944728738600452128) (lf 3424567)) (node (lf 55528894308389) (lf 44535120437257) (lf 68727060930637) (lf 3457383)) (node (lf 3288719399) (lf 62128917192777) (lf 2007267) (lf 109962437656616))) (node (node (lf 4764917767) (lf 1581225) (lf 68725718605909) (lf 3219847)) (node (lf 10256777031044682629126) (lf 9445602264933595480224) (lf 1603340847750594628) (lf 3375433)) (node (lf 56628540137479) (lf 181425459019852) (lf 1080994217999302828) (lf 3359091)) (node (lf 26941189333009) (lf 132506252353681) (lf 2007253) (lf 125357211287616))) (node (node (lf 110512261111943) (lf 4362575925) (lf 123709890928845) (lf 3277079)) (node (lf 4093911061) (lf 125907571875973) (lf 1612345298024710182) (lf 3424597)) (node (lf 1333088032240467976) (lf 15906480325) (lf 131957436039342) (lf 3359103)) (node (lf 132503030833297) (lf 14430134419) (lf 2056315) (lf 131956428636256))) (node (node (lf 7674638256168252833928) (lf 4362592315) (lf 6376054815) (lf 3506473)) (node (lf 4362346527) (lf 12027736546106405347334) (lf 15638257833) (lf 3408225)) (node (lf 1417261) (lf 16040730831) (lf 141303419347153) (lf 1376296)) (node (lf 33538661834789) (lf 1098995421161226388) (lf 14020088513050138345532) (lf 33538661834789)))) (node (node (node (lf 11074084997) (lf 1396149973036613654) (lf 14967087323) (lf 17249050849)) (node (lf 5704687637) (lf 35738356260913) (lf 123710025212065) (lf 3375425)) (node (lf 10773348923201055662084) (lf 1477220814650114056) (lf 68726792429613) (lf 3309933)) (node (lf 7449468967) (lf 132505178595529) (lf 2023651) (lf 105565196386356))) (node (node (lf 13355786375) (lf 12819341499) (lf 68725987057749) (lf 3293443)) (node (lf 100615985488007) (lf 55531042054213) (lf 130307766132933) (lf 3490121)) (node (lf 100617059360903) (lf 14631420108) (lf 7584211047) (lf 3539315)) (node (lf 26941055115281) (lf 1728595) (lf 16980549813) (lf 116561655005256))) (node (node (lf 900812293645844612) (lf 8389140541) (lf 1135030266232520916) (lf 3440927)) (node (lf 10478164998020239884300) (lf 954875284611965060) (lf 131407143297191) (lf 3359063)) (node (lf 11342766217) (lf 1695823) (lf 62129856946225) (lf 3473791)) (node (lf 8855301943827497320616) (lf 46734814781461) (lf 1007707) (lf 131956831289446))) (node (node (lf 5570207763) (lf 4362592303) (lf 123710025162911) (lf 3244331)) (node (lf 6509830161) (lf 127008023060679) (lf 15638241481) (lf 3514795)) (node (lf 4094009381) (lf 16040845519) (lf 9445818464107209818288) (lf 1638472)) (node (lf 1387141674136125460) (lf 52232641470487) (lf 141304224653533) (lf 1387141674136125460))))) (node (node (node (node (lf 1204359) (lf 12685058213) (lf 1540282755446259734) (lf 9445872513899808129212)) (node (lf 14161191059) (lf 4228309039) (lf 1008928926708908190) (lf 3391797)) (node (lf 123708011454623) (lf 963883583378350214) (lf 132506789159081) (lf 3391845)) (node (lf 15906250925) (lf 53331750412361) (lf 1007667) (lf 1884262))) (node (node (lf 13221666949) (lf 12282290327) (lf 14698569883) (lf 17248952545)) (node (lf 116560313360530) (lf 11806208975238779502624) (lf 1153045214430625952) (lf 3522881)) (node (lf 1368103) (lf 1044949476249747652) (lf 132507057823949) (lf 3375473)) (node (lf 12819226791) (lf 114912724066449) (lf 2056371) (lf 125356540198966))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 68725718556749) (lf 3482023)) (node (lf 1269787) (lf 11953868503918762827780) (lf 9003056068993060733092) (lf 3260747)) (node (lf 1035923583082487942) (lf 7315497029) (lf 7449927759) (lf 3375485)) (node (lf 62125695639569) (lf 5839151123) (lf 2023639) (lf 126458065109076))) (node (node (lf 113811198713999) (lf 139100906021045) (lf 53332690001999) (lf 3211559)) (node (lf 122606352326799) (lf 56630151028807) (lf 9076870068535266164902) (lf 3539287)) (node (lf 385069) (lf 7449731143) (lf 1657386792527724592) (lf 105562780467216)) (node (lf 3959873587) (lf 1531270608053633044) (lf 16846119099) (lf 3959873587)))) (node (node (node (lf 2483101701) (lf 1499191) (lf 999917328870719638) (lf 7449862207)) (node (lf 7748434236364146507923) (lf 105015911309471) (lf 53332555735073) (lf 3522869)) (node (lf 29140078370853) (lf 44535120453701) (lf 68727060930661) (lf 3359079)) (node (lf 15906349229) (lf 62127843418185) (lf 1666398938913718322) (lf 109961766567966))) (node (node (lf 4764803079) (lf 1499305) (lf 53332555817045) (lf 3162371)) (node (lf 47832447049751) (lf 12953559217) (lf 15504023779) (lf 3293509)) (node (lf 56628540153895) (lf 1044949476249747592) (lf 132507057627309) (lf 3482023)) (node (lf 16040452239) (lf 132506252353737) (lf 9224480056518695862450) (lf 116561118134336))) (node (node (lf 40134926016521) (lf 4094124085) (lf 123709890978005) (lf 3178761)) (node (lf 4093861909) (lf 112713432342661) (lf 61029808365607) (lf 3277139)) (node (lf 26940786663433) (lf 14832771277) (lf 132507192058031) (lf 3473789)) (node (lf 132504104607919) (lf 14698586323) (lf 16577650871) (lf 126458199326806))) (node (node (lf 7674638247921714299016) (lf 1135012671898730668) (lf 6510338079) (lf 3408169)) (node (lf 8191210140627843072142) (lf 56630687948871) (lf 16175145191) (lf 3490139)) (node (lf 1532077) (lf 100949364644900102929432590) (lf 141303419363537) (lf 126453501706256)) (node (lf 12282388627) (lf 1098999269653364932) (lf 1711436586065690716) (lf 12282388627)))) (node (node (node (lf 4630814725) (lf 1396149973036711974) (lf 6376104027) (lf 210014103650366)) (node (lf 46732801122323) (lf 864796144299262110) (lf 1585320401457250336) (lf 3473719)) (node (lf 55528088969221) (lf 1477224663142154308) (lf 68727060930605) (lf 3506535)) (node (lf 4228259887) (lf 53331750363153) (lf 2007251) (lf 116559507521576))) (node (node (lf 4765048839) (lf 105565331554472) (lf 6241869909) (lf 3227907)) (node (lf 100615985488019) (lf 1613893) (lf 1603340847750594596) (lf 3408201)) (node (lf 10847144907794660253702) (lf 1695949) (lf 1135039063399170220) (lf 3391859)) (node (lf 62125695688745) (lf 8855446076609906966728) (lf 2007221) (lf 126456722931776))) (node (node (lf 110510650499205) (lf 68723839311925) (lf 139103322218709) (lf 3326231)) (node (lf 6241394709) (lf 125908377247941) (lf 1612349146650951718) (lf 3473749)) (node (lf 1333091880732508168) (lf 13758931085) (lf 131407076245678) (lf 3383707)) (node (lf 132504104607913) (lf 14698569875) (lf 1024123) (lf 138553498501216))) (node (node (lf 1543675923) (lf 35738356211759) (lf 123710025195735) (lf 3522857)) (node (lf 6509830175) (lf 118211393167559) (lf 16175145189) (lf 3440993)) (node (lf 3288703013) (lf 14966972615) (lf 9445818464107210014928) (lf 1474612)) (node (lf 29140480991253) (lf 9003002017000365523092) (lf 1711436585126035516) (lf 29140480991253)))) (node (node (node (lf 13221568645) (lf 11437260579116744491030) (lf 16846135515) (lf 17249050817)) (node (lf 46732801122309) (lf 35738356260897) (lf 141302345474209) (lf 3408193)) (node (lf 125906229502117) (lf 1477224663142154248) (lf 13429734148748914294828) (lf 3342701)) (node (lf 7449600047) (lf 132506252353743) (lf 2023635) (lf 105565330604086))) (node (node (lf 13355835527) (lf 12685107379) (lf 6510321749) (lf 3326211)) (node (lf 118208171532423) (lf 46734143692805) (lf 130307497435301) (lf 3539273)) (node (lf 127005875364007) (lf 1679437) (lf 62129856897103) (lf 3252619)) (node (lf 62125695672361) (lf 5839167571) (lf 16443547861) (lf 125357748158536))) (node (node (lf 112711552868493) (lf 4094074925) (lf 1135030266232520908) (lf 3490079)) (node (lf 1302559) (lf 1026932878649892996) (lf 9076870068535266394310) (lf 3408215)) (node (lf 11879653541) (lf 5436465223) (lf 1657386792662171728) (lf 3506559)) (node (lf 1466419) (lf 51132995510293) (lf 1007675) (lf 138553901154406))) (node (node (lf 82814444134824463330082835) (lf 4362592287) (lf 123710025097375) (lf 3309867)) (node (lf 6510092321) (lf 118210990497927) (lf 15638241449) (lf 3539297)) (node (lf 7315234853) (lf 14966972559) (lf 9445818464106941382832) (lf 1736788)) (node (lf 1387137825643986964) (lf 52232641372183) (lf 139104127525053) (lf 1387137825643986964))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18523f0c2e90801 0x1f9614487e38bae 0xf823f3c3bf0805 0x1d3436b85ef0b0a) (w 0x1c2438586450c8e 0x1fa628782bd0976 0x1c1a3f5c5850c29 0x1fbe39487ed8e96)) (q (w 0x164e30485930c0d 0x1ad4303c7570db9 0xba418e84070c13 0x13542c5821a8fe3) (w 0x191c32487150d32 0x4bc20386e30dca 0x1d5c34847f385d2 0x1fde23787e48feb))) (q (q (w 0x1bd43fcc74b0e91 0x132a3fec5ef0ff7 0x85a262c4c50b2a 0x4740b582870252) (w 0x18c431c86610cfa 0x132e000862f0c6e 0x19862d085ab09c1 0xb7a3ffc53d0c25)) (q (w 0xfbc1f98525004e 0xf3c2dd85e30c02 0x200e04180ca9003 0x1854402c5870431) (w 0x19243ad8699100f 0x202637086e50c8a 0xfc2405c58d0805 0xfca1f8c3f90b2e)))) (q (q (q (w 0xfe62dd86010b4a 0x203605781e10431 0xc22407c3bf07c9 0x204620784110b96) (w 0x1d1c409c7570ea9 0x11d44048402902b 0x105240bc3bf015e 0xfd2207c40f0b3e)) (q (w 0x1ca220ac0a305a6 0x20662af85ef0ff2 0x185a40dc5830c31 0x1eca40ec64d0eaa) (w 0x1eea3d9c61f0c3a 0x1eee3d987d70c56 0x5ca3ebc59b0c01 0x1342145c28b051a))) (q (q (w 0x207434e481f8956 0x1b42410c2a1103b 0x10041f186dd0eae 0x206c26843e3877e) (w 0x208e3a5869e9037 0x1bca412c7450d85 0x20a63aa88278eae 0x1cd42c7482b892e)) (q (w 0x16c42e947358c9a 0x20be2da85d2905b 0x1a7432687550c29 0x20ce3a086889063) (w 0x20d638a872f0dc5 0x1b4a41bc5890971 0x20ee37a88398e96 0x20f63be84fd0f09))))) (q (q (q (q (w 0x1b7241fc5010981 0x1bea413c401104e 0x210635286fb8dfa 0x208c3434843892e) (w 0x211e17e8412908b 0x1dd4424c2350ef5 0x21362eb86109097 0x1b52427c00d03fd)) (q (w 0x1a340ff48518e82 0x1042429c6d90c92 0x1614308485588fa 0x19243af48578802) (w 0x190c37a849890b3 0xb2c1f7485b8da6 0x217e2eb861290bb 0x103a430c8430555))) (q (q (w 0x9ec30a486385fe 0x1a72433c5d710cb 0x1a7415448698eae 0x184c435c7550c9a) (w 0x21be3fa869c90db 0x85a438c6530169 0xebc25348738d22 0x21de2c3861090eb)) (q (w 0x1c3c43cc7570e4d 0x21f6292859290f7 0x1b2243fc74b0e51 0x5ac19a867f0de2) (w 0x220e04280089103 0x215a442c0a10011 0x1a021b4c36906da 0x104a1b6c16b0c82)))) (q (q (q (w 0xf341f946818b2e 0x221e3f5840090af 0x125a444c58b0971 0x14f430b488b88d2) (w 0xcb41a6832e911b 0x195e3208656911f 0x164a448c74b0d0d 0x1bf434648938a56)) (q (w 0x214c1f348958db2 0x1b5a44bc1e110a7 0xf9c44cc70b0e5e 0x143c3c2489b8972) (w 0x21a64348754913b 0xaaa435c86b0c2d 0x16341f4489f908a 0x216c1f542018402))) (q (q (w 0x228e37e86d89143 0x164a452c5ad0825 0x1d5c38748a78a1a 0x1852455c7051153) (w 0x161c30a48ad8bba 0x22c645584d4915f 0x1282459c5e30855 0x16341f348b588b2)) (q (w 0x19fe33f816a916f 0x159443cc8790ea9 0x155a45dc6171173 0xd542bb48bd86f2) (w 0x23061a9833c917f 0x129c1bb88c3883a 0x166430048c5894a 0x18542c381fe918f)))))) (q (q (q (q (q (w 0x193432187550d0e 0xaa434e869f1193 0x193438784d09197 0x233e3f58402919b) (w 0x8c40a2817103e1 0x21bc15248d1846a 0x20ce419874c90df 0x17ca469c7410e99)) (q (w 0x235e10188d59066 0x80a442c0a31109 0x227e08a81c5113e 0x1a7c46cc27b0549) (w 0x7840fe86870c86 0x237622285f291b7 0x9bc198801d0419 0xb2c1f8845b069e))) (q (q (w 0xf3c1e8833d0012 0x107c2d7426f8b5a 0xb2c004833d03d6 0x9bc1fa83f305a6) (w 0x5140b68171110a 0x7ae11882330456 0x17ca137c84503f9 0x230c1f948df8bae)) (q (w 0x108c2f448c387ea 0x20542f848e182e2 0x230c10285ae91c7 0x1fd43a3420591c2) (w 0x9ec2f9821511cb 0x97422280ab0bae 0x1dfc1e682051022 0x83c14d82370f16)))) (q (q (q (w 0x17cc4728216840b 0x95c10ac5d704f6 0x239e115877891cb 0x149c3c248e98eee) (w 0x6c41c281150af6 0x1a2415584950406 0x190c322869f0dea 0x18b419e87490e9a)) (q (w 0x108c2ea85f30122 0x3fc22284631186 0x89c11088110b5e 0xf343c5877904ae) (w 0x23a42e8829b0912 0x2044231886491d7 0x87410b80ab0b0e 0x1a7432686910eaa))) (q (q (w 0x1e123aac27b0552 0x23b61f7889f05ae 0x2042477c27b042d 0x21bc10b48f19186) (w 0x130c3c248f384f6 0x9540f088f291eb 0x8cc3bc877701fe 0x212c09387750276)) (q (w 0x208e411874891ef 0x1d2c33748f9854a 0x1d0435048fb8d0e 0x109424248fd8ce2) (w 0x3bc0748377084b 0x16bc2fd83f2890b 0x24413782aa91ff 0x131a137c1c90202))))) (q (q (q (q (w 0x4543c2890185a2 0x3fc44f4903821a 0x24401289010f0a 0x186c22d878907e2) (w 0x1e2a482c2cb0b6a 0x10b422d820311aa 0x241e1fa83ef0122 0x1d8c1f8826f0f11)) (q (w 0xcc41d3834f074a 0x3fc479426f8596 0x242e46a81fa9213 0x24362eb8263088a) (w 0x784487c5b51206 0x57413749118eee 0x98c488884b0eea 0x2422137c77703c2))) (q (q (w 0x187c489c77b04aa 0x49c0f0826f0f16 0x243c3c5426f8eee 0x1002487c255120a) (w 0x245e36e891588d2 0x17cc3a389198c9a 0x1e2c222890f0b0e 0x1dec3ba8255120a)) (q (w 0x9bc3bc822d045e 0x24162da85d30eee 0x24120f5c5b503d5 0x8b43bd890f0b1a) (w 0x9bc3bc822f0eea 0x24162da87770ba6 0xf442d785d5120d 0x95448189050012)))) (q (q (q (w 0x8bc110877b0eea 0xb2c1378779045a 0x16d42e9804505c6 0x16340fe426f8eee) (w 0x1b7434484011207 0x1d1c3a6864d0c8a 0x111404884690be6 0x107c3c583f304c6)) (q (w 0x24161e785d50bc6 0x98c48882151095 0xfcc21684530f16 0x16d42d781df0eee) (w 0x23444894907879e 0x8843bc8907010a 0xf3c48285af03be 0x7ac3bb826f067a))) (q (q (w 0xb8c17e82f90f02 0x136402281270b8a 0x1dea0f5c5b509b6 0x220a137c61f1212) (w 0x117c1f783f3004e 0x77c110877904de 0x16d409384890b5e 0x19343a388de9107)) (q (w 0x9bc3c58445122e 0x186c3c549058ba6 0x7142228789120f 0x1a7437982ab0926) (w 0x11a420086dd0c9a 0x8bc3bd877501fe 0x7844824909845a 0x220c1de89090ef2))))))) (q (q (q (q (q (q (w 0x174c022812705c6 0x187c3c548838b6a 0x241612a82630ef6 0x190c08686870405) (w 0x125c16f86f50986 0x3fc2348395004e 0x1dec3c4809107de 0x186c47f85f90bf6)) (q (w 0x174c482877d0c3e 0x17ee2d385a50b6a 0x11ac11280f10ee5 0x16340f084010ef2) (w 0x20c36e868903fa 0x2432686450102 0x9c04887470e9a 0x11141f783f30be6))) (q (q (w 0x17542fd878b08be 0xdec1bb88830b4a 0xb8c1fd83070676 0x174c48280450912) (w 0x20400445fb8b6a 0xfcc20880271107 0xf3420f842307de 0x22c04288f0883f)) (q (w 0x22e110823711a2 0xcf40a4841f0b5e 0x1e0418183cd11ee 0x7ac26d80450bf6) (w 0x1ddc26c85c50b6a 0xf342da808a8bf7 0x78413788e08117 0x24140938779028a)))) (q (q (q (w 0x116c476878891e3 0x1dec07f88eb0c36 0x244478820f045a 0x16d42e989051186) (w 0x230e0a483cd066e 0x78413781710bd1 0x10441138779028a 0x52404585af1186)) (q (w 0xce418388f7079a 0x49c48285fb066e 0x7ac26d84dd008a 0x16d426c85c50ba6) (w 0x3bc3b9408b8eee 0x1dca137c0ab01e6 0x209439045fb81f2 0x54a412c54b066a))) (q (q (w 0x1b9444348c3821a 0x1a6432286490eb6 0x9ec23482170d2a 0xf3407f8754910f) (w 0x1d560228127060e 0x1d6c475c7410dc1 0x2194478c40111db 0x11a444385870b1a)) (q (w 0x16bc20f85e8910f 0x1e2430d820503be 0xc0c1e68755038a 0x5140b888870f02) (w 0x8ac474877b0eea 0x22c0f982310466 0x49c2e282e30ba6 0xf6c26d84d9008a))))) (q (q (q (q (w 0xaaa045c1eb0b6a 0x7ae07780f304aa 0x81607c827f0551 0x23d20f5c1eb0ee6) (w 0x159c08681150a1a 0x191c338872d02a6 0x107e35086a30c8a 0x1bdc3aac7410d71)) (q (w 0x23de24b831f11eb 0x7ae0e2841f03d5 0x107e3ad87410d29 0xc7a34ac615042e) (w 0x1bdc02786450d72 0x2bc3b948ff8ec6 0x24260278762920b 0x19f4487c73f0c6d))) (q (q (w 0x130444e49118002 0x244e2608784913b 0x1304263818d0a6d 0x246e1358172922f) (w 0x246a338c7410ce1 0x243c362426784ce 0x152a487c3350002 0x175c3f1861104fa)) (q (w 0x1ff63fe84909237 0x247632187490be5 0x245a48fc7fb0be5 0x7840fd492185b6) (w 0x24962c184b69247 0xaf41f089190da1 0x16cc3c58785087a 0x244a48cc3bf0b62)))) (q (q (q (w 0x244e15b82bd0a1a 0x1b443a383e10bde 0x175c20086dd0c9a 0x249e21e83bf08d2) (w 0x24a6369874b0d6d 0x1dfc48c89270f15 0x7ac3ba492785c6 0x1de4113822f044a)) (q (w 0x1e24443839511d2 0x249c30f861b0ef6 0xfec183837b1232 0x1364022812705c6) (w 0xc34045877f09b6 0x21ce326887283d7 0x1bca48cc43f0931 0x23bc3bc492790e6))) (q (q (w 0x1dec093892b8276 0x244c2b3492d83be 0x1dd4489c1c5062e 0x1a4435c872d125a) (w 0x1be432686450c8e 0x136417186f30dee 0x1e241ca877b09b6 0x24be29884c0925b)) (q (w 0x24c615b82bd0f0a 0x85a499c5310985 0x78410b49358b16 0x178c49685ae926f) (w 0xf82496c4db07a6 0x1b4c496833d1262 0x3fc24c86f50c86 0xc0c26d84d9087e)))))) (q (q (q (q (q (w 0x17143c483950ef6 0x7ac3c0808b0efe 0x24b630d861f0b62 0x1852498c1150971) (w 0x90c14949399052 0x18fa121c0ef01d6 0x24ac3ba42938c82 0x1a4435c872d1226)) (q (w 0x1be432686450c8e 0x3fc24c86f30dee 0xe54496858d087e 0x187c30d877b0f12) (w 0x136409382e30b62 0x18fe045877f09b6 0x1dea320c2350c59 0x23960f0862911ca))) (q (q (w 0x1ddc47284890c81 0x1e2c21e81270466 0x12d2320c7790efe 0x1b4c38383e10b12) (w 0x4ec32047078c86 0x30440846418116 0x1c8448d846f0ee6 0xf0419a86c30c6a)) (q (w 0x10f426683e1077a 0x1d64314877b0ab2 0x179c0f685ae8c6b 0x14a419e817307a6) (w 0xaf43c284c10a4e 0xe1c31a45e7856e 0x1d24321830d071a 0x17cc3a686450daa)))) (q (q (q (w 0x175c314877b04ba 0x1adc2f38317087a 0x9742f987490c86 0x1142e282e3028a) (w 0x1e0418184db09b2 0x1904045877f087a 0x175c314877b03d6 0x9ba2f3c63f0f16)) (q (w 0x1d6410e84990fee 0x17ca137c6930dea 0x10f431ac74904ba 0x119441247218bae) (w 0x1f8c309838d070e 0x1c84321875904de 0x69c09f877904f6 0x175c2f381930352))) (q (q (w 0x13342ac86290ef6 0x1dfc3c5843d024e 0xa8a137c63f0116 0xa6c31645e784ba) (w 0x10a42f447218912 0x22420588d10b5e 0x3b602280ed01de 0x11bc3af86fb0921)) (q (w 0x23fc24c440b8fee 0x1dcc07680f30206 0x1de4390877b0816 0x5c40d481a7027e) (w 0x1e0426d85c505c6 0x22c3bf878b087a 0x1dd41378789072a 0x3b60f5863f0c82))))) (q (q (q (q (w 0x514244822d0c59 0x1904022826f01da 0x1bd424940ed8c7e 0x1d2407c846f0c86) (w 0x95c06088df0ee6 0x18a4472877b0ef2 0x1e1408a87e90f12 0x16dc2d988110eee)) (q (w 0x19043ba80ed0b2e 0xc0c31f878b087a 0x49c18681eb0f02 0x3b6045877f008a) (w 0x12442f7855b0c21 0x191437987470eb6 0x100436e86e10c9a 0x1e2c23485d7087a))) (q (q (w 0x227209fc3bf0c3e 0x1bf437241a78a1a 0xcc20f5c6990353 0x3fc249405780ae) (w 0x102e3c0846904df 0x102a31fc11502a5 0x1b7432686f3087e 0x4fc3bd84690802)) (q (w 0xbf43c083bf0f12 0x22c3bf80ed0efa 0xa7c3f1440b85c6 0x1d1c3ad84930be6) (w 0x1b8432686450de6 0x10f4390c4010dba 0x1dec3c584690bae 0xefc20586290c36)))) (q (q (q (w 0x3b43be82fd0f02 0x3b6045877f05c6 0x10f42eb83bf0e41 0x1c8621e826e8817) (w 0x1c8437a86430c69 0x1e2c21e85d708c6 0x1dfc314861b0ef6 0x1fa231ac0ed0116)) (q (w 0x1ddc3c28775022a 0x16dc2d9878b0c82 0x1e24045877f0b62 0x175c2f746418c6a) (w 0xc5c15b81a70e43 0x136c26c82e30f16 0x1ae437a86430e92 0xe5424886f70c8a))) (q (q (w 0x3b423186350f12 0x9ec49b41a78c82 0x8cc3bc87770fd3 0x1dec48987750276) (w 0x1cb432081a70c3e 0x191432386910d72 0x1bcc37b86f90c9a 0x49c17183950922)) (q (w 0x22c3bf84db09b2 0x18d43c480ed08c6 0x1934379826e834f 0x3b423184010dba) (w 0x1e0409f877b077e 0x1e240d3877d05fa 0xb8c045877f0c6a 0x3b6045877f087e)))))))) (q (q (q (q (q (q (q (w 0xf9209fc5e30b5d 0x1b440d3c43f013a 0x11a420086dd0c9a 0x22c3bf83bf05c6) (w 0x23a4443877a89b7 0xb8c26d87770462 0x17142e944db824e 0x190607684d90c6b)) (q (w 0x175c23782890d29 0x204608a84ba8c8f 0x1dd23fdc7fb0931 0x85408a87790276) (w 0x1914344812703f6 0x175c12b85f30e9a 0x191436a83e10b1a 0x175c12b85f30e9a))) (q (q (w 0x1624498884a913b 0x191436a870907c2 0x1df415e889d0e9a 0x10f426d878105fa) (w 0x16dc3bb85b30f0a 0x1dfc32085b10f16 0x8b40a248d18116 0x1e242bc81a103ae)) (q (w 0x23442f7850d0a1e 0x3b426e84d9008a 0xaf444e877b0bae 0x136c3c082fd0efa) (w 0x1ddc2d98785087a 0x19042d8878b0b6e 0x124a045c08b0efe 0x16341f040ed904e)))) (q (q (q (w 0x13662d985d283af 0xa9226dc3bf0801 0x209e0fe8641908a 0x15da44ec91f0925) (w 0x101a468c57f030e 0x234429c48e583d6 0x56c0a248d18aee 0x208c2f8415b8342)) (q (w 0x86a411c2570556 0x145c2f848ff83d6 0x19d437e86bc9227 0xe540ab831f0ceb) (w 0xaf418c46bd838a 0x246e15e83e08633 0xf9248fc8510e99 0x1d3436c85f30b0a))) (q (q (w 0x1a2434686450c92 0x18e431b80008c93 0x191436a83e48c6f 0x17cc0fe874d0b1a) (w 0x16cc26046398c92 0x1a262c683e48c8b 0x1c9236ac0ab0439 0xd1c2f746d986da)) (q (w 0x19de32586769257 0x85c496c64b0d35 0x24f61ca831e9277 0x5aa325c64b0d1d) (w 0x23d424c49119222 0x192632481fc927f 0x19f40b549418b0e 0x17bc48f83e48cfb))))) (q (q (q (q (w 0x1b1636283349287 0x1be4396c72f0e59 0x251e15e8316928b 0x19ba4a4c1c50c7d) (w 0x1cbc35d494b8fda 0x24661ca89188d77 0x21924a6c92907cd 0x1b4c1f5494f8b0e)) (q (w 0x14cc26149518c86 0x255612a889e92a7 0x124a4abc2b707cd 0x18bc0004959887e) (w 0x1b4c1f2462f8c62 0x181c34246318c86 0x19ce397867292b7 0x216637288590c21))) (q (q (w 0x10124aec3bf1229 0x11a4205495f91fe 0x258605584068817 0x1a7c321874911bd) (w 0x3b24b2c8d912c7 0x78410d40ed88d2 0x24421683f292cf 0x25ae16d84c692d3)) (q (w 0x86a4b6c11502a9 0x24da326c64d0d22 0x161c2f9469190de 0x1d244b7c1fd10df) (w 0x16ba321c6430d0e 0x25ba343c3d103de 0x251a3a4c7510d1a 0x1d5c336496f8d6a)))) (q (q (q (w 0x25ce30d857e92e3 0x192240bc289102d 0x3aa324c263013a 0x11c18f40838106) (w 0x190632081fa81d7 0xd8c0cf86d90a95 0x1f8c0c0855b04a2 0x17bc2f984910c22)) (q (w 0x1d043a386f30eb6 0x257436e86e10eae 0x104236cc43d0bae 0x11a436c4975879a) (w 0x145c13085f08db3 0x25e60e182aa92ef 0x25ee10f81eb0809 0x21e630888790ac1))) (q (q (w 0x54a4bec2b707e1 0xf341fa497f8cee 0x192622586489303 0x18524c1c7570e09) (w 0x18e24c2c47504fe 0x12da4c3c2630896 0x262e0ff89898b16 0x1aa43a0868f0e12)) (q (w 0x7fa347c7530e9a 0x12dc25d858b07be 0x1d1c34287050bde 0x17ca4c6c50f022a) (w 0x112c407891f923e 0x25ea4c7c263013a 0xf924c8c289015e 0x247e2eb844b123e)))))) (q (q (q (q (q (w 0xf924c9c53d0c21 0x22e430849958896 0x265e3a0875a9173 0xa5e0b6816f052d) (w 0x171427584af09c9 0x24a649483209333 0x17c4469c8d30e11 0x267623d840c9337)) (q (w 0x267e1e984770819 0x173c05d83d50825 0x268e2c185ee9343 0x1b843a0875b0fc5) (w 0x269629e84d68dc3 0x269e26b88350809 0x15524d4c74b0e21 0x152444049ab86f2))) (q (q (w 0x162426a49ad8a8e 0x158443d84d0935f 0x26ce304831c9363 0x1584395c7410e55) (w 0x11c444049b58e26 0xd0c28b8283050e 0x1584309861106c2 0x1d04393875b0aca)) (q (w 0x135c38787130eae 0x26de29e85d7025e 0x134a4dcc7270ac9 0x14f428789b5936a) (w 0x11d43f249bb8956 0x87c2c684088fcb 0x87a4dec6970dc6 0x1d6c34b86190b0e)))) (q (q (q (w 0x1c4c38a87410e5e 0x1fbe3f78560937f 0x162c37e871709a9 0x14f426846e58dca) (w 0x98c22582009383 0x14f42b04201813a 0x27162c184d09387 0x1b9620286e512f5)) (q (w 0xa2405784751379 0x162c34d821e92f7 0x26fc3b084d30d52 0xa2405784750fca) (w 0x11641d184a6843f 0x1c263a087088d37 0x180a3f2c8990969 0x265c38948998a1a))) (q (q (w 0x22e62eb88b8932f 0x1b4a38ac72f0e29 0xe7c25249a99352 0x26fe23e84a4937b) (w 0x271e1cf847b0949 0x17c2387c9710e1d 0xe1425349718a1e 0x1b5c34582009393)) (q (w 0x1c2e397870a8403 0x101235cc72b0d71 0x16c197472b935e 0x272e29286028e5f) (w 0x101425c89830db9 0x1b7625582e9057a 0x22e24c1c03d09c9 0x1d6430949cd8a7a))))) (q (q (q (q (w 0x27461cc8320939f 0x15fa4e9c351094d 0x24eac4f9075e 0x13c19042938526) (w 0x87e29e821e93af 0x20824ecc2e909ad 0x12ac26948218a7a 0x1b4e43f86d293b7)) (q (w 0x208243fc3e50ac2 0x253418e49dd838a 0x11d413f882093bf 0x7140e1877093c3) (w 0x1a9e35486a68ee3 0x13524f1c761054e 0x7724f2c2e90956 0x71c3c449e78306))) (q (q (w 0xba44d349e98ec6 0xefc48f49a78a7a 0x27ae4cb8616923f 0xfca389c7410e25) (w 0x118c25149ed88ae 0x9a4132817293df 0x9a604e899484cb 0x1ee24c7c5d7131d)) (q (w 0x26123b3c767038e 0x265613f85d713c6 0x1802471c8e30fc5 0x175c4c249e3897a) (w 0x18042d184c893e3 0x27d623a87e293e7 0x24ca4fbc5c7105d 0x16fc48049338b72)))) (q (q (q (w 0x254e2dc89529203 0x27ca4b5c5bf12d5 0x2744c349f38b72 0xda62398368930f) (w 0x2490c5bf1241 0x18cc000463d8c7a 0x631d80008c67 0x5aa03fc65100fd)) (q (w 0x19ec0b5463b8cf2 0x1946360833482d7 0xcd233cc6c30669 0x1b2419a467b8d8e) (w 0xcd636583348d83 0xf2a1b7c6cd06dd 0x1ba420d43cb8d9e 0x1b1e375841a8d87))) (q (q (w 0x106a364c6ef0835 0x1c04256441b8dda 0x12b638184ac8d97 0x163a366c7370b1d) (w 0x1cf42c746cf8e72 0x163e39d858e8dd3 0xdba32dc7570cb5 0x1d5c361436f8eae)) (q (w 0x1b1e3a586c68d87 0x1b3a366c74b0d99 0x1bf432f46cf8e82 0x1fe37e807e8cbf) (w 0x1962364c6fd0d91 0x1d0c31d46598d52 0x19463a186508c77 0x5aa319c7450c65))))))) (q (q (q (q (q (q (w 0x1d1433c416b8e8a 0x198e39f86628cf3 0x1ab2334c73f0cd1 0x1cfc36546a98e7e) (w 0x639180008d5b 0x1aba33dc7230cf5 0x1bc431e46af8de2 0x1b0637886c08c7b)) (q (w 0x262a365c3391001 0x22240fd46eb822a 0xb4c00446ed822a 0x78c48846ef87a2) (w 0x7f408986f183ca 0xb4419846fd8406 0x1bb2380c3af09f2 0x1a7a376c8910fda))) (q (q (w 0x95422582ab0c86 0x26240fd4703813a 0x1d4c3a6864b0e12 0x1c8e08a850f0be2) (w 0x1cde13c80af0431 0x1d8439cc92d0431 0x14d40c786048e77 0xfc41aa85a50e7b)) (q (w 0x115c1fc85bb07e6 0x1d06144880c8e7f 0x1d0e1d78507065d 0x12e40bd83471101) (w 0xbac31b4745896e 0x1d2e2018407078e 0x128239ec73d0c01 0x20243f34757873e)))) (q (q (q (w 0x1a2c38584b69003 0x45439181fb0b06 0xadc1fb48898a1e 0x1c8c2c388889313) (w 0x222635582c68e47 0x1fb43fc89a3096d 0xf0c1e0890e9317 0x27e61ca83209347)) (q (w 0x7f249fc93f0641 0x22de4488839116e 0x244231cc9410c71 0x54a4a0c12b0262) (w 0x4bc26949fb824e 0x22b24fec4ab0a7a 0xe4c19a48ad88ca 0x169420949ff8716))) (q (q (w 0x280e09789da9403 0x28162b2860f092d 0x2812503c1c50555 0x148a502c6ff0e66) (w 0x124a504c6c10e3a 0x10bc23288ad1052 0x28360f482189417 0x229a507c4650925)) (q (w 0x6944f34a11885a 0x284e2f2860493cf 0x27fc507c433141d 0x285e1ab8060942b) (w 0x217250cc12f09a9 0x12ac4e04a1b88b6 0x28762c382169383 0x218a50fc12d0435))))) (q (q (q (q (w 0x204c4034863817e 0x201e37f86f3125a 0x1052510c5d712e1 0x143c39044158b86) (w 0x65c0cc86128e43 0x194438d85209447 0x1a0a512c17b0ca3 0x85a0e5c1cb0c76)) (q (w 0xbf420646838506 0x5ec2904a278b96 0x1a0e0f386828a43 0x1352514c58b09a9) (w 0x6544ed4a2b806a 0xcc51541998332 0x28b625584b49457 0x1852517c36d0e3d))) (q (q (w 0x28ce13a8a318bbe 0x137a51ac34b0969 0x12ac5154a3785fa 0x28ee28686009473) (w 0x11b424b83630c21 0x14740bc85f0947b 0x29060148008947f 0x211a521c01302a9)) (q (w 0x3041144a45879a 0xb8c231840e948f 0x292e2ef86129493 0x29361fa835308bd) (w 0x293e360871d0a3d 0x29460d981bb0cfd 0x55a190c8f50641 0x227247ac2a911fa)))) (q (q (q (w 0x23f4154489d84ba 0xbfc061841291fb 0x1a9c1524a538b9e 0x20c641882a494ab) (w 0x862519ca331101 0x1a743fa8813129e 0x1c3c0ab494f8552 0x12e44a5815494af)) (q (w 0x12d24a5c4ab025e 0x40c15a4a5991a6 0xd9c26a4a5b83b2 0x297609784ab1406) (w 0x19fa513c3cd144d 0x14ec3084a5f850e 0x2ac171840e94c3 0x137c0d5817294c7))) (q (q (w 0x14b42d185e509ca 0xb7a532c5930c0a 0x299e1f983f506a6 0x237a534c33b08bd) (w 0x179430148f991f2 0x99c296860294d7 0x23041fa4a6d82e6 0x24b438c48c187e6)) (q (w 0x11b423286c094df 0x177c0f3869494e3 0x29d641c83e694e7 0x124a439c8730cd9) (w 0x295c26a4a779082 0x5ca52bc4ab025e 0x12420e9c1d3039e 0xbdc19e43218642)))))) (q (q (q (q (q (w 0x1a743fa821894f3 0x29f61e6841494f7 0x29fe17b84830819 0x2a0644782e10659) (w 0x512541c6ff0931 0x2a1627284df0356 0x2a1e197801f064d 0x253a544c2e1064d)) (q (w 0x4bc47a494f84f6 0x11bc43548f584f6 0x2841fa4a8b84fe 0x2a3e33888c2951b) (w 0x124c548c83b07c9 0x276c0a585609527 0x2254ac72d096e 0x20a43084a9787aa))) (q (q (w 0x1c4c3504a998926 0x2a761ba85549537 0xe1c18b8365092d 0xaec28d84b486cb) (w 0x2a861aa82de953f 0x86a551c03705e5 0xd7c2684aa5826a 0x95c2f84aa786c6)) (q (w 0x91612285e89553 0x1176230833908b9 0x2ca092c2d10249 0x182230c0010caa) (w 0x6603880730032 0x1292030c0ff12b1 0x2aae23f89598736 0x2ab629e85d71031)))) (q (q (q (w 0x21e629e85d710f1 0xa5614a81710531 0xfd214cc3770615 0xbf44d04aaf8b6a) (w 0x2ace31086009563 0x180255ac45707e1 0x1d7c30b4ab78a4a 0x2aee39685649573)) (q (w 0xfa255ec42d0945 0xec4c14abf9146 0x23de17488f69307 0x2b0637986070805) (w 0x95c2878a590bed 0x2b06560849294b3 0x24762eb891d0eb1 0x1140d584dd028d))) (q (q (w 0x10441bb830889bb 0x171c1ea84131587 0x14fc17384d0958b 0x9fc237888c8a7f) (w 0x2282563c6f31026 0x2b1c24c4ac9857a 0x4961698124958f 0x1aae31786ab0591)) (q (w 0x135a2fbc7fb0bed 0x26bc3f047fb90f6 0x137c04584e090f7 0x14f40d48ab8935f) (w 0x11ac24b4ab98fc2 0x12bc261446b81f2 0x13ac25786449597 0x2b3e1e68412959b))))) (q (q (q (q (w 0x2662092c12507e1 0x24e42494ad18286 0x13ac25789ae9273 0xda41b74ad38b8a) (w 0x204c303854305ca 0xdbe41a84d086d3 0xc9a56ac83509a9 0xf341f74ad785fa)) (q (w 0x2b6e16883ee95b3 0x164a18fc6b5063d 0xebc2c04add88ae 0x2b864cb861295bf) (w 0x180a3f2c7e507cd 0x30c5674ae384ce 0x2b9e25584b695cb 0x16ba574c3af0949))) (q (q (w 0x7f2575c5b3095e 0x9ec10c4aed83c2 0x2bc612b872295df 0x2bce1f7802707e5) (w 0x1c5426a4af58b6a 0x97447c4af78d2e 0x9e622580f504f2 0x202257cc83907c1)) (q (w 0x2b4a57dc46904f6 0x11a40304afd8a76 0x2bfe44a81fc80c3 0x95446cc0ff11b1) (w 0x28de2e58a369603 0x104a581c09d03f9 0x6340914b058b96 0x211e2e58846960f)))) (q (q (q (w 0xcb2584c2d107e9 0x2a1c5444b0b85fa 0x1ce639c86e69513 0x1c324f6c5bb13d9) (w 0x1a9c155497f92fe 0x2c3e1d084a4961b 0x104a588c64b0e19 0x1042589c41106ee)) (q (w 0x1a140fe4b158b8e 0x1b343494b178e6a 0x2c6e27986349633 0x2c761f9835307e9) (w 0x237a526ca4d07e5 0x95c47c4b1f8ea6 0x29ee53d82a49643 0x174a591c1e10d99))) (q (q (w 0x1c32592c5c509de 0x13ac31a4b278d4e 0x103402184109653 0x2cb62e383cd1657) (w 0x103c1b983d30679 0x171c197888f0826 0x174a447c03b0082 0x2a02597c5c70c4e)) (q (w 0x16542da85b31306 0xc27983010ba6 0x81c2614a818b8a 0x166c2ce86031663) (w 0x174a599c5250ba6 0xfe455a859f097a 0x149429582de966b 0x1c6449688ee966f))))))))) (q (q (q (q (q (q (q (q (w 0x221e09788869673 0x7f259dc46910cd 0x16fc5844b3d84aa 0x286e2dd8a1a9613) (w 0x10841f94b3f879a 0x16e455b4421884e 0x166c2d28b2a956f 0x274e4e985929683)) (q (w 0x2bb2431c47d10c5 0xb441f84b4384ba 0x29ae2928a6a968b 0x22ca0c8c1910a6d) (w 0x16e44e548b388ee 0x2d1e57f83e69397 0xfbc5a4c5a50c01 0x2d2e2dd834d06a2))) (q (q (w 0x244a5a6c255104d 0x784577491384b6 0x7241cc856495df 0x261e2eb89868733) (w 0x13925a7c1c50ac9 0xbf42e38a85111e 0x20ac30b488f89e6 0x2d46257888e9057)) (q (w 0x13e45a9c2d1064d 0xa925aac2f7073a 0xc242064b5781fe 0x2d6e1688ad896b3) (w 0x10425aec12702ad 0x16a42604b5f87a6 0x131c58384c096c3 0x2d8e2cb85a9160f)))) (q (q (q (w 0x21f25b2c3af0661 0x173c1144b678c42 0x12d42168a3a96d3 0x2dae0fb86cc9477) (w 0x2db622b85bb07dd 0x4e2243c339090d 0x62c09146698cd2 0x2a1c1aa82e096df)) (q (w 0x202c10d4b71864e 0x10441828a9696e7 0x1a525bac5cb081e 0x175c47982150916) (w 0x6942aa448b84f6 0xde401e830a96ef 0xb825bcc3270662 0xc72013c02707da))) (q (q (w 0xfb64f282e9029a 0x2dee1a584170669 0x2202522c5cb1489 0x48a5bec283050e) (w 0x19140c48b7f8052 0x18042d18b818986 0x2e0e30d852510fa 0x22ca041c0810105)) (q (w 0xcf2459c45107a6 0x5ca5c2c39b0746 0x1814300818f047a 0x8f637881fc831f) (w 0x2372378c5bf16b5 0x17ca46ec5d704c6 0x115442e4b5b84c2 0x2c450f811c90bb))))) (q (q (q (q (w 0x19fc33e863d0cc6 0x9ec23488ce8cc7 0x1b761df86dc970f 0x12da44ec4451139) (w 0x23fc2014b898a1a 0x47e08f895291ff 0xf2a5c5c3cd1611 0x27ac26943cb8cf6)) (q (w 0x27ae20f86128cf7 0x264a5c6c8a909a5 0x11a43084b8f88c6 0xde41834b918bae) (w 0xb441fb4b9389c2 0xd442604b958b7e 0x229e12488a6972f 0xfda5ccc4690921))) (q (q (w 0x2444be4b9b8b4a 0x2e76325871892fb 0x24525cfc373094d 0x28f651e835f0b0a) (w 0x80a5d0c89507c9 0xdd42ab4ba384aa 0xb725d2c5790b02 0xea42c04ba78052)) (q (w 0x11644e94ba98a56 0x2eae1e689ec93a7 0x6425d6c9971325 0xd4c013419186b6) (w 0x215e2da8856804f 0x26ba58ac3cd1629 0x16fc56d49af8b8a 0x2d2e1a78b4a95b7)))) (q (q (q (w 0x29aa42ac5c710a9 0x17145754a6b8b72 0x2b962e78ae495d7 0x2b12365c4530d95) (w 0x3e45454ac5800e 0x2e0e2d98b829517 0x29a2536c5bd14d9 0x11cc1b44a69866e)) (q (w 0x29c00280a886d3 0x138c2ce84e6814f 0x138e27b8b828153 0xcd21b4c38906d1) (w 0x24c2273c42f0876 0x24243be4b838956 0x2dae5b583e69213 0x8e403b8a2b1221))) (q (q (w 0x54c0ff81fb032e 0x19dc32589370436 0x65e09781e1125a 0x65c0a9817903f5) (w 0x4bc0f086770c96 0x67c439815282f3 0x65e501812f0332 0x5451580770c79)) (q (w 0x1fd40ff84b90436 0x19bc33688910fda 0x4bc08a84ab03c2 0x192c42781788333) (w 0xf0c374417983c2 0x148431e82c70bb2 0x4418883470aba 0x1c3425c84b70e8a)))))) (q (q (q (q (q (w 0x5540a9802f02f2 0x18ec357871b0332 0x4bc26a8a5d0cfe 0x4540f081970956) (w 0xf2437441979406 0x268c37441998bc2 0x194435485db058e 0x2222163c3470d8a)) (q (w 0x664374862f0782 0x5ec0cb82c70bc2 0x12dc18883470aba 0x29740bc870d0972) (w 0x55401781531406 0x5e6255812f09aa 0x8e433e89ad0d59 0x1f8c3088181033e))) (q (q (w 0x1b34363875f0bde 0x1f9c36f81a90ff2 0xefc0f480ad00f2 0x60411c8a5e80f3) (w 0x1fe43af85ef0fc6 0x19f20ccc6df0352 0x1cd43a385ef0302 0x67e1088239050e)) (q (w 0x1d7c19a80cf0d91 0xba4256819f0c2a 0xa4c0cc840105ca 0x67e05886370c7a) (w 0x150c36080cf0835 0xa1c31d871b0a3e 0x1f8c30881810472 0x6643fc875f0bde)))) (q (q (q (w 0x1f9c36f81a911d6 0xaf41df8079033e 0x1cd203cc2b9057e 0x2b41088293095a) (w 0x100c3f182eb05d2 0x33e30388130802 0x1b442f9807907c9 0xaf415f80cf0e8e)) (q (w 0x143c2a54079877e 0x163c1b68725095a 0x84411c82870302 0x17bc2f982e505d2) (w 0x100420187e30c22 0x228c30388130ea2 0xefc03c83e10da2 0x33e08d81fe80f3))) (q (q (w 0x80a0ccc92907c1 0x10b412483e5112a 0x27920cfc6010c06 0xfb425c42119352) (w 0x1b5c45486bb0e16 0x12ac1df891b0da2 0xb1e1aa85928473 0xc463fa860716e5)) (q (w 0x12e21e4c353174d 0x134a1f6c1ff1622 0xba4268441b926a 0x164a2a5c4ab0a43) (w 0x1012135c52d04d6 0x144425a458f85d2 0x86a2f0c5890576 0xfca31dc9e514de))))) (q (q (q (q (w 0x7a410d4651910a 0x95c24546af815a 0x2e7c251448b83c2 0x1b263f686ea8d8f) (w 0x157c2b2817b1411 0x85c01980b48e37 0x2bc10e47258432 0x11c430847458512)) (q (w 0x1acc17a47518bba 0x11c4239888085eb 0x1d4c35382a28d67 0x125c1a08492909f) (w 0x20b630d882c8683 0x30442a48738b8e 0x22bc07c88269113 0x4da44ac27f08de))) (q (q (w 0xa4a09bc63d0cd6 0x24c07080e30062 0xd8c19a809901a2 0x196c24984970682) (w 0xa9435286fb0d3a 0x11bc456861701f2 0x1352018c89504fe 0x29543b040d185da)) (q (w 0x3e413f803101c7 0x6340c1857a8063 0x12ac29e867a86c7 0x196e317864e8af7) (w 0x47608e863d0cc9 0x1592332c3951175 0xe942bb466b872a 0xd7c48748958a56)))) (q (q (q (w 0x541618077006a 0xf8420087e70922 0x20e447586fb07ca 0xefc3ac875b0ebe) (w 0x9cc528435f88d2 0x24da139c2a50556 0x4cc2a4828713d6 0xb1e1a982c69253)) (q (w 0x78449ac11503fd 0x1dec116884b0ef2 0x27ae3858b829353 0x472463c5a7118d) (w 0x4760fd81fd0026 0x9b2528c3610abd 0x2c0a52ac16d02e2 0xae44874a5d84aa))) (q (q (w 0xfc400d832894bf 0x4540ac432985a6 0x175c23480789607 0x2dce097893680f3) (w 0x1ffa5cfc53d0cd5 0x145c4404baf8bae 0x2ece2c585209763 0x7ec1418181032d)) (q (w 0x1fd444881e116e6 0x1fb425b866d1152 0x2ed625581150cde 0x8e24bfc97f096d) (w 0x2ed40a94239857a 0x56447d81fa976f 0xbd25dcc11503c2 0xb8c4b042f58526))))))) (q (q (q (q (q (q (w 0x2dfc26049618452 0x2b42014b7f8986 0x2ef61da85769777 0x11a405780f9129d) (w 0x10dc22486c4929f 0x16344774bbf8c6e 0x5360a688ee9783 0x2bca5e1c3cd16d9)) (q (w 0x2f1622b85bb079a 0x5f60be8181096d 0x2f1e125825306d9 0x181c40987eb0fc1) (w 0xa8a5e5c69d1793 0x4545db4845908a 0x2cac5ac4bb7825e 0x2f3615e8b8296b3))) (q (q (w 0x21ea319c63310e1 0x196c029487185d2 0xbc4058872a80a7 0x1cae51482168cb7) (w 0x21c243dc92d1152 0xaaa438c6071152 0x1c3c4ed4a2983f2 0x22ac0cb470f8c7e)) (q (w 0x984128811515ce 0x122a0cbc50f0e46 0x1dc08e48ab825e 0x7845b981fd0432) (w 0x1fa44898971026a 0x192c49685d704ae 0x2ebc3ac87f90ec2 0x10c44d6491384f6)))) (q (q (q (w 0x2f3e1318722935b 0x1c4c573814b09a5 0x1c2454a4bd18fda 0x1d1c3a6874f1152) (w 0x16242904a958956 0x23ac3898bd38fc2 0x2f562348b910eb6 0xaaa5ccc3951731)) (q (w 0x1ae43354a7794ee 0x144c28888808d73 0x2024405873a97af 0x202647889928e77) (w 0x1d6c2c487130a41 0xba429e89931012 0x202e08a81fa9013 0x25c2478ca6f09ad))) (q (q (w 0x21a4151484f909e 0xfc1844971975e 0x2f6615e83e6807f 0x23725edc0250245) (w 0x78c0fd4bdd8ff2 0x11b42a3861097bf 0xf14238840097c3 0x250426a4be385d2)) (q (w 0x4440dd815897cb 0x45c16284b897cf 0x11c423986c497d3 0xd842a1856497d7) (w 0x19f4096863697db 0x2fc60e282a297df 0x17662ec84170bdd 0x176e2ed82510be1))))) (q (q (q (q (w 0x264a5f9c5450cf9 0xd2c2af4bf58bae 0x2fe621d849897ef 0x19fa5fdc16b0ccd) (w 0x1ffa5fec27d04ea 0x300629e8bff938a 0x300e101810f0df9 0x1042602c0d70549)) (q (w 0x49c26b4c078b2e 0x302e2c184d29813 0x125a606c53d1326 0x4bc4384a15942a) (w 0x30460588636981f 0x7ea32dc1350cb5 0x192c15189370296 0x19520a5c6a7125a))) (q (q (w 0x9ba609c7250002 0xaf441b426f885a 0x27c31b48379236 0x446088867e982b) (w 0x3541514c178d82 0x306e05882929833 0x28d61618a3507c1 0x264a01bc03702a9)) (q (w 0x14f438d4c1d8baa 0x308613d8612983f 0x2e8a611c4470669 0x4641014c25822a) (w 0x19a433e4c2784a6 0x30a60a184e48cd3 0x290a5dfc09b177d 0x4c0ac4a43801a)))) (q (q (q (w 0x6d433e4c2b801a 0x43c1298202836b 0xd9c2ee8334985b 0x5621b3c6170c2a) (w 0x151430b4c2f82f6 0x28c61418a309863 0x4540f0810f0995 0x30d61d4833c9867)) (q (w 0x6fe0df81b70cf9 0x10d622384350d89 0x5520dac1bd0369 0x19f40da819500a6) (w 0x9445ef41bd8c6e 0x25040de8152888f 0xf9c1a286aa837b 0x8ec39a46ab87ca))) (q (q (w 0xbc01b423b842e 0xcc0158154805f 0x2dba017c02f080a 0x7d439a40218042) (w 0x43c12f8202806f 0x1fe056807e83eb 0x4bc5b9860f09ad 0xbac024831c96df)) (q (w 0x30de09784d697bf 0x13025dfc095177d 0x2b45064c3989d2 0x5c0088154941b) (w 0x48a61dc6af0526 0x36c6024c3d8a66 0x30162578c3881b7 0x14c0a786830369)))))) (q (q (q (q (q (w 0x79c11d40538c6e 0x6d603b8460829f 0x8ee3c181070ee5 0x442341c1c50acd) (w 0x20e448d41118c7a 0x30fe39685609873 0xa8a620c58703f5 0x310e0fd811d02ee)) (q (w 0x311612582530cfd 0x1012620cc410be5 0xe14075440585d6 0x311e04e877681d7) (w 0x2b7a202c0b10809 0xa3c0b94c498a0e 0x27c0da428f8522 0x16040d282669897))) (q (q (w 0x14ac1d288950c06 0x6242c948958b7a 0xebc283857e989b 0x3146162890e989f) (w 0x28d252fc2bf14bd 0x314e3f688390956 0x1582511ca230545 0x7cc6234c558a8a)) (q (w 0x316614f820298af 0x155a62dc43f0f05 0x192c52e4c5d873a 0x13d45c984e498bf) (w 0x31864d584e09727 0x1592631c8350b1d 0x10fc5484945928a 0x135a548c3bf00c2)))) (q (q (q (w 0x2ebe29e8baf132e 0x6a438a875f1819 0x79c3594c658dc6 0x31a62a784e098cf) (w 0x31ae31083b5094d 0x216a636c5510af9 0xd9a42dc91b072a 0xa4c41c87ed146a)) (q (w 0x185404d86f50b06 0x282c234835f01da 0xefc13d8a9100c2 0x1f9a030c0ff087e) (w 0x2ada04dc46915f6 0x14f44e2435f8c42 0x149427d84c2938b 0x1e621e807889f7))) (q (q (w 0x216a51ac54f135d 0x1cca42dc43f01fe 0x14ec2704c6f8d4e 0x20ec5cc4c718c26) (w 0x152a639c91b1077 0x1e43c5454b906a 0xbc409a86e4906b 0x1840588ac098eb)) (q (w 0xefc21f809501fe 0x4cc269406188d2 0x14545d840958a82 0x2ec663782a89583) (w 0xf9a51dca3b07c1 0xbac4d94c778022 0xb7448b49b3880a 0x31ee119877698f3))))) (q (q (q (q (w 0x6a438a875f1035 0x11cc2a384010dc6 0xb34262481b85de 0x2ecc10c4c7d8a4e) (w 0x1b9c371892d0e2a 0x116419e4bb38b1e 0x20e45b54c7f88a2 0xefc2c786dd0dbe)) (q (w 0x12e236ec4ab057a 0x1fb436683e703ee 0x46c44b41f79072 0x219c47684da96d7) (w 0x31ea476c47305ca 0x9f45114c81931e 0x309c08d823d1447 0x1d6436d864b0406))) (q (q (w 0x320e1f388b70d3e 0xc2a62ac1b918a9 0x3216196833106e2 0x1b42643c53b0151) (w 0xde1f3889b006e 0x2aa2640cc810f15 0x192c621455d8aba 0x7843244c438d4e)) (q (w 0x322e4488a5c9913 0x78413d82190d26 0x16442ce84c6991b 0x13d428487c0991f) (w 0x324e57089da9923 0x2a422a5c54b0fc1 0x325e63d8c95813a 0x1d6264ccc430ec1)))) (q (q (q (w 0x28bc28f4af995f2 0x2e442ad8942945f 0x124421e83bf0bae 0x1b4441c88130dea) (w 0x250e21e83bf07ca 0xba43f0858306dd 0x14f4234836f9012 0x250e23489429937)) (q (w 0x2cea1ccc72d0731 0x129a64ec8df102a 0xe942c04c9f8752 0x2dc65b88ade9943) (w 0x2e4a651c255168d 0xbbc4874b938b8a 0x27463d4ca585e2 0x32a64cb888c994f))) (q (q (w 0x27e2643c2e3190d 0x3c18e494d929a 0x92c49686bb0996 0x2d1c36d86d704a6) (w 0x3e0f0889707ce 0x297c23885dd1011 0x2ecc05880ad001e 0xefc174853d1036)) (q (w 0x5c1f344cb84f6 0x224441c81ff0d56 0x225e1618c508d57 0x1f9a5b5c2c516d5) (w 0xdc64147398e72 0x79444b858b0b0e 0x19f42888c54806f 0x33c1498637066a)))))))) (q (q (q (q (q (q (q (w 0x1b6c129824b0c96 0x225e44b83e7168e 0x225a5d9ca5f1945 0xde01b8c8b0e52) (w 0x257a44bcabd07c9 0x2972178c13505e2 0x32644324abd9742 0x2adc43e85d50492)) (q (w 0x5ca5d0c27b03c2 0x8a42d581ed18d2 0x1e0a147c5cd051e 0x325c6408c518c3a) (w 0xdba62ac1491096 0xe44028436f8a7a 0x193c19a831d062e 0x322c31782930d6e))) (q (q (w 0x78452f800f16d6 0x2c405683ff001f 0xefc2398471191a 0x1466538c7b0292) (w 0x1b3430c84cf0fd1 0x6a42ee892d0ebe 0x136c00786e70dbe 0x1de2007c2e91036)) (q (w 0x2eca028c22f00a2 0xa4c256439183c2 0x2d1c58b82bf057a 0x1b9a256c5dd04aa) (w 0xb94267c4db18be 0x329c1df84ad0722 0x78439c80ad0162 0x2b40078c7b04f6)))) (q (q (q (w 0x78413d87390162 0x5241df822f0ef2 0x3e0288ca718f6 0x118c250842d1579) (w 0xb82028c3af077e 0x5840b184fb1752 0xebc3a18a87064e 0xe4417184ce8723)) (q (w 0x174c0f0859d00a2 0x1e243be87790a0a 0x31ec1ed822f0f06 0x32046538c550b62) (w 0x14663d8c95001e 0x1e1a256c22f0ef1 0x13fc2e985c51802 0x1aac3c287110eb2))) (q (q (w 0x2c405683ff006e 0xefc2398471191a 0x329c62a8c810b62 0x9ec63d81e100a2) (w 0x1e1a01bc00f095a 0x1d62267cc910c6a 0xdc267888d1916 0x14462a8c810b62)) (q (w 0x12b413d8c7b03c2 0x1fb451d400f801e 0x1b7436f85d51072 0x12ac15e83bf0b1e) (w 0x7dc2ea8a3a806f 0x12ac15e88390fda 0x7de53089ae80a3 0xb14267c8a902f1))))) (q (q (q (q (w 0x2ed40ff83ed0d0a 0x13ee0f081150956 0x14a317c1131865 0x2ed40aa817914de) (w 0x4bc0f08115176e 0xbc605882f08c9f 0x181c4548b6f0801 0xaf442946cd8fea)) (q (w 0x13cc2e946dd822a 0x17142d8877d0e73 0x13ac2e94a3b8f0e 0x28ec62b86dd0f0a) (w 0x16c41df87870b8a 0x31da51dc84b03c2 0x55434680531146 0xa0c31781ff02a6))) (q (q (w 0x1aac349866f16e6 0x14e27d812f03c2 0x20e43c1823b112d 0x1a4c231846908ea) (w 0x14c05686af11fe 0xefc0f082f118ae 0x8ec3634053825e 0x178c64d833d0f06)) (q (w 0x138c30285310f12 0x43421682b713e6 0x7fc1f283e70492 0x2f343c2809d03fa) (w 0x264434286d10e0a 0x4bc02982e90d9a 0x16c41df884b1476 0x14e0f081f31092)))) (q (q (q (w 0x154c1be83810485 0x6bc24289988487 0x12162aa81ab035a 0x1de2029c0530ef5) (w 0x13c4e84849845a 0x26461cb89d6912f 0x20ee1df883b07c9 0x274627784f70fb1)) (q (w 0x1e9a029c0531091 0x1dea3d0c7a109fa 0x19dc267405380a6 0x45425b870d0e0a) (w 0x53a267c1e10956 0x8c43bb414f8fea 0x27ce3a88ca493af 0x31ca029c05313ad))) (q (q (w 0x14c3bd4a3b877e 0x1216121848480a7 0x14e029861f0ef5 0x1b74530c58b1135) (w 0x26ba36ec115057a 0x229c3754abd8a76 0x13f42e94b478406 0x1f9615e87e496d7)) (q (w 0x182618e860909b5 0x23fa5b7c09d0db9 0x131a5d4c0b1025a 0x2ece2dc84c1187a) (w 0x48616a8121098d 0x1602020c04109c9 0x74c166833d073a 0x29ac2d184c10bc6)))))) (q (q (q (q (q (w 0x74e29285b91396 0x1aac0fe80d300fd 0x7841df809d07ca 0x2fa40bc407f9072) (w 0x1a5c3f686730e2a 0x78408a84ab0d26 0x1aae3b08c0c81a7 0x29ae45488131819)) (q (w 0x1fb41f28a110dd5 0x1392375c8911072 0x13e40e94a1198c2 0x24be166892e83a7) (w 0x17944d7854f02e5 0x2e8a600c52d0b46 0xf9436d8ba38c96 0x2c92619c42d181b))) (q (q (w 0x32540294c3d8c36 0x6860d0857898ab 0x20b262fc5b11879 0x140c3be482d8b92) (w 0x34c5b94c69905a 0x31ce3bc878704f6 0x8dc63bc20f11d1 0x14343858ae69903)) (q (w 0x454101819f0d16 0x6860d581a0833f 0x1fa639cc7300a5 0x2dcc34986991122) (w 0x1e9c0f0827b05e2 0xefc6348c730fb2 0x22ba03fcc5f00a6 0x9ec47982a510d2)))) (q (q (q (w 0xa6c03f8c8085e3 0x60c2c0407f80a6 0x16745c089ca90d3 0x186c29285b90b36) (w 0x13dc2e988af89ee 0x1fc2dc861b1703 0x2dfc43484c280ff 0x2dfc0c184c290d3)) (q (w 0x31a62e482368307 0x16c4029829b0ba6 0x1fc3ca85030c36 0x7940f18be480ff) (w 0xba44434be58b16 0x100423a8c4a98e7 0x14435b86df17be 0x13bc3c382e9006e))) (q (q (w 0xefc36e82bd105a 0x1e14107861b0b62 0x1fc1df8b6e806f 0x1b343428a5c80a3) (w 0xefc4e886cd85d2 0x1f62416c05303c2 0x78441686350d9a 0xefc01b80510f4e)) (q (w 0x186c2d8807f00a6 0xb1c5d340378eee 0x272c2d186450986 0x13dc292861b0b62) (w 0x1fe27b85d280a3 0x186c2d88b81006d 0x13a456540378eea 0x168c2ea81f689d3))))) (q (q (q (q (w 0x20b639485608d9b 0x45462d83bf1819 0x32543e949d180a6 0x1f4e04e805313a2) (w 0x164c375850d1059 0x7944f989c08dd7 0x1a1458b88a91026 0x9240cf82030baa)) (q (w 0x226c16282c30dd6 0x4541df84ab0a7a 0xcf20cfc053038a 0x128c25383ab08f2) (w 0x3ec3c787690d8e 0x227c61980f301ea 0x1f0c3df811504aa 0xb0e2d885c50e72))) (q (q (w 0x1dba162c1151819 0x3cc07d84a70762 0x67c3e08255113e 0xefc3c482c5085a) (w 0xb0c3c285b100a6 0x1f4c0298037077e 0xb0e3f78ae6833f 0x12820cfc09d033d)) (q (w 0x1bae1cd82c588fe 0x7720cfc19f0ee9 0x1b603a806d0346 0x68e30e8c550f05) (w 0x32543cd419f833e 0x14f4569878683bb 0x168c5bf47398a76 0x31a45b547698c02)))) (q (q (q (w 0x1e6e39686828edf 0x14c2d8829b0edd 0x22320cfc19f0efa 0x2b4a3b7cb73083e) (w 0x123c3184485890a 0x223445d886b0eb2 0x2822247c1c50a7a 0x2d3c2b086318686)) (q (w 0x1f0e1718a848f7f 0x54a0cfc1a3033d 0x196c04a8be90222 0x68e0f58402812b) (w 0x14a0cfc19f0eed 0xd4439e41eb9522 0x297415f8be48cb7 0x192c45b8715185a))) (q (q (w 0x95437386df0dc6 0x14842c58a5c8fa7 0x1b6c368864b1152 0x196c3004521901e) (w 0xda461688808cb7 0x18c45a747ef8c96 0x1cb461687be901f 0x71436d86d70c96)) (q (w 0x22de16e8bb28f7f 0x31344a949d18006 0x2ca43c249538a66 0x27ce1df86dd0b62) (w 0x8fc4548c090451 0x14cc2b081730e4e 0x1804302818f0a1a 0x6260c484c8847f))))))) (q (q (q (q (q (q (w 0x17940b985330b26 0x1fea11fc23f0b46 0x14341148561024e 0xa4430285930b4e) (w 0xadc055823f14aa 0x1de41f3858f0b92 0x1dcc26587bf0fa6 0x11d42398471085a)) (q (w 0xba429e836f0a42 0x17ac3c481c50f0e 0x1b742d880530536 0x78452e423f877e) (w 0x27cc11f87848997 0x25ba11fc3bf0dba 0xb96172838906d2 0x8fe3ba809d047d))) (q (q (w 0x1f52290c0491279 0x8fc30e8053192a 0x9d413e87ee8b1f 0x19ac45d87330e4e) (w 0xe540e287850e72 0x20ec21d842f08d2 0x1e0c1df86dd00a6 0x150c4dc442f8c3a)) (q (w 0x266221dc38906d2 0x2d3c171831316ba 0x19dc475872d0802 0x1d443b0875b0eba) (w 0x2742174313838a 0x3112217c23f0b1e 0x10bc0ee41b98372 0x776029823f0c3a)))) (q (q (q (w 0x816102884108d5 0x30ac11fc67513f1 0x7743bb442f801a 0x7ea01bc037033e) (w 0x211410141dd821e 0x23421383d888d7 0x9ec42281fc811b 0x8c50b442783c2)) (q (w 0x169e27c8c7c8b1f 0x2daa33ac5b31651 0x189c57446dd8b66 0x4862e081208f7f) (w 0x19423e9c4ef1801 0x2c463a46518b86 0x5e608a81788fab 0xe4628386210721))) (q (q (w 0x1fbe2d8861d1635 0x53c38586af0129 0x24b433b86071152 0xefc36d86d10dae) (w 0x2f6204ac4ab025e 0xda108c3bf0422 0x2cc44e547fb8456 0x143461f483b8a4a)) (q (w 0x1efa420c4c30d46 0x27ba4b7c0f308c6 0x7ac3c149b981e6 0x114425041eb8fde) (w 0x152448849cb88f2 0xa844ed8be902fa 0x1a9c454814f0e16 0x1b6c36886d70386))))) (q (q (q (q (w 0x3cc08283e50ec6 0xcf43758aab085a 0x2bc05687731396 0xefc3ea84ab025e) (w 0xc9a0a7c05304f6 0x1a4c171883912ae 0x22540a7821d0dca 0x1e0c2e983af0b36)) (q (w 0x16c41df87851522 0x1e1c097805304f6 0x239c0f5861b0a06 0x186c2818b33006e) (w 0x2dea0a7c0370b62 0xf9c49686771876 0x25438c89b507ca 0x14f42bd881b0faa))) (q (q (w 0x4bc25581c513fa 0xefc3c387850f12 0x123a04ac05304f6 0x24ea0bec3bf08d2) (w 0x223433d87610b16 0x10b443f42a18a7a 0xf9e30186050a1a 0x92410388410545)) (q (w 0x166c2ce83e7091f 0x1e240e2853d0ba6 0x9ec2d883bf0f0e 0x53c04a84fd00a6) (w 0x25601b88e703d6 0x1e1c3c4817d0f05 0x7ac0a780950c3a 0xdc02988e704f6)))) (q (q (q (w 0x13a204ac7750efa 0x53e2928051040e 0x1e0c6398b250f0d 0x14c0bec5b10c36) (w 0x139c026829283d7 0x1e1415e8a3b129a 0x2c405688bb0e72 0x26c1ca81c50876)) (q (w 0xefc3c1878908d2 0x2f5c3f2409b84f6 0x139e026890e87cf 0xaf44a389df071e) (w 0x15ee5ec86d70d76 0x14c47381eb0135 0x11a457e86648137 0x138433b89fa83d7))) (q (q (w 0x434432853b0ec2 0x297c26385dd0626 0x13ac2e283bf056e 0x2c40e2843b095e) (w 0xc4e13d8801015a 0x20e415180d907d5 0x21ac3b087590d4e 0x10dc273467b8c2e)) (q (w 0xb8c1f186090892 0xc4c33d853b09be 0x9ec40080b1015a 0x10ec25784eb0b8a) (w 0xbc52f4313838a 0x24b433b8607141a 0xbe1df87330e4e 0x181c506840514bd)))))) (q (q (q (q (q (w 0xc540ac866d0fea 0x1434086802f0d06 0xefc15b8645098e 0x18c42b2402f838a) (w 0xfac36b872d0ac2 0xa8c154825901b2 0x36453a869e81b3 0x11c40568a5f01b3)) (q (w 0x1f5455c853d134e 0x4a40884315825e 0x177c4778be91136 0x2422088c5870b06) (w 0x1f940ab850d177a 0x137c05484a9024e 0x136c30c82e30a76 0x181c36d8677061a))) (q (q (w 0xefc5ec86d11026 0x12ec2c5814c87c7 0xa4c19a83430fca 0xaf44ef8317009a) (w 0x1c2c35d86db125a 0x2b8a0a6cbd90dae 0x1f942a785a30a1a 0x49c2c580a909ca)) (q (w 0xb8c1ff821d0432 0x28342388473029a 0x14c13d86db125a 0x2f643688607080a) (w 0xed43b1414d877e 0x14ec0d881c312e6 0x4440a6861907c6 0x204c3858a0d080a)))) (q (q (q (w 0x1b4436b892d0c0e 0xefc15e8bd90db6 0x1874029827b0b62 0x1e120a6c4ef0b8a) (w 0x16c41ed814d029e 0x4bc108414d861a 0x26c0a687870f0a 0x2544388414f91ce)) (q (w 0xadc55b84d5085a 0x4bc17485a30952 0x81c3c384c3098a 0x53c27b852500a2) (w 0xc342d883db029a 0x53604d861d11ce 0x8642c581e707cd 0x1514238857b07fe))) (q (q (w 0x1014088861310ca 0x181c409870b141a 0x1b6c36886d7125a 0x71421d82bd17b2) (w 0x9ec1df87890f0a 0x4460a688e700a6 0x53e02985b10625 0x55c07980191211)) (q (w 0x84635386770552 0x225c3b181050031 0xdc403482110d7e 0xc1c0ad8145066e) (w 0x138426f8127008a 0x11c401780d90a76 0x10ec40b8773029e 0x12bc08f8789038a))))) (q (q (q (q (w 0xfec2f585c509d6 0x83c18685b1077e 0x26c02988e704f6 0xbe08884b3029a) (w 0x1e1c0e2843b0629 0xbc13d83bf0f12 0x239c0a681110966 0x2543ba80530bd6)) (q (w 0x3c029402f806e 0x5e2017c02f001f 0x15da034c8a90ce6 0xcf437585510bfe) (w 0xbd204ac3af1396 0x1b4204dc5430a7a 0x19b206cc6db10f6 0x44608a866f1192))) (q (q (w 0x47e186822b033d 0x2662030c0610f09 0x14a0a0c3010282 0x3fc435414d80c2) (w 0x11a43c481c50e72 0x5360a6877904f6 0x166c2ce883b00c1 0x16c430d85030ba6)) (q (w 0x1dd43bc814d00a6 0x67c08f878300a6 0x1e12030c02f061a 0x1e240e281eb10b6) (w 0x31cc13d878702fa 0xefc3be87750ef2 0xdc3c1822b00a6 0x4bc150406180c2)))) (q (q (q (w 0x53660c82a8823f 0x53e174812f1349 0x1de20adc23f02b1 0x1874592417d8ff6) (w 0x1244d9419f8b62 0x2efc61c869e83d7 0x7140f582e5029a 0x67c3c28789057a)) (q (w 0x1df4029827b077e 0x1dd42d8861d1636 0x434286897e83d7 0x16842cd820d0c06) (w 0x84404a82668423 0x2aac08287630386 0x22541d789cb067a 0x140c2d885d30b36))) (q (q (w 0x68c3a240958c3a 0x5320d1c475015e 0x1e240e289fd1536 0x1df40d18773012a) (w 0x1f5440d8bbf0472 0x1e143c384ab025e 0x5f413d877503d6 0x1840178091077e)) (q (w 0x83204ac03700a6 0x53424786a1151e 0x20ec3c481c50a7a 0x166c2ce85a1025e) (w 0x20f43f786dd0f0e 0x16c430e80910efa 0x174a0bec27b0966 0x13dc10384c30b3a)))))))))) (q (q (q (w 0x16c430e852500a2 0x7ae30e86748347 0x22a40f5814f0f0d 0x1e240e2814d0d3a) (w 0x9ec0be830d0346 0xbc1ed88e70eea 0x25401b805300c2 0xde5eb84b4805f)) (q (w 0x1b8c49687150e55 0x1cb434b40538dce 0x25660587fe80c3 0x128a007c00f005d) (w 0x185a017c45108f2 0x16ac29d822904e2 0xb8c05584e50152 0x181c40989150806))) (w 0xbec4690b9a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(7,16979255381),(12,62871669684270893737582734),(16,98967322140813),(19,125359158239381),(23,9445872500154771439775),(24,436884902009806879),(27,7220817623877866079342034374049838),(31,1035941177416278159),(32,74357498236005667501695111),(40,9335137994715539505340),(41,12654930343813439741990),(43,8560226109437798129797),(48,3023159),(52,8621046651157975999391358970568708),(54,4868293345967529398097962876371080),(60,4612122915425703501879),(63,1153056760913600741),(65,8191075032088595030158),(69,127006949040225),(70,117661972979867),(74,115465624150921100168511526),(77,34156249905595844747378692),(83,14228553877),(84,1071984270166769830),(103,11363649242107861958661),(104,13208332681418627137543),(105,93997782959226897801060393),(108,12581143367518601535526),(109,1441203012411834389),(113,1724914395572043808),(117,1477295585937137734),(118,3579082729299630407712),(136,89766468772061558941753364),(142,6247229764068414440926157362839558),(143,4169428083101185531945),(144,8560320698774204096645),(146,66498779297098099254927508),(155,30829305680793252013326340),(159,76473634987712128990462130),(160,1040457421494280327),(165,1072075721353374567144484126761),(166,1441187619047604245),(167,108203030283588564769234985),(173,279803768023152502811975254024),(181,216057927548972),(188,7261835529744121302002566739337220),(190,1022608598670481767610406592594),(193,604186074354943536044875063464),(196,73753182891143743202107565),(199,77380587633871626241040558),(200,138554573168781),(203,37783101291044110716018729),(204,27808430166968156451012616),(207,139104396042465),(208,9445818463007429484711),(211,1531277205324841013),(212,3514711),(218,1992383480595245744132),(220,14905478154053432549425),(222,49183525110511960124471845369342377988),(223,1783487578738401321),(229,33852284393686771224117264),(233,77380587593330981982445756),(235,1531274456545656883),(238,11363464594523139973161),(250,1387137825308483604),(251,115460976102903054340989022),(256,15643401971192929099812),(258,3579060207452061827103),(266,37782326356633689086378022),(271,37783101291036414134501407),(284,31133566511758590756855849),(285,106113677393950),(286,762589200042650530362150666244),(289,591805161882311353947127013526),(290,138555311210687),(306,139101174472878),(307,139100905971886),(308,1531292598487629877),(309,9445872508950931742893),(311,1585388571379613761),(313,122113313990051685577596960),(316,562996687028019231),(325,106115691282591),(327,596757225156310956348273844374),(329,224851335888900),(330,105565935550622),(331,105565935476894),(332,1035950524204638342),(353,34156213174254881670037540),(354,9445746396615688183967),(355,1153060606586691772),(376,3468280652822214918176),(392,15237433991081509568534),(396,99135643833552435346456584),(399,1855527031841275912),(400,29319919527915765965029384),(404,8117526773515532419205),(410,224306412503116),(416,1585320401457225760),(431,9335178533710396661980),(433,8892402627796626940069),(434,106397573627092320303743008),(435,15054263590886797008958),(436,1860048774350102601),(438,224854020571180),(439,4169428083102863474761),(456,5132053817309163456362007722770601),(460,15680241429889050746897),(484,995412079304810661),(485,27204004159657838140555282),(502,30528992813381748808515604),(504,120960574849172),(508,9445872506202152935572),(517,4612122915425703477313),(519,122060220711062),(522,959382182841196677),(525,108210298332287599078989862),(527,3137847),(528,1098998719897100436),(530,1008928926440472731),(531,2398346975800010866708),(535,279803768023152502811975131141),(538,1783494178157273166),(541,508954591950872624),(547,1387177408666705956),(558,138553499295956),(560,1992383480595044417540),(565,19647332235247981995261972),(578,326709458347705675429117816860507527888993),(579,1008928925903593630),(581,4612122903329062166566),(598,1384502),(610,1062977070777794724),(613,1387155418836820021),(615,32644797613767974375989252),(620,140753999036645),(622,131404995559591),(625,9335137994716076212392),(628,9003096605238333579428),(637,31133566480215799031472148),(656,99136086609449551411879943),(671,13208377720165357969481),(677,33249260523596731722121289),(686,940872213290266487855325290545),(711,13221855373),(713,1153060608667254972),(723,1085493418036633764),(748,1711436585126060123),(749,1711436585125765173),(752,13134590742770001485897),(755,1441220604597878832),(763,37782916796576829731733536),(765,86867928686625),(771,3383639),(791,767540355810700743991263117318),(793,3172975101312455720964),(794,140753864818919),(795,218254266122244),(796,4612100396326377136148),(797,255046176679795867854066466838),(798,222652312633348),(799,10920927384338698674214),(800,19647332235247982129479712),(801,15385147558008749203476),(802,1062977070778040516),(803,4612122897831168360479),(804,68725181423666),(805,3547445),(806,1860016886029533206),(807,2089338274826751834106851147956228),(808,990909030104211590),(811,3350807),(812,3547421),(813,633901773896676373164203933905),(815,3514655),(816,1071984270166614182),(817,421966752096624259329823143097241952206852),(818,34156213124710336087703600),(820,30829748465705265861550086),(821,13577312605487772540976),(824,3449129),(825,3481897),(826,17181761765),(827,3547433),(828,216060075294796),(830,217707194990636),(831,222105241501740),(832,1108020212937572502),(833,13577312604387119996969),(835,75566940623001156706558099),(836,1531274456545517588),(839,14056905428455328612372),(840,19647332235249081842450464),(842,4501428926438655279142),(845,9445872500153832251552),(851,3547457),(852,3252549),(853,15939599230480971186214),(854,218259904036963),(855,1396163716931960851),(857,3505273228957730586668),(860,12138466567738427514928),(862,279803768023161519357078847496),(864,222657145061452),(865,124826092304153396034289690),(866,217709342736460),(867,1153045214430617760),(868,126041880375618785197236244),(869,9445872508950864896200),(870,14094443003379419193438),(871,1896082519909613618),(873,3023189),(874,1396198901773951014),(876,37782695435645196773670965),(878,140753999012041),(880,188574633541694),(884,1945622115810689074),(886,15385039458423552778281),(887,959382732597141638),(888,1031445275377049801),(893,3514721),(894,762589200042650530363560067078),(896,8892362091552025682056),(897,4612068860133399461920),(899,15385071001765033975876),(900,3449189),(901,3481957),(903,33249260523574189116170278),(905,3449191),(906,3481959),(909,7464233777429770628539699872514124),(912,1711436585461653596),(913,4612194980714644938793),(914,767606847874518221259964399634),(918,3481969),(919,574467049787519330996378976388),(922,1860053722890649650),(923,11437373174605322534943),(924,125901665591393),(925,14130629346659406372886),(926,633901773896676373164203933900),(927,77380587588826834210037908),(928,1396163716932083743),(929,8892344063958369771656),(930,1396163716931960863),(932,15790975927630359339028),(933,119998505593084561550655492),(936,210014103625815),(938,3449161),(939,9445818456959444811983),(947,8855301925678172479529),(948,42540427918933106160482617329886527656),(951,34155954856764911877791785),(952,1080943079768596521),(973,15680241428790008881193),(976,1049438775446929462),(985,141304223498304),(989,141295566454848),(991,1085491220154228896),(993,609136625549358419378934169671),(1001,9335183037310560952417),(1002,3800421137435886804999),(1003,9445872512251077689564),(1008,12618036868861838114889),(1009,210015110283326),(1011,1540282755446382614),(1012,1396151622304178214),(1013,210013029818430),(1014,3416421),(1015,139103724904649),(1016,31133308234815862963617800),(1017,31133308234815862091358230),(1018,3383607),(1019,1720443783642275871),(1020,3416445),(1022,37783433354953239219109968),(1025,102265185853589),(1026,1396183508611162134),(1027,1589822349669490710),(1028,4501514517374181236809),(1029,11363649245956354228265),(1030,11437373172956055117855),(1031,500916249433740749382317311395753055584297),(1032,13134568224770857803817),(1033,3383679),(1034,3137917),(1036,37783433377478385121067088),(1038,176478999003198),(1039,1612349146651205702),(1040,279805582186631672750512930848),(1041,37783433354935644281241632),(1042,33854018585810625662386222),(1043,19647332235247982129446932),(1044,3137889),(1045,4058720597062372016160),(1046,1873559574775955504),(1047,140753999036629),(1048,4501428928088392564768),(1049,3121461),(1050,9297595910147929612343),(1051,107606942186586264648097828),(1052,3416405),(1054,15637184584),(1055,73753182891143743537709225),(1057,1445708813008764960),(1058,1391648023146627120),(1059,1040449725517078678),(1060,1581110),(1061,524328),(1062,210015110414430),(1063,309521886228262374873621823536),(1064,3449173),(1065,25692699239112873404039188),(1066,1013428127752511638),(1067,120960709206164),(1068,188574432346206),(1069,34155881083312062117519425),(1070,9003024534998502449353),(1071,210015110414398),(1072,29319919473864323226796064),(1073,1013428127148531847),(1074,1720442134173589559),(1075,1720443783441031223),(1076,42540245369819033059736523455644205224),(1077,4058707070319363227680),(1078,4501500985682430394400),(1079,1711436584052031539),(1080,15237474527328594370598),(1081,139104396050647),(1082,9445818456959310438560),(1083,210014103650355),(1084,4612194984565821653040),(1086,9445872508951536042172),(1088,3320765255823988736044),(1089,83023128215684),(1090,117110136283270),(1091,31133418915278655752429609),(1092,1013428127752708255),(1093,1585320400987488288),(1094,1720437186975481918),(1095,8523413693780588937384),(1096,3416373),(1097,9445872508950931939516),(1100,9445872513900344737901),(1101,30528992889958886600376340),(1102,4612235510914549817376),(1103,279804976653788186213557207060),(1104,29319845709414273399390228),(1105,3514709),(1106,1108003719122149526),(1107,1153060607592603709),(1108,3383655),(1109,37782732329121247551463465),(1110,210013231210558),(1111,9335165022911514181800),(1112,1607841698397339686),(1113,1139534415481462938),(1114,9445872500154973159629),(1115,42041541452770861791971978035911262340),(1116,4612194985664729186352),(1118,131407076188334),(1119,77380144857964063808397509),(1120,9002993009801110864020),(1121,1333156202632519718),(1122,9445746390018014355616),(1123,1153060608667254963),(1125,232752374717855211716054614036),(1126,1860047126156558406),(1127,14094852755069543628822),(1128,633901471333153050184327495884),(1129,3121509),(1130,1391681012522254396),(1131,37783433282875301464145940),(1132,1441205211435073591),(1133,2398346975800010735636),(1134,208915598680117),(1135,208915598639164),(1136,138555311251631),(1137,4612235516961863745596),(1138,1400671166997774358),(1139,1482806),(1140,442420),(1141,3449175),(1142,37782141979275391106818103),(1143,1396151622304153638),(1144,1400679964164538406),(1145,2398346975799809458208),(1146,31132238179530654026563592),(1147,255044968012293734397047472136),(1148,4612100385331395133472),(1149,2531625),(1150,1337604827618082848),(1151,28412966863738020437475350),(1152,8560320698775009566884),(1153,1387154318989631508),(1154,86867257516055),(1155,17248952444),(1156,109960826789897),(1157,37783433282875301464260644),(1158,563003283292438564),(1159,3320765255821304053764),(1161,4612194981814492127285),(1162,1540284404713799750),(1163,623995533130310267332200071364),(1164,12987016787981436002336),(1165,12544240884268099321929),(1166,210564866080828),(1167,562997787881865236),(1168,623994323909329235074650570885),(1169,1387141674270367780),(1170,1603349094557589540),(1171,1589804757013643302),(1172,549495783079452719),(1173,14020088513049064480837),(1174,3547447),(1175,76473561146694288360972489),(1176,13134536697924198768681),(1177,9335097462319832735908),(1178,11363649242107862130708),(1179,1396149973036736550),(1180,4501442454832206561312),(1182,12101573072442572193800),(1183,29319845686892426971840520),(1184,31131979875570177766735876),(1185,4612194978517433884692),(1186,1589832798251384880),(1188,89464680070542517336350758),(1189,31133566403654604560826376),(1191,3579060199205053530143),(1193,77380587552798587014054061),(1194,34155880939179279103819796),(1196,9445746397715132653728),(1197,2810165),(1198,1540284404713824326),(1199,26297162157928486757777430),(1200,6937193211099269804917620864696407),(1201,176480005619772),(1202,4612100385331260874784),(1203,1396146124611698710),(1204,1098995421160382485),(1205,8560320698775009263749),(1206,10920927384338228887560),(1207,1085491218744074273),(1208,37783101291024319976538160),(1210,1108007568553975958),(1211,14020088513050473570349),(1212,11806208974137992675345),(1213,15643230826159879274527),(1214,120960573808661),(1216,1098996520874180756),(1217,9076843046387410083975),(1218,1720442133703827487),(1219,8389304373),(1220,9003002017000365129797),(1221,15385147566807594008612),(1222,1020100375804530819952653279273),(1223,68725315903541),(1224,12101501001654058950673),(1225,1720442135448969310),(1226,37782141889192951520952351),(1227,3137895),(1228,127008962560166),(1229,1607853794636169276),(1230,9076811512392852299974),(1231,1108009218089869510),(1232,118210789040275),(1233,3136320334185749331972),(1236,1387164214862716948),(1237,131957435981998),(1238,309518561313305554164793163820),(1239,1071984270166999137),(1240,34156213174254881468891184),(1242,34156213174254881468710950),(1243,309519165776170312837313724457),(1244,1153045214429700129),(1245,4612194981816907989030),(1246,9445818456959444705440),(1247,9445746393866908729503),(1248,1612350795918647366),(1249,1657386792527913008),(1250,1612356294147891270),(1251,9445818456958974943392),(1252,1153045214430232657),(1254,4612194981816438489136),(1255,228706606759998),(1256,42041541452770861791971978035911262343),(1257,9445872500153832145056),(1258,77380144857962415681773744),(1259,1581108),(1260,13208364209365737611302),(1262,279805582186631672750512873504),(1264,279805581928377254618262143007),(1265,633901773896676369315980345541),(1266,13208332683068834390054),(1267,8855513621256522236069),(1268,131951059410985),(1269,15680196388944639074345),(1270,1139534415078768788),(1272,1720443782971269151),(1274,1720443782971244575),(1275,140753059373269),(1276,12101573072442572177416),(1278,13208377720165559099433),(1279,1837530776884428881),(1280,1130538760830238870),(1281,13208364209366676987945),(1282,130568157919433757775233056),(1283,11806425149670160670752),(1284,37480722248671019093557292),(1285,436899197338763296),(1286,1396163717401862163),(1287,193520556793888),(1288,74357793388417197140197542),(1289,9445872510600199241915),(1290,15054128493344745832480),(1292,13208332681418425950249),(1293,1139527817807634633),(1294,1396183508611162150),(1295,11437229051169969717255),(1296,1711436585461653564),(1297,14094753691269427855407),(1298,37480832969667857997201457),(1299,1040453574143418569),(1300,96716463884617087231197205),(1301,1612345298024325127),(1302,1603340847884836932),(1303,33853944789819433645621292),(1304,210013029621815),(1305,945814603091556729632995000364),(1306,8892375605650314879073),(1307,8781695141208057897161),(1308,1612345298225651719),(1310,945892588104166460805685567520),(1311,14020088513049668231213),(1312,108312969494662),(1313,1333088032240345093),(1314,1040449725718405270),(1315,74356870862035935812698271),(1316,118207567093831),(1317,210014103388219),(1318,76171329655755785862004884),(1319,33853944789827131569438764),(1320,13577312605488510918735),(1321,968389382095954055),(1322,105565801316527),(1323,31133566412661804285370376),(1324,309519165702432888233877053493),(1325,77380144655278989489987729),(1326,1387155418836803634),(1327,27203967239142594794635270),(1328,30528513261094473547677716),(1329,122060219670551),(1330,42540427923887284501318277863484997820),(1331,73752887671172173986431108),(1332,138553499295951),(1333,1860048775423967270),(1334,77380587633869974691815598),(1335,2941239),(1336,222657614962764),(1337,423372453793161254),(1339,29319919527907518755242016),(1340,981902929958609095),(1341,19647332235249081641074710),(1342,968391031363379333),(1343,9076766473647598149791),(1344,140752992149639),(1345,1945608371512672288),(1346,609136625549358428175966994566),(1347,1044949476249747589),(1348,70126110207823587592184006),(1349,495449289687171103),(1350,9002970490152766840979),(1353,29319919527918515347783700),(1354,115154353777909426801123369),(1355,118211661054084),(1356,4501501003276764282912),(1358,131957436063918),(1359,13134644785966536564809),(1360,1067478469435760772),(1361,12027664488512367419431),(1362,11437445226701466550279),(1363,1612345298024800335),(1364,14020088513050138124341),(1365,9445746389468392456351),(1366,4612194984565821636688),(1367,117112082825364),(1368,1040449724912951443),(1369,76473782561672966145056988),(1370,1139534415078654100),(1371,9445872513900143747292),(1373,1914091971422060592),(1374,1044962122310475873),(1375,15827720793143261036564),(1376,37783101318059662709833774),(1377,609136020496080754009288392838),(1378,1035946125218201747),(1379,279805582297433744278649307167),(1380,250093207781356229803358027796),(1382,129757876101316),(1383,1108003720128938134),(1384,1040457421293019271),(1385,130857387728993),(1386,1544791303614152742),(1387,8560329699926614810820),(1388,1098999269787607236),(1389,1031445275242807497),(1390,9445872506202488479932),(1391,77380144848956865694474416),(1392,197370525368382),(1394,968391031162069127),(1395,1603340847884836900),(1396,9445818456959444656288),(1397,1126026915805282482),(1398,1387141674270367764),(1399,1396151622304178198),(1400,4612194980714980483113),(1401,1098999269653364869),(1402,120960574963845),(1403,1400676115538296870),(1404,1724929240522702916),(1405,12654903331561725681686),(1407,1535760461839351828),(1408,1441205211435032629),(1409,10920927384338698674184),(1410,1040449725517054102),(1411,604184865318429929681886445700),(1412,1031441426750709908),(1413,8560329699926145007752),(1414,1950094376806252576),(1415,9445746397715132317841),(1416,2924853),(1417,1108003719927685270),(1418,122060220833942),(1420,1400686560898859058),(1421,140753864810697),(1422,1098995421161300116),(1423,237502900961340),(1424,4612100385331395076128),(1425,15385134050509878386741),(1426,140753864892647),(1427,2924865),(1429,1108007568553951367),(1430,122060220833927),(1431,1099010815800647895),(1432,73753182904656193364926645),(1434,5192923329947630649658610651127956),(1435,9335137999112780685444),(1436,1616828004045307942),(1437,14093875475599671697463),(1438,1387144422915194900),(1439,1139528917520589001),(1440,138003609215111),(1441,11363757335096324431892),(1442,1031445275242733716),(1443,59156893428488453847937601113900220436),(1444,9445872510601273245907),(1445,1153060607123661005),(1446,2398355981899552522260),(1447,13577312605486631624745),(1448,8523427204579471048872),(1449,8560320691627848442054),(1450,8892362086054467592393),(1451,1441205211435089980),(1452,74357424408490929508958408),(1453,14020088513049064284205),(1455,1108007568822427798),(1456,9003074085041039106244),(1457,70126147096801536703266948),(1458,8892375602350102446216),(1459,9335137994716412084412),(1460,7932955736241568268438),(1462,1139534415078768836),(1464,42540184500304883287618189285683413168),(1465,11437445230550093045801),(1466,1040453574142902404),(1467,131957436039345),(1468,72241878047169870420320452),(1470,3320765255824324354092),(1471,604186074354943536044875022504),(1472,77380587606848379813265576),(1473,13134545706772720951337),(1474,123709689569481),(1475,115465033783040500491018262),(1476,1603411766250586148),(1477,1031442526463664276),(1478,1860047126156558374),(1479,1720497661390233703),(1480,1720443784515035223),(1481,69823804974946434319433862),(1482,8449599694789079015572),(1483,73753035317191154398240964),(1484,12987016787981905879113),(1485,9261364524271848161428),(1486,2941237),(1487,13577312601639481843760),(1488,23386847569632316140628112810756666097412711006214),(1489,1950094376336392212),(1490,77380144848956866029813934),(1492,28412966863738020437499911),(1493,1139534415213011092),(1494,1616859344019447902),(1495,4612194981814827728934),(1496,1661864000788758560),(1497,626467786025566774630070681732),(1498,10957829906074121445417),(1499,3800484172986658979881),(1500,30527590802285351592599560),(1501,12617996332616565317651),(1504,1396161518579933222),(1505,1139534415213011140),(1506,1139534415213011077),(1507,1842007985816510510),(1508,15237474527328594370622),(1509,11843273617766036873278),(1510,107598198429891477224464425),(1511,563012082606710825),(1512,8539926918379562255679575762018345),(1513,108211478923908318638039113),(1514,4612181471017757761609),(1515,34156176249234388490338350),(1517,810742502202318997),(1518,229256563793973),(1520,1720442134777831503),(1521,1540287703517159497),(1523,10920927390935567114248),(1525,217709678354508),(1526,1657386791655301168),(1527,143617668984422448746939432964),(1528,11806425149670295044137),(1529,1783487582295244844),(1530,1720443784716410974),(1531,13577312605487504162893),(1532,12986944723789992796192),(1533,162181857787948),(1534,222105711403052),(1535,115465624150921100168577086),(1537,93089501958331363368271878),(1538,9003096605238333579460),(1539,1108020213407473814),(1540,1612380483202375750),(1541,1612356293946564646),(1543,124825391327875845084078121),(1544,14647106637931078631428),(1545,6287759921559154487902266057605124),(1546,14647097629632178044934),(1547,250091091644622525645348741157),(1549,15089828495700107870212),(1550,1720513053948960862),(1551,7464233777429512374122667938791500),(1552,1720442135247331383),(1553,15053106165233746616398),(1554,11363649248705133223956),(1555,11363649248705133256724),(1556,74357498236005667501957255),(1558,11363487112520941248532),(1559,10920963408737201324040),(1560,1720437186371239983),(1562,1085491219885859022),(1563,13208364209364596613161),(1566,139104597450983),(1568,114859316620739711664037924),(1569,71946493673769882459112421467768373254),(1570,1819489987679658030),(1571,12080291861),(1572,77380144848953015792959657),(1573,25691666153878105062809606),(1575,77380144857960215047700649),(1576,17249050720),(1577,15385048483766427336781),(1579,5704687637),(1580,93089686470811944692752404),(1581,15033147477),(1582,8892407130296810021038),(1583,16980517095),(1584,609139043437913678974176051366),(1585,13245226163519336554518),(1586,1544796801508032550),(1587,28715198291620080034103340),(1589,9335137992517052792977),(1590,77380144848943670346776751),(1591,3023169),(1592,945860547512266535688284880958),(1593,31133418915280305019871273),(1595,1499188),(1596,41875631369449486008200261808541991044),(1597,1384500),(1599,139103322218702),(1600,105565197238324),(1602,70126184003803232857030790),(1603,1044962118283944007),(1604,68725181440053),(1607,1112516666678870180),(1609,4501501006575768682534),(1614,37782510945686460199043127),(1615,9445818456959310471328),(1616,77380144848956864352297136),(1620,1616854395545960510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687887,get4 s2687887 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687887 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f41338a1302e5 0x168c2ca86048347 0x8360558aee83d7 0x2d1a108c61b105d) (w 0x8fe08a88910fda 0x17343bf84ef0421 0x84614d8237001e 0x8fc30287590d99)) (q (w 0x80c08d823c8543 0x224436442e5984e 0x4444488c5885eb 0x20b2189c1590cde) (w 0x1874417431585ea 0xb60168138862f 0x28140ff855b10ed 0x19dc44882f51026))) (q (q (w 0x4e608a866f0cda 0x4e44a4802d02b1 0x232c13e816b0cce 0x45444f824b04a6) (w 0x199c0164139838a 0x3fc09c43b582d6 0x4e21f1c4cd08d2 0xc5c3c1413988d2)) (q (w 0x3c3bf85cd07c6 0x1514334894887c7 0x94c14f86650222 0x2fea088c1c50496) (w 0x2524341802d0a26 0x9d413e86730e5a 0x444101846b0d16 0xe540e281150092)))) (q (q (q (w 0x71408a84690626 0xed2016c4cd0272 0x44612582530336 0x4e60e2889f0552) (w 0xcf40cdc5e30e79 0x3cc25386c71696 0x19bc4a481590272 0x187422b823f0d3e)) (q (w 0x13cc3be802d0f06 0x1dfc08a81c507c6 0x1ddc3ba87850f12 0x84400785b1099a) (w 0x94092402d8ef2 0x19145d9818d0bfa 0x49616889010ba6 0x4e6229845b0679))) (q (q (w 0x1cc437d80ff1115 0x7141ca853b0aca 0x30f43c1878915a6 0x13ac09283170efa) (w 0x12bc3ba877f0b8a 0xb600785b1005a 0x1d8a092c945092d 0x8b43bd421181fa)) (q (w 0xb4189c779053f 0x25ac01283f0805b 0x28f424b43b585b6 0xa940dc82a887c7) (w 0x13b448041b997fa 0xdcc03943e7895e 0x1002032c06501de 0x2ddc0b2407390b2))))) (q (q (q (q (w 0x10161c7855e87ff 0x258221bc1c117f9 0x9c429d80a90cc2 0x5f42c287eb0c22) (w 0x204c30385cd08d2 0x93412c867e82fb 0xa9421b82aa8893 0xcd42888404886f)) (q (w 0x97c33f44058ea2 0x1784362424f849e 0xda4201874b078a 0x3112235c60708d2) (w 0x6e60dc843702ce 0xb221bc1e303f9 0x31844cc402d895a 0x80c0bb82aa88e3))) (q (q (w 0x704213417784a6 0x1a6c19e448f84a6 0x1dcc11d8aab005e 0x129c5a5833c8977) (w 0x1dcc11d802f0d8e 0x1d04017c4570912 0x1dd411b823f0d26 0xc5c33a84f50f0a)) (q (w 0x1ddc107861d08ae 0x136e2e2800f0efe 0xb8c067895b1229 0x49c0ce80a9026e) (w 0x2bbc3f48a0d0162 0x14ec13d81e1099a 0x1a4c4488b3c89cf 0x14ec569878509ce)))) (q (q (q (w 0x11a40f087eb0c2e 0x154627a814904f6 0x26bc07982430aa9 0x164c0f582a90fa6) (w 0x9240c981950c0a 0x133406781fd026e 0x2e8408683fe826f 0x2e4c1bc898303fe)) (q (w 0x1e142578ad31332 0x171410783fb026e 0x1dfc2dd8b1b08d2 0x1a9c27a8149001e) (w 0x1dcc13d8a0d0c96 0x2c405581e10e6e 0x24b43f4812715de 0x9bc3bd85510ec2))) (q (q (w 0x11a42a8875f0df6 0x1e0c10782370ef6 0x4de016877709b6 0x2e1c05880ad0c79) (w 0x1a6444881a9019e 0x19fc3c284e70d26 0x177c2a28739091e 0x78443287eb0c2e)) (q (w 0x13d40a4827b08d2 0x1d843258b3c819f 0x1dec3c181e1019e 0x1e6c34540cf8f12) (w 0x1e144ff893517ae 0x1ce42a1848f06da 0x22b430b85df0a8a 0x64e13d81e110ca)))))) (q (q (q (q (q (w 0x3cc05584850f09 0x192c1548aef126a 0x64c3b086a7125a 0x1dd40e2894f0ee6) (w 0x4dc30d8789019e 0x83c1fd877b04f6 0x1e0c234877703c2 0xd9a067c02d09b6)) (q (w 0xaec16084010526 0x1e1434283ed0c0e 0x14ec3178ad303fe 0x28342c185df1752) (w 0x78430a87eb0c2e 0x19d43c2413788d2 0xb041f64193926a 0x11a4201846b0b12))) (q (q (w 0x1a2c38586850c0e 0x6fc0268636832b 0x2b4109863f12da 0x19cc0f081950162) (w 0x65608a82830d16 0x153c25b84a9135d 0xa8430082650a1a 0x84e27781150c3e)) (q (w 0x15343b181d90afd 0x124419e80fd070a 0x10b4229845b0926 0x1e2427786cd0426) (w 0x1c2c58d877d032a 0x64c34686fb0d16 0x187c2dd82350eea 0x3c3bf81e108d2)))) (q (q (q (w 0x2e645fb871a81fb 0x1e243a8839506d2 0x1e145698c3d0a76 0x1a1458d877d0bd6) (w 0x1a3437d868b0e5a 0x16ec11a87750326 0x136c3c180cf0c3e 0x1ddc007877f03c2)) (q (w 0x3f409b4195805a 0x64c34281950fea 0x1dd426d878303c2 0x1df43bb802d046a) (w 0x16ec067861f1636 0x1da207ec00f0efe 0x10b4286813792a6 0x1e241ca8b990abe))) (q (q (w 0x13ac5698c3d0a76 0x1bec49a8785095e 0x1d743af864b0e5a 0x2c6c3be80fd0ec2) (w 0x33c11a861f0eea 0x1dfc2dd877703c2 0xb426d8783001e 0x168c2ea8c70805b)) (q (w 0x70c0ac40cf8b36 0x64e16b833c81fb 0x198a09dc13b02f9 0x1cfa0bec115021e) (w 0x5620cac61d0cea 0xc0437742139452 0x13cc197833107e6 0xf444c1800884df))))) (q (q (q (q (w 0xfcc1f8801f0b52 0x9be2e284f304de 0x2bbc57d841f119d 0x652150c46904f6) (w 0x220cac5b1187a 0x16a41e883231852 0xfc41f9826f05a6 0x5f2191c4f30b8a)) (q (w 0x19dc109417d83c2 0x14645f942138d4e 0x6fc1c785670aca 0xe2c36041bf8d8a) (w 0x6e41a08497141e 0xf9c3c241b981fe 0x2eea1a0c10d022a 0x1bcc0dc4367878e))) (q (q (w 0x4ec3bd81b98d3a 0x1e0c23484f5046a 0x4ee007877f032a 0x12420380330d79) (w 0x5421742eb85d6 0x3fc5868a048717 0xbac0da88cf04aa 0x81423486071026)) (q (w 0x6e40e2838b072a 0x1dd414f878908d2 0x1dfc0ca87830276 0x83c3c48091001e) (w 0x245209dc02d0eee 0x1fac30b8127190e 0x1fd4303881311de 0x6d60dc827b08d2)))) (q (q (q (w 0x11a427a82350ef6 0x3c3bf81950f06 0x1de40f087890122 0x185c14181be8373) (w 0x6fe3c287390ea2 0x1be4325872d1016 0x35406b8b990dfe 0x93a06ac1e108d2)) (q (w 0x6fc202880b0a8a 0x1bfc37c864b0e5a 0x18f431b80d5092e 0x7841ca84690526) (w 0x4b418840d58132 0xda41b380d50162 0x1e2423486071026 0x2443bf81950f06))) (q (q (w 0x35c24b40d5801e 0x1dd406a86f31732 0x1e0c1ca84690372 0x244007877f032a) (w 0xb409d87790f12 0x3fc53b40d58eee 0x10b43ba81c504aa 0x6543c18323045e)) (q (w 0x16ec58d861f0ef6 0x1de40f081b4825b 0x2c6c30f877b025a 0x1e2406a877d09e6) (w 0x1e0c23485bb0eee 0x244007877f032a 0x4a449b402d805a 0x30f401640d5850e))))))) (q (q (q (q (q (q (w 0xb6007877f0b76 0x2182096c4431101 0x287a09dc395038a 0x1b2c61a41b58162) (w 0x6e643a84a70d8e 0x8fc37680911311 0x25f410141bf8b76 0x26431e42058dda)) (q (w 0xb7c5b643118126 0x93e188824e8647 0x202a188c5b909d1 0x2d845844369908a) (w 0x16ec29282d109f2 0x114c1e783ee8717 0x2640bc43ff8b76 0x22443398715126a))) (q (q (w 0x10060f086930d2e 0xa2405788e51019 0x3a421280ee880b 0x15f2032c06300ca) (w 0x1e7a074c52d030a 0x14c419e442584aa 0x2bd455083ee885f 0x24d2235c5bb0c02)) (q (w 0x1c3433b864b1486 0x78408a84cf15ce 0x163448a4485825e 0x1c1432586071016) (w 0x140c2e9448f8e1a 0x72c0258636899f 0x3540bd82830cfa 0x24dc0aa86af036a)))) (q (q (q (w 0x2ed45db8401090a 0x12e08a81e1025e 0x1e140258c5f0f0d 0x21243ba829b0ab2) (w 0x12c2dd8b808097 0x166c2cf846a8097 0x86c2c48af688d7 0x8c43bd44e792be)) (q (w 0x146615b881089d3 0x14b62d2850d07ee 0x16942c58b891565 0x115c2dd81bf1016) (w 0x18120dfc1150fda 0x6fc1248add0a5a 0x115c2dd823f0122 0xac40dc41bf8fda))) (q (q (w 0x16941f741b988ae 0x154658882028a5b 0xfde2648bdb07ed 0x27920dfc891037d) (w 0xb0425c44c9825e 0x11d4202455b822e 0xfe4295833c880b 0x2bcc191457b8d96)) (q (w 0x1282191c4570b76 0x204052439b8736 0x16ae1d184a08b43 0x21f427185a31661) (w 0x138e27b8525156e 0x1ddc05781e10c75 0x1322017c02f0efa 0x1e743d681bf0e22))))) (q (q (q (q (w 0x13a4425812f005e 0xc4c2dd8c3d0f0e 0x1dec11884da805f 0xbc285873f0122) (w 0x115c23585d30626 0x1694191402f8b76 0x2b74302852b09b7 0x6e622b85bb0372)) (q (w 0x196c2dec2b1094d 0x16f416345e18c0a 0x169419183ef1696 0x115c2dd81b90bc2) (w 0x16f62d28b6c8373 0x28c56e86051542 0x1c544bd45e18412 0x2b9c5d1870c8c13))) (q (q (w 0x27aa30ac1150a1a 0xb941f7868b056e 0x2b7455982490b4a 0x78c0f2894085cb) (w 0x24240fd8be702aa 0xdfc386806f0c96 0x2c00f80230492 0x2a8430284a115ce)) (q (w 0x16941cf850d0ae6 0x27b42bd83f9156a 0x16ec22b846b0ba6 0x8e0df866f022a) (w 0x18be3b8890902b1 0x1ba162c39f0589 0x1284085801f06fe 0xb142b98aa10b1e)))) (q (q (q (w 0xfe455a839f0d8e 0x178200fc4570af6 0xdfe22b82c58b76 0x136a00fc26b003d) (w 0x115c2dd865b1696 0x15ce2cd831687f3 0x15ee22b84f7156e 0x115c2dd8b3513d9)) (q (w 0x178c4f183fe8b1f 0x12f42de45e18b76 0x115c2dd8add0c0a 0x10bc5a48b6c897b) (w 0x10be22b85bb0326 0x16ec30284bd0ae5 0x3cc4e444bd88ae 0x68e13581a28ae7))) (q (q (w 0x7cc135c02d0f0d 0x5b40e880188b7b 0x9ce22482728033 0x110e1c684430931) (w 0x9dc318c1b30551 0x13c07e427384e6 0x18040488b9a81fb 0x18c213bc5bb047e)) (q (w 0x7440b9463184fa 0x20242c2836e8c77 0x16ec296860486df 0x18fe0978a6a8a5b) (w 0x198602682c113f1 0xf8a331c3671835 0x621f1c8130c0e 0x6ec155401980c6)))))) (q (q (q (q (q (w 0x14f43a8406384b2 0x199e0568c108ccb 0x1302334c5011201 0xede1db8351069a) (w 0x261423a85850fc1 0x118233dc8130c0e 0x6241fb469b878e 0xfde12a86ec8313)) (q (w 0x1aee198803d064d 0x19a205ec0bd0451 0xcc2334cadb0b52 0x50c05e46bd82c2) (w 0x1eb41b787b8817b 0x1ecc30f84690f6e 0x3fc32046bf8c36 0x28e434d46c984aa))) (q (q (w 0x1d644c287e1080e 0x9dc2ea86df0e22 0x9de17485bb0c02 0x101c51c804d0d35) (w 0x2f2414e81590fc2 0x19dc30388a90cf6 0x4543868705091e 0x2c3214ec46905d2)) (q (w 0x10cc3738547144a 0xba407689150a96 0x3b607f846906de 0xd7453b83c51449) (w 0x1e22076c0ff01da 0x1dec234836f0096 0x1afc3be87870f06 0x11a41b7404b8eee)))) (q (q (q (w 0x1dd46398786878b 0x123e025877d0f06 0x116c19e825501d9 0xaec13b842d08a6) (w 0x12e42ad850d056e 0x454234829d15ce 0x15642f587850956 0x1e22076c7750f0e)) (q (w 0x3b43c38277878a 0x12e247804b0f06 0x1e1c025861b04ed 0x12e3bb877d0f06) (w 0x1854098812b05c9 0x8c388809113ca 0x1dd43c2802f037e 0x8e22b85bb0c42))) (q (q (w 0x1874017c46b0ba5 0x115c2dd80230a16 0x8e3be87870096 0x8c30e81b91901) (w 0x221c47440238096 0x7cc3ba84e90f06 0x1df43c3802305d2 0x1cfc00f83168097)) (q (w 0x8c118837f08d6 0x12c30e804b08ae 0x32421986c2803f 0x18dc3058bd7078e) (w 0xaa417586610d06 0x181c3aa872d0cfa 0x151412c824d0d4e 0x1bfc37986f70df2))))) (q (q (q (q (w 0x3fc24b81250276 0x71421d8469072a 0x13bc2e2882e8047 0x1e12025c61b003e) (w 0x1dd43be87890046 0xb2011c04b0f06 0x8e00f802309d2 0xb2025c2310059)) (q (w 0x7c30e819506fe 0x163444d401f8046 0x8e08a82bd07da 0x1032064c3cd0819) (w 0x205455440ed8b2e 0x4ee0e28a8a824b 0x1c6a0cac90307c9 0x155c1b141bf8e5a))) (q (q (w 0x9de0b68337074a 0x125214ec2550061 0x11144b242bb93fe 0x2fba172c25d01fe) (w 0x10e436241298252 0x157430942eb8c6e 0x1a1432588130ea6 0x175c0f081fd084e)) (q (w 0x192c0be81fa862f 0x130a1b1c1e1125a 0x54c269810d0952 0x147a0a9c6730e2a) (w 0x120c1844347868e 0x324a1bfc4110826 0x512099c2870266 0x51627084df008a)))) (q (q (q (w 0x112c0fe88330be9 0x9a21e2c263013a 0x32a134c09d15fe 0x39607280890482) (w 0xce419d86cb0775 0xebc56d865a884f 0x10ee22885e3084e 0x21cc3c0446b879e)) (q (w 0xce419d83bb0ae2 0x178c22885b10c02 0x123e63785628777 0x14f40e4827b0552) (w 0x1f443b687cf0f4a 0x1b742e385c90f62 0xe1458d83af0cb6 0x12e62d886010a1a))) (q (q (w 0xeee2f184510776 0xa9a213c4270efd 0x9ec0e4853d091e 0x1ebc3b587c70f92) (w 0x167c2e4843b0f46 0x2c6c1d7865b0dba 0x14341dd800f084e 0x16c430286010492)) (q (w 0x12841c280f30bc6 0x11442518105020e 0xa9e2dd846a8393 0xc221ddc00f0f01) (w 0x394065840f000e 0x16445ac44278482 0x1382213c4270c0a 0x15c42b6843b844e)))))))) (q (q (q (q (q (q (q (w 0x39406281eb0b26 0x172c5af8b2b0112 0xcec1e988b3084e 0x128c0e484a10bc6) (w 0x5bc2dc853508a2 0x39406586050b26 0x109c2e58b5f0112 0x128c2f183390676)) (q (w 0x22cc1e981c908a2 0x32e00787810113 0x16c425c82b10c09 0x178c06583b101e6) (w 0x3c22884a10946 0x10ac12088028197 0x11442f183cf13da 0x1e5c0e289e081cb))) (q (q (w 0x1ebc33a84ff0f8e 0x15c4158865b0f92 0x128c07984a10ba6 0x7ae30282490c02) (w 0x23ac3af87eb0811 0xba4070865d0cbe 0x31c1448475015e 0x171421587a30f8e)) (q (w 0x1ef40f5859f0b92 0x181407287910f8a 0x3cc2f180890b62 0x32c0e484510946) (w 0xec4153877e8113 0x32c22884a10112 0x31e02282288113 0x1032065c4770111)))) (q (q (q (w 0x2944f640e185ee 0x164a072c3cd178a 0x14c42c941c98562 0x90615e8a2c83d7) (w 0x62e261818b16fd 0x2562070c47b01c1 0x4544a542a788f6 0x10261b8833c85ef)) (q (w 0x2c3a213c09d15d9 0x16443eb442b88f6 0x2744488aec88a3 0x1644076446b8d26) (w 0x11d62cd8a0081db 0x11d422886810c01 0x31600180c4891f 0x12e616885010989))) (q (q (w 0x2ee06180bb0011 0x47628b850f0239 0x21e43ac8bd10eb5 0x143c2558bf50a7a) (w 0x77613081dc8a03 0x14d62cc85ad1639 0x152e13d85d7109d 0x148e1b6871f0a45)) (q (w 0x2e422adc4eb098d 0x21322aec8dd102a 0x95c018456d957a 0x16463a388dc8ae3) (w 0x25c22cccbdd0eb1 0x118c426460b838a 0x19763138b248c2b 0x197e27b85b3160d))))) (q (q (q (q (w 0x19865b98a6f0991 0xc42238c4eb08e1 0x27c60943118a4a 0x305233dc1e1012e) (w 0x20cc46e4681812e 0xdc61b883088d07 0x2ff234dcbb10cd5 0xa0c52546bf94e2)) (q (w 0x1b3629e8a8a8d87 0x1b462698aa309a1 0x78434280690d15 0x1b5e144876e80d3) (w 0x128a238c5c508e1 0x29439f46db869e 0x1b9622784a28dc7 0x171c20646eb88ee))) (q (q (w 0x78412b8a7a8ddb 0xc3e18784b48ddf 0x139426f81ab0aa9 0x24b438a86aa8357) (w 0x16cc48b46ab8d2e 0x11dc59546f789fa 0x1cae5cb89168e37 0xfcc2b785a9135d)) (q (w 0x9be2da84ef04de 0x22443fc886f1015 0x1cde08089788e63 0x1ce644887f91881) (w 0x1cfa134c26304d1 0x4bc4b3473f8b1e 0x2c241688b628e83 0x12062408b5e8e97)))) (q (q (q (w 0x1a6a320c2570c81 0xba4273469b838a 0xf3455744e7825e 0x1dae22b835e8ed3) (w 0x172c26f837d0819 0xde41be840e8edb 0x1060208a848f2f 0x172e2e583031339)) (q (w 0x1d603780e700e9 0x327a073c5c31519 0xf4407345c388aa 0x1e6e128812881cf) (w 0x78409784010435 0x13d456286e28803 0x8dc30e89f70a0a 0x18940dc46e3978a))) (q (q (w 0x8a40ae805c8373 0xa5c003806b00de 0x39452a810b030a 0x231c46285e504da) (w 0x115c2dd86010b26 0xd3419b8bc51542 0x104c5e1832306ae 0x1b8c2e7841108fa)) (q (w 0x2d7a035c3cd0372 0x189c25040e588ee 0x12bc2ad415d873e 0x4bc45841858b66) (w 0x1a2136c4ab1706 0x784405826d0582 0xa5e281887284db 0xbac433836b0c25)))))) (q (q (q (q (q (w 0x4c04980331026 0x209c53d844d0d3a 0x23cc4b282a50c82 0x97413d85d703c2) (w 0xc8e27e8b5285d7 0x156e12e891d10cd 0xcf22c9c25d0a95 0x1d121d0c3ab0742)) (q (w 0xb4437b4641883e 0x167c2ce85b310ba 0x1e765708a028dc7 0x8e23d2c27f11f1) (w 0x1fd436a42398896 0x55c171866d081e 0xf1c58c46d594ae 0x246a3d9c1e90d5e))) (q (q (w 0x229411447bd8b1a 0x134c268812705c6 0x4bc50e879c89a3 0x1e765018719125a) (w 0x47a3e7c61b099d 0x2e4004411f84f6 0x1f5e5ba80bf0fa7 0x299a3f0c0030149)) (q (w 0x1c4c20d47e58b42 0x168439f441b925a 0x1ae30e8bc500d6 0x1fee2e780c112e9) (w 0x73e2bb81cf0aad 0x22a4384830f103d 0xc3e25587470e9a 0x4a23ffc30515c9)))) (q (q (q (w 0x16d4267412983ce 0x133e2da8b1a83cf 0x160203fc62900fd 0x14345bf41cf839e) (w 0x1d6a400c81902da 0x106e30987610836 0x296a39dc73b0fc5 0x108c2d748038492)) (q (w 0x20604080850822 0x1bda042c5c70191 0x108e58482d10b52 0x14f4454881317fd) (w 0x20265158aa48def 0x2036237827f0c2d 0x20463788b550271 0x2cfc1688a79064d))) (q (q (w 0x20164028c20902b 0x1242243c337090d 0xf2a40bc46d070e 0x2c1203ec41900fa) (w 0x220c58a43cb860a 0x121c16f4419965a 0x6760ce867e890f 0xfba003c0070fc1)) (q (w 0x106442b47e18b6a 0x69a40cc3cd15ea 0x1bfc325809d1206 0x26d240dc6f51072) (w 0x9ec29e841b0b06 0xb4c05d8a44903f 0x2ff41a586c0905b 0x184c2f885f308e6))))) (q (q (q (q (w 0x204c3a98751109a 0x1d462eb86850c96 0x22721f1c46907c5 0x3024523483b81fe) (w 0x104420785ad05c6 0xc0461448418182 0xc1461443018b9a 0xf4c09f48458b9a)) (q (w 0x17a419d8554827f 0x2f62e680bc909b 0x1dfa2e6c249140d 0x1dc43b343bb8776) (w 0x1dc61df82688ecf 0x213e1e7800707e9 0xd6e1ad83571599 0x24244f486b91279))) (q (q (w 0x1ba35cc77d0f12 0x14ec3ba86b913ce 0x1ae613f877280df 0x80c216809104dd) (w 0x1d843ac864b0e72 0x189c3c184690fc6 0x26bc2d48aae84df 0xecc2b7805b0036)) (q (w 0x13c62788327065a 0x216616583a50661 0xc42430c1090855 0xc462928c050792) (w 0x17c21e4c6270ce9 0x5ee12d82a302f6 0x113c12dc4550679 0x9744b182a290df)))) (q (q (q (w 0x11f43fd487b84f6 0x21f62dc892e8ff7 0x163a2d5c4550b55 0x187425e458f8c3a) (w 0xf4e1e9871a897b 0x1cfa03fc5b300fd 0x16c43e7471b8c3a 0x74e31181d28e7f)) (q (w 0x138a2f0c4530bc1 0xc0c3b644e38b66 0x5e60f081788c47 0x4da238c4af08e1) (w 0x16fc0c441378b72 0x13462e784d08313 0x16e629c816d0aad 0x2fe23b6c8bf11a1))) (q (q (w 0xb5426347cf871a 0x341f644ed89da 0x248c0aa80690022 0x12ac0f0812f176a) (w 0x188456e400d822a 0x1a627b8b2e8023 0x1b6e23e86db137d 0x2d0420683a30611)) (q (w 0x16942cd83370942 0x11e623c86e48747 0x2344624837d0b71 0x2c943a1832302c6) (w 0x167c2da885d075e 0x2cba191c505105e 0xd3c25245b98a06 0x1d7440246e58946))))))) (q (q (q (q (q (q (w 0x9ec38c8715125a 0x21fe12a8a7a900b 0x220e270853b1841 0x54a443c589157d) (w 0x4bc0e2881f0a1a 0x14f43ce41538a7a 0xc9c1a98a88903f 0x4bc29e841a9117)) (q (w 0x225e18381aa912b 0x2b6a44dca6110a5 0x31e244ec3cf089e 0x6ac54283370006) (w 0x44c14948a5895e 0x2e543288bda9163 0xf041e18a5e8ca3 0x9ca459c3eb07ca))) (q (q (w 0x1bfc02486a70c7a 0x1c9245dc499127e 0xf0c19a8b7d0cae 0x2b5a32bc58d0782) (w 0x4ac269472589e6 0x58c62444d38a82 0x18ee0ea863a8a83 0xd4c1ac854116c9)) (q (w 0x1a62d9806886a7 0x24e22a0c44b10f5 0x21ee13f80f908de 0x1a7435286fb07c5) (w 0x16346318a1887c7 0x19d245fc4e70b16 0x11a441d48c78c5a 0x125a464c5d71077)))) (q (q (q (w 0xd0c2f748cb870e 0x246a1a1c4410922 0x110433c46578cae 0xb2635482c88cf3) (w 0xfca01fc37b007d 0xd1449546a98b6a 0x22d631088b4868b 0x4a2467c9c51325)) (q (w 0x8b4542412983d2 0x2a0458d82fd0b2a 0x171c315823509e6 0x23762eb88e283d3) (w 0x2c2448080250cbd 0x17ba471c50305a2 0x6b462e468f8d1e 0x6b615685790b02))) (q (q (w 0xa2c14685291749 0x6b415a428b855a 0x3428681b10492 0x133c3c38485176e) (w 0x1de411a87750c52 0x2d6a0d6c503045a 0x214a146c1dd1066 0x27c32f82b70226)) (q (w 0xa3433e86670016 0x1a5449488ff0506 0x175c23483bf087a 0x1e1c3c0878b025e) (w 0x19d42ce85c7115e 0x1dd431481f300fe 0xab6116877903c2 0x1e12294c1e10ee1))))) (q (q (q (q (w 0x1e2411a89d7055a 0x16742cf88e2855b 0x1e14156877f00fe 0x1df411a89d703e6) (w 0x6b43bf42ad8f12 0x1c440bc465f8efa 0x2ed42eb8b23013e 0xefc3c584ab09f6)) (q (w 0x17143c083bb0f0e 0x6f23b8c3db0b8e 0x1a543d9809f0506 0x4bc25584fb176a) (w 0x1f0a0dec1e1022a 0x6f43c386d91502 0x1df41df84691752 0x175c21e828d0b2a))) (q (q (w 0x7842e985b10f16 0x193a0dec7750ef2 0x27c10d81550056 0x13ec0698bb5012e) (w 0x1e044478787025e 0x1dd408a877d037a 0x174c2ca877903c2 0x18a411687790ee2)) (q (w 0x1df411a87750a06 0x1e244eb82ad0cbe 0x98c0d88bb881a7 0x2d941ac80470b02) (w 0x222c1bb88c5067a 0xebc253841d0966 0x17d40fc8150837b 0x20e43fc867307d2)))) (q (q (q (w 0x11c15b86930d2e 0xcbc19387450362 0xdf41bb877313aa 0x1434293833d1556) (w 0x1e1c2ce812f10d2 0x1e141e485b30dba 0xefc3c585d7037a 0x140c0f9877f0776)) (q (w 0x129c20e842d0eea 0x5463c087bf075e 0x16742cf88e30f09 0x18a40f981e7035a) (w 0xcf41ac81ce835b 0x1de40a882a703d2 0x129c20e8503045a 0x6b43df8629075e))) (q (q (w 0x5463c1877d046a 0x231414c803d16c9 0x34c0a8403d875e 0xf12069c9d70f12) (w 0x1de20a8cadf0a1a 0x320d6c22d0a52 0x167c471878504c6 0x133c0f387870b3a)) (q (w 0x7cc31481ad0efe 0x8d411687790eea 0x226424241ad8efa 0x74c0f387850b36) (w 0x1e2c2d883bb04d6 0x7cc31483fb035a 0x8b43bc82b10eea 0x6b6069877d046a)))))) (q (q (q (q (q (w 0x54408a890d0f05 0x1e2c3bf87850bae 0x171c14b89f700fe 0x1de40f081ad0f02) (w 0x8d43ba822d0566 0x18a4069877d0a06 0xfc2069c78913ae 0x54621685ed0a32)) (q (w 0x6b6131844b11a9 0x129a0dec2fb064d 0x1cba0e7c4a5083a 0x1dda0e9c14309ba) (w 0x29b43bb426b930e 0xab600d8008854f 0x26b2159c02d0f01 0x18a42aa42fb8882))) (q (q (w 0x130c16b8536865f 0x13ac25785b3030a 0xf2a1e2c12305af 0x4fa182c3050082) (w 0x18543eb41f183e2 0x1ce43ac8b910f02 0x11142b8877304ae 0xa4086822b0eee)) (q (w 0x15ac32284af0986 0x14ec2d9878b0cea 0x133e27584af135e 0x248416d83591599) (w 0x137627584af076a 0x16cc2e286870012 0x1224463456b895e 0x2dfa267c4cf0536)))) (q (q (q (w 0x175c41145378a6e 0x7458583ba8bdb 0x13ac2d982d509da 0xeea276c4af099e) (w 0x133c27680091562 0xc0625784eb0602 0x13b60d582270f2d 0x12bc4d785c509ca)) (q (w 0x4ec3c745f589d6 0x20343c6413b8f2a 0x204c3968563038a 0xe5424b86f30df2) (w 0x120423185fb0276 0xcf409f822316be 0x5b45bf850d0a62 0x17142fa83031356))) (q (q (w 0x12bc4d7853b0b66 0x8ac11784cf09d6 0x1e2426783010776 0xed4004413b8ef2) (w 0x2dfc2fc85fd0d0e 0xf34311855502da 0x8bc2d989f7108a 0x171425784eb0456)) (q (w 0x8ac15984ce8603 0x12bc4d7813b0602 0x317c3bc84cf09d6 0x2baa09dc779099e) (w 0x211452081ef07aa 0x2e42159c4eb095e 0x89c209430195f2 0x4ee09d877a892f))))) (q (q (q (q (w 0x48c19b8003112d 0x2b340c28917031a 0x13ac25785b30b8a 0x1de4116813a899f) (w 0x19dc036862e8277 0x17c4411875301e6 0x1dec12e81c50bae 0x12bc48b83510042)) (q (w 0x74585878b0f12 0x614086818d0246 0x13ac3bb8acd0a1a 0x8b43ba822b0b66) (w 0x1b630e80ca8043 0x2b34298833d0f06 0x137a010c0210606 0x171401084e509da))) (q (q (w 0x14da010c4eb095e 0x4fc4d584e582da 0x89c4cc8303067a 0x12bc2d985c50446) (w 0xb6421d822b09d6 0x13ac25785c50176 0x39431642238042 0xb6419e40e5827e)) (q (w 0x5bc62885e8827f 0xf541aa85af16fe 0x64c09f800905ba 0x211433a822101ca) (w 0x84115822d0b66 0xc0c2708a370446 0x12bc27585c509be 0x5b44d5847481cb)))) (q (q (q (w 0x16cc2618b7f0566 0x4fe11584eb095e 0x14dc0d5816d1355 0x4fc1aa87830c3a) (w 0x88c07286750f2e 0x12bc2d985c50042 0x1de409d822b09d6 0x9740e289948043)) (q (w 0x1dec3c487750ee6 0x1c4079878101cb 0x140788c7903a6 0x15ac2d783d9011a) (w 0x89419d837d0702 0x2a744268ad10442 0x61c4d584710aaa 0x64429b816d02de))) (q (q (w 0x16cc2e2861d0f16 0x19d411584eb095e 0x1f34016862c827f 0x4fe1aa813e830f) (w 0x1e643e281c50e05 0x3cc07287b10fa2 0x2340e980f100e2 0xe042b585af18f2)) (q (w 0x884112833706fa 0x155454e884d15a2 0x5b40b789ab08e2 0x130c5bf818b0052) (w 0x18743c5813f0306 0x12bc2d985c5030e 0x1ddc11684eb0cea 0x187427240718456))))))))) (q (q (q (q (q (q (q (q (w 0xc1c16681871356 0x89c4cc83790086 0x8ac25785b300e2 0x1c633a84eb045a) (w 0x245c1a88331099d 0x7427584af0b66 0x8ac566818d0246 0x18743e6408d830a)) (q (w 0x29c04740e5805a 0xcf41eb8aeb0852 0xb3416a82f90012 0x1463c40a785a2) (w 0x17a42d7856b07b2 0xcdc19d853702de 0x89c11080a7060e 0x1c427084df0286))) (q (q (w 0x171433a80e5011a 0x8ac27584af0b66 0x863bc813b0042 0x16cc010865d0f05) (w 0x863bc822f0276 0x542038cbcf0eed 0x1fb44c582f50122 0x2fc1e5408d822a)) (q (w 0xa7c5788774814f 0x12b43bc88e70eee 0x2c0a072c0210f0a 0xcf2078c90913d2) (w 0x1dcc3b186db0856 0x227c07980f501f6 0x1e143bd877f188e 0xa7a07dc7770eea)))) (q (q (q (w 0xeec03680fb04aa 0x12b4010822b0eee 0x1e2c30e8779045a 0x1fbc03540fb81ca) (w 0x3ec00f87810456 0x84072878b0fde 0x812072c4ad0ef2 0x1cc207dc1151122)) (q (w 0x1e2209dc0fb085a 0x10f441b40e581ca 0x1a34451868b0e16 0x2bc4016878a827f) (w 0x843c2829f0f02 0x1de411587770f12 0x5620a1c4ad0eea 0x281c15489490222))) (q (q (w 0x71408a869f0cde 0xe141098a828223 0x13cc5858725008e 0x1dfc15e83df0efa) (w 0xfdc04882b70ed2 0x1ddc0a184cd0222 0x71401087850456 0x1de43ba8789053e)) (q (w 0x1de414f80ff095a 0x44407f89548223 0x843ba8785053e 0x8ac3bb8789095a) (w 0xd404d41118ef2 0x11a44ae8b910fce 0x92c13a83688137 0x162444d414383c6))))) (q (q (q (q (w 0x4443c140238046 0x6c02e40e581ca 0x17e02f83ad00ea 0x20bc088c26b0efd) (w 0x13bc313822b0b8a 0xc643be415181ca 0x1ae447c416f8f0a 0x1a3444389308307)) (q (w 0x27410082030e16 0x61e225811504c6 0x1e2a0a8c1510ef1 0x1e0c0728151033e) (w 0x62e256879282a3 0x2e4412b87390eb1 0x1e143c0829f022a 0x8ac08841918eea))) (q (q (w 0x125a088c5b50ef2 0x1de40a885c50116 0x16c4088878a833f 0xaf408a80228223) (w 0x74e3c28023988e 0x44607281111649 0x2a62a683030151 0x1ef2100c2cf0e49)) (q (w 0x4fc3a681fb10a2 0x1ddc12b81150be6 0x5443bc822b087a 0x1e142eb83130eea) (w 0x4fe3be8021095a 0x23043b181d500bd 0xa3c39b8b15067a 0x1dcc34f80c10902)))) (q (q (q (w 0x23a405485710276 0x16d41e6825d033e 0x1e143ba877f0ffe 0x54427780210b8a) (w 0x4fc18980e50ef2 0x186c3c584ad0f02 0x44202fc0e50222 0x17a09fc0e5120e)) (q (w 0x4fc2eb81511076 0xd4625405f8626 0xefc20583e50806 0x1e04234843d0ae2) (w 0x1d1c3a6860710a2 0x95c3bf843d0be6 0x15b201ac78b0bae 0x211c20785a908c6))) (q (q (w 0x1dcc3a380c11026 0x15c412b843d0be6 0x54407284ef0bae 0xc4c02f82fd0ef2) (w 0x394088861b0f16 0x2209fc8e70eee 0x211419e856f0402 0x103c2d48483135e)) (q (w 0x1e4406088470902 0x268409f87cb0ae2 0x13bc2e2803505fa 0x44430d877902a2) (w 0x1ddc02f831301ca 0x20b4278403591ce 0x4440a882fd0ffe 0x4fe3bc80e5045e)))))) (q (q (q (q (q (w 0x67e02f80350f02 0x23e04784211499 0x44430d86830f15 0x3940a888e70eee) (w 0x16a455e819083ab 0x841f883f5085a 0x80c048813f02a2 0x186c3c5825703aa)) (q (w 0x1dd41a083130222 0x13bc01a805f045e 0x239c3bb877901ca 0xf4405b808e827f) (w 0x2f409f82d30012 0x80c405809103be 0x9bc3b9827103aa 0x1dd41a0857104ae))) (q (q (w 0x8bc0cf878b0f0a 0x844738777006a 0x186c3bc81510912 0x17c18980e50222) (w 0x7c2010c1110ba2 0xcdc4e84035800a 0x12bc4d58555150a 0x16c430e863480bf)) (q (w 0xf0c02688ba811f 0x3fc21f885b127e 0x4541f640b7872a 0x18a459240bd83c2) (w 0x4462da8ad881cb 0x2b4325811d11b9 0x1d840f082570162 0x9ec59d87770e76)))) (q (q (q (w 0x524010877b0466 0x5404d411d88d2 0x204c428836707c2 0x563a3874d0c0e) (w 0x52442582e50041 0x26c62f878a8137 0x4c04986328137 0x29ec01986c9104e)) (q (w 0x78401880ff11e6 0xb412a802104f6 0x18b44fb40138eee 0x4c244877f0f02) (w 0x8cc27a809b046a 0x1e2c08e81491096 0x8d404d87890026 0x4e11981491096))) (q (q (w 0x1d1c09388131105 0xb62eb88df042a 0x2faa04dc6a701b5 0x17c443386ad0a2a) (w 0x1d4c3b086e91442 0xef42d4802d0136 0xc5c2eb81e1099a 0x2bba04dc25704f6)) (q (w 0x12a4496873507fa 0xb42ad87530e8e 0x26c1f9842d11be 0xc5c04885d703c2) (w 0x26e3bb825704f6 0x215c58e844f0679 0x26c3c083cd0b96 0x95c13d83170122))))) (q (q (q (q (w 0x20bc30e87890f16 0x16d400987830cba 0x212c119877f0eee 0x13d40a480210b8a) (w 0xefc21e80148027 0x5603c84691286 0x1ddc01081e104d1 0x1e0400983bf0466)) (q (w 0x26e13d831680f3 0x1e406dc3bb0f15 0x19ea03cc01307b6 0x97464e411d8066) (w 0x107c577413f887a 0x104c23180ab0c2e 0x4a0a8c27b081a 0x19243c54191887e))) (q (q (w 0x6443c184f5011e 0x8cc3bb81e10026 0xf7452c41918042 0x197436787850f12) (w 0x165425484af0e9a 0x17142eb802d11be 0x4c31c81e109ea 0x84119877704ae)) (q (w 0x474577402d8322 0xc446f8753125a 0xc612b827b0916 0x95c31c802d0f06) (w 0x1ddc009807907f6 0xb60c880210466 0x9ec07f8c471699 0x8cc3bb801303c2)))) (q (q (q (w 0x1e2c04787830042 0x52442584f5005a 0xb646987208027 0x1e1403cc2bd030d) (w 0x7a433a87770efa 0x1dd43c1862b0462 0x14a4010408f8026 0x23c11887810eee)) (q (w 0x8e0118776811f 0x1e0c315882f0efd 0x4c5e78774823b 0x13ac3c282310eee) (w 0x23c08e84ef0f12 0x23ec4d4408f8b8a 0x24244f48c471606 0x61e3bb829b0212))) (q (q (w 0x129c19e83ab01e1 0x228c1f4842d0d8e 0x1a2c34685890ce6 0x1df415e89a9017a) (w 0x3943c28187188e 0x8c403687770cea 0xa6c01083db0776 0x1fbc00987750b62)) (q (w 0x1dfc27581b8817b 0x1e0c3f780bd023a 0xa6c047878b0f76 0xb1411b408f8b8a) (w 0x1fbc22b871b0cea 0x1974010820f0c3a 0x164c01040bd8b6a 0x19743c48785038a))))))) (q (q (q (q (q (q (w 0x39600987750b6a 0x5b409388c305ad 0x184c29d814509c2 0x1a7435088130ce2) (w 0x13ac257820f0b8a 0x9ec2eb85e70042 0x71405e878b01ca 0x842da865d0f12)) (q (w 0x2f600987750ef6 0x3963b183990d45 0x2f43bf85410041 0x1e2c0098775038a) (w 0x3c604787830ef6 0x1e0c07883c90f11 0x19742db823681e3 0x1e0c0098021041e))) (q (q (w 0x152c010411d811e 0x4c3ba8789038a 0x3c43c2811d04ba 0x3c6047877b0f16) (w 0x47610c81290439 0x20e434e814d07d1 0x2fc2094c6930fea 0x96428984b5164e)) (q (w 0x4a410c811d0b16 0x172c20783bd0156 0x10b422c833d0606 0xb8c0b7411d838a) (w 0x169435086ed0eaa 0xe1432d82a91212 0x128c25080f3020a 0x11f43eb800b023a)))) (q (q (q (w 0x1e240e2806d0042 0x4c3ba85b10cba 0x187433a8785057a 0xda005c7ef0efa) (w 0x160c2ee85450a86 0x204c43286171462 0xde34f87ed0d3a 0x128c25083a10215)) (q (w 0x3d4154803708c6 0x1e240e287730ef6 0x11ec08e40378ef6 0x1dd401b8459067a) (w 0x1e24009802100da 0x1e1415e85b10cba 0x1fbc3be861d0cea 0x2f43bf83bb0016))) (q (q (w 0x3d447e40378ef6 0xdc026811702b2 0x1e240e2800b0ee6 0x1dfc33a87850eea) (w 0x19743bd87ef0efa 0xeec00985b10c3a 0x1e0c078827b017a 0x2e04780210ef6)) (q (w 0x147a01bc1e10295 0x1c740b381b306d2 0xd2c1b586c1104a 0x17c44338613082e) (w 0x115c1fc84a6811f 0x1d8404788de817b 0x7842eb80370ea6 0x7142a0408f84ae))))) (q (q (q (q (w 0x12a440981f681e3 0x24d41f686850b06 0x1f841f982b70122 0x45e08a802103c2) (w 0xd645b80350679 0x1c8208ec2610f35 0x1dda094c43d002a 0x12c3c582310aba)) (q (w 0x2c3bd8ad30a76 0x1e2c486800a8097 0x840f0830d003e 0x12c3c28777022a) (w 0x8c43bf80130eea 0x3c41a404b8ef6 0x2c010804b028b 0x1c2428c87688097))) (q (q (w 0x1c84347874d0122 0x52e08a850f0bae 0x1dd43c484e900e1 0x1d448440718026) (w 0x1adc17182af0636 0x8fc24782c706ae 0xb7c1a68aa100ba 0x2bd404885a1056e)) (q (w 0x1dd435481111032 0x8c418684b3079a 0x21202ec7810c3e 0xcf418180758906) (w 0x29c02e845308b6 0x4c00583950ef6 0x1760258781079a 0x201c053c0ab1625)))) (q (q (q (w 0x114c22d8495067a 0x121a0a6c3cd085a 0x534088881915ea 0x842e2846f0512) (w 0x1dcc1e6800b0912 0x1743b980f7029b 0x12c3c0830d13ae 0x1e2c259800b072a)) (q (w 0x8c4011405d8ef6 0x1dfc3bd80130eea 0x8e3c4807100ba 0x83c2e2855300bd) (w 0x19d202ec4eb0042 0x8c3c2877b0c3e 0x13740b683c480e3 0x117453489f7065e))) (q (q (w 0x2b4c27584890026 0x8c3c280710016 0x8c402587810ef6 0x20044d540718ef6) (w 0x1e2c45285d7087a 0x1dfc3c4853b095e 0x14c40b8803481ef 0x187c09b805f00ba)) (q (w 0x8410785c501ee 0xe543c0830d0ef6 0x13ac25785b30026 0x1e14038800b15a6) (w 0xd602587890046 0x188c0c980810011 0x44442b83b5060a 0x8410785c5079a)))))) (q (q (q (q (q (w 0x13ac25785b30026 0x174118803480bb 0x1dec011878500e2 0x1e2a011c04b0f02) (w 0x4c2718035930e 0x27dc3bf82310eee 0x8c277877b0c52 0x1dd40e9804b0f02)) (q (w 0x1dfc00982310eee 0x13bc3bd862913ee 0x17602587810046 0x17e04b809f0239) (w 0x27dc005848908b9 0x13bc02587810c52 0x1c602e877b0046 0x1c42d8831103a5))) (q (q (w 0x1ddc4fb877f00ba 0x8c27782310c52 0x1dd4186804b0f02 0x18d2011c77b0026) (w 0x13cc3bd85b10c3e 0x1a3a025c0230efa 0x1e143bb81150a1e 0x841078b510462)) (q (w 0x34c3be80130eea 0x10f43bd85d70046 0x176005804b0f16 0x1e2c02e89430f01) (w 0x2c01180d30096 0xadc180405d8ef6 0x14345698acd0a76 0x5409485ef0f0a)))) (q (q (q (w 0x8c0698021077e 0x1e2c21e877b0bae 0x193200ac00b0096 0x2ac0f0898d00be) (w 0x16a420987770e46 0x223c17e82310f0a 0x17400a878116a2 0x4c3ba820f0b8a)) (q (w 0x8401180d30efa 0x12c3c5877b0bae 0x52c2168116802b 0x289c1e6878508c6) (w 0x1dd4010820f16a2 0x12c3c584f30026 0x1ddc2da800b01a6 0x1df400a877f0462))) (q (q (w 0xb202ec77b0046 0x12a408b84b7085a 0x2e4429d89af0b52 0x143c391808d0eb2) (w 0xb623485b509e6 0x1374566818d0789 0xb43c282d107ce 0x1ddc1a0805d0f02)) (q (w 0x1e2c00a877f0462 0x1df406985590096 0x4c3ba877b0046 0xb9400540158016) (w 0x23a011c021002a 0x9ec010402d84f6 0x2494554404b802a 0x17e34d877c80bb))))) (q (q (q (q (w 0xadc0ad804700dd 0xedc08681af05c6 0x15540d58acd0efa 0x14c443e893306b6) (w 0xa6c24485c5066e 0x2b4c27584af0b66 0x186c3c481c50016 0x54011878b0cea)) (q (w 0xb72023c0130eea 0x8410783bb16a2 0x1be011878b0026 0x1df4038c0ff0d35) (w 0x9ec014806f05a2 0x4c3ba80150042 0xa60058ad30a76 0x1df45a889010775))) (q (q (w 0x9ec107802900e2 0x186c3c484eb095e 0x1dd4011878b0cea 0x14ec0108013002a) (w 0xa6023800b15a6 0x5041dd83cf0ca1 0x1554038877d16a2 0x1e2413d820f0676)) (q (w 0x4c00a87750c36 0x2c569853b0042 0x14cc33a85fd030a 0x8c3c58029159a) (w 0xcac079805e80df 0x104542803b0486 0x154c1bc83751422 0x11c014806f067a)))) (q (q (q (w 0x1e240e28a8b0ee6 0x2b4c29d86750c36 0x1e143c584af09d6 0x2c10785c50eea) (w 0x9ec01180130536 0x305a014c0150042 0x160c2b384b70726 0x22b44328a3117ae)) (q (w 0x150c40987ed0e5a 0x1a7434f86a30a8a 0x9ec0e282a910d6 0x52020c0ff0077) (w 0x4c3ba8021016e 0x1df401482bd0016 0x93444040478efe 0x2d5c03187cf0c62))) (q (q (w 0x1dd43be881701fe 0x1bd434f877f0026 0x12c00a8759115a 0x22c067405f8016) (w 0x17c2168a650c0a 0x13bc2d885c50eb2 0x8c3c5861b0096 0x28d40d1405f8016)) (q (w 0x1c1c25a842d0952 0x1dfc15e800b0fda 0x13bc3bb877d0052 0x1e2c02387890c36) (w 0x9245ab40638046 0x54031869f00be 0x11c3c4804b0016 0x18041a783b880bf)))))))) (q (q (q (q (q (q (w 0x15e405485a303a2 0x153c0d089af0aee 0x186c27785b10912 0x1bec1b2865680c7) (w 0xcfc49688390eaa 0x1d643ad875f01fe 0x5d4309833d0ec2 0x26bc0b9853b0a9a)) (q (w 0x17542f185e510f6 0x68c301842d0b46 0x17c286806304ce 0x1e24277804b0c36) (w 0x8400a8777008e 0xaf400583bb0b62 0x1dfc007877d0052 0x8da023c0230f16))) (q (q (w 0x83c023804b83e6 0x4c01080150536 0x1062318040808f 0x8400a800b1032) (w 0x317c3c487810eea 0xa42598047003e 0x17e011878b0026 0x3fc18180750299)) (q (w 0x17c229845b067a 0x1e241ca8781002a 0x12cc023801f18be 0x8c3c580130052) (w 0x1e02023c77d0016 0xec2318469144e 0x2c3ba878901fe 0xa40108013002a)))) (q (q (q (w 0xee02385c50e7e 0x1e2a02fc3a70661 0x1e2a01dc0230076 0x10420640238046) (w 0x1e2444782fd0b52 0x8c62f87750776 0x5401480470076 0x83c2e280130016)) (q (w 0x41c36d400b8042 0x5602c805e8027 0x192c385875300b9 0x8612b81fb0d16) (w 0x20fa011c2570135 0x1e8c1688adb0b52 0x17cc286842d0896 0x264c3ac87f91552))) (q (q (w 0x1eac212879f0bae 0x8cc11787770f52 0xa611a800b0b66 0x1e7c3d3825d1441) (w 0x8bc3d4403b845e 0xec3a3881317ea 0x1e2c3be8029046a 0x1eaa014c00b08c6)) (q (w 0x1e1a014c029045e 0x1ddc005803b9226 0x19a45c286bc8083 0x112c3d7889d05a2) (w 0x28842f987b5085a 0x2fd413187590ff2 0x2c3bb80410f6e 0x1e2c2eb82350a12))))) (q (q (q (q (w 0xa43be84630466 0x237c06b81fc8083 0x31ec12e81e105d6 0x1d843ac864b0ff2) (w 0xa402087b910ce 0xa63c58463046a 0x10656d8a1b0e79 0x3c3bf804788ae)) (q (w 0x166c2cf85c70f02 0x18743be85090ba6 0x155a014c0290b62 0x58c0858c4f08fe) (w 0x295414c874300b2 0xfcc3028875000e 0x14ac170405988ae 0x1545598ab716ca))) (q (q (w 0xf4185849d0006 0x167c02c839106ee 0x21cc2e9859b0b3a 0x8cc282800b0b62) (w 0x17b43bd40598c4e 0x143425f81650362 0x8cc3bb80590f16 0x1d0c022850516ca)) (q (w 0xa42ac80d300aa 0x16040af84c2808b 0x16741d782e1008a 0x2d9400186270ba6) (w 0x116014850500aa 0x1db42c081a51179 0x1d0c02282cd06aa 0x1414005805516ca)))) (q (q (q (w 0x34c02c83af0c4e 0x1842022c0290ab2 0x1ddc23185d7024a 0x34c02c878b0466) (w 0x14343bd80290ab2 0x58c6278adf0a76 0x2c02282990e86 0x189c597855901a6)) (q (w 0x2752022c0290a0a 0xdf4544874302c6 0x1761d7833706ee 0x129c0e783530679) (w 0x1741d7804501e6 0x11601485050c4e 0xd4c4458a790079 0xf61d784a7039e))) (q (q (w 0x6940b6853915bd 0x2a2446888bd00bf 0x11f40854063875e 0x2b7c1aa8b79002a) (w 0x18c01e88bd034a 0x34c02c80450b66 0x141400586270ab2 0x2d9200ac029075e)) (q (w 0xebc2bf876d02c6 0x69400a8b70807b 0x1142d9803d0aae 0x189c282800b00ba) (w 0x15640698059075e 0x17c2ab40158052 0x217402a8701007a 0xc8c2cf829906ee)))))) (q (q (q (w 0x542da882f13ee 0x189c282800b00b2 0x1df4014855901a6 0x1ddc48984ac802b) (w 0xa600587870466 0x2242d5839b0679 0xa43c5861d08ae 0xeea01ec77d002a)) (q (w 0x16c430e85d30b8e 0x114014878a808b 0x212c3be8509007a 0x2c843c540298292) (w 0xbac3c5403d808a 0x9ec216803d08ae 0x3cc25684a10eee 0x189c3df83af0466))) (q (q (w 0x54014877b0f12 0x563be8509046a 0x1042014c61d0111 0x1bba01ec3d50172) (w 0x18742e9404584f6 0x2e1419840598b62 0x169a02ec2d1113a 0x17e1d282cd0d7a)) (w 0x70428981190585 0xdf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289377796),(3,12080816263),(5,231),(6,3800484175735572308009),(7,16979255381),(8,9335137998564702724284),(9,9445746393866707673247),(10,15100878920),(12,72845455396146612939251857),(15,9335079439123485098071),(16,37782916814576383022219300),(17,4612194960923100094484),(19,125359158239381),(20,139103322226907),(22,37783064393032572460245033),(23,633901773675261394486554173640),(24,2535541388632547240725592047788053),(26,16912130101),(27,130868618329269356340879401),(29,8486065285986584551477),(30,1108007568553533587),(31,126457260597391),(32,5192923331761572848956760110285001),(34,4611978782643293782038),(35,5192923331761572848959508889354441),(37,105565331456053),(40,9335137994715539505340),(41,12654930343813439741990),(43,8560226109437798129797),(44,139104731594977),(46,8560320698225253752968),(47,8892375604549394178217),(48,3023159),(49,42540407629094653273488819960527028425),(50,37222724788103240020365959704943403144),(52,132506520920279),(53,626470203840308022588948938932),(54,139103322202327),(55,34156213151735781605679149),(57,4501501001627026997318),(60,4612140928723895885865),(62,28715161434176124608938005),(63,135256105328833),(64,609140252142318315476731732115),(65,8191075032088595030158),(66,122060220833990),(74,115465624150921100168511526),(83,1108003719927685143),(93,118209782145156),(94,633901773527669425848630968480),(98,819742003734659205),(99,74356280566225577106915463),(100,1108007568553976006),(101,1153060607929049303),(104,13208332681418627137543),(105,12952928328),(106,1396146124611772457),(108,12581143367518601535526),(109,14363033724),(112,9076811512392852299977),(113,1724914395572043808),(114,11843458275797663031361),(115,117111143178387),(116,77380587593335930254500013),(117,1477295585937137734),(118,134705074331846),(120,4612194971918887477289),(125,126038634221539773659914281),(126,10920801290145732263953),(136,120960709206212),(143,4169428083101386858537),(144,8560320698774204096645),(150,29319882625419318772744236),(153,4501501006575768625199),(156,139103053717710),(157,126038375570805974517588009),(159,4612122915425703436343),(161,3726535069304258691113),(162,436896998315597879),(167,108203030283588564769234985),(168,609131486839735665730242666549),(169,8620628266417277851149370780999721),(174,1085491220154384591),(181,216057927548972),(187,96725429056282854917668884),(188,886454532439467932373360123908),(189,114859759342613973703311405),(190,51509349549918677013035279974718914564),(193,5829734127827537068064),(196,39216871107069651019518920144669016232),(197,12214255656),(199,77380587633871626241040558),(201,1031444175731146949),(202,102770058275970783923052564),(203,37783101291044110716018729),(204,27808430166968156451012616),(205,633901773675297423283573186764),(206,1819515276245696551),(209,9445872508950931742894),(211,1531277205324841013),(212,3514711),(214,1391681012522197045),(218,11437373169107428777991),(220,9335079445721427542209),(222,8560226112736668975239),(223,8620331124837915842704693195817036),(228,9445872506202152771745),(229,33852284393686771224117264),(235,1531274456545656883),(238,11363757328498919055401),(243,1153056760712044745),(245,9445872502353862172860),(250,1387137825308483604),(262,1396198901975277621),(264,9664471073),(266,37782326356633689086378022),(271,37783101291036414134501407),(284,37782732347147742702280745),(285,106113677393950),(286,762589200042650530362150666244),(287,1032519373351505834276999733268),(288,13134568225872584286281),(290,138555311210687),(295,274748717414916102),(301,1013431426824708302),(306,139101174472878),(307,139100905971886),(310,255046176163273525740431646761),(313,14906410399175895490592),(315,72846340956972236735357093),(316,562996687028019231),(325,633898146455071686178689769631),(326,37783433282871452972195881),(329,224851335888900),(330,105565935550622),(331,139104395911369),(332,1035950524204638342),(334,53330676457503),(335,1499200),(336,3579060199205053571094),(339,77380587633869974691758132),(342,81923415285894),(349,1010265461698397453190494371872),(353,34156213174254881670037540),(355,1153060606586691772),(356,14647165196274395291652),(370,68725986828343),(373,562985691240636448),(376,3468280652822214918176),(379,31133566403654605366173704),(381,37783027504065619404734508),(391,115154243088435036375621705),(393,524342),(394,279807698323486957053413761044),(399,1855527031841275912),(400,29319919527915765965029384),(404,8117526773515532419205),(410,224306412503116),(417,114860939934234693262360653),(418,1711436586065436741),(419,13429734148748914237484),(431,9335178533710396661980),(433,71946229990064425484256049839284043780),(438,224854020571180),(439,508963389050642505),(440,1035942826683719814),(447,609136020496080754006604038278),(453,9335137994715606622356),(464,123709689569425),(465,633901168695811224612172914893),(474,8560320698775479427205),(477,16980295892),(489,1108009218089869447),(497,1445708812538994720),(502,30528992813381748808515604),(504,120960574849172),(508,633901773527669425848631042248),(511,139102919499972),(512,3800484172986658922518),(514,391851654179627039),(516,119860794851527),(519,122060220711062),(522,959382182841196677),(524,999917329071644804),(525,4501501006573151379494),(529,76171182104318444939321492),(531,1387155418501275701),(535,77380587539285588571758798),(538,1783494178157273166),(539,1387141674538803220),(545,1585320400316342304),(547,1387177408666705956),(548,222105711386670),(552,1153060609405583580),(560,1992383480595044417540),(565,1400666217383387189),(572,9445746396066267529375),(576,1108005919286091926),(578,3984960646211910934569),(581,4612122903329062166566),(598,1384502),(604,8707894644217054830756),(605,77380587521257994244063262),(606,1139536614907355324),(610,1062977070777794724),(612,108202661339699891323461673),(613,1387155418836820021),(616,886430054901723552358106718306),(617,13208377720165357707305),(620,140753999036645),(621,76473819383094721889534152),(627,31133049917338539434254358),(637,31133566480215799031472148),(640,4612194981816908365865),(656,99136086609449551411879943),(657,37480722248663321169739820),(662,9445872497405590012092),(666,117111747141780),(671,13208377720165357969481),(672,562996687028019248),(680,1607818055877165076),(696,563003284097769503),(697,1153045214429585441),(701,9445872508951536083157),(711,1139536614907355284),(712,226507784724533),(716,210564866121781),(720,98966181159044),(723,1085493418036633764),(732,1099010815330803913),(734,139095066730549),(737,9445818456958840709280),(742,11806767449630455439392),(748,1711436585126060123),(749,1711436585125765173),(752,9445872504553489522901),(763,37782916796576829731733536),(771,3383639),(772,13245154096577637564447),(773,37783101291024319976538153),(792,1441187618040913952),(795,218254266122244),(796,4612100396326377136148),(797,132503634845841),(798,222652312633348),(799,15237519568273140015145),(800,1724926489730007071),(801,15385147558008749203476),(802,1062977070778040516),(803,4612122897831168360479),(805,3547445),(812,3547421),(816,255046176679795871702692831273),(817,123625283051928447866822660),(818,1720437186975457367),(819,1787976884513071108),(821,13577312605487772540976),(825,3481897),(827,3547433),(828,14499703845221684691022),(830,217707194990636),(831,222105241501740),(832,1787975784867209222),(835,75566940623001156706558099),(836,1531274456545517588),(840,19647332235249081842450464),(842,4501428926438655279142),(845,279807697917532493240246542368),(851,3547457),(853,1400681613432176678),(855,1396163716931960851),(857,3505273228957730586668),(860,10603733055),(861,1044949476249731207),(863,3579096234050057658412),(864,222657145061452),(865,210014103363639),(866,217709342736460),(867,1153045214430617760),(868,3578961118363849736228),(869,9445872508950864896200),(870,4169428084750654242847),(871,1896082519909613618),(872,886463599641378489965073776712),(873,3023189),(874,36890437856142376339599390108207595528),(875,34155954856761063452778527),(877,9445746393866707402911),(878,140753999012041),(880,188574633541694),(881,76171440408283870276526281),(882,1153045214564819104),(885,9445746396066402181280),(888,1031445275377049801),(891,1860048775423770686),(893,3514721),(894,762589200042650530363560067078),(896,8892362091552025682056),(900,3449189),(903,33249260523574189116170278),(905,3449191),(906,3481959),(909,1139542662221308052),(912,1711436585461653596),(917,623995533130310267332200112324),(918,3481969),(920,126035128835757662777286697),(927,139104731668681),(928,11437445226701668032534),(932,15790975927630359339028),(933,574473397090807682966138028164),(936,93394131746692323263086636),(939,9445818456959444811983),(947,1080969473349263401),(949,9335178533710396661973),(950,633901471333153050184327495877),(951,34155954856764911877791785),(974,4058747622507218919465),(976,1049438775446929462),(978,4612100385331260686367),(1001,968361341193601156),(1002,3800421137435886804999),(1008,120960574963908),(1009,210015110283326),(1010,604183655802242449298991276164),(1012,1396151622304178214),(1013,210013029818430),(1014,3416421),(1016,31133308234815862963617800),(1017,31133308234815862091358230),(1018,3383607),(1019,1720443783642275871),(1020,3416445),(1021,1013428127954034847),(1022,37783433354953239219109968),(1025,77380144655278987543715901),(1026,1616852743728062486),(1028,108210298300759652438523911),(1029,11363649245956354228265),(1031,500916249433740749382317311395753055584297),(1032,9335137994715740938441),(1033,3383679),(1034,626467786025530756280627101897),(1035,1585320401323024457),(1036,122060556394709),(1037,1589824000480477237),(1038,176478999003198),(1039,4169428086949476229161),(1040,279805582186631672750512930848),(1041,37783433354935644281241632),(1043,19647332235247982129446932),(1044,3137889),(1045,4058720597062372016160),(1047,140753999036629),(1048,4501428928088392564768),(1052,3416405),(1054,15637184584),(1055,73753182891143743537709225),(1056,7261711771709942363216525818445927),(1057,1445708813008764960),(1060,1581110),(1061,524328),(1063,9002997513399798497415),(1066,1013428127752511638),(1067,120960709206164),(1068,8892375595753301155976),(1070,9003024534998502449353),(1071,210015110414398),(1072,9445746393866841890961),(1073,1013428127148531847),(1075,1720443783441031223),(1077,4058707070319363227680),(1078,4501500985682430394400),(1079,123709890928846),(1080,15237474527328594370598),(1081,139104396050647),(1082,9445818456959310438560),(1083,210014103650355),(1084,4612194984565821653040),(1087,19647332212729983992594454),(1088,3320765255823988736044),(1090,117110136283270),(1092,1013428127752708255),(1094,1720437186975481918),(1096,3416373),(1097,9445872508950931939516),(1098,4501514517372033490985),(1102,1031448024424554697),(1103,279804976653788186213557207060),(1104,29319845709414273399390228),(1105,3514709),(1107,1153060607592603709),(1108,3383655),(1109,37782732329121247551463465),(1112,15089675365617135403014),(1113,102762089251001896586608646),(1114,9335137992517187403981),(1116,4612194985664729186352),(1119,31133049917346786107006998),(1120,9002993009801110864020),(1124,68725987008577),(1125,12986944728737727979552),(1126,1860047126156558406),(1127,14094924823110016024646),(1128,633901471333153050184327495884),(1131,37783433282875301464145940),(1132,1441205211435073591),(1133,2398346975800010735636),(1135,208915598639164),(1136,138555311251631),(1140,442420),(1142,37782141979275391106818103),(1143,1396151622304153638),(1144,1400679964164538406),(1145,2398346975799809458208),(1146,31132238179530654026563592),(1147,255044968012293734397047472136),(1152,8560320698775009566884),(1154,86867257516055),(1156,109960826789897),(1157,37783433282875301464260644),(1159,3320765255821304053764),(1161,4612194981814492127285),(1162,1540284404713799750),(1164,12987016787981436002336),(1167,562997787881865236),(1171,1589804757013643302),(1172,549495783079452719),(1174,3547447),(1178,11363649242107862130708),(1180,4501442454832206561312),(1184,31131979875570177766735876),(1202,4612100385331260874784),(1204,1098995421160382485),(1207,1085491218744074273),(1208,37783101291024319976538160),(1210,1108007568553975958),(1211,14020088513050473570349),(1216,1098996520874180756),(1223,68725315903541),(1224,12101501001654058950673),(1225,1720442135448969310),(1227,3137895),(1229,1607853794636169276),(1231,1108009218089869510),(1233,3136320334185749331972),(1240,34156213174254881468891184),(1243,309519165776170312837313724457),(1244,1153045214429700129),(1245,4612194981816907989030),(1246,9445818456959444705440),(1247,9445746393866908729503),(1248,1612350795918647366),(1249,1657386792527913008),(1251,9445818456958974943392),(1254,4612194981816438489136),(1255,228706606759998),(1257,9445872500153832145056),(1258,77380144857962415681773744),(1259,1581108),(1260,13208364209365737611302),(1262,279805582186631672750512873504),(1266,13208332683068834390054),(1268,131951059410985),(1270,1139534415078768788),(1272,1720443782971269151),(1274,1720443782971244575),(1275,140753059373269),(1278,13208377720165559099433),(1279,1837530776884428881),(1281,13208364209366676987945),(1283,11806425149670160670752),(1284,37480722248671019093557292),(1285,436899197338763296),(1287,193520556793888),(1290,15054128493344745832480),(1292,13208332681418425950249),(1293,1139527817807634633),(1297,14094753691269427855407),(1303,33853944789819433645621292),(1305,945814603091556729632995000364),(1308,1612345298225651719),(1311,14020088513049668231213),(1316,118207567093831),(1318,76171329655755785862004884),(1319,33853944789827131569438764),(1320,13577312605488510918735),(1321,968389382095954055),(1322,105565801316527),(1325,77380144655278989489987729),(1326,1387155418836803634),(1327,27203967239142594794635270),(1329,122060219670551),(1331,73752887671172173986431108),(1332,138553499295951),(1335,2941239),(1336,222657614962764),(1337,423372453793161254),(1340,981902929958609095),(1342,968391031363379333),(1343,9076766473647598149791),(1347,1044949476249747589),(1353,29319919527918515347783700),(1354,115154353777909426801123369),(1355,118211661054084),(1356,4501501003276764282912),(1359,13134644785966536564809),(1363,1612345298024800335),(1364,14020088513050138124341),(1365,9445746389468392456351),(1366,4612194984565821636688),(1367,117112082825364),(1369,76473782561672966145056988),(1373,1914091971422060592),(1376,37783101318059662709833774),(1377,609136020496080754009288392838),(1379,279805582297433744278649307167),(1380,250093207781356229803358027796),(1383,1108003720128938134),(1386,1544791303614152742),(1389,1031445275242807497),(1390,9445872506202488479932),(1396,9445818456959444656288),(1398,1387141674270367764),(1399,1396151622304178198),(1400,4612194980714980483113),(1402,120960574963845),(1408,1441205211435032629),(1412,1031441426750709908),(1417,1108003719927685270),(1418,122060220833942),(1422,1098995421161300116),(1423,237502900961340),(1429,1108007568553951367),(1430,122060220833927),(1431,1099010815800647895),(1435,9335137999112780685444),(1436,1616828004045307942),(1439,1139528917520589001),(1441,11363757335096324431892),(1442,1031445275242733716),(1447,13577312605486631624745),(1451,1441205211435089980),(1459,9335137994716412084412),(1460,7932955736241568268438),(1462,1139534415078768836),(1465,11437445230550093045801),(1470,3320765255824324354092),(1473,13134545706772720951337),(1474,123709689569481),(1477,1031442526463664276),(1478,1860047126156558374),(1479,1720497661390233703),(1486,2941237),(1487,13577312601639481843760),(1493,1139534415213011092),(1494,1616859344019447902),(1495,4612194981814827728934),(1498,10957829906074121445417),(1499,3800484172986658979881),(1504,1396161518579933222),(1505,1139534415213011140),(1506,1139534415213011077),(1507,1842007985816510510),(1509,11843273617766036873278),(1510,107598198429891477224464425),(1513,108211478923908318638039113),(1514,4612181471017757761609),(1520,1720442134777831503),(1521,1540287703517159497),(1526,1657386791655301168),(1530,1720443784716410974),(1537,93089501958331363368271878),(1539,1108020213407473814),(1541,1612356293946564646),(1543,124825391327875845084078121),(1545,6287759921559154487902266057605124),(1550,1720513053948960862),(1551,7464233777429512374122667938791500),(1553,15053106165233746616398),(1554,11363649248705133223956),(1558,11363487112520941248532),(1559,10920963408737201324040),(1560,1720437186371239983),(1562,1085491219885859022),(1563,13208364209364596613161),(1569,71946493673769882459112421467768373254),(1577,15385048483766427336781),(1579,5704687637),(1581,15033147477),(1586,1544796801508032550),(1587,28715198291620080034103340),(1589,9335137992517052792977),(1590,77380144848943670346776751),(1593,31133418915280305019871273),(1595,1499188),(1597,1384500),(1599,139103322218702),(1602,70126184003803232857030790),(1604,68725181440053),(1607,1112516666678870180),(1616,77380144848956864352297136),(1620,1616854395545960510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687887 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212a038c5c7133d 0x301c2e940758536 0x64c1f740898b8e 0x171c1e680e08117) (w 0x23e19c819a811b 0x23a04dc11b07d9 0x64c088408f88a6 0x2a6205bc1390153)) (q (w 0x11ec0ae40b98b0a 0x3de1d488b4819f 0x18e2086c4671195 0x16645fa411784ae) (w 0x2be05784e6823b 0x1dda052c1f30149 0x8243bb40a18142 0x28e0518776824b))) (q (q (w 0x1dda094c20b0eed 0x17043bb41378b6e 0x48e0f981228283 0x1dda0a5c2070eed) (w 0x10543bb414d84ce 0x56e53e877682b3 0x29520aec8850eed 0x4843bb415f83e6)) (q (w 0x58e0f981888243 0x16820b2c1a30eed 0x39c3bb416783e6 0x5b60f987e481cf) (w 0x213a035c1f300d5 0x7cc003416f83e6 0x5c60f9874a800f 0x1b420bac00b0f8d)))) (q (q (q (w 0x19fa0c2c4ab0a7a 0x195405a8281050a 0x80a000c0010c7a 0x16c401740b5821e) (w 0x61e07988da805f 0xab20c4c63f0de5 0x1745a283d1000e 0xb2c3f0405d95b6)) (q (w 0xcf423b88188323 0x6461e68191011a 0x1154227808d0679 0x70c47a408d8322) (w 0x85c2c58a188323 0x4dc2dc419b9152 0x2f1459b8bc2833f 0x1e2a008c08d0022))) (q (q (w 0x68e4c781a1801e 0x65644888390329 0x13020d2c10f185d 0x6ae166852709f2) (w 0x48a0d7c1e110fd 0x19145578025031a 0x6362ce859f191e 0x2e7a0d9c27b103d)) (q (w 0x2ce460541cf838a 0x74e13d841b0b0e 0x1a5c20d87151815 0x9ec3f4853d03ab) (w 0x4bc13d841a83d3 0x10f4018811683e3 0x7ce29f8c1e8063 0x1a4207cc0f9158d))))) (q (q (q (q (w 0x7545b941f784ae 0xd3c22f41d5825e 0x1bf42c584d28403 0x4b2102c1f503fa) (w 0x8442fb412d8866 0x14343c1878b04c6 0xebc1c285bf107e 0x79a103c2d10766)) (q (w 0x58425c42098aea 0x16c103859d0412 0xf3c2298b090036 0xd3c1d9839d067a) (w 0x13e4168832d064e 0x15d44fb405b885a 0x6c0128331098a 0x10645c584f905a2))) (q (q (w 0x17c09140259716 0x742d384f904ee 0x117c10085a70662 0xbf44088025083a) (w 0x16c27c82d1011a 0x189c0c681e6804b 0x13e4168830d002a 0x149430d8576802b)) (q (w 0xc941bc801514d2 0x940058c850616 0x5627c82d100b6 0x1540d5870108bd) (w 0x2c241c581710b52 0x54001800702de 0x5627c82d10b7e 0x16a41e883b50149)))) (q (q (q (w 0x16fc00a83ef07e2 0x6f200ac4f905a2 0x22012c33d073a 0x156168801501ce) (w 0x9601283a50d75 0x16e09085a902b1 0x16c168802500a9 0x131202ac4f9002a)) (q (w 0x16742e985750252 0x39c02d80090d76 0x5402a83cf1612 0x16e2df82d109f2) (w 0x2c2402d81291201 0x13e400a8055079e 0x10e02180c6802b 0x2e2c0ad80a10011))) (q (q (w 0x4c40958c0280ab 0x1c443a984d70c96 0x14f42eb86430be6 0xdb450a405b84c6) (w 0x1d443a9897680bf 0x79a050c5d70c96 0x9fc07140c78b92 0x1582071c0f513e2)) (q (w 0x94c0e081fb02fe 0x15840c082a281cf 0x9f461841218382 0x1c41e983088247) (w 0x173c42041298b8e 0x12841d1840882b3 0x4a20adc5a5081a 0x236a094c00b0676)))))) (q (q (q (q (q (w 0x1a04459416184aa 0x13f42e3805882df 0x16140d68a5c82e3 0x1d2445183e90b1a) (w 0x63622c889282ff 0x14f40ea82890975 0x1d406989d70f0e 0xc3431284890016)) (q (w 0x6f60058786835b 0x12f2002c0050189 0x18940dc86c70562 0x135a062c1ad08ae) (w 0x1fd4454821b14c6 0x27a429e81570cda 0x4bc23d80690f12 0x2184484800b0f0e))) (q (q (w 0xbda0e0c1ad0c4a 0x24240e08785057a 0x2c3c388611096 0xa6c3be83bb0efe) (w 0x3140f081ad0c4a 0x178c0c98162818b 0x2d9c1af85a30b4a 0x31fc1dd801f0a4a)) (q (w 0x8d406281ad0f02 0x64e062833c82c7 0x116429581c9094d 0x58c0368c350326) (w 0x1dfa0b1c0c50c4a 0xb1c296419398ae 0x2f20e0c62508ae 0x70431282b1085e)))) (q (q (q (w 0x58c06281ad0672 0x1df43f985bc817b 0x11e42318775120a 0x181401482350562) (w 0x1e0405e833d0bc6 0x115c06281ad0c4a 0x10bc0dc40298b76 0x6b431280290196)) (q (w 0x7ac2854029818a 0x171c11a85d30562 0x1164312800b0b62 0x1b4009833c817b) (w 0x11ac5b940138c4a 0x2f44e982890492 0x1e1c425833d0ee6 0x1dfc005806d0026))) (q (q (w 0x3140d686250536 0xa41dd802902c6 0x271c19e401393ae 0x118c1b78788817b) (w 0x14141fc84a10b7a 0x115c186861d005e 0xbe1dd8c7b0f02 0x14b430282c709b5)) (q (w 0xeea062c5bb08ae 0xc340178781003e 0xbe5d689c0803f 0x30c09e829116d1) (w 0x22a440980948187 0x12b43ba40958a7a 0x58e4b485f2827b 0x44c102894101a1))))) (q (q (q (q (w 0x80c2c581e303ca 0x52c02840d183fa 0x2e605c8a928297 0x5fa017c2f3005d) (w 0x29bc50c417f813a 0x6e6097821e835b 0x14f45fa8997186d 0x27c45481788383)) (q (w 0x2f3427d8bb50e0a 0x1fe40b18aec82f3 0x18244f241639122 0x114c01380248393) (w 0x9e30d86ca804b 0xaac13a81bb06d9 0x6ee3188bc7054a 0x79628a84411559))) (q (q (w 0x1e0a0f5c0f50ee5 0x18840c6420181fe 0x8162838774831b 0x23a103c5b10f15) (w 0x54371408f8b76 0x82e00a84228413 0x202099c5490265 0x23b40d04081810e)) (q (w 0x72617481c88423 0x11a109c5d71445 0x44c0be40478b76 0x1ae046806a82fb) (w 0x5fa0adc59b02b5 0x14143ba417f84c6 0x87e27f87748433 0x1dd2110c5090ee9)))) (q (q (q (w 0x7343ba4223845e 0x89663d8774839b 0x76a0a3c149028d 0x52428541db8292) (w 0x12e0a4804a844f 0xdc2000c02b0001 0x11407984a515d2 0x2cac04480ed0156)) (q (w 0x4dc103886708c6 0x2c10c8b2f0b2e 0xcf2015c6270b8e 0x1b944e38ae90252) (w 0xb2433e40458c4e 0x2b3a044cc2d184a 0xe456740ed9586 0x1c184403985fe))) (q (q (w 0x7020a4c337163a 0x2fc231841305c6 0x2fe1e685c7165a 0x23c20e0c2db1301) (w 0x13c0e5420785c6 0x12145da81550302 0x4bc08a800d176e 0x103c01f80ee8457)) (q (w 0x3be0d68b72807f 0x204c4468a490ded 0x118c65489c0845f 0x171c5678b1505c6) (w 0x54c34b821c8463 0x4dc27e8225025e 0x8bc34e415384f6 0x21cc02582188467))))))) (q (q (q (q (q (q (w 0xc0038a66846b 0x21cc27b85b5079a 0x3b61e680ec8007 0x2822050c53d0141) (w 0x94421b4237871e 0x111c45883348487 0x217a125cac10a2a 0x7a2126c27d0a92)) (q (w 0x46425b41e9825e 0x98428e899b0a3a 0x99e1028ca084a7 0x155a134c47b0ead) (w 0x8141338577039a 0x3a40ed857c839b 0x8b43d140e98aae 0x15f20edc7af0026))) (q (q (w 0x14d2102c3a90a5e 0xcf20f7c1ef014a 0x11e405e42678b86 0x99a05ec1070db6) (w 0xcf2133c9c70dd6 0x1e12135c47908fe 0x1482137c7870802 0x95c485427785da)) (q (w 0xde12b80368503 0x5a60b48a4f0bb5 0x702002c00502d9 0x10fc3bf416d8b7e) (w 0xa1606087728383 0xe3424681bb0669 0x4c40aa428f88ca 0x202c51742918092)))) (q (q (q (w 0x6dc33541dd83ba 0x151c41541b78a8a 0x21ca151c46d070e 0x12c404042ab8432) (w 0x2cfc3788081867a 0x1c05280ed1626 0x215c57a83cd02ce 0x16c40e082ad879a)) (q (w 0x706216800b0b8e 0x7060e084450f15 0xabe08a85511705 0x2732125c1310495) (w 0x1e243be81c5072a 0x171c00582ac8567 0x21dc49a42ad8b62 0x1ccc393864b1026))) (q (q (w 0xdb453889ff169e 0x1bc387812b0cfe 0xb160e2853d0286 0x1dfa164c4f710e5) (w 0x83411742ad855a 0x1732106c27b0fea 0x56c39986050d4e 0x12840798385169e)) (q (w 0xe24560415b8946 0xb3629e88791172 0x1e243b9827f0c15 0x1bc41658080859f) (w 0x59c05280ed1626 0x215c57a85b5000e 0x171c00583cd0222 0x8120b3c77f0103))))) (q (q (q (q (w 0x17940b985570c76 0x634559815f01d2 0x33c19e852b0752 0x1b430e85b10016) (w 0x10c061818e81d3 0x2e142d285ad06e2 0x3042508411081e 0x16c42e3800b08fa)) (q (w 0x1e22021c06d0c3a 0x30e216829b01d2 0x9fc0ad846313b9 0x1e1c3b9853d04aa) (w 0x18742d8800b0186 0x12c02181eb00da 0x1e0c3c5842d0536 0x1a1426540438896))) (q (q (w 0x1e24036c779041a 0x1e2c15582230f0e 0x59c22580430016 0xcf2021c1c1085a) (w 0x188407b80cb04d2 0x21240bc87868187 0x316c3bf40cb8016 0x32074c42d0102)) (q (w 0x1b7207bc485114e 0x1aac3a0415f8b8e 0x2d613080b482cf 0x2a623b847b0151) (w 0x5ce11680130ef1 0x2040c6c44b0efd 0x3a421681730f16 0x143425489b081d3)))) (q (q (q (w 0xb8c00e84c5098e 0x7616a8a870662 0x12a439382e31199 0x2e14395856500e2) (w 0x13f416a801d070a 0x3a43bd40718b66 0x11bc36b40438086 0x63e1ca8ac881d3)) (q (w 0x70612882610cf9 0x224441c86891269 0x55e0e58156840b 0x17bc1e082b9149d) (w 0x20e43fc83e507d6 0x9a62c48b8c84c3 0x2c4c24081390115 0x9dc459408b879a))) (q (q (w 0x1a3440b86b71146 0x274213881b032a 0x6260c4849084ef 0x18606a8061036d) (w 0x236206acb9d1269 0x6de12a820d0d3a 0x268a106c81b0931 0x162440484d505ce)) (q (w 0xfac0d382bf0572 0x1a4c388868d1146 0x2740f08195084e 0xafe07f8160834f) (w 0x78404980991825 0x4d4496864b1686 0x237c10a80f50ea6 0x78412a827b05d6)))))) (q (q (q (q (q (w 0x205c34f828e81eb 0x206c0ca820d0926 0x65604e80ff04aa 0x8365f08829102d) (w 0x7e40e0829102dd 0x1fe413086730be6 0x5be34986971072 0x26440cc82690d69)) (q (w 0x13c3078a710572 0xd1c3fe4199872e 0x13c1cb81990642 0x11940df41998bae) (w 0xaf415c86f908da 0x7cc3c340b98172 0x1cb41f285890782 0x1bcc37c88391152))) (q (q (w 0x228424c82b90dea 0x1df43c4818f072a 0x8043c181930efe 0x19ac36983ea831f) (w 0xad444081b10572 0x11b4232824904be 0x62413b828304e2 0x14f41ca81d500c2)) (q (w 0x2c3c380f30626 0x22820c4c77b0c3e 0x2e61ca84990172 0x17ac05c818f0311) (w 0x2c3bf87870a7a 0x9240d340b998ae 0x63e10f84d88313 0x1dec11181b70ef1)))) (q (q (q (w 0x2c3c3878900ea 0x2141038740834f 0x2dc04584830156 0x4bc07485e10ee6) (w 0x8b430f877913ee 0x1e2429e85c70b6a 0x22a05bc00b0f0e 0x3e43bc8773050a)) (q (w 0x171c05b877b03d2 0x16d43c4800b0f0e 0x8bc13884d08117 0x3e439382851152) (w 0x1dec025853d039e 0x1e142e984ab0c3e 0x1e1c2e3808b044e 0x16d43c483950016))) (q (q (w 0x29c405581668117 0xa0c05f867f01da 0x3a403081d50ee6 0x79429e85c7025e) (w 0x1861ca800b0f0e 0x95c15986bf12e1 0x1de4116877b038a 0x794556851700c2)) (q (w 0x1e241ca800b0f0e 0xcf2030c08b0f16 0x122405c408b8292 0xd4030877f0f12) (w 0x10c0d380610efe 0x20144e040358efa 0x54411882e30156 0x14f41e685c704f6))))) (q (q (q (q (w 0x16410f806a80c3 0x129205bc7830b8e 0x88c03640b98742 0x2c3c3877b0efe) (w 0x1e2401a80b700ea 0x1c841878aac80db 0x1de205bc53d0a1e 0x88c42580f99226)) (q (w 0x1b43c5800b0f0e 0x2a420c406d8f12 0x2a20a4cbc508ae 0x342054c47b04b6) (w 0x1c443a9810f0c96 0x175c32185f311ae 0x24b43a0877881a3 0x17cc0b687530176))) (q (q (w 0x98c02d85d70122 0x115c05582e30f16 0x2a440c8b150192 0x1e1c3c187890b8e) (w 0x2dc3c5405b8016 0x4a402d878500d6 0x10c3c387890f06 0x16e005806d006a)) (q (w 0x1ae10780130095 0x27a43a08abb0d2d 0xfc1c283a10156 0x1dcc11d847d137e) (w 0x1de40ea82710512 0x1e0c094862b045a 0x2c3c387890a7a 0x9fc0f5886a807f)))) (q (q (q (w 0x14f4231847d0ee6 0x281a054c00b0f0e 0x1294079810501ca 0x2de060840f0812) (w 0x9fc413858710d9 0x95405b877303d6 0x2a40ad845918ae 0x1e0c09485b10c3a)) (q (w 0x7a43bc81c50a7a 0x1b401a803f0ef6 0x2a63c4800b0f0e 0x1e2c12b8c5701a1) (w 0x1dfc01f877b0152 0x10c02d87870f12 0x1df4005806d006a 0x95c01b8b1e806b))) (q (q (w 0x8cc154403784f6 0x29e41b98084807f 0x1bc41ff8139102a 0x16e1e68a1b05a2) (w 0xafa030c0610f0a 0x884030806d8326 0x4e40404061806a 0x2161e685c714fe)) (q (w 0x1e0c42580610379 0x1e1c489878a80c3 0x4f442580610016 0x1e2c01d813c80c3) (w 0x2c425806100b2 0x1e2401a82210b8e 0xf601e80088077 0x12a030c0d51405)))))))) (q (q (q (q (q (q (q (w 0x2a62d885d30c3e 0x25d2030c1e100c1 0x18fc3a084630156 0x64c03040b78fea) (w 0x2a43b9883d010a 0x1e1c3c580e90a7a 0xc343c485c70016 0x18601d820f006a)) (q (w 0x1843c5806b0f05 0x2dc2c840618076 0x1ae00587870b8e 0x1e240358c890efd) (w 0x12a035c0610076 0x1e142e386dd0c56 0x1ac3c38783032e 0x1e2401d800b00c2))) (q (q (w 0x1ed2030c20f006a 0x15a035c7a7045a 0xb5403887670762 0x184189405789fa) (w 0x1e240f4878680c3 0x2e3c0ac40718016 0x2a629e88a91026 0x2d3c2b083930a45)) (q (w 0x1a74342872702ee 0x9c413a827d0152 0x2a629e81c510da 0x1a9c37d81bb0575) (w 0x183426887190e2e 0x9c429e85830bba 0x2a205bc1c5007e 0xa1410080b718ae)))) (q (q (q (w 0x6f4366877f0ee6 0x13f4316805b0bd6 0x12242e384b30dba 0x714038829b0ef2) (w 0xccc2ee802e80b7 0x1ac43408a71058a 0x5ac33e867f0efe 0x14440958131010a)) (q (w 0xb0c037870f0f16 0x1dcc08a8af10286 0x6f429e86cd0f0a 0xfec18681c500b6) (w 0xd401d80430f12 0x2a9c5a7402f80c2 0x14f43888729030a 0x218c54b405b8956))) (q (q (w 0x2ec12b82cf10aa 0xa6c0b880570f16 0x15e00587870a7a 0x1ac4340820500b5) (w 0x4ac098816b0cfa 0x1e140a1806f0e1e 0x14f4046877f00ae 0x7143c387830ef2)) (q (w 0x1c4186800b0086 0xfec01a803b00c2 0x26a017c789005e 0x29c19e40358582) (w 0x3dc013845b04de 0x171c00587850f16 0x212c1e6802f0c52 0x944099822a804f))))) (q (q (q (q (w 0x9c3c2800d0bae 0x13dc2ac80d3037a 0x1dfa006c84b005e 0x9e0de878502f2) (w 0x1564069884b001a 0x36424802f09ee 0x1564069818900a1 0xee3bf800b0f0e)) (q (w 0x296c38f81990ec5 0x924128867f06da 0x6640ab40578ab2 0x1d4c38f80010cee) (w 0x19fc1b68097013e 0x15c14186390be6 0xa2c0b78b730e82 0x1dcc1468929041a))) (q (q (w 0xec3c586470bae 0x12cc3c3877f025e 0x1564069800b07f6 0x9c0f0862913ee) (w 0x18a44fb855901a6 0x212c021800d1092 0x1458a4001805e 0x2f41338081093a)) (q (w 0x1e0c2da83cd0c52 0x1e43c54005845a 0x1e0c3c2877f02e6 0x156406984f7000a) (w 0x1a40658784800b 0x144fb87830efe 0x156406986290002 0x63bd884b005e)))) (q (q (q (w 0x310c57780771685 0x58c3a986930c96 0x78413d88df026a 0x1de412b848b0bae) (w 0xf3415582230f16 0x2c3c385b30966 0x1e0a002c0690f06 0x1409e806900da)) (q (w 0x1204589808a800b 0x15c43b98285159e 0xf34439804b0f16 0x13dc14d85c70016) (w 0x3603487830b66 0x1e0c00681950efd 0x1603480050efa 0x8f45f08a9f00f9))) (q (q (w 0x192c384811b0fd6 0xa0436781350eb2 0x24a40b187530e9a 0x94c0f0827b0916) (w 0x1de412b85d711be 0x16d415582230f16 0x12ac1fd83db079a 0x1de2006c00b0f0e)) (q (w 0x1df4006822300da 0x1de4409802a801b 0x95c46f82230e8e 0x343c180590f16) (w 0x142e382190f0a 0xf6c22b82ac801b 0xa7414280ec804f 0x171c00582350006)))))) (q (q (q (q (q (w 0xe000829b005e 0x2442408b131181 0x1de446b8773050a 0x95c45585d70ae2) (w 0x1e1c2e380030f16 0x1e1400681150016 0x10c0178001000a 0x60a001c5b5079a)) (q (w 0x12c3c582550ff6 0x189c133802701e6 0x3414d80030f06 0xe021802f0002) (w 0x1c3432581931849 0x1e14001877f179a 0x1400687870efa 0x4017800b0086))) (q (q (w 0xd6407081cc8003 0x11f4250859700c6 0xebc2dc80690c4e 0x140c14b85c70016) (w 0x23840a38b688007 0x2940f78687048a 0xcf452688590036 0x30453f8b150902)) (q (w 0x5425885b5052e 0x140c0258a530016 0x156418680d30b8e 0x3d43bc4005879a) (w 0x1e1c1fd80050446 0x15c43b984890016 0x34c3bd82970f16 0x222002c559061a)))) (q (q (q (w 0x5fc06e81130692 0x64c07f82030486 0x1dfc01887790446 0x196432583fb000a) (w 0x1d1c409824d0ea6 0x1e2c2eb82570be6 0x1dec0058787052e 0x162ac830d01a6)) (q (w 0x34c00188890095 0x165c0468559061a 0x25bc3f140038b72 0xc3b9827f0f4a) (w 0x1d1c40980050f06 0x1e2c2eb82570be6 0x34c14b80430ef6 0xbc2ac8001061a))) (q (q (w 0x3bc2c186948003 0x1601687de8007 0x1bcc2f8834303b9 0x992006c7470d0a) (w 0x6e0ec8a5b00ca 0x784174812f0005 0xba4607831e8007 0x32013c397009e)) (q (w 0x303c00189290506 0xae2eb846903c2 0xb607f88431601 0xe3404c85dd121d) (w 0xb40b0883107c6 0x11a407f82551602 0xa8405880ad04f6 0x18f40ce8616805b))))) (q (q (q (q (w 0x24c01985df1026 0x20c434e811b0232 0x1b240b082f1035e 0x78407f82551602) (w 0x2f2c5ab402f84f6 0xe5c47b403188d2 0x43419a4033809e 0x1bcc0dd8443141e)) (q (w 0xca01dc0ff0d3a 0x199c21a40338202 0xf845f18a5e8087 0xba41df80d900a6) (w 0x7ec12781fe809f 0xb6016877880af 0x10202dc0010f01 0x16c4417859b0b3e))) (q (q (w 0x9ec40e8b008083 0x1862de884b0a7a 0xa1c14181f500bd 0x18fc3b786850de6) (w 0x2643318a1480bf 0x319402f86f30436 0x4bc0f0863f0d56 0x11a43c585bd00c2)) (q (w 0x17e3c4805b0ef2 0x6d4357817d00ad 0x1aac34282870506 0x784097863f0ede) (w 0x11a4425877900af 0x17c07f81bd0f12 0x39c440405f80b6 0x9d42c382ef0726)))) (q (q (q (w 0x19944c988cf0aca 0x48c3c388210a7a 0x204c448872d08d2 0x1a7434f86a31152) (w 0x95400581c5140e 0x18614f87890446 0x17c03080ff053d 0x11a408e405f80b6)) (q (w 0x17c02d81bd0f12 0xa4424405b8f06 0x76c3bd805f8f16 0x43c58781001e) (w 0x27a423c80b880c3 0x26dc3b9823b08c6 0x212c24481b900ae 0x1e043be82e90c56))) (q (q (w 0x247a02bc1bd0002 0x1de402b877f0326 0x18413180010f02 0x11cc560405780b6) (w 0x2fd433286c30be2 0x1a1432588130ea6 0x14f40f0892903fa 0xa0c1b140658bae)) (q (w 0x24a438c80930132 0x175c0a78065175e 0x212c09782e904c6 0x6f400087810f5a) (w 0x16c03080570f3e 0x270a02bc789053e 0x71429e8665101e 0xa942b9855e80c3))))))) (q (q (q (q (q (q (w 0x9ec37b869d0e4e 0x63c228850d0a7a 0x187422b8779003e 0x6f417483bb037a) (w 0x19414d804a80cb 0x43c082550f16 0x6f4489818a80cb 0x8c06b82ea80db)) (q (w 0x8e00587a9006e 0x22a440986b3119d 0x208c34e85170a2a 0x9d42eb81c5140e) (w 0x8a01bc60b04fa 0x194011c06d01f2 0x1963be805700b6 0x22443968c2d00c1))) (q (q (w 0x1a7434f86a31026 0xd7436380f3140e 0x89c2f084b3085e 0x115c38d882f0122) (w 0x18740de877f0446 0x954005878b0342 0x1862e480010f02 0x10e422686b30599)) (q (w 0x92a036c0d1016a 0x19944e18b4f06c2 0x204c39688cf13b2 0x237c3a3874f1152) (w 0x9f4036809301ae 0x182c050803704ea 0xba40e282550a7a 0x88c0008781037a)))) (q (q (q (w 0x16c032877d00c2 0xc5201bc78900ae 0x1d9429e850d038e 0x4243d487a115ba) (w 0x2c02580290562 0x1d644c940298c3a 0x8b403587b7047e 0x11c2ea8029041e)) (q (w 0xa6419480a5010e 0x129c2508463000e 0x13f4110808f170a 0x115c38d80410122) (w 0xc34005878903b6 0x18740008781001e 0xeea014c05b0f16 0x1642cd859f008e))) (q (q (w 0x12c30e80010442 0xa414d805b0f16 0x30743434047806e 0x1a743ec80a51026) (w 0xa64503889f0652 0x129c25080f308c6 0x23c0488007170a 0x12c400084570e36)) (q (w 0x88c005861d0dba 0x1dfc02d85b10b92 0x43c0800f008e 0xdc01482550f16) (w 0xf4419480a4808f 0x12840038b6d0532 0x23c1578b85056e 0x24427e82210fb6))))) (q (q (q (q (w 0x1f2422b871b0082 0xa412a80470fba 0x1e2c3c0800f0c3a 0x16c01b800b0002) (w 0x3e10486dc800f 0x1de431581970f0a 0xa60de85eb0ef6 0xa43bf8c890ef1)) (q (w 0xdc14f87891096 0x1a014c00700b6 0x88c3c480290046 0x27422581168047) (w 0x82c04180088083 0x115435d801d06f6 0xc9c24d849f10de 0x3c167805d170a))) (q (q (w 0x17ac27e889d05a2 0x1e1429e85b5038a 0xdc0de8af104c6 0x8c003802900b6) (w 0x24020877e8013 0x1e3c48029000e 0x139a004c1e1015d 0xcf2007c1e1120a)) (q (w 0x170c23c826b137a 0x24540938ad4803b 0x77c2c5858d0452 0x69413a8a2e8047) (w 0x2aa41a282130fc6 0x1a9c33b87f90ebe 0x101c37386df0352 0x175c12b82e90fe2)))) (q (q (q (w 0xde082801c8053 0x11cc2a382ef00e5 0x212c111802c8083 0x72a016c0010f02) (w 0x2edc0c08283050e 0x9b401384850cc2 0x6f417480070ab2 0xc4c000878108d2)) (q (w 0x1604075801a808f 0x18a400585250516 0x6e08181d909ee 0x1e2c015828b1005) (w 0x2ac3b186b50036 0x7842738027181e 0x1e1427b822d0ef2 0x2c3bd8629008e))) (q (q (w 0xba424480070ab2 0x43c08469037a 0x6f400483128037 0x6c3b980010f02) (w 0x7b431d4009805a 0x2ac29d82290af2 0x21c42038bd3024e 0xec13886071152)) (q (w 0x13dc29282550062 0x11a4019876305d2 0x1e1c63987790b92 0x186c00087810016) (w 0x26401a401b800e 0x28e42c683c708c2 0x181c4548915080e 0x31cc17484690076)))))) (q (q (q (q (q (w 0x1e1c25580010f02 0x37c00d87850016 0x10c44098a328037 0x202c140851b0d0a) (w 0x43c084690042 0x8608a85d704ae 0x245417d87310dbd 0x94c010858d03c6)) (q (w 0x95c00087810956 0x862a385490bae 0x18dc006807b1859 0x10c43628169149e) (w 0x1bcc2f985f10686 0x1b7c303864b0ff2 0x101c024804d0dce 0x11a400385590052))) (q (q (w 0x151c2a485d704ae 0x1e041748bd50042 0x19e414040278002 0x118405981130ca6) (w 0x341a181688053 0x4c443887470de6 0x2f8c48a83c70052 0x31cc23480070ab2)) (q (w 0x151c2a485d704ae 0x1e041748bd50042 0x1f8a010c0270002 0x6a4006875f04ea) (w 0x1c2ac80210c0e 0x15242eb825708d2 0x36000878117aa 0x8c48a82710dc1)))) (q (q (q (w 0x9c055800d0b1a 0x1de42e4801b0f16 0x2c3c382e918e6 0x1e042348009005a) (w 0x1dca006c0df0002 0x26004800d053a 0x1564006c0d30ef5 0x1e02010c0070037)) (q (w 0x1e12011c00108d2 0x82013c77d002a 0x4f40038027005e 0x863bf80090046) (w 0x1e2c39f85c90095 0x1c2ac80d30efa 0x12010c0210012 0x1600385590016))) (q (q (w 0x6c00088c90f01 0x260048021000e 0xbac3c5876b003d 0x10143b9801d01e6) (w 0xba42cd85c90ef2 0x1d43c3877b105e 0x189c3c0800b0432 0x6e0008783000e)) (q (w 0xa92010c6270af5 0x31ac07981050d72 0x1a7c33780fd0ec6 0x9243c2811501f6) (w 0x189c22b8021018a 0x17c3bd830d000e 0x1dea011c7830f16 0x6f4007801d020e))))) (q (q (q (q (w 0x1c31380010f02 0x10b44dc81f6801f 0x78413d82150006 0x3c002812f04ae) (w 0x1c31380010f02 0xdc3b940038bd6 0x1d6407e89f10ec6 0x1e1408a813b0cde)) (q (w 0x1de42e485d309ee 0x95c2da80010f02 0x1c31388490ef6 0x1e0c00d80230006) (w 0x2440c340038012 0x115c12a89ed10ea 0x273a002c0070c4e 0x95c2eb853b02c6))) (q (q (w 0x2174002878b11a2 0x541d7827b0b3e 0x8643be877b105e 0x34c3c185b50c4e) (w 0x12a002c0070ab2 0x14003855901a6 0x1610780030012 0x3e3be80c70ef1)) (q (w 0x1e0c3138003000a 0x68c3bf80070012 0x72000c0010f02 0xe31487730476) (w 0xc2a002c021003d 0x1b02003c3270d76 0x110c5078a711196 0x463b400981fe)))) (q (q (q (w 0x8e00082248037 0xbfc27e80390659 0x42e382d100aa 0xae051816c8053) (w 0xb613d853d0d35 0x2c3c380ff11d2 0x5245d5402f8002 0xb243c4802f0f06)) (q (w 0x1e2c3bd80290efa 0xbe00089d70046 0x23a44eb8c730ef5 0x12cc01380210f06) (w 0x4011800b0f0e 0x11a408f88e88043 0x9e000800b0f0e 0x42c781250979))) (q (q (w 0xce4eb877a8063 0x8c0108789004e 0x1e2c01887830f02 0x7c2010c001005e) (w 0x1fd40cd40278a7a 0xae000802a805f 0x118c3b98b2d0079 0xc62e387e30fee)) (q (w 0x162c56782e31431 0x1c4c10e82170156 0xc43b0875b125a 0x23a43c3827b025e) (w 0xc600085c70016 0xd62e3807f0ef5 0x1dcc05f87d306fd 0x175c29e841b0512))))))))) (q (q (q (q (q (q (w 0x4bc2e383cd0016 0x1de401a8789037a 0x8c014802b0042 0x1a401887828053) (w 0xae011802b0042 0x1de43c380270f11 0x842eb802b0063 0x1e0401480230016)) (q (w 0x1d8c48481908053 0x1dcc00e80f3020a 0x189c3c3825d01c6 0xa400582e50f06) (w 0x5600a80210046 0x175c011800b0061 0x22fa00ac0150042 0x54474401d85d2))) (q (q (w 0x5c18e40158002 0x1ad4336804d02aa 0x860008032802f 0x560008c77002a) (w 0xa607f800904e5 0x1e22015c13f0341 0x1dfc0d0878110e6 0xc63c5801509fa)) (q (w 0x75a019c0150efd 0xd634f88f31072 0x3fc15b812f087e 0x13143c3877b11b2) (w 0x14940a589d70492 0x2c00a84f700a2 0x8c3c587890002 0x447480330062)))) (q (q (q (w 0xde172877a8063 0x1df2015c02b0f01 0x275c01b4039828a 0xc600080310ef2) (w 0x54c0e280ab007d 0x9ec0058787044a 0xb43be40378002 0x4bc04a402d8f0e)) (q (w 0x24643e0403b84f6 0x1a7435286fb0076 0xdc01181c50552 0x1e04018800b04f6) (w 0xaa01bc0330342 0xb40c7402b82be 0xac01c87810b8e 0x156400584890c5a))) (q (q (w 0xcc01b85eb0536 0x275a015c0ff0062 0xac010402d8002 0x1e02015c00111d2) (w 0x409240318342 0xe60008136806f 0x23a201ec0010281 0x40a6403f8002)) (q (w 0x12600082a6808f 0x572025c00102c9 0x40cf404d8002 0x1e0c03483ba8003) (w 0x1e243c5802b002a 0x15632089f480a3 0x1e0a017c12f005d 0x155a02bc02b00d2))))) (q (q (q (q (w 0x27543b18aab0032 0x25940d881c301e6 0x6ac0c6825d0a82 0x6600a803d075e) (w 0x2f8c02782931845 0x14c3ea80ad002e 0xba4108801d005e 0x1543b980190efa)) (q (w 0xb42ce877b04f6 0x4bc266803d0ba6 0x6631384f7077e 0xbc02780170085) (w 0x4bc2eb804104f6 0x2b405882e9077e 0x643c04017803a 0xac011878300ae))) (q (q (w 0x663c480510066 0x6f200ec02b0f05 0xb8c01740198032 0x6600c87788057) (w 0x17740908bed046d 0x1a743938b4f0ac2 0xec29e811f004e 0x1df2017c1c504f6)) (q (w 0x64259802f02e2 0x1dec3c58023003a 0x743c580130f0e 0x4c3bd401d8016) (w 0x15040ba40138f16 0x8c00a81c5004e 0x5600c801d0bae 0x8200ec02d0f6d)))) (q (q (q (w 0x3c40184015802a 0x5400c80230066 0x5600d87790042 0x161437a8c530d81) (w 0xbc449c84930892 0x6621f827b1416 0x1bd4629892d1781 0x260048a710dfe)) (q (w 0x2413984490069 0x4bc15185490032 0x10fc15e827b0f3a 0x1e2c17287788013) (w 0x1e2200cc01b0ef6 0x9e2e380190e7e 0xb7a017c77d01a6 0x44457a8037058e))) (q (q (w 0x541e6803907e6 0x1bec34e80288063 0x2ac10e86990fea 0x4bc01881391626) (w 0x1dec3c3861b04f6 0x171c0058789007e 0x8c00c830d079a 0x87200cc02d005e)) (q (w 0x103405582e3035a 0x1df2014c12f0822 0x3fc0044027804e 0x1dfc3bd87850f0e) (w 0x8c005801b0ef2 0xb400a80270032 0x6cc3c340098f06 0x6600a877b0f0a)))))) (q (q (q (q (q (w 0x62013c12f03a5 0x24011803f0016 0x2324004c781005a 0x124c2c38926805f) (w 0x151c12c812d1272 0x9c53982f10a92 0x9e07f827b025e 0x166c01b80250c09)) (q (w 0x1e2430d85030e7e 0x9600a8039009a 0x1e1c30d8027001d 0x2c234830d0f12) (w 0x1e1c639803e801f 0x243c5800f0efa 0xbc3bd800b0046 0xfec06d400f8ef6))) (q (q (w 0x1dec004800f1192 0x543c24009805a 0x2c00c8008801f 0x1e0c016803f0046) (w 0x2eac01b80108013 0x17fc1cf8c6c8023 0x9e023862118fe 0x14ec30c89971405)) (q (w 0x42c2ea81d10afa 0xea429584a71566 0x33c0258463067a 0x409480390186) (w 0x189c00d87790046 0xbe004800b0f0e 0x19c382802b0705 0x91c28680490482)))) (q (q (q (w 0x744013402b8c06 0x15a40154027808e 0xf5406680270c06 0xa408585a50b5a) (w 0x31fc1cf847b138e 0x4a42e38295005e 0x1de459780230002 0x2c3c384ab0036)) (q (w 0x189c01c80110efe 0x70c36a40118012 0x11408287631212 0x1e1c097800108fa) (w 0x8c00d87790016 0xf342318028804f 0x9e412e877f05e2 0x1dcc008878b03d6))) (q (q (w 0x12ac097827b004e 0x1df401187870ef2 0x400585c70036 0x2414d87810f12) (w 0x27b2000c021001e 0x14ec0f84011804a 0x443c588d10bae 0xfc3c3859f10ba)) (q (w 0x2c1d7850303ce 0x8c00486270072 0x9346334011802a 0x2a7c0bd88ef10ce) (w 0x1fb43fc875d0bae 0x1c543c586a7125a 0x9ec00287190e22 0x1de425584c9025e))))) (q (q (q (q (w 0x3c008877d0f0e 0x24005800107f6 0x14ec3b640058046 0x175c19b81f1000e) (w 0x1e1c1dd81a100c6 0xebc281803f0efe 0x189c005800107f6 0x1e00a80230012)) (q (w 0x219a008c015003d 0x5ec4778a9f18ce 0x24b43f687f90eba 0x1c6438887150d4e) (w 0x12ac264812f0266 0x3c2eb800102ea 0x5c3c3401584f6 0x1df40058001002a))) (q (q (w 0x1ea200ac023000e 0x1e2c00a877f0472 0x14003877d0022 0x41fd800f0012) (w 0x32002c0230016 0xc3bd4007861a 0x1224003877d0392 0x4bc0048001001e)) (q (w 0x1df2001c023037a 0x1dfc0d080070472 0x140de87790006 0x6c0118001001e) (w 0x6401140018f12 0x2c000829b0ef2 0x4c00440038036 0xc14f87790006)))) (q (q (w 0x11345288b7c800b 0x22a43908a3f0e4e 0x27f454a89bb0bb2 0x14f444a812f0a02) (w 0x175c3cf800b003a 0xb4000800f0a1e 0x6c00280030046 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u124 := (R (R (R Z3937 u12 12) u60 60) u76 76)
  have good : Claims4 f s2687887 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1313 u58 58),(R (R Z2191 u44 44) u59 59),Z3205⟩,⟨(R u65 Z434 65),Z1565,Z2421,Z3525⟩,⟨Z797,Z1801,Z2689,Z3769⟩,⟨(R u21 Z1085 21),(R u101 Z2000 101),Z2911,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1369 92),(R u101 Z2311 101),Z3304⟩,⟨Z495,(R Z1627 u28 28),(R Z2482 u108 108),Z3616⟩,⟨Z929,(R (R Z1844 u44 44) u52 52),(R Z2777 u53 53),Z3820⟩,⟨(R u85 Z1156 85),Z2046,(R u121 Z2938 121),Z4053⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1481 85),Z2343,Z3328⟩,⟨Z557,Z1728,Z2588,Z3661⟩,⟨Z981,(R u37 Z1907 37),Z2813,Z3861⟩,⟨Z1197,(R u57 Z2070 57),(R u121 Z2981 121),Z4107⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1518,(R Z2381 u78 78),Z3488⟩,⟨Z747,(R Z1763 u97 97),Z2642,Z3719⟩,⟨(R u92 Z1029 92),(R u37 Z1960 37),(R (R Z2881 u52 52) u64 64),Z3886⟩,⟨(R u57 Z1239 57),(R (R Z2138 u44 44) u58 58),(R u57 Z3124 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u92 Z1326 92),(R Z2196 u59 59),Z3210⟩,⟨(R u65 Z443 65),(R u63 Z1572 63),Z2435,Z3566⟩,⟨Z823,(R Z1814 u97 97),(R u124 Z2693 124),Z3778⟩,⟨(R u85 Z1107 85),Z2017,(R u57 Z2926 57),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z71 65),Z1393,(R u101 Z2322 101),(R u124 Z3308 124)⟩,⟨(R (R Z511 u76 76) u78 78),(R (R Z1631 u28 28) u64 64),Z2488,Z3620⟩,⟨Z941,(R Z1866 u108 108),Z2792,Z3827⟩,⟨(R u85 Z1167 85),Z2051,(R u121 Z2942 121),Z4058⟩⟩,⟨⟨Z151,Z1500,(R u14 Z2347 14),Z3337⟩,⟨(R u14 Z625 14),(R Z1735 u33 33),Z2592,Z3668⟩,⟨Z989,(R u37 Z1912 37),(R u63 Z2824 63),Z3874⟩,⟨Z1202,(R u57 Z2083 57),(R u124 (R u121 Z3029 121) 124),Z4120⟩⟩,⟨⟨Z346,Z1541,(R u63 Z2388 63),Z3501⟩,⟨Z771,Z1773,Z2674,Z3733⟩,⟨(R u21 Z1046 21),(R u37 Z1971 37),Z2886,Z3906⟩,⟨(R u57 Z1251 57),(R Z2142 u58 58),(R (R Z3155 u117 117) u127 127),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1353,(R Z2219 u108 108),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z459,Z1596,(R (R Z2456 u44 44) u64 64),Z3572⟩,⟨Z896,Z1822,Z2765,Z3786⟩,⟨(R u85 Z1112 85),Z2024,(R u121 Z2930 121),Z3970⟩⟩,⟨⟨(R u1 Z99 1),(R u124 (R u92 Z1433 92) 124),Z2332,Z3318⟩,⟨Z532,(R u92 Z1644 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3644⟩,⟨Z946,(R Z1870 u108 108),Z2796,Z3831⟩,⟨Z1182,Z2055,(R u124 (R u121 Z2973 121) 124),Z4069⟩⟩,⟨⟨(R Z162 u12 12),Z1507,Z2358,Z3408⟩,⟨(R u14 Z678 14),Z1752,(R (R Z2615 u52 52) u59 59),Z3707⟩,⟨(R Z1010 u28 28),(R u101 Z1934 101),Z2842,Z3878⟩,⟨Z1218,(R u121 Z2100 121),(R u124 (R u92 Z3091 92) 124),Z4129⟩⟩,⟨⟨Z403,Z1553,(R u63 Z2394 63),Z3510⟩,⟨Z776,Z1785,Z2679,Z3756⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),Z2897,Z3914⟩,⟨(R Z1282 u81 81),(R Z2165 u108 108),(R (R Z3180 u58 58) u64 64),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1364 u28 28) u59 59),(R u37 Z2287 37),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u14 Z476 14),(R Z1604 u127 127),(R (R Z2461 u44 44) u64 64),Z3578⟩,⟨Z901,(R Z1840 u44 44),Z2769,Z3792⟩,⟨(R u21 Z1133 21),Z2030,(R u121 Z2934 121),Z4024⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),(R u14 Z2339 14),Z3322⟩,⟨Z551,Z1723,(R (R Z2565 u52 52) u58 58),Z3654⟩,⟨(R Z962 u17 17),(R u101 Z1891 101),(R Z2804 u117 117),Z3837⟩,⟨Z1191,Z2059,(R u121 Z2977 121),Z4075⟩⟩,⟨⟨Z186,(R u14 Z1514 14),Z2369,Z3458⟩,⟨(R u14 Z687 14),Z1757,Z2630,Z3713⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1939 101),Z2859,Z3882⟩,⟨Z1228,(R Z2112 u97 97),(R u57 Z3111 57),Z4141⟩⟩,⟨⟨(R u1 Z411 1),Z1559,Z2412,Z3517⟩,⟨Z787,Z1797,Z2685,Z3761⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),Z2907,(R (R Z3924 u12 12) u76 76)⟩,⟨Z1305,(R Z2169 u108 108),Z3186,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1314 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3206⟩,⟨(R u65 Z437 65),(R u63 Z1566 63),Z2426,Z3545⟩,⟨Z811,Z1808,(R u124 Z2690 124),Z3774⟩,⟨(R u85 Z1103 85),Z2009,(R u57 Z2923 57),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1370 92),(R u101 Z2316 101),Z3305⟩,⟨Z505,(R (R Z1628 u28 28) u64 64),(R Z2484 u108 108),Z3617⟩,⟨(R Z930 u81 81),Z1845,(R Z2778 u53 53),Z3823⟩,⟨(R u85 Z1158 85),Z2048,(R u121 Z2939 121),Z4054⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1487 85),(R u14 Z2344 14),Z3331⟩,⟨Z558,Z1729,Z2589,Z3663⟩,⟨Z982,(R u37 Z1908 37),(R u63 Z2814 63),Z3866⟩,⟨Z1199,(R u57 Z2074 57),(R u121 Z2982 121),Z4110⟩⟩,⟨⟨Z334,(R u14 Z1519 14),Z2382,Z3491⟩,⟨Z748,Z1765,Z2643,Z3721⟩,⟨(R u92 Z1032 92),(R u37 Z1961 37),(R Z2883 u64 64),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u57 Z1242 57),(R Z2139 u44 44),(R u121 Z3137 121),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1328 92),Z2211,(R u63 Z3226 63)⟩,⟨(R u65 Z446 65),Z1582,Z2439,Z3568⟩,⟨(R (R Z824 u76 76) u78 78),(R Z1817 u97 97),Z2696,Z3780⟩,⟨(R u85 Z1108 85),Z2019,(R u57 Z2927 57),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z90 1),(R u124 (R u92 Z1424 92) 124),Z2325,(R u124 Z3309 124)⟩,⟨Z512,(R (R Z1632 u28 28) u64 64),(R u57 Z2490 57),Z3632⟩,⟨Z943,Z1867,Z2793,Z3828⟩,⟨(R u85 Z1168 85),Z2052,(R u121 Z2943 121),Z4061⟩⟩,⟨⟨Z153,Z1501,(R u14 Z2348 14),Z3339⟩,⟨(R (R Z665 u69 69) u78 78),Z1749,Z2593,Z3670⟩,⟨Z990,(R u37 Z1913 37),(R Z2829 u53 53),Z3875⟩,⟨Z1206,(R Z2086 u33 33),(R u121 Z3039 121),Z4122⟩⟩,⟨⟨(R Z352 u69 69),Z1544,Z2389,Z3505⟩,⟨Z772,Z1774,(R u124 Z2675 124),Z3735⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1972 37),Z2887,Z3907⟩,⟨(R u121 Z1271 121),(R (R Z2143 u44 44) u58 58),Z3158,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1358,(R Z2220 u108 108),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u14 Z465 14),(R Z1601 u127 127),(R (R Z2458 u44 44) u64 64),Z3574⟩,⟨Z897,Z1825,Z2766,Z3787⟩,⟨Z1129,Z2025,(R u121 Z2931 121),Z4018⟩⟩,⟨⟨(R u1 Z102 1),(R u124 (R u92 Z1435 92) 124),(R u14 Z2333 14),Z3319⟩,⟨(R Z533 u12 12),(R u92 Z1649 92),Z2541,Z3651⟩,⟨Z954,(R u37 Z1879 37),Z2797,Z3832⟩,⟨Z1187,Z2056,(R u124 (R u121 Z2974 121) 124),Z4070⟩⟩,⟨⟨(R Z163 u12 12),Z1511,Z2361,Z3424⟩,⟨(R u14 Z681 14),Z1753,(R (R Z2616 u52 52) u59 59),Z3708⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1936 101),Z2851,Z3879⟩,⟨Z1223,(R u121 Z2102 121),(R u124 (R Z3099 u108 108) 124),Z4133⟩⟩,⟨⟨Z404,Z1554,(R u63 Z2399 63),Z3512⟩,⟨Z777,(R Z1787 u33 33),(R u124 Z2681 124),Z3758⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1986 101),Z2898,(R (R Z3919 u12 12) u76 76)⟩,⟨Z1288,(R Z2166 u108 108),(R (R Z3181 u58 58) u64 64),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1365 u28 28) u59 59),Z2299,(R u124 Z3301 124)⟩,⟨(R u14 Z477 14),Z1606,Z2464,Z3579⟩,⟨Z903,(R Z1841 u52 52),Z2770,Z3810⟩,⟨(R u21 Z1140 21),Z2042,(R u121 Z2935 121),Z4025⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1462 21),Z2340,Z3323⟩,⟨Z554,Z1724,(R (R Z2567 u52 52) u58 58),Z3656⟩,⟨Z971,(R u101 Z1895 101),Z2806,Z3840⟩,⟨Z1193,Z2060,(R u121 Z2978 121),Z4077⟩⟩,⟨⟨(R Z188 u76 76),Z1515,Z2372,Z3460⟩,⟨(R u14 Z690 14),Z1758,Z2636,Z3715⟩,⟨(R u92 Z1020 92),(R u101 Z1941 101),Z2862,Z3883⟩,⟨Z1229,Z2117,(R u57 Z3112 57),Z4144⟩⟩,⟨⟨(R u1 Z414 1),(R u63 Z1560 63),Z2413,Z3519⟩,⟨(R u14 Z791 14),Z1798,Z2686,Z3762⟩,⟨(R u21 Z1080 21),(R u101 Z1997 101),Z2908,(R (R Z3925 u12 12) u76 76)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2170,Z3187,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1317 92),(R (R Z2194 u44 44) u59 59),Z3207⟩,⟨(R u65 Z440 65),Z1570,(R Z2429 u127 127),Z3563⟩,⟨Z812,Z1811,(R u124 Z2691 124),Z3775⟩,⟨(R u85 Z1104 85),Z2011,(R u57 Z2924 57),(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1372 92),(R u101 Z2317 101),Z3306⟩,⟨(R (R Z506 u76 76) u78 78),(R (R Z1629 u28 28) u64 64),(R Z2486 u108 108),Z3618⟩,⟨(R Z932 u81 81),Z1851,Z2790,Z3825⟩,⟨(R u85 Z1159 85),Z2049,(R u121 Z2940 121),Z4055⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1488 85),(R u14 Z2345 14),Z3333⟩,⟨(R Z559 u76 76),Z1732,Z2590,Z3665⟩,⟨(R Z983 u81 81),(R u37 Z1910 37),(R u63 Z2815 63),Z3868⟩,⟨Z1200,(R u57 Z2076 57),(R u124 (R u121 Z3027 121) 124),Z4114⟩⟩,⟨⟨Z335,Z1530,(R u63 Z2385 63),Z3495⟩,⟨Z751,Z1770,Z2644,Z3722⟩,⟨Z1038,(R u37 Z1969 37),(R (R Z2884 u52 52) u64 64),Z3902⟩,⟨(R u57 Z1245 57),(R (R Z2140 u44 44) u58 58),(R u121 Z3138 121),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1339,(R Z2217 u108 108),(R u63 Z3227 63)⟩,⟨(R u65 Z450 65),Z1587,Z2444,Z3569⟩,⟨Z883,Z1818,Z2753,Z3783⟩,⟨(R u85 Z1109 85),Z2022,(R u57 Z2928 57),Z3963⟩⟩,⟨⟨(R u1 Z91 1),(R u124 (R u92 Z1427 92) 124),Z2329,(R Z3314 u127 127)⟩,⟨Z528,(R u92 Z1637 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3635⟩,⟨Z944,(R Z1868 u108 108),Z2794,Z3829⟩,⟨(R u85 Z1170 85),Z2053,(R u121 Z2944 121),Z4067⟩⟩,⟨⟨Z157,(R u14 Z1503 14),(R u14 Z2349 14),Z3341⟩,⟨(R (R Z666 u69 69) u78 78),Z1750,Z2594,Z3680⟩,⟨Z992,(R u101 Z1932 101),Z2838,Z3876⟩,⟨Z1215,(R u121 Z2093 121),(R u121 Z3040 121),Z4124⟩⟩,⟨⟨Z401,(R Z1547 u78 78),(R u63 Z2390 63),Z3508⟩,⟨Z774,Z1775,Z2676,Z3737⟩,⟨(R u85 Z1060 85),(R u37 Z1974 37),Z2888,Z3908⟩,⟨(R u121 Z1274 121),Z2161,Z3178,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1362 u28 28),(R Z2221 u108 108),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u14 Z466 14),(R Z1602 u127 127),(R Z2459 u64 64),Z3575⟩,⟨Z898,Z1831,Z2767,Z3789⟩,⟨(R u21 Z1130 21),Z2028,(R u121 Z2932 121),Z4022⟩⟩,⟨⟨(R u1 Z103 1),(R u124 (R u92 Z1438 92) 124),Z2335,Z3320⟩,⟨(R Z534 u12 12),Z1656,(R (R Z2562 u52 52) u58 58),Z3652⟩,⟨Z956,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2802 u117 117),Z3833⟩,⟨Z1188,Z2057,(R u124 (R u121 Z2975 121) 124),Z4071⟩⟩,⟨⟨Z177,(R u14 Z1512 14),Z2366,Z3427⟩,⟨(R u14 Z683 14),Z1754,(R (R Z2618 u52 52) u59 59),Z3710⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1937 101),(R (R Z2856 u117 117) u127 127),Z3880⟩,⟨Z1224,(R u121 Z2106 121),Z3105,Z4137⟩⟩,⟨⟨Z405,(R u63 Z1557 63),(R u63 Z2401 63),Z3514⟩,⟨(R u14 Z780 14),(R Z1788 u33 33),(R u124 Z2682 124),Z3759⟩,⟨Z1076,(R u101 Z1987 101),Z2899,(R (R Z3922 u12 12) u76 76)⟩,⟨Z1293,(R Z2167 u108 108),(R Z3183 u58 58),Z1293⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1366 u28 28) u59 59),(R u101 Z2304 101),(R u124 Z3302 124)⟩,⟨(R u14 Z478 14),Z1608,Z2465,Z3614⟩,⟨(R Z906 u17 17),(R (R Z1842 u44 44) u52 52),Z2771,Z3816⟩,⟨(R u21 Z1142 21),Z2043,(R u121 Z2936 121),Z4035⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1475 85),Z2341,Z3325⟩,⟨Z555,Z1726,Z2579,Z3658⟩,⟨Z979,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u63 Z2811 63),Z3841⟩,⟨Z1194,Z2064,(R u121 Z2979 121),Z4103⟩⟩,⟨⟨(R Z191 u76 76),(R u14 Z1516 14),(R Z2378 u78 78),Z3463⟩,⟨(R u14 Z697 14),(R Z1760 u97 97),Z2639,Z3716⟩,⟨(R u92 Z1023 92),Z1958,Z2863,Z3884⟩,⟨Z1230,Z2126,(R u63 (R u57 Z3117 57) 63),Z4150⟩⟩,⟨⟨(R u1 Z415 1),(R u63 Z1562 63),Z2415,Z3521⟩,⟨(R u14 Z792 14),Z1799,(R u124 Z2687 124),Z3763⟩,⟨(R u21 Z1081 21),(R u101 Z1998 101),Z2909,(R (R Z3928 u12 12) u76 76)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2183,Z3198,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 Z1325 92),(R (R Z2195 u44 44) u59 59),Z3208⟩,⟨(R u65 Z441 65),(R u63 Z1571 63),(R Z2432 u127 127),Z3564⟩,⟨Z813,(R Z1813 u97 97),Z2692,Z3776⟩,⟨(R u85 Z1106 85),Z2016,(R u57 Z2925 57),(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1375 92),(R u101 Z2320 101),(R u124 Z3307 124)⟩,⟨(R (R Z508 u76 76) u78 78),(R Z1630 u64 64),(R Z2487 u108 108),Z3619⟩,⟨Z936,(R Z1865 u108 108),Z2791,Z3826⟩,⟨(R u85 Z1166 85),Z2050,(R u121 Z2941 121),Z4057⟩⟩,⟨⟨Z141,Z1496,Z2346,Z3335⟩,⟨Z618,(R Z1734 u33 33),Z2591,Z3666⟩,⟨(R Z985 u81 81),(R u37 Z1911 37),(R u63 Z2823 63),Z3873⟩,⟨Z1201,(R u57 Z2080 57),(R u124 (R u121 Z3028 121) 124),Z4117⟩⟩,⟨⟨Z336,Z1533,Z2387,Z3500⟩,⟨Z759,Z1771,Z2645,Z3724⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),(R (R Z2885 u52 52) u64 64),Z3903⟩,⟨(R u57 Z1248 57),(R (R Z2141 u44 44) u58 58),(R u121 Z3150 121),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1341,(R Z2218 u108 108),(R u63 Z3231 63)⟩,⟨Z455,Z1591,Z2450,Z3570⟩,⟨Z894,Z1819,Z2764,Z3784⟩,⟨(R u85 Z1111 85),Z2023,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3969⟩⟩,⟨⟨(R u1 Z92 1),(R u124 (R u92 Z1429 92) 124),Z2330,Z3317⟩,⟨Z531,(R u92 Z1643 92),(R u121 Z2516 121),Z3639⟩,⟨Z945,(R Z1869 u108 108),Z2795,Z3830⟩,⟨(R u85 Z1171 85),Z2054,(R u121 Z2945 121),Z4068⟩⟩,⟨⟨Z160,(R u14 Z1506 14),Z2356,Z3351⟩,⟨(R u14 Z677 14),Z1751,Z2607,Z3703⟩,⟨Z995,(R u101 Z1933 101),Z2839,Z3877⟩,⟨Z1217,(R u121 Z2096 121),(R u121 Z3041 121),Z4126⟩⟩,⟨⟨Z402,(R Z1550 u78 78),(R u63 Z2392 63),Z3509⟩,⟨Z775,Z1782,(R u124 Z2678 124),Z3739⟩,⟨(R u85 Z1062 85),Z1983,Z2893,Z3911⟩,⟨(R u121 Z1277 121),(R Z2164 u108 108),(R (R Z3179 u58 58) u64 64),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1363 u28 28) u59 59),(R u37 Z2278 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z469,(R Z1603 u127 127),(R (R Z2460 u44 44) u64 64),Z3577⟩,⟨Z899,(R (R Z1839 u44 44) u52 52),Z2768,Z3791⟩,⟨(R u21 Z1131 21),Z2029,(R u121 Z2933 121),Z4023⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R Z1441 u76 76) 92),(R u14 Z2336 14),Z3321⟩,⟨Z550,Z1712,(R (R Z2563 u52 52) u58 58),Z3653⟩,⟨(R Z959 u17 17),(R u101 Z1889 101),(R Z2803 u117 117),Z3835⟩,⟨Z1189,Z2058,(R u124 (R u121 Z2976 121) 124),Z4072⟩⟩,⟨⟨Z180,Z1513,Z2367,Z3430⟩,⟨(R u14 Z684 14),Z1755,(R (R Z2619 u52 52) u59 59),Z3712⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1938 101),(R (R Z2858 u117 117) u127 127),Z3881⟩,⟨Z1226,(R u121 Z2109 121),(R u63 (R u57 Z3106 57) 63),Z4139⟩⟩,⟨⟨(R u1 Z408 1),Z1558,Z2409,Z3515⟩,⟨(R u14 Z781 14),Z1796,(R u124 Z2684 124),Z3760⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),Z2906,(R (R Z3923 u12 12) u76 76)⟩,⟨Z1296,Z2168,(R (R Z3184 u58 58) u64 64),Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1367 u59 59),(R u101 Z2310 101),(R u124 Z3303 124)⟩,⟨Z479,Z1609,Z2477,Z3615⟩,⟨Z927,(R (R Z1843 u44 44) u52 52),(R Z2776 u53 53),Z3817⟩,⟨(R u21 Z1144 21),Z2045,(R u121 Z2937 121),Z4050⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1478 85),(R u14 Z2342 14),Z3327⟩,⟨Z556,Z1727,Z2586,Z3660⟩,⟨Z980,Z1905,Z2812,Z3854⟩,⟨Z1195,(R u57 Z2067 57),(R u121 Z2980 121),Z4106⟩⟩,⟨⟨Z289,(R u14 Z1517 14),(R Z2379 u78 78),Z3465⟩,⟨Z724,(R Z1761 u97 97),Z2641,Z3718⟩,⟨(R u92 Z1026 92),(R u37 Z1959 37),(R (R Z2880 u52 52) u64 64),Z3885⟩,⟨Z1235,Z2135,(R u63 (R u57 Z3118 57) 63),Z4152⟩⟩,⟨⟨Z429,(R u63 Z1563 63),Z2417,Z3524⟩,⟨(R u14 Z793 14),Z1800,(R u124 Z2688 124),Z3764⟩,⟨(R u21 Z1083 21),(R u101 Z1999 101),Z2910,(R (R Z3929 u12 12) u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2188,Z3204,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
