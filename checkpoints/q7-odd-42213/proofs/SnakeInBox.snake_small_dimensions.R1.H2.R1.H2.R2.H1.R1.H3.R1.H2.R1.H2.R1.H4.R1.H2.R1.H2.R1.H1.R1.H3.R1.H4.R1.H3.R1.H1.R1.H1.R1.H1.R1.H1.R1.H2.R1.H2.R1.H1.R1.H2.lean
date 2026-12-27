import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650191573046) (lf 57349) (lf 57349)) (lf 16040583343) (lf 1513271052884099148) (lf 62129856946225)) (node (lf 13758734477) (lf 135802102669479) (lf 14564384969) (lf 16980599003)) (node (lf 14698373275) (lf 499761) (lf 17248805073) (lf 3326211)) (node (lf 26940786663461) (lf 468418346611163144) (lf 62129454227497) (lf 3244383))) (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 16174686377) (lf 6107603027) (lf 1085498367919390896)) (node (lf 1812127763) (lf 4228358203) (lf 16846135515) (lf 141304224653501)) (node (lf 29139809902597) (lf 125907840344261) (lf 1876069) (lf 3326245)) (node (lf 828759099802173604) (lf 745549) (lf 68726792429645) (lf 3309933))) (node (node (node (lf 4765048839) (lf 139654083887216) (lf 4765048839) (lf 4765048839)) (lf 837769598330101906) (lf 46734747664404) (lf 2056403)) (node (lf 5704687637) (lf 4094124085) (lf 14832853205) (lf 141304358985951)) (node (lf 125906229502117) (lf 56630687899719) (lf 129757741613220) (lf 3326259)) (node (lf 7315267629) (lf 14832771277) (lf 139104127393965) (lf 1867876))) (node (node (lf 4899020805) (lf 846777897163571348) (lf 51682885550102) (lf 2039929)) (node (lf 47832446984211) (lf 1564735) (lf 1826911) (lf 141304358969585)) (node (lf 10847144912192706764806) (lf 127008023109831) (lf 1071983720075411622) (lf 3244363)) (node (lf 4228259887) (lf 6375989263) (lf 140203907735783) (lf 100067638165556)))) (node (node (node (node (lf 1106053) (lf 126457259802696) (lf 1106053) (lf 1106053)) (lf 62125695688745) (lf 16174948559) (lf 508967238281003056)) (node (lf 113261375774854) (lf 9076626847213796245654) (lf 16711885013) (lf 16846119099)) (node (lf 14832279693) (lf 55530505183301) (lf 17248755921) (lf 3227913)) (node (lf 216195324652584968) (lf 110514274869385) (lf 66528037642313) (lf 3342687))) (node (node (node (lf 13221568645) (lf 138552827412566) (lf 13221568645) (lf 13221568645)) (lf 3959857203) (lf 12470404365078758055954) (lf 1007715)) (node (lf 14161191059) (lf 4228341811) (lf 14967070875) (lf 1153060609606779068)) (node (lf 55528894341157) (lf 125907571875973) (lf 59930430971973) (lf 3309863)) (node (lf 828759099802157192) (lf 1794253) (lf 13429734148748914294828) (lf 3285391))) (node (node (lf 13355786375) (lf 33538661720085) (lf 121510599237829) (lf 1728691)) (node (lf 117110136283283) (lf 8389107765) (lf 14832853205) (lf 140204578824415)) (node (lf 1026915284316102788) (lf 47834057990151) (lf 61029808365639) (lf 3178821)) (node (lf 3984766962290204639244) (lf 13758931085) (lf 1957999) (lf 2064508))) (node (node (lf 11342520455) (lf 1499191) (lf 119311441649815) (lf 140754200477880)) (node (lf 118209782145159) (lf 8523341879) (lf 1576329145188302926) (lf 17249050873)) (node (lf 127005338443943) (lf 1035941177416278150) (lf 62129454243941) (lf 3178833)) (node (lf 7449468967) (lf 14966989007) (lf 140203907735727) (lf 131953475846196)))) (node (node (node (node (lf 1089541) (lf 139651399532616) (lf 1089541) (lf 1089541)) (lf 7583703085) (lf 16174948557) (lf 141303419363565)) (node (lf 114358739894408) (lf 136901614297269) (lf 1794139) (lf 68727731888189)) (node (lf 120956615032972) (lf 55530236715013) (lf 140752388325584) (lf 3162395)) (node (lf 468400752277356552) (lf 119310502109321) (lf 108807456308923179341512744) (lf 3342691))) (node (node (node (lf 13221666949) (lf 136354743648356) (lf 13221666949) (lf 13221666949)) (lf 3959840787) (lf 14698602707) (lf 811059)) (node (lf 14161240211) (lf 12685107355) (lf 1810525) (lf 69827243663455)) (node (lf 10773348923201055662084) (lf 125908377182341) (lf 486445941139456036) (lf 3244331)) (node (lf 163831125229612) (lf 5436448837) (lf 132507057823949) (lf 3219847))) (node (node (lf 11208417415) (lf 32988905898004) (lf 990909030104334484) (lf 16712130775)) (node (lf 117110136283269) (lf 12685107381) (lf 1810645) (lf 9445881521099734106302)) (node (lf 56628003282983) (lf 12027736546106405347334) (lf 495453140528414790) (lf 3342661)) (node (lf 12684992677) (lf 1695823) (lf 69826572574799) (lf 109962437656616))) (node (node (lf 13490004101) (lf 34088551858198) (lf 8191327264458147414166) (lf 2056315)) (node (lf 1543675913) (lf 11732696719070832541742) (lf 17114587351) (lf 3162371)) (node (lf 100617059360903) (lf 44535120453701) (lf 66528037642343) (lf 3277139)) (node (lf 11879702695) (lf 13893165199) (lf 131407143362735) (lf 109963377180726)))) (node (node (node (node (lf 2483134469) (lf 131955623329876) (lf 2483134469) (lf 2483134469)) (lf 16174686383) (lf 16174948553) (lf 132507191877809)) (node (lf 114361021595784) (lf 136351858475188) (lf 6376087635) (lf 68727664771132)) (node (lf 120958896734348) (lf 11953868503918762827780) (lf 6913040483) (lf 3326235)) (node (lf 101716168335497) (lf 972888033719779464) (lf 62129722662957) (lf 3342697))) (node (node (node (lf 2617319431) (lf 136354877866086) (lf 2617319431) (lf 2617319431)) (lf 12148170899) (lf 1744981) (lf 2023651)) (node (lf 5704425491) (lf 12550824091) (lf 1567320846287716436) (lf 69827176546366)) (node (lf 99517145063557) (lf 1026937276964839556) (lf 129757741859012) (lf 3162419)) (node (lf 12483674284) (lf 7315497029) (lf 132507057627309) (lf 1490998))) (node (node (lf 2751537159) (lf 103916265447573) (lf 52232641372183) (lf 17114783927)) (node (lf 5838659603) (lf 139100905971885) (lf 139103053717709) (lf 9408965512754617893054)) (node (lf 56628540203047) (lf 113812943986823) (lf 131407143526599) (lf 3293511)) (node (lf 15906218125) (lf 6375989319) (lf 69826438291503) (lf 126455112319016))) (node (node (lf 1155205) (lf 101717107957911) (lf 9076798001593970114710) (lf 8523833435)) (node (lf 155037179535378) (lf 139650796044462) (lf 1144036915530088654) (lf 3252619)) (node (lf 819750800968704134) (lf 44535120437257) (lf 66527500754985) (lf 3277149)) (node (lf 12819226791) (lf 1712209) (lf 1144046262788145326) (lf 126456051843126))))) (node (node (node (node (node (lf 155653) (lf 116561655005256) (lf 155653) (lf 155653)) (lf 16040452239) (lf 1513271052884099144) (lf 62129856716849)) (node (lf 11745222791) (lf 7010591510958326464662) (lf 16711885015) (lf 16980598971)) (node (lf 119859250946194) (lf 4161241136) (lf 14832836817) (lf 3350935)) (node (lf 22542605918217) (lf 468418346611146760) (lf 66527500738633) (lf 3277151))) (node (node (node (lf 9463472261) (lf 126458199326806) (lf 9463472261) (lf 9463472261)) (lf 1080961229026328744) (lf 5704933395) (lf 9445818464107209818288)) (node (lf 3422740499) (lf 4094124083) (lf 14832853147) (lf 139104127525053)) (node (lf 55528894308389) (lf 112713432342661) (lf 57731139264581) (lf 3162407)) (node (lf 792726454291169416) (lf 745551) (lf 68726792429613) (lf 3342701))) (node (node (node (lf 9597689991) (lf 138555109113976) (lf 9597689991) (lf 9597689991)) (lf 1482805) (lf 414377900465750036) (lf 2056371)) (node (lf 46732801122309) (lf 8389107771) (lf 16980353243) (lf 141304358953199)) (node (lf 125905692565637) (lf 47833655336967) (lf 1892455) (lf 3277117)) (node (lf 4094009381) (lf 15906513101) (lf 1080994217999302828) (lf 1884262))) (node (node (lf 40134925950981) (lf 828761849185206420) (lf 122610110882003) (lf 136905775325369)) (node (lf 47832446984199) (lf 4228341815) (lf 69825364451415) (lf 17249067257)) (node (lf 10847144912193109417990) (lf 127007486173319) (lf 1108012517094375590) (lf 3260747)) (node (lf 7449485359) (lf 7449731087) (lf 132507192058063) (lf 109963242962996)))) (node (node (node (node (lf 1204357) (lf 131954818023496) (lf 1204357) (lf 1204357)) (lf 7583703087) (lf 1712335) (lf 4169459615997977296944)) (node (lf 11879424137) (lf 9076653869361651826838) (lf 136903762026697) (lf 1144052860663316666)) (node (lf 14832607381) (lf 42336097181701) (lf 1153043565163249872) (lf 3326217)) (node (lf 468400752277372964) (lf 119311039013063) (lf 66528037642281) (lf 3195235))) (node (node (node (lf 11074117765) (lf 139652339056726) (lf 11074117765) (lf 11074117765)) (lf 3557187603) (lf 14430150867) (lf 1007699)) (node (lf 10403111059) (lf 4228341787) (lf 14698569883) (lf 1139548160517701820)) (node (lf 55528357404677) (lf 125908377247941) (lf 57731139018789) (lf 3326247)) (node (lf 385069) (lf 1794255) (lf 13429788193594314162220) (lf 3342703))) (node (node (lf 10134610055) (lf 32988906012708) (lf 990910679573217476) (lf 1126035161941164210)) (node (lf 12147925125) (lf 8389107757) (lf 16980353243) (lf 140204578824383)) (node (lf 1026919682631049348) (lf 56630151012359) (lf 61029808365607) (lf 3227973)) (node (lf 11879686309) (lf 15906611405) (lf 69826572574823) (lf 2080894))) (node (node (lf 13490004103) (lf 30239992635415) (lf 118211661586583) (lf 1153058410315055288)) (node (lf 100065692762246) (lf 8523341871) (lf 14967070935) (lf 17249050865)) (node (lf 100616656707719) (lf 1035945575462789254) (lf 66527500755045) (lf 3211601)) (node (lf 4228243471) (lf 16040730831) (lf 132507191861423) (lf 136351522422836)))) (node (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (lf 7583703081) (lf 1712333) (lf 132507192107217)) (node (lf 936845489046913160) (lf 136901614297257) (lf 6376104027) (lf 68726792364093)) (node (lf 120958896783508) (lf 55531042086981) (lf 140752388292816) (lf 3195163)) (node (lf 97318121824421) (lf 972891882211819716) (lf 1941613) (lf 3178857))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (lf 11289668611578937106450) (lf 14430134419) (lf 679987)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 68725718605909) (lf 69827243532351)) (node (lf 10773348927599370608644) (lf 954875284611965060) (lf 468429893160960036) (lf 3260715)) (node (lf 1433773) (lf 6241787981) (lf 132507057823917) (lf 3342715))) (node (node (lf 13355901063) (lf 101716973740197) (lf 990910679573102740) (lf 16712130743)) (node (lf 954862087049461892) (lf 139100906021045) (lf 16980353229) (lf 9445881521099733975230)) (node (lf 30239321546759) (lf 12027736550504854511622) (lf 495453140528414758) (lf 3211591)) (node (lf 11611185293) (lf 5436465223) (lf 69826572574767) (lf 116559507521576))) (node (node (lf 110512261111941) (lf 30239925518358) (lf 9076798002144061571222) (lf 8523849851)) (node (lf 188425) (lf 140200551866551) (lf 17114587343) (lf 3187075)) (node (lf 127005875364007) (lf 57729259987013) (lf 62129454243913) (lf 3178845)) (node (lf 12819243183) (lf 16040845519) (lf 140203773255855) (lf 116560447045686)))) (node (node (node (node (lf 4630618117) (lf 136353669906516) (lf 4630618117) (lf 4630618117)) (lf 11879686313) (lf 1974481) (lf 141303419347121)) (node (lf 1204243) (lf 136351858475176) (lf 8255168603) (lf 68726725247036)) (node (lf 1351717) (lf 11953940561512800755716) (lf 194620404039779) (lf 3178789)) (node (lf 101716705222821) (lf 972891882211819656) (lf 68727060930637) (lf 3178861))) (node (node (node (lf 4764803079) (lf 138553901154406) (lf 4764803079) (lf 4764803079)) (lf 12550856883) (lf 51132995510293) (lf 2023635)) (node (lf 46732801122323) (lf 16845856923) (lf 1567320846287716428) (lf 69827176415294)) (node (lf 125906229469349) (lf 1630279) (lf 129757741858980) (lf 3227955)) (node (lf 1417261) (lf 7315628109) (lf 139104127590605) (lf 1638472))) (node (node (lf 4899020807) (lf 101716973625493) (lf 51682885648454) (lf 16577781975)) (node (lf 3691175943) (lf 16980091061) (lf 14832804045) (lf 141304359002361)) (node (lf 56628540137479) (lf 127008023060679) (lf 131407143297191) (lf 3342663)) (node (lf 8707709976289488437388) (lf 7449731143) (lf 13503521126143398363182) (lf 131952670539816))) (node (node (lf 1417357) (lf 105015777091751) (lf 14564384981) (lf 8523833403)) (node (lf 155037179789339) (lf 4228358193) (lf 14967087321) (lf 3260675)) (node (lf 1035923583082487942) (lf 468418346611163204) (lf 57731273269289) (lf 3293533)) (node (lf 11745419407) (lf 62127843434569) (lf 1144045712428351662) (lf 131953610063926))))) (node (node (node (node (node (lf 155655) (lf 117661166649416) (lf 155655) (lf 155655)) (lf 1450033) (lf 14027448521) (lf 62129722499121)) (node (lf 13892706439) (lf 9076653869361651925158) (lf 136903762043081) (lf 17114816731)) (node (lf 10403094669) (lf 1613893) (lf 17248788697) (lf 3178761)) (node (lf 57727112241189) (lf 114912455614661) (lf 66527500738601) (lf 3293535))) (node (node (node (lf 10000343173) (lf 131955757547606) (lf 10000343173) (lf 10000343173)) (lf 1466419) (lf 6107619411) (lf 1153054011731607728)) (node (lf 3025491222364862709779) (lf 4094124059) (lf 14967070931) (lf 1153060609606910172)) (node (lf 55528088969221) (lf 125908377215173) (lf 59930162520133) (lf 3211559)) (node (lf 828755251310133384) (lf 181425459019852) (lf 13429788193594314358860) (lf 3211631))) (node (node (node (lf 10134560903) (lf 139654620758136) (lf 10134560903) (lf 10134560903)) (lf 33538661834789) (lf 50583239688212) (lf 1859795)) (node (lf 12147925139) (lf 68723570860085) (lf 1810651) (lf 141304358887647)) (node (lf 125906229436549) (lf 56629748359175) (lf 61029942616135) (lf 3277119)) (node (lf 7315234853) (lf 14832738501) (lf 1135039063399170220) (lf 1966192))) (node (node (lf 4899282953) (lf 846776247694688404) (lf 119311441748119) (lf 141303956054201)) (node (lf 10256777044238822162438) (lf 8523341883) (lf 69825364418639) (lf 17249067249)) (node (lf 100617059377319) (lf 127008023044231) (lf 1108016365720617126) (lf 3293515)) (node (lf 4228243495) (lf 4058707078566841466894) (lf 132507192058031) (lf 125356405981236)))) (node (node (node (node (lf 1204359) (lf 136352864600136) (lf 1204359) (lf 1204359)) (lf 3288703017) (lf 14027432137) (lf 508967238012370992)) (node (lf 14027202701) (lf 9076653868811560468630) (lf 16711885001) (lf 2072701)) (node (lf 14832607373) (lf 55531042054213) (lf 122060556402896) (lf 3277079)) (node (lf 468396903785332744) (lf 119310502125705) (lf 62129453998121) (lf 3228003))) (node (node (node (lf 13221601413) (lf 126459138850916) (lf 13221601413) (lf 13221601413)) (lf 3959873587) (lf 14698586323) (lf 1007667)) (node (lf 14161207443) (lf 4501284810151336230938) (lf 16846119067) (lf 1153060608667254972)) (node (lf 55528894275589) (lf 117111747289221) (lf 59930162274341) (lf 3162411)) (node (lf 483373) (lf 14631420108) (lf 13429788191944442740780) (lf 3252619))) (node (node (lf 11208351879) (lf 32988906012692) (lf 990910679573217428) (lf 17114800375)) (node (lf 14295408773) (lf 68723570810925) (lf 14832804045) (lf 140203773386943)) (node (lf 1368103) (lf 56630687883271) (lf 56631493189671) (lf 3260741)) (node (lf 12685025453) (lf 15906480269) (lf 62129856897103) (lf 98967321215016))) (node (node (lf 110512261111943) (lf 34638307581975) (lf 135804653068439) (lf 136905708208312)) (node (lf 117657878806662) (lf 69823216705591) (lf 17114587355) (lf 17249018097)) (node (lf 127005875314855) (lf 1035945575865442438) (lf 57731273498697) (lf 3293521)) (node (lf 7449600047) (lf 14966972615) (lf 140203773452495) (lf 138550545711156)))) (node (node (node (node (lf 2483101701) (lf 125358553464916) (lf 2483101701) (lf 2483101701)) (lf 11879702697) (lf 16174948553) (lf 141303419363537)) (node (lf 114361021612172) (lf 136901614280873) (lf 6241869907) (lf 68727664902236)) (node (lf 120958896783500) (lf 46734412128261) (lf 140752254075088) (lf 3277083)) (node (lf 101716168335525) (lf 7969930299079227113608) (lf 68727060930661) (lf 3211625))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 12282405043) (lf 14698569875) (lf 67076786634802)) (node (lf 1220629) (lf 12819325083) (lf 68725718556749) (lf 69826438225983)) (node (lf 99517413531813) (lf 1026932878649892996) (lf 486445941139210276) (lf 3309867)) (node (lf 1532077) (lf 7315529805) (lf 139104396091597) (lf 1376296))) (node (node (lf 13356032135) (lf 99517816152213) (lf 1761367) (lf 17114783975)) (node (lf 1237015) (lf 16980091067) (lf 1810637) (lf 9445881521099197104318)) (node (lf 56628540153895) (lf 118211393167559) (lf 468430992672604198) (lf 3227975)) (node (lf 15906218149) (lf 6376005711) (lf 62129856700463) (lf 117659019165736))) (node (node (lf 13490266249) (lf 34088551759894) (lf 9076770979996205891734) (lf 8389615707)) (node (lf 172041) (lf 140200551833775) (lf 140202699612375) (lf 3195139)) (node (lf 127005338427527) (lf 40136939708425) (lf 62129454243881) (lf 3195229)) (node (lf 11879702671) (lf 16040714383) (lf 1144046262788341966) (lf 117659958689846)))) (node (node (node (node (lf 2483200005) (lf 138552693194836) (lf 2483200005) (lf 2483200005)) (lf 132503030833321) (lf 1728595) (lf 1153054011731837136)) (node (lf 1543675923) (lf 136351858458792) (lf 6376087579) (lf 139105067180253)) (node (lf 29140078370853) (lf 11953940565911115702276) (lf 15504023779) (lf 3227941)) (node (lf 101716168319113) (lf 972891882211803272) (lf 68727060930605) (lf 3195245))) (node (node (node (lf 2617434119) (lf 139653412798566) (lf 2617434119) (lf 2617434119)) (lf 12282388627) (lf 50583239802948) (lf 2023603)) (node (lf 3556941829) (lf 9224227824150620029082) (lf 12839492372788973043788) (lf 69826371108926)) (node (lf 125905424130181) (lf 47834058006599) (lf 125909249589412) (lf 3277107)) (node (lf 3288703013) (lf 3984911095072614285324) (lf 139104127590573) (lf 1736788))) (node (node (lf 40134925950983) (lf 103915996881045) (lf 51682885648406) (lf 16577781943)) (node (lf 5838659591) (lf 16980091053) (lf 16980353237) (lf 141304359002353)) (node (lf 10846928735012546469894) (lf 118210990497927) (lf 1108016365720846534) (lf 3162443)) (node (lf 1433647) (lf 5302181903) (lf 13503584177088541343790) (lf 138549740404776))) (node (node (lf 1679501) (lf 105015777091735) (lf 119311441764553) (lf 13946306041455445753914)) (node (lf 12550627475) (lf 516157) (lf 14967054545) (lf 3293443)) (node (lf 1035927981531652230) (lf 3837283095438648967176) (lf 66528037642341) (lf 3342685)) (node (lf 16040452263) (lf 62127843418185) (lf 1974385) (lf 136351656640566))))) (node (node (node (node (node (lf 141838207991812) (lf 125357748158536) (lf 141838207991812) (lf 141838207991812)) (lf 3288719401) (lf 132505178595529) (lf 508967238281003088)) (node (lf 13892968591) (lf 9076653869361651925142) (lf 14564368585) (lf 17114816699)) (node (lf 12684796045) (lf 46734412161093) (lf 17248788689) (lf 3211529)) (node (lf 26940786647049) (lf 119310502125765) (lf 57731139051561) (lf 3318163))) (node (node (node (lf 11074084997) (lf 136353804124246) (lf 11074084997) (lf 11074084997)) (lf 3691421747) (lf 5839151123) (lf 1153054011597390000)) (node (lf 10134659219) (lf 8254890043) (lf 16846151899) (lf 1153060609606910140)) (node (lf 29140078338053) (lf 117111478853765) (lf 55531981545509) (lf 3227943)) (node (lf 828759099802173576) (lf 1695949) (lf 13429788193594314358828) (lf 3244399))) (node (node (node (lf 11208302727) (lf 139654889193596) (lf 11208302727) (lf 11208302727)) (lf 29140480991253) (lf 117112149942421) (lf 1859763)) (node (lf 14295408787) (lf 4094074925) (lf 139103053766869) (lf 141304358887615)) (node (lf 810742502202318980) (lf 56630687948871) (lf 57731273252903) (lf 3350935)) (node (lf 7315365933) (lf 15906480325) (lf 1135037413527748780) (lf 2031736))) (node (node (lf 9740205152082650513412) (lf 846777897163456660) (lf 122610110881991) (lf 140754200477912)) (node (lf 118209782145171) (lf 4228309039) (lf 1576312102422495310) (lf 141304224751857)) (node (lf 96218610196615) (lf 963883583378350214) (lf 9076870067985174806694) (lf 3342667)) (node (lf 3154436111) (lf 14027448519) (lf 140203907735759) (lf 126455917625396)))) (node (node (node (node (lf 9798992004) (lf 138551887888456) (lf 9798992004) (lf 9798992004)) (lf 62125695672361) (lf 132505178579145) (lf 508966138500743216)) (node (lf 96766553849992) (lf 101717107974313) (lf 1117012018962530504) (lf 68727732019293)) (node (lf 103364428988556) (lf 46734143692805) (lf 140752388325592) (lf 3293463)) (node (lf 468400752277372936) (lf 119311039013061) (lf 66527500509225) (lf 3309923))) (node (node (node (lf 11074183301) (lf 131956697071716) (lf 11074183301) (lf 11074183301)) (lf 3691405331) (lf 14295916691) (lf 811091)) (node (lf 12013756563) (lf 12819341499) (lf 9224371956933029675162) (lf 2089087)) (node (lf 10773132750418941878276) (lf 125907840311429) (lf 486445941139456068) (lf 3195179)) (node (lf 483375) (lf 1679437) (lf 139104396091621) (lf 3187075))) (node (node (lf 13355835527) (lf 29140413874196) (lf 972894631594852500) (lf 16712130791)) (node (lf 14295670933) (lf 11658900734477227950124) (lf 16980353237) (lf 9445881521099734106334)) (node (lf 30239724216359) (lf 12027664488512367419398) (lf 61029808136231) (lf 3293509)) (node (lf 15906250925) (lf 8707854109071898083468) (lf 62129856897071) (lf 100066832859176))) (node (node (lf 11342520453) (lf 34088551858214) (lf 9076798002144061571270) (lf 140754200232120)) (node (lf 188437) (lf 69823216672815) (lf 14967038159) (lf 1157564759124410608)) (node (lf 127004935774343) (lf 1646665) (lf 57731273498665) (lf 3342673)) (node (lf 4058562945784431820814) (lf 16040714439) (lf 140203773452463) (lf 139650057355316)))) (node (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (lf 132503030849705) (lf 1712329) (lf 141303419363505)) (node (lf 114361021612168) (lf 101717040857256) (lf 8255152219) (lf 68727664902204)) (node (lf 990895282450497676) (lf 55531042021381) (lf 1859683) (lf 3293467)) (node (lf 101716705222823) (lf 936859236700815496) (lf 62129722662989) (lf 3228009))) (node (node (node (lf 1543577607) (lf 131956831289446) (lf 1543577607) (lf 1543577607)) (lf 12550840499) (lf 981902380739747986) (lf 2056439)) (node (lf 3556941843) (lf 16845889723) (lf 1567303803656110156) (lf 69827176546398)) (node (lf 125905692598437) (lf 1026937276696404100) (lf 130307497435301) (lf 3326251)) (node (lf 1532079) (lf 6241755205) (lf 139104396091565) (lf 1474612))) (node (node (lf 1122313) (lf 103916265447589) (lf 52232641470535) (lf 17114783959)) (node (lf 3691175955) (lf 12685058221) (lf 2072797) (lf 9445881518900173848766)) (node (lf 56627600613383) (lf 127007486189767) (lf 495453140528185382) (lf 3260743)) (node (lf 15906349229) (lf 7449747535) (lf 69826438291535) (lf 125355600674856))) (node (node (lf 900812293645844612) (lf 101717107957927) (lf 9076798002144061472918) (lf 8389615675)) (node (lf 1476558856) (lf 105015844192430) (lf 140202699579599) (lf 3227907)) (node (lf 127005875298439) (lf 44535120453641) (lf 66527500755017) (lf 3244381)) (node (lf 16040468655) (lf 8781650092566125265038) (lf 1080995317645164718) (lf 125356540198966)))) (node (node (node (node (lf 4630683653) (lf 139652204838996) (lf 4630683653) (lf 4630683653)) (lf 16174686381) (lf 5839167571) (lf 1153054011731837104)) (node (lf 3422724115) (lf 1531963) (lf 14832853203) (lf 139105067180221)) (node (lf 55528357437477) (lf 117111747322053) (lf 15436906723) (lf 3309861)) (node (lf 6789194545579406164104) (lf 647245) (lf 62129722466349) (lf 3244397))) (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 12550824083) (lf 50583239802900) (lf 2056419)) (node (lf 5704425477) (lf 1548349) (lf 1567320846287667276) (lf 141304358985967)) (node (lf 99517413499013) (lf 56630151028807) (lf 1062975421309026468) (lf 3309875)) (node (lf 4094042157) (lf 14027432133) (lf 130307497500845) (lf 1753174))) (node (node (lf 2751537157) (lf 846777897163571364) (lf 47834259308566) (lf 16577650871)) (node (lf 5838921751) (lf 1135011022429913260) (lf 16980353229) (lf 17249067261)) (node (lf 10847144907794660253702) (lf 127007083520135) (lf 1108016365720846502) (lf 3195211)) (node (lf 3288719399) (lf 7449862223) (lf 13503584176538181550126) (lf 139649252048936))) (node (node (lf 13758472325) (lf 101717107859607) (lf 136903762043093) (lf 17114833147)) (node (lf 14698111123) (lf 516145) (lf 17248805081) (lf 3318163)) (node (lf 1384489) (lf 468414498119122952) (lf 62129454227529) (lf 3211615)) (node (lf 12819226767) (lf 1513254010252525640) (lf 62129856946257) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fea424c34108b5 0xa2a425c7f90ae2 0x99a141c2830c7a 0x4fe065813f05ae) (w 0x99a145c235050d 0x1aea09cc0cb0272 0x107c22e484d8ce6 0x7440e9810e909f)) (q (w 0x1a54315843c90a3 0xc342bf853490a7 0x18ac35d48558b2a 0x2166060824c90af) (w 0x13dc237485b844e 0x18c4139485d8cae 0xf1408b485f8aaa 0x53c13748618792))) (q (q (w 0x1cc409881b105de 0x1bdc37986f90e36 0x157a431c0070de2 0x1ae2432c63d0c8e) (w 0x190436748678b96 0xac408148698c76 0x1172435c1110232 0x13b41d6486d8c66)) (q (w 0x1132438c4f310df 0x9c2439c6a50c82 0x19fc3524875844e 0x21e620f843e90ef) (w 0x11da43dc65708e5 0xd54238c4710c76 0xc9c227447789de 0x9ec0be487d81a2)))) (q (q (q (w 0x18dc352487f83f2 0x220e28c85509103 0x1aa2442c7b10ebd 0xb6435448878cfe) (w 0x1832444c6df0cfe 0x18bc299488b8ae2 0x223e1ad8562911b 0x1ada448c35b08e9)) (q (w 0x225622d88938c56 0x1a9a44bc31f0895 0xd7423848998cfe 0x227617486ba9137) (w 0x221a44dc4f11135 0x1ec438948878dbe 0x18f413047138efe 0x7ac0f3826e913f))) (q (q (w 0x7ae18f845283cf 0x93a450c4150a29 0x16bc35648a3844e 0x1bfe37f870e914b) (w 0xe9439a87870ec9 0x1944335470f8362 0x22a60b58288914f 0x2252455c23904c1)) (q (w 0x99a1eec3dd07c6 0xb8414343e3826a 0x6c43818736915b 0x22be215844c8e6f) (w 0x14ca458c659050d 0xb6c35448b38c62 0x22de26e844c916b 0x22e61cc83bf0735))))) (q (q (q (q (w 0x1ab245dc1cb0371 0x159245ec4df0b6a 0x98245fc16d0cba 0xbcc0dc48c185b6) (w 0x99432484509187 0x231e14a8668918b 0x1102464c5930d59 0x192414448cb883e)) (q (w 0x1a0425748cd8c76 0x2346269850a919f 0x6c2469c6330881 0x193433547358e6a) (w 0x235e26b851491ab 0xeb246cc16f034d 0x135c45a48db86ae 0x237e1f785fa91bb))) (q (q (w 0x12ba470c3c70c39 0x1172471c43501fe 0x197c14448e590ae 0x230611a88c091cf) (w 0x7aa474c4a10c95 0x1b0434548eb89b6 0x9ba360c1b7094e 0xf1c2e248ed85d2)) (q (w 0x23c6192853c91df 0x932479c6890c95 0x22143d248f58c66 0x23e62ed88f7874a) (w 0x1bda47dc67f0d9d 0x1c39888fd8f5a 0x14f40ea85c491ff 0x7540d449018a72)))) (q (q (q (w 0x6e2481c5c5039e 0x1d82482c2d305b2 0x23f61d2800711fa 0x92a483c3311201) (w 0x1eb43b04909844e 0x243631485309217 0x14e2487c23504c5 0x16ec29d49118b76)) (q (w 0x2456318826e9227 0x24248bc22704dd 0xb740dc491980fa 0x7ec044491b85aa) (w 0x247e0918532923b 0x2ca380c7030e01 0x186c47740b38472 0x14ec0d4853d039e))) (q (q (w 0x14ba30dc2950276 0x23be21e87038c5e 0x14e2490c23b0c95 0x22aa491c43d060a) (w 0x48c0c548ab818a 0x6e2493c581124b 0x32c46049298476 0x24b633986949257)) (q (w 0x192a497c2e9122d 0xb2442d49318d02 0x1fdc2ca87fa9267 0xf9c2dc83ac926b) (w 0x187249bc6250c3e 0x199a49cc625039e 0x171a233c6d708ce 0x5e249dc61d1272)))))) (q (q (q (q (q (w 0x6e249ec1f1032e 0x167434b493f8d0e 0x1a5a4a1c2c91283 0xc3421e49458c02) (w 0x25262c98694928f 0x1bde37c86f7000d 0x1be61278633087d 0x171a4a5c2c90d31)) (q (w 0x253630f86250786 0x202a4a7c58706fd 0x23ca4a8c8070b2a 0x1944a749538862) (w 0x1fdc18687f0929f 0x255e1dc869492ab 0x25660b98929050d 0x111219bc033066d))) (q (q (w 0x8d412f495b816a 0x8ec15b864a92bb 0x257e0b981b912b2 0x1ae24b0c1690371) (w 0x304451496385c2 0xc5c187880692cb 0x23fe47f81b092cf 0x9324b4c291121d)) (q (w 0xb24060896b8c5a 0x1cc40d8494b9296 0x25b6314852e8e63 0x20ba4b7c06506fd) (w 0x1d841d249718b0e 0xb5c16881b88ec3 0x25d6315869892e7 0x15fc1bd4977887a)))) (q (q (q (w 0x190c1324979861a 0x25f60da82f692f7 0x982493c213124d 0x744130497f805e) (w 0x260e060824e9303 0x2272057c0af0481 0x2572120c8ed0c5a 0xa4414549858522)) (q (w 0x26262de853a930f 0x1aea4c5c3050881 0x263e476898d8c5a 0x1bc637986f1000d) (w 0x1b42379c0d508c1 0x89c13949918cfe 0x2656245866c9327 0x265e22f863304e5))) (q (q (w 0x3aa4ccc3310a79 0xb2434b499b8472 0x48c2c3818c933b 0x26863168698933f) (w 0x1ebc38849a3849a 0x269619884528e23 0x192a4cfc065133d 0x1a524d3c42f047a)) (q (w 0x10ac23949a98b2a 0xaec15c864a9357 0xe94442877e935b 0xb7e15882de910b) (w 0x1f024d7c0d508bd 0x19cc44e49b18b2a 0x26d624683669367 0x119c36b83ed0cce))))) (q (q (q (q (w 0x1540bc81f908cf 0x26e62588510936f 0xd9c1f383f1012d 0x66402a8667091a) (w 0x156c327893d136e 0x120c33349b780aa 0x119a4dbc64f136e 0x15432789b704f6)) (q (w 0x1f2c32786690ab6 0x26de148866888cf 0x26ee014802d0121 0x114a4dec3c70a75) (w 0x1b8c3e549bf860a 0x18c4298446788ce 0x187a4e1c24f1383 0x63a4e2c6250786))) (q (q (w 0x27262c689c780ca 0x272e22f862f0aa1 0x1ada453c483114d 0x1bb433449cd8b96) (w 0x88a4e8c64f139f 0x274e0f982f9036a 0x27560d981b505f1 0x275e327851d0ac5)) (q (w 0x2766005800901d9 0x11ba4edc5ef0371 0x25fc4c249dd89de 0x13ac237497f846a) (w 0x10cc23a49df8862 0x154a4f0c65f01ce 0x123433649e38a32 0x8dc0a4825e93cb)))) (q (q (q (w 0x15414449e7836a 0x46c13349e980a6 0x27b61f785f893d7 0x27be2eb85d90e1d) (w 0x157a4f8c62f0aa9 0x172c4f149f38a3a 0x27de314855093eb 0x134c4fcc40d0a29)) (q (w 0x110e189844293f7 0x1ada4fec5930d4d 0x13bc28949ff8ce6 0x135428a4a018812) (w 0x13ac262850e9407 0x281e2ca8696940b 0xc34504c5950a69 0x53406a82889417))) (q (q (w 0x283e327866c941b 0x14d2508c64304c1 0x98408d864313fa 0x5cc14249fd84ce) (w 0x285633986989427 0x11824f8c9f108bd 0x11ec4d54a178682 0x286618285329357)) (q (w 0x96012802704cd 0x27aa50dc5c90ab9 0x15e440449eb816a 0x1440bc4a1d8b1e) (w 0x28862d786a6943f 0x288e40c85cb102d 0x289641283411015 0x22ea513c34108bd))))))) (q (q (q (q (q (q (w 0x1242b148bb83e6 0x159c31f86d09453 0x191c12f4a2b8caa 0x28be3238262945b) (w 0x1892518c3c30a29 0x1c040034a33882a 0x28d627584708e03 0x158a51bc4f108e1)) (q (w 0x20ba51cc51d0cb6 0xa2251dc58b0b0a 0x105c04b4a3d82ee 0x290615782f8947f) (w 0x98a461c2f51185 0x7f41424a43828a 0xa2c0fc8288948b 0x19745094a47846a))) (q (q (w 0x292632e828a9427 0x29061458a471481 0x98a525c35f0735 0xb8414149819302) (w 0x172c3044a4d829a 0x2946159864a949f 0x1552529c8c30515 0x295e1a08a558a32)) (q (w 0x98252cc1cb0445 0x294a520c2351482 0x7543564a538cb2 0x297620a839a94b7) (w 0x297e023804d011d 0x14e2530c0510509 0x286a531c5b10642 0x14742ae4a1b8676)))) (q (q (q (w 0x299e33986b894cb 0x2972534c48d0cdd 0x17a449f4a5d86be 0x1d2a535c6d70da6) (w 0x242e18d83a51216 0x202a536c5950b36 0x14fa537c58f0b16 0x29ce3528a718c7e)) (q (w 0x1b5636a86370dad 0x1b5e407830d1065 0x29d601581d30291 0x11da48ec04d1239) (w 0x194c4c344778902 0x2be15c80ae930f 0x29a215cc653136d 0x120444d49b78dda))) (q (q (w 0x236603688d89137 0x27924bfc29112fd 0x15b452b4a778c9e 0x256632e895894af) (w 0x110a4fac56913e9 0x13941ee4443896a 0x257e32e895e87bb 0x1a37ec6fd000d)) (q (w 0x1bec00346f58dea 0x1bee39681b0800f 0x6c2396c72f0361 0x1cec11941b18e66) (w 0x1cce39e82328e5f 0x8ca39dc73f0465 0x1d0411947398e72 0x1cf63ae83a48467))))) (q (q (q (q (w 0xe9239fc75f0749 0x1d941d247418ec6 0xe963b383a48ebb 0x146a214c7710851) (w 0x1e4428d475f8f1a 0x1d963c5851a8ec7 0x19f228dc78f0a35 0x1ebc391467d8f66)) (q (w 0x1bee3d786fa8e47 0x1cf239cc7af0e71 0x1ec43ba473d8f5e 0x1dc63d8879c8ecf) (w 0x1cb237ac7b10de9 0x1ec439f472d8f62 0x1d963d887648e7f 0x1c72384c7ad0e11))) (q (q (w 0x1eb4393471d8f5a 0x1d2e3d6874a8e4f 0x1e5a3aac7ad0ea9 0x1eb439747758f5a) (w 0x1d7e3d6875e8e5f 0x1d5a3a6c7a90e99 0x1ea400347578f52 0x6c63d481b0800f)) (q (w 0x1c5a3a0c7a90e81 0x1e1c3a747178f0e 0x1d663c387588e9f 0x1dea3b6c7870ed9) (w 0x1e1c3c2477b8f0e 0x1bf63c386fc8f0b 0x1c823aec7870eb9 0x1d1c38c47218e8e)))) (q (q (q (w 0x1cae3a3872a8e33 0x8ca385c7470e15 0x256414142338e8e 0x1e1e318824e8e8f) (w 0x14d23c5c1231385 0x22cc125478d8246 0xc9c007478f8246 0x11342298791885e)) (q (w 0x16144034797899e 0x8a447f479d8b1e 0x93409087a98456 0x9c0a447ad84a2) (w 0xe723d7c2631302 0x158a3d8c4150652 0x25660b687b38cba 0x270e2d884110c39))) (q (q (w 0x1aa253cc4f30759 0x29f62e18a7b83ae 0x113422983c70c82 0x52a439c4cf10e6) (w 0x5bc46c81a50396 0x29fe113824c91b3 0x1c3a458c8c31161 0x14c429981c10772)) (q (w 0x1f8c1a087e69503 0x2a162f0861e9507 0x23ec369820105ed 0xd0c37b4a878cfe) (w 0x117423084271513 0x1fa42e587e69517 0x20d41868810951b 0x1fa42be87e4951f)))))) (q (q (q (q (q (w 0x20d42be88409523 0x1fdc2be87fa9527 0x1f042c187ba952b 0x15f42c48806952f) (w 0x1fdc2c187f09533 0x15ac2be88369537 0x2a7e0b5800e953b 0x142a53eca7d0d49)) (q (w 0x2a8e2798aa18812 0x1784552c16d0abd 0x92a553c6590a3a 0xc142284aa98246) (w 0x281c3168aa89557 0x2abe1128270955b 0x2ac60f981ff011d 0x97a559c203011d))) (q (q (w 0x279e4f38237005e 0x2ad61338a750231 0x2ade29886290d29 0x2ae6211842111f9) (w 0x23fa469c8d30499 0x1b4a55dc15102ae 0x7540a44abd8cfe 0x190c12f8261005e)) (q (w 0x62a55fc6ad0d52 0x279c1304ac1829a 0x35c37b49e7846e 0x2b162cb83a49587) (w 0x11d2050c0a101f1 0x5544f14ac78c82 0x2b2e11688fe9593 0x1c3607280070e19)))) (q (q (q (w 0x992566c0ef04e1 0x2abe05a80ef155e 0x2b3e3ae87a10b59 0x35c568c22f04e1) (w 0x162c2c0883095a7 0x2b5e32b8abc95ab 0x43a56cc4b11191 0x18cc1384adb8206)) (q (w 0x2b7e292863495bb 0x1d0a570c6830d51 0x1552167c2cf0362 0x33c226474382aa) (w 0x1aa2572c4dd15c7 0x136444b4ae78796 0x2bae068844c95d3 0x2bb628c85cb0aa1))) (q (q (w 0x9ba577c52d0c1d 0xc341c14af18c5a 0x54c1394af380ca 0x2b0e06d8ac295eb) (w 0x205457bc673140d 0xb419a4af9903a 0x33c08c84510792 0x2bf623e844c95f7)) (q (w 0x1c7a57fc6770d31 0x195c36c4b018dfa 0x7840f186b89607 0x99411a829a960b) (w 0x1e6c2d54b0784ce 0x2c12584c1c10e7a 0x2bc60f081df15e2 0x11ba3b4c73d0ed1))))) (q (q (q (q (w 0x16aa585c65b06b6 0x1c043a84b0d8382 0x23ea587c01f0632 0x1cbc3984b118dba) (w 0x7f4482472f8552 0x2c5631885549627 0x2c5e07480e7001d 0x2c662d0831311dd)) (q (w 0x1a5258dc2c315fd 0x2c762d083b112da 0x155258fc11b160d 0x77c4f14b21807e) (w 0x14642984b2383c6 0x2c9e1ef8550964b 0x9ba590c03d1641 0x17843124b2985c2))) (q (q (w 0x2cb628c852e9657 0x2cbe1db83bb0a69 0x1bdc3bc80b90979 0x2bf225ec7610e82) (w 0x190c3544afd8856 0x1cdc3d14b3184ca 0xb9433d86ba9667 0x2cde1dd852e966b)) (q (w 0x2c8259cc35b0ab9 0x10ac2284b3b8a32 0x2cfe2c986a4967b 0x1a5a5a0c0650701) (w 0xcc0074b4392da 0x2d1e3498534968b 0x6325a4c1730519 0x17c0c84b4b803a)))) (q (q (q (w 0xb8435d4b4d824a 0x2d462708470969f 0x23ba5a9c11b0a69 0x2d425aac3b1076a) (w 0x19ec35c4b518676 0x2d662f388fa96af 0x2d6e16c85b71131 0x214a5aec5c912c5)) (q (w 0x176a5afc3b1076a 0xb2c47f4b618f56 0x81c106873496c7 0x33c16d8b0696cb) (w 0x17940b9855e96cf 0xbc63a282f096d3 0x11d23a2c63f0db1 0x2dae32f835d01d2))) (q (q (w 0x1b745ad88c30da5 0x108421e4b5b8cfe 0x2dbe34186aa96db 0x2c2a5b8c31106fd) (w 0x1ada585c47d0856 0x7f40dc4b738b92 0x18fc34185630aba 0x2dd635686a90b6e)) (q (w 0xcd25bbc35b0735 0x2de6226844f078a 0x1a9a5bdc00b0192 0x17942b24b7d8d06) (w 0x11bc02980ea96ff 0xb6c5984b8188e6 0x10ac23f844c9707 0x2e1e2e486bc970b)))))))) (q (q (q (q (q (q (q (w 0x181a4b8c58d12e1 0x190c1314b898b32 0x35419d84789717 0x11e43228562971b) (w 0x2e461aa83ac971f 0x2e4e1328a75021d 0x3a10cc2190129 0xce41cc4b958192)) (q (w 0x7f40bc4b979172 0xe4a5ccc5630aba 0xe4a5cdc39b0052 0x3242274b9d8672) (w 0x2e8615f869a973f 0x23ec5d1c2010bed 0x12843454ad795ae 0xd7407484708943))) (q (q (w 0x2e9e219800e974b 0x21da5d4c5e71275 0x98226cc5b509b2 0x9925d5c0cf12e6) (w 0x199a5d6ca750c92 0x17e25d7c64d0dc2 0xa3c3fb4bb187d6 0x14a421e4bb38fae)) (q (w 0x2ede19f8b26976b 0x2ee618485a10a5d 0xcd25ddc4990c69 0x46c0d14bbd878e) (w 0x2f06020834e977f 0x16a418d874f0f41 0x10fc0e3801f1787 0x16841898852978b)))) (q (q (q (w 0x2b0c0ad8272978f 0x2f2639a87310dfa 0x2f2e1eb83d30aa1 0x2525e6c7a50bb9) (w 0xa12011c0970046 0x164c34d4bcf82ca 0x2f4e27a846e97a3 0x2f5618b80bf0889)) (q (w 0x1abc2ae84670abd 0xfbc1b44bd78c9a 0x2f6e26083ac97b3 0x2ac0814bdd899a) (w 0x2f86192814897bf 0x27fa5f1c4050a25 0x1ba43354be58b96 0x235637188d48cd7))) (q (q (w 0x1822084c1090121 0x19644c84be78b2a 0x2fae37586a497d3 0x1a925f6c4cf08a5) (w 0x197451e4bef8b5e 0x2fc62ca8b42947b 0x15025f9c30d06fd 0x11c5144bf58b26)) (q (w 0x2fde2d886269453 0x14ba5f8c2c917e1 0x15f43ed4bf98b26 0xcfc2a84bfb8fae) (w 0x172c35e4bfd8b9a 0x1f442bb87d897ff 0x2f861938be09803 0x300e37887490635))))) (q (q (q (q (w 0x30162d981410a75 0x19a2603c5890fb5 0x147429d4c098c9e 0x303628e85389817) (w 0x11d2522c2011489 0x3140074c0f8856 0x2f865f084529823 0x261a609c17713ad)) (q (w 0x298611a865314c2 0x5ea60ac6e70cd1 0x174435b4c1780a2 0x36406e87009833) (w 0x1d841d28a8b1837 0xf761ee83e4983b 0x30521f2c5d1067a 0xe4a60fc5af1102))) (q (q (w 0x2af2610c48506b6 0x291449f4c238c9a 0x309646186d50da6 0x112a613c30d0a65) (w 0x2f82614c487064a 0x11ec4574be1890e 0x30b65f082629857 0x1ab2617c1f102f5)) (q (w 0x10543134c31899e 0x30d60658a429867 0x14c261bc0e9181d 0x304261cc5190ad2) (w 0x5645654c3b8196 0x2b2e13a827115a6 0x120461ec4150a25 0x124c24c843e987f)))) (q (q (q (w 0x310e06f845e9883 0x2ab2622c51d0c95 0xc42264aad8592 0x8e45a24c478896) (w 0x3126228826704c2 0x142a4a2c9450d71 0x114a625c4150902 0x1442193c0cd064e)) (q (w 0x313e3758c4d8836 0x17b4628c3570ab9 0x17843674c538caa 0x4ec0d04c558caa) (w 0x316603f886a98af 0x316e27784050a19 0x1b5262ec65b1671 0x31862f38c5f89e6))) (q (q (w 0x51a631c65b08e9 0x17b42b34c6583aa 0x224632d889098cf 0x113a634c53708a1) (w 0xd6c1cc4c6b864a 0x2e765cd8b9c98db 0x1502637c67f11b9 0x1ba446e4c71864a)) (q (w 0x11cc1f6847498e7 0x194423f847298eb 0x308e36d8c2298ef 0x22da63cc64f0ccd) (w 0xf142274c7b8912 0x17242a8444f889a 0xaec15a86d298fb 0x31fe17486b88577)))))) (q (q (q (q (q (w 0x3206237805308e5 0x3202254c4a90205 0x320e328842b08fe 0x15740ba83f30bf1) (w 0x10c41d64c858ac6 0x22e423a847107d2 0x14432884850736 0x1bb43334c87808e)) (q (w 0x3214644c6510906 0x1442418a3708e2 0x322e32883650ac6 0x9c2646c5af0a75) (w 0x32461138c8f85d2 0x142a649c2570a75 0x199a64ac3f909c2 0x16d419a4c978c76))) (q (q (w 0x2e8c3694c998b5e 0x32763268c9b8d9e 0x93264fc2210c49 0x18b41384ca1816a) (w 0x3296203839c9947 0x329e34184ad0205 0x32a631b86411901 0x1432518ca310d59)) (q (w 0x7dc30e4cab881a 0x32be1928452995b 0x2df2658c42f0899 0x7cc3114b7d8b5e) (w 0x32d60ec85c49967 0x14f265bc42f18d5 0x13ac4674cb98a3a 0x32ee1748302919f)))) (q (q (q (w 0x32f62768685095d 0xf0c22586410d49 0xd6c2b24cbf877e 0xb2c4a04cc18cb6) (w 0x330e06f8c909283 0x3202662c1d70b89 0x84c3064cc78862 0x332e164869a9993)) (q (w 0x19445cc8c870ac5 0x333628e8c8786b6 0x1892667c2db1149 0x1e40874cd1880e) (w 0x33562f5861e99a7 0x11ba66bc5e70c49 0x5bc0d24cd986d2 0x3376218847299b7))) (q (q (w 0x191429e8c650a71 0x338620a839c99bf 0x183a671c16d0349 0x2292672c6ab0b26) (w 0x197c1464ce78dd6 0x16bc36e86a499d3 0x7a42ee4ceb8cfe 0x33be267844a99db)) (q (w 0x33c626786df10ed 0x2d62679c16d0511 0x1c9c0b14b5989e6 0x33de0e9814699eb) (w 0x243a67cc28f04c1 0xce267dc28f0276 0x33f61c98b9b078e 0x1b941d384091751))))) (q (q (q (q (w 0x33fe43682729753 0x11c42398365174d 0x1f40884ba78cb6 0x7dc2fc4d0189aa) (w 0x4ec11b825e9a07 0x179410b861e9a0b 0xa12683c6ad1236 0x107c22f4d098cba)) (q (w 0x343632a855c9a17 0x157c2b0865b06cd 0xeec24983a49a1f 0x248632e89209a23) (w 0x344e2f086550ac9 0x345617682ef0e1d 0x51a68bc4890ccd 0x14e40e88d198066))) (q (q (w 0x18fc68ec53b1a37 0x1b9c2d788a50d4a 0x15540f4815c9a3f 0x14744ac4d218aa2) (w 0x34962ca852e9a47 0xff434a83b706f5 0x15cc5fe4d278b36 0x6e448d8b6e97fb)) (q (w 0x2ec061870096df 0x48c16485ac9a53 0x130c21888ce9a57 0x101420683ac919f) (w 0x15dc2c488369a5b 0x2fa64618be89a5f 0x34c606f886d04e1 0x1a940eb82af0371)))) (q (q (q (w 0x1ea41264d338d52 0x195c2188bd28f53 0x34d6166869897a7 0x4c244bc4cd112d) (w 0x1bf438e80e315ea 0x1a6a69bc7350e62 0xfd42fb4d39838a 0x34e41254d3b8406)) (q (w 0x10422f4d39859a 0xd4269ec0e304e6 0x107c5134d3f87a6 0x350e24688d49a83) (w 0x22a26a2c4b11429 0x7cc0d048a981d2 0x27ce0b989f29a8f 0x11726a4c5930a61))) (q (q (w 0x5044c448939126 0x35360bf829a9a97 0x26426a7c64511e1 0x11e26a8c5e10caa) (w 0x2ce22acc64b0ab2 0xee41bd4b398a3a 0x35561e383329aa7 0x190423c4d578052)) (q (w 0x235624188d49ab3 0x19346adc6e30cd1 0x357e2d486969abb 0x343a5bfc16916fd) (w 0xd9a687c56107ce 0x358e2af8d6187de 0x179c6684d6592b2 0x359e1af856299a3))))))) (q (q (q (q (q (q (w 0x2f5a6b4c3c30a71 0x8ec1424d6b8bc2 0x35be33986349adb 0x35c632982930cd9) (w 0x23226b9c48d0ccd 0x7642e14d75857e 0x135c3544d77879a 0x26fe05a89be9af3)) (q (w 0x18d26bdc3e90a29 0x121c28a4d7d8cf2 0x19744f94d7f882a 0x3606019833293e7) (w 0x360e2da84110c4d 0x22da518c4d31461 0x14526c2c42b08f6 0xc040c54d878822))) (q (q (w 0x32d61e68cb49b13 0x31da530c29114c1 0x1b746a84c778856 0x2a8e3728aa29aa3) (w 0x278a52ac56b14a9 0x15ac59d4d8b8ad6 0x32fe1e08cbe9b1b 0x311262dc48118b5)) (q (w 0x197c61b4d8f8c9e 0x307e3738c1e986f 0x1e5a454c65f1151 0x15a45764797890e) (w 0x36462b58b2495db 0x23625e3c4b5178d 0x161c57948d98012 0x2d6e32c8b5a95e7)))) (q (q (q (w 0x349256bc65715ad 0x70c6954d938afa 0xf9627283e49a57 0x1562612c6591849) (w 0x260461645598cb6 0x158431c8564985b 0x15962b78ac88ac3 0x2362564c42f16f5)) (q (w 0x12d458c48d980da 0x2d561d98b549633 0x2d7a58ec3b31639 0xfec1f24b5f896a) (w 0x15e42c2882c87cb 0xf141e4811496f7 0x247e28c891e9b2b 0x31a2667c4d7199d))) (q (q (w 0x1aa43568b310c82 0x31a606782db09ba 0xe3c31285eb0759 0x5242e183350336) (w 0x9840dc8033078e 0x1a040ea844d08a2 0x1ab432086430d06 0x33c16d88b51662)) (q (w 0x28746004d9789ba 0x36661e685c29803 0x1ab46bbcd770231 0x1cc42cc85dc9b37) (w 0x4b41274d9d8f4e 0x368636f88fa9b3f 0x19a26d1c6e51899 0x40a6d2c6530526))))) (q (q (q (q (w 0x29d40a481170016 0x1a0426588b49b4f 0x36ae1e386ac9b53 0x36026d6c4170a29) (w 0x14e429d8daf878a 0x117a6d8c5af183e 0xd046d9c42701b2 0x245648a85529b6b)) (q (w 0x15420f0c1e303c2 0x36e628c8db78682 0xdec6ddc41d1555 0x37c07b4dbd88b6) (w 0x37060fb8bb09b7f 0x370e33f86590c95 0x37162db82d90d59 0x130c6e3c4d30759))) (q (q (w 0x1054243850a9b93 0x3736317843e9b97 0x1f7a6e7c0d908b9 0xd1c47e4dd18b0a) (w 0x213c22d80d91ba7 0x1cfc3bf84e89bab 0x37662cb852e9baf 0x2e526edc62f0612)) (q (w 0xe1c2264b9581a2 0x377e5ca84511bbb 0x378632b843108f1 0x300c1d284b30879) (w 0x8bc1394de38e02 0x255c21e4de581c2 0x7c5b14de7896a 0x2d8e21f843d0d32)))) (q (q (q (w 0x33fa6f4c1bd0265 0x160c4054cff81be 0x192a54cca99105e 0x281a361c6c30d7e) (w 0x276c2b34deb921a 0x35ec28749db8caa 0x37b636d88fa9af7 0x10fc222830f1571)) (q (w 0x1aaa6f7c6930b36 0x13c423c4df189ae 0x13542884df38cae 0x7a43064df58822) (w 0x18ac60c4df783be 0x37e623d8cee9833 0x37ee20284f30a21 0x10a26fec0c10f15))) (q (q (w 0x8d467c44298932 0x37fe165869899f3 0x3806028805508e1 0x14c41dc85990e1d) (w 0xd6c4ef4e038a66 0x138c35b4e058cb6 0x328c35c4e078cf2 0x382e3ad83509c13)) (q (w 0x1c3a706c3150881 0xdea707c4e309ca 0x8a442c4e118b06 0x104c20583ac90b3) (w 0x385632284509c27 0x57a70bc6e71b49 0x1fe270cc6fd0e52 0x57270dc7f70ad6)))))) (q (q (q (q (q (w 0xa2270ec6fd0e52 0x14745524e1f90ca 0x388609187f6954b 0x247c29883b90b55) (w 0x6e22d5c1230a32 0x190c341828902ca 0x72c3104e238c6e 0x1bc43824e2583aa)) (q (w 0x2c04098470580ce 0x19a432688009c4f 0x1c9c0ae4e299b4a 0x139435e4e2b8e62) (w 0x38be28c8c269c5b 0x38c6326864f1079 0x38ce2da840f0c39 0x38d613986310aa5))) (q (q (w 0x10cc32f80e708e5 0x36ae1e28daa9c6f 0x68271cc123049d 0x46271dc1a7004e) (w 0x158271ec1d903ae 0x1dcc25b4e3f92c2 0xda42384e418e7a 0x747134e43974e)) (q (w 0x181a713c24b049a 0x39162e886b707aa 0x391e272833d08b5 0x176a724c28f12b9) (w 0x5944944e4b83c6 0x1b62458c2831162 0xc1c47e49299186 0x33ce32e8cf29c9b)))) (q (q (q (w 0x89c727c0df04e1 0x394e32e8aa49ca3 0x228a72ac04906cd 0x48c0c84e57816a) (w 0x1d843aa83509cb3 0x39760aa89169cb7 0x2f9a72fc67310cd 0x30407b4e618b96)) (q (w 0x39962ce870e9cc7 0x63a733c15519fd 0x305c1434e6982aa 0x1ad413a4c17850a) (w 0x39b632a86d09cd7 0x382a737c33b0ac1 0xcec3794e0b8e02 0x1bce32e8567051a))) (q (q (w 0x14e2738c0310665 0x117268cc53b1a32 0x13442884e7381c2 0x39de56e8c429ceb) (w 0x120c4da4e7981be 0x37e62158df8936b 0x39ee267842b188d 0x10f250cca1908a1)) (q (w 0x8d41424e7d8962 0x3a0622c82749cff 0xb1c39b4e8394aa 0x15a47304e858582) (w 0x8a41158aba9cc3 0x55458a88ec9d0f 0x3a2606a828c962b 0x27c61a680e313e1))))) (q (q (q (q (w 0x1a52745c71d0e61 0x399a746c6750966 0x97a733c1551d06 0x1940c84e838c7a) (w 0x3a4655d818a9d1f 0xba458a8e81131d 0x1cdc3d5498f82aa 0x3a4e2e7870e9d03)) (q (w 0x232a74ac6730d2d 0xba472f4e97861a 0x348437e87289d33 0x3a7608d82509d37) (w 0x1c3a74fc0c111a5 0x10fa750c5990b2e 0xc342204ea3883a 0x3a9e1708e509d4b))) (q (q (w 0x3aa605e80b71791 0x51a755cac30e61 0x8a41254ead805e 0x1c043a8831c9d5f) (w 0x30418688d29d63 0x3ad627188fc9d67 0xc3475bc4b316d9 0x1094271845a9d73)) (q (w 0x8340c84ebb8682 0x1da42004ebd823e 0x3afe06082508ed3 0x3b0606c80b901ed) (w 0x49609283170a65 0x3b0e0ab834d14a9 0x2d5a762c4e50749 0x306422d4ec785ca)))) (q (q (q (w 0x1941c14ec987a6 0x3b3620b850c9d97 0x3b3e39881530ded 0xc0a768c2130c1d) (w 0x124c34a4ed38426 0xb1434b4ed58cea 0xb8436a4ed78cee 0x3b6e1da85ac9db3)) (q (w 0x1ab276ec5d30e61 0xa3c1454edf857e 0x3b8e0df870e9dc3 0x364a772c0130ded) (w 0xc0a773c519061a 0x181a774c2cb0422 0x232a775c60d0382 0xe44cb4eed860a))) (q (q (w 0x123a777c0df0076 0x3bc6288850f082e 0x1c92155c2ab01f5 0xecc3074ef38e5a) (w 0x1a541d986069deb 0x3bcc0af4ef78b36 0xbac17287349de7 0x27de4fb88669df3)) (q (w 0xe9277dc41f1bcd 0x3344d24efd87b6 0x3bfe0a68274934b 0x2734780c6290aa5) (w 0x60448b4f038b96 0x56c4f84f058606 0x7940f6855293e3 0x3c260a986fc9e0f))))))))) (q (q (q (q (q (q (q (q (w 0x68a446c30d1119 0xf6c3064f0b8296 0x1bd43a98d3f06a2 0x213c22d80d901ba) (w 0x37407b4f0d883e 0x1040c74f0f80b2 0x3c4e1a88f118076 0xe943a98c1b08be)) (q (w 0xf543064f158e7e 0x310478a8f1787be 0x10fc22083b71e1a 0xf6422f4f0d883e) (w 0x1b7c55e4f15909e 0x3c6e1a6845e9e33 0x2db278ecc1b0e02 0xe9418d8f1f8926))) (q (q (w 0xdc6854f218ea2 0x3c8e0ab834d031e 0xc0a792cef91c59 0x3c9e39d82a90546) (w 0xc4c21e8d110a5d 0x117c1ec849b0ec2 0x18d420f80ef109e 0x3c7437e86f71e4e)) (q (w 0x3c8c05c80bf083e 0x31bc41e4d118a32 0x2cdc21e4c6f9076 0xf6c2ee4b378626) (w 0x36440c089e314aa 0x2c8c3d187ab161a 0xe942718b349e47 0x278c2eb87351e53)))) (q (q (q (w 0x3c8c5868d910302 0x83478e86fd0f46 0x2e0a586cec3040e 0x3c525c1c6eb09ae) (w 0x2c6c259876101de 0x107c37e86f70e6a 0x18d278ac0b9017e 0x3c9c25d8f23892e)) (q (w 0x3cae78e86fd0efa 0x3cb625d873d0ee5 0x213c22f8c4107b2 0xedc1218f2b01b2) (w 0x107c2208317087e 0x2c9a795cec30a32 0x3c741d28dd5068e 0x168c6c84b27883e))) (q (q (w 0x60e0a881830e1e 0x278c0c5811f13dd 0x19cc31a82310306 0x117c1ec8dd70a32) (w 0x2c9c06c8ec1109e 0x3b0c28c841f0966 0xc5c21f83b71e56 0x27fa0c1c41f0882)) (q (w 0x139422d8f2b87b6 0xf645848d909e5f 0x213c22f81871882 0xedc58680d91d82) (w 0x107c2208317087e 0x1a3c11886349613 0x61c1ec8d911502 0x364760884f08be))))) (q (q (q (q (w 0x3b0c58484b3164e 0xc5c21f83b70a32 0x61e103841f0882 0x1f0a0c1c1830f85) (w 0x60e0c18213030e 0x306c620877d0975 0x11041db845f08b6 0xe5a0c3c41f087e)) (q (w 0x195447d4231882a 0xcec0c3468f8bc2 0x107c22083050462 0x2c261d184ba9503) (w 0x1d6c3be81871e26 0x2a0402b80f71836 0x107c21f8441076e 0x1a441814a818a86))) (q (q (w 0x3c9c0b1863503ca 0x149c37a86fd0e4a 0x3dc0c7819101ba 0x2c9e18b841f1d82) (w 0x8c419d80f308bd 0x2a045938f3180ae 0xc5c1868305087e 0x2a062a1841f0882)) (q (w 0x90c5408f0d0f89 0x107c2208317061a 0xe8c1a84a818a86 0x1d6c3be8b278976) (w 0x15c07b80dd1836 0x61c118c33b0462 0xc3421f83b7060a 0x150c20f8441062e)))) (q (q (q (w 0x63429686969e1b 0x1c9439a81630cee 0x37418086f50dfa 0x83418b8ec101ee) (w 0xc147868f31040e 0x3b062a1841f0882 0x1d6c3be8b27030d 0xedc07b80dd1836)) (q (w 0x3c3620f843f0882 0x2a041098ec10f89 0xc343dd41838306 0x60e0c1841f0882) (w 0x2a061d2870b00cd 0x2c320c1c1830f69 0x84c10682071e2a 0x14647618b371a22))) (q (q (w 0x2e405f8243083e 0x3c4422f4b0d8306 0xd42688cc1b0e02 0x3c4a760c45f07b2) (w 0x107c427845f07b2 0x107c688875b01de 0x213a788c0b9017e 0xe942498f3181de)) (q (w 0x251c5aa894f067a 0x34447888af3061a 0x3cce05c80bf083e 0x63408d8b830f91) (w 0x213c79bc0f11e6b 0x392c5ab4f39816a 0x3b0405a8f369e77 0x1d6c39281631e72)))))) (q (q (q (q (q (w 0x2fc20f87010dea 0x1cc2760c2070172 0x1ae279bc7a71e76 0xe947258b370c52) (w 0x2cdc39f4f398f56 0x176c15687a50c62 0x1cdc07c8b570cf6 0x3cd259bcf390e32)) (q (w 0x37402c845f0082 0x3ccc05a841f1d82 0x83406e8f149d83 0x19d434c4f15840e) (w 0x375a79cc4b31e6b 0xbfc1808f39166e 0x213c22f83d9166f 0x107c7608b191e2a))) (q (q (w 0x81c10685fd0172 0x1dbc2004ec19e66 0x253c1a1833d0e02 0x3b04579830d16aa) (w 0x253e2fe80b9017e 0x12f2760c2130f89 0x251c1a18b550926 0xf6405f841f15e6)) (q (w 0x63416d8b1e897b 0x84c02c8041107e 0xf6425e8f111c16 0x107c33080ef08be) (w 0x3cc405c80bf016a 0x253e0c18b0d129e 0x3c446888eb90749 0x2c6405c80bf083e)))) (q (q (q (w 0x8341038b36963f 0x117c1ec8b1f0426 0x107c4a78b1901de 0x60c5868f310172) (w 0xe9475c83508307 0x1a5a4a7c7010eb6 0x60c3da4b0d8b46 0x5546f288fc8307)) (q (w 0xc3418b8eef1cb6 0x11046df8c41076e 0x107c62183d9087e 0x364258fc0df109e) (w 0xba46ce8731023e 0x159437b82e305ce 0x253a59bcec31cce 0x382c57984bd16aa))) (q (q (w 0x12f605c80bf07b2 0x16413a82ff031d 0x2e459b84bd02a6 0x310c1ec8b1f017e) (w 0x12f606f884f083e 0xc3418b8eef1501 0x11046df8c41076e 0x107c62183d9087e)) (q (w 0x1ed2540c0df109e 0x1cea0c1c183097a 0x77c0b142a98552 0x1cf225ec18d0322) (w 0x12ec0c3877307b2 0x10fc22083b71882 0x16407b4187883e 0x63258fcc1b0e02))))) (q (q (q (q (w 0x37402c845f0082 0x36763b984ba966f 0x18d409981ad0e75 0x1c9438f8497097a) (w 0x1d8c032833d183a 0x306c60186f50dfa 0x116c06e80d901be 0x1bac6674e67876e)) (q (w 0x3c4641a8841199f 0x1af416d8f15910e 0x6442a7821305fe 0x300c00b8021031a) (w 0x1d645934f318682 0x12f439287290ece 0x399c18780170042 0x116c121868d1e62))) (q (q (w 0x37406c80df083e 0x357a593c3b70962 0x1c3c6afc79b0cee 0x1f24798c4b30e7a) (w 0xc040a88213041a 0x5c010818d0322 0xedc1a083471806 0x3cee33b86969e67)) (q (w 0xd4439683a30976 0x1d9c3b887590b52 0x1c943948213041a 0x12f40c8830103be) (w 0xc3c00b8021031a 0xedc5938f331cce 0x116c121843f0882 0x37406c80df083e)))) (q (q (q (w 0x6ac0b14767909e 0x12f46f48133031e 0xb6c26b8f14964f 0x60c07787669e2b) (w 0xd046014767909e 0x116c06e80d91cce 0xf541d24e67876e 0x36460d8c031682)) (q (w 0x139439e4f3388b2 0x12ec3b982131e2a 0x3cc46ce4f3d8d1a 0x2841564d9d8e7a) (w 0x16a43cd87110df6 0x1f2431886290d2e 0xbfc6ce83df0aa2 0x3cf41808213041a))) (q (q (w 0x6440c681df08b2 0xedc79980170042 0x60c2208c411e1e 0x36763b3841f087e) (w 0x1cb479d8f150f91 0xc04109820d0b52 0x1c943b8873f09ca 0x77c06f8d9d097a)) (q (w 0x5c0108191031a 0x3c3c21f83b71e66 0x11040c187671882 0x17c4854771883e) (w 0x117c07b83d900ca 0x110462083b70ee2 0x1d9c0c1841f087e 0x2cda6cec0ef0ee3))))))) (q (q (q (q (q (q (w 0x1c8468887011bd2 0x19ec2a786b89a23 0x37a45b282ff031a 0x1acc1814f158e3e) (w 0x153409986350386 0x3c540c781911e4e 0xf6437e8e0b0e3e 0x84c38e8f369e2b)) (q (w 0x6f41038de905fe 0x3c541a68b371e26 0x34443ad845f07b2 0x1e24274820781ea) (w 0x34441d283b31d96 0x90c0c180bf0172 0x107c6ce845f07b2 0x1dc421d87670926))) (q (q (w 0x9d40a98e0a9e27 0xecc76582e9131e 0x124c2748f130876 0x1e243b3845f07b2) (w 0x2fc05c8d9d1a22 0x107c12181830ee2 0x344422f83d9074a 0x1dc405f80b91b3a)) (q (w 0x124c20f82430306 0xb6c4434f138ece 0x1c9438f8b269e2b 0xd041a186f50dfa) (w 0x13a41d08f2100ca 0xe941838206964f 0x344422f83d909c6 0x2c9c20f80bf0172)))) (q (q (q (w 0x34443c4845f07b2 0x81e20f80bf0172 0x54c1d283071c15 0x138c174898f04ea) (w 0x263e20f845f07b2 0x2d940c8811b04c5 0x1bf431a8225045a 0x1941a083430ec6)) (q (w 0x13a41d0849b1e42 0x81c134829b131e 0x117c1ec80b50cc2 0x367468887890ece) (w 0x60c3b880bf0172 0x107c789843d0486 0x81e78888468307 0x1d9e0c68de9031d))) (q (q (w 0x1dc600b83751805 0xf6400b83751215 0x1ed24c7c45f01ee 0x31044c741838306) (w 0x10fc22083b7109e 0x153c13a4b27883e 0x13a41748d119c12 0xf6437a8e0b0efe)) (q (w 0x94416385aa9b3b 0x2aec49345ab8246 0x94411485ab058e 0x146431a87b70246) (w 0x12ec1d184971c16 0x48c34982508b57 0x16ac6f4c7b71bfa 0x11041db80dd061a))))) (q (q (q (q (w 0x2c7c3d1877d087e 0x213c06c841f08b6 0x197432c883c8b57 0x7941814dfd8512) (w 0x91439a8b65138e 0x12ec24b86350452 0x1bf428d8b1f0efa 0x300c1a084bd023a)) (q (w 0x3643b886f50e4a 0x37c1db845b01ba 0x213c220843f1cce 0x12cc60e4b1f883e) (w 0x16ac601833d163e 0x116c42780dd01b2 0x107c21f8441076e 0xc0412887b68b57))) (q (q (w 0x16ac00b80210322 0x1eda2d5c41f0882 0x60c2d58b1f8182 0x3c3c799898e8b57) (w 0x107c6f4843e9ccf 0x37a60c185ab030e 0x11041db8c411ccd 0x16ac6f4841f087e)) (q (w 0x37a637e873a8b57 0x13943398efb0749 0x60c3db4e6789c6 0x16ae2d580c10307) (w 0x6440c1830104a1 0x2fc02f84410042 0x9420c1c41f0b56 0x3bf22d5c2c70252)))) (q (q (q (w 0x3be435d86bd092e 0x16ac60d8efd8dfa 0x3641db80c1062e 0xec0334f1181ba) (w 0x306c22f80f71e27 0x60c3da4f218e16 0x2c361658b0c9e63 0x18d2799c4150725)) (q (w 0x125c70383510a92 0x16bc3134f378746 0x2e1e5c385609e7b 0x1fbc3f28ceb0fd1) (w 0xb0c79d4f3f8fda 0xc3c19e88fc9e77 0x3bf63808efc91fb 0x3d061a381510e1d))) (q (q (w 0x22d267accf50e61 0x2ffa7a1c67f0dba 0x158a526cf03149a 0x2d3c1434f4582ee) (w 0x2d4a7a3c6370ce2 0x2d4e3568b310b26 0x6425a5c0131695 0x23727a4c013003a)) (q (w 0x12f27a5c67f0dbe 0xf6c3034f4d8e4a 0xb1c1284f4f87a6 0x19e41d24f51823a) (w 0x3d560e081909ea7 0x1af433c83db1e59 0x174c35e4f578d76 0x89c08e88629eb3)))))) (q (q (q (q (q (w 0xf6c3ae48638246 0x18b44c686b70552 0x19ec15086ba9eb7 0x63c0f4860a9ebb) (w 0x14746864f5f8412 0xcf418d4f618bc2 0x1dcc3bc873d0e9a 0x146a3a6c3b70976)) (q (w 0x146c31a47798eba 0x3d9632c828c9ec7 0x3d9e10782090e61 0x1d827b4c3bb0b59) (w 0x3a427b5c4b50966 0x3aba748c2c70582 0xe7c5844eaf858a 0x11041db8c029613))) (q (q (w 0xa9c33e4c03887e 0x135c3e442a7892e 0x19644618abc892f 0x2fbc35287fb0b7a) (w 0x3a74539467d8cfe 0x339c3758a73857e 0x29cc4524f6d8b5e 0xd0c47e4a738b5e)) (q (w 0xeec77a48fd860e 0xac67b4ef59e5a 0x33de36f87ca8057 0x3bd678b84931de9) (w 0x39b27b7c0e10149 0x124c25d4f718bc2 0x138c7624f73965e 0x14742f0855e9d8b)))) (q (q (q (w 0x1741bf4f758caa 0x5542ab4f778686 0x3dee37587c49ef3 0x1ac635885cb1ec5) (w 0x130c2698b590759 0x1fbc36f8f3f0fd2 0x3d8e31f85389e7f 0x36827bec6eb0ff5)) (q (w 0x2b427bfc6550bde 0x16f40a340e181c2 0x3e06116863495a3 0x3e02099c1c50265) (w 0xf646eb4f818cee 0x3e1617387349f07 0x2b7a0c1c17f0305 0x63a56fc92d0466))) (q (q (w 0x7945334037806e 0x2e0c3fd4f8783d2 0xc4c78e83a49707 0x2f5421f843d0172) (w 0xf7c4414bd5883e 0x10f41898dd707b2 0x6bc0ae4f89883e 0xd3437e8de90e52)) (q (w 0x18d428c88830aa6 0x92434d41af8a32 0x3e2e060843e8e53 0xdea7c6c2271a79) (w 0x34a27c7c3d907aa 0x16cc29d4f919f1a 0x16cc2a04f93826e 0x2e841324f95826e))))) (q (q (q (q (w 0x14f42a086470b26 0x18f411b8a869743 0x3e6606087e09f2f 0x4c27c8c41f1f21) (w 0x332c3ff4f9b8a5a 0xbf46514f9d8fc2 0x10f41dc8efb0d36 0x18b41254f9f883e)) (q (w 0x3e7e06f8f9e9f43 0x1ee27d1c28f1e61 0x1d41cb4fa59886 0x148436b8fa79a5a) (w 0x10f4621833b060a 0x1cdc3b146d7883e 0x18d417385250a9a 0x149604f80e11bca))) (q (q (w 0x3ea620f83d91885 0x253c2d483710c19 0x2b2c3cf81e91c16 0x9d402086f716c6) (w 0x117c29282fd0602 0x3b5479c8dff01be 0x14967d48dd70936 0x107c21e801f0f72)) (q (w 0x14f24a7cb1b10f2 0xafc565c2650c8e 0x1fdc34d87cf0276 0x253c18983b91f3e) (w 0xc1443c80b50306 0x20ea4a7c41f087a 0x3e9c40783411972 0x124436b88330276)))) (q (q (q (w 0xcec21e83051bae 0x60c3ee8c4307b2 0x1b5e20f894f0ffe 0x20ec7d3c34d1b39) (w 0x20cc09d853d0a3a 0x1b5c1d08313060e 0x1ffc05c8c4301be 0xc1400f894f0fba)) (q (w 0x60c20f8879087a 0x14b42a087f68daf 0x1a64316824b0236 0x1f847ce82c90b26) (w 0x107c36b843d060a 0x10f400f8524929f 0x253c58d841f087e 0xee47cf8f9c8a4b))) (q (q (w 0x107c36b843d0a4a 0x389c0de83028a4b 0xb1c39a494f8496 0x3043f64f9d8582) (w 0x1b5c21f85251f3f 0x3e243e14525883e 0x33cc3a883810636 0x117c06a8c1b01e2)) (q (w 0x7c6eb83d907aa 0x8d443c841f087a 0x20ba36bc5251f46 0x24a437285c90c0e) (w 0xafc1338135184a 0x20d434d86710cb2 0xc4c1d883b91df6 0x13847988cfb0dae)))))))) (q (q (q (q (q (q (q (w 0x107c21e8879016a 0x1b5e2928fa3046a 0x3e8c34c82bf04c1 0x126c11a8879016a) (w 0x21e2292c5250dae 0x3d2c3e48525163e 0x16bc2a045258f96 0x3d0e26b8f428daf)) (q (w 0x117a7c4c0b51181 0x59c0d24fa98686 0x3eb606087e89f57 0x107c2928b1f087d) (w 0x3ebe2e486d48a4b 0x3e927d4c0e31f51 0x124c6eb83d9083e 0x3e963e48525096a))) (q (q (w 0x149425886df1169 0x69a7d2cfa50cfe 0x4ec65c4fb18442 0x5342ab87c29f67) (w 0x342c06a828919e6 0x124c6eb83d907be 0x3cc432c8525096a 0x2f3a7dac2351f46)) (q (w 0x25cc1f14bcf9186 0x3e921f1c2f51186 0x22246124fb59f6a 0x3e8c3e482350dbe) (w 0x12c42708fa51f6a 0x6e2444c7b70a4a 0x3dba7d2c217043a 0x8437b80e10556)))) (q (q (q (w 0x89c7c8824f0882 0xaae38c841f1f1a 0x2c9a7b7c243163d 0x1102540ca8101be) (w 0x13a41db87891a52 0x1dda7c8c4931bae 0x3e44584877d0556 0xaae20f8f8d0926)) (q (w 0x7147c8c71b0261 0x8434b86f10a5a 0x3a7c12682510c5a 0x60c06080dd01b2) (w 0xf641648d0b1f6b 0x12d444484931bae 0x5840f74fb78a4a 0xbf416387230df6))) (q (q (w 0x1dcc11485510602 0x9441ec83e107be 0x3cb425d824f0f0e 0x61c1db80210002) (w 0x107c7db80c10882 0x222429284930306 0x14947db82aa82c3 0x39220b0c88902c2)) (q (w 0x146469041878276 0x5860b087ca8557 0xaaa1f0c0df109d 0x230c45845258e4a) (w 0x149c15386348ee7 0x93c1268d9f0e02 0x74435642a78882 0x4fc60883e28f0f))))) (q (q (q (q (w 0x1dcc145828902d6 0x3cc43dc8659046a 0x1edc0b0884f01aa 0x22267d187b88ee7) (w 0x5841f087730f6e 0x1b7c372883e8ee7 0x30461648fb49163 0xa9c724c0211805)) (q (w 0xa9e220843f049e 0x3ed616381290495 0x1dca0cfc045033d 0x154c3e14fb78182) (w 0xa342e4814d02da 0x89432c88c317d2 0x173c3044fb98c62 0x382c37e87350416))) (q (q (w 0x1f143e08f4f062e 0x3ee42db85bd0376 0x164c22082a70452 0x1f0c69187c0854f) (w 0x21dc1538341061a 0x35479887c90dbe 0x116c608803f0676 0x107c21f84b10882)) (q (w 0x3edc3dc884f01b2 0x5841f081610ee6 0xa9e7b5843c82c3 0x221c2b181691235) (w 0x1dce32a84d70a3a 0x33ca0b0c1610f95 0x191c4ac4c11846a 0x7940af4f4f99e6)))) (q (q (q (w 0x3ee660d8e669f6f 0x6e27ddc1831501 0x3e940d34fbd857a 0x10f41088ef49f7f) (w 0x1eac73383150bb6 0x1cac39f86f50e5a 0x8b4020815f0e4a 0x9c413a854f03d2)) (q (w 0x57e20f845f1c12 0x3c8218ac30f1c99 0x60c20f843b062e 0x2e405f87009c9b) (w 0x21e4726898e9e43 0x3bec20f8e6709c6 0x2b7a4c7c1610ce6 0x2fc21d890b1636))) (q (q (w 0x1394271898f0172 0x19cc77d841f1cce 0x3c847524adf82c2 0xa145ae85609f83) (w 0xd343e1865d02da 0xcec56f84411e42 0x107c22f8e670ce6 0x3f0256fc1610f72)) (q (w 0x33ec3e08adf0686 0x399c3dc82351f46 0x107c0b0845f1e62 0x1fdc09d8aca95bf) (w 0x20ea565c3050626 0x20ca5aecc111182 0x23043e44fc19182 0x2b7c3dc8fa31f87)))))) (q (q (q (q (q (w 0x147469087f895bf 0x1fdc09d853d0a2e 0x3c842208305062e 0x107c7338fb90e56) (w 0x37422c81610306 0x3df40de8ef48e57 0x1ffc7b98b53025e 0x181c11286b096a7)) (q (w 0x1fdc09d8b8304ca 0x10f41dd83b316a6 0xe9438d8acb0ffe 0xb6c37886fd0efa) (w 0x1ffc05f8f2109ae 0x2b2e1db8f2c8d63 0x1ac45a9c8790882 0x107c06c80dd0e56))) (q (q (w 0x13942718f310306 0x3ee2358cadf02c2 0x2e0e56f8161017e 0x3ee418b8cfb0f81) (w 0x58420f8b830882 0x1ac679886b115be 0x2b7c35880ef16a5 0x58427284e3083e)) (q (w 0x138c0c1815e8d63 0x58417480e109ca 0x3da0afc6b101be 0x110422f898f06ea) (w 0x1bbc2884375883e 0x1d420b816b1f62 0x1a5a358c9671876 0x4ec0c382bf17ea)))) (q (q (q (w 0x1cac60d8fa30d62 0x1984346867306ea 0xc1425884e10d5e 0x138c43c83b7074a) (w 0x107c05a844109ca 0x21e41db8f2d02c2 0x2d422084e509c6 0x2d47dd8161083e)) (q (w 0x1ae20afcf3102be 0x30443e143758ba6 0x36dc31488668d63 0xe9405f8c1a8e57) (w 0x10f43398efb0966 0x584427841f0882 0x2d45ae87b892cf 0x107c06a88890882))) (q (q (w 0x116c427834112ce 0x259e0b0841f1c8e 0x306c6f487631af9 0x364187830d11fa) (w 0x2cd4798834112ce 0x213c20f845b007e 0x110247ec16102be 0x57c427841f01de)) (q (w 0x27421d8b6292cf 0x18d40518f5a931f 0x21e42598e5b0a92 0x3bec17583db131e) (w 0x2cd4339884d13fe 0x213c20f845b007e 0x35f45ea498f82c2 0x2d747e083470a32))))) (q (q (q (q (w 0x3543dc841f19f6 0x116c21d8889016a 0x37a40b0884f083e 0x2cd4798809d003e) (w 0x213c20f845b007e 0x23f44b3898f02c2 0x2e243fd409d82be 0x382c1188d3f07b6)) (q (w 0x393418b875b1dfa 0xfc3fc8fb30fee 0xc14427841f08b6 0x1fc40b08879076e) (w 0x1e6c2d281c89113 0x152431a87390e5e 0xbfc33c8e07139a 0x3d5c79682eb05fa))) (q (q (w 0x8400d86b1068e 0xedc59a841f062e 0x37540338f0c8037 0x37a43ad87071e6e) (w 0xfc59a87010dea 0x28b2033c41f08b6 0x1ffc09d853d05b6 0x116c798801b0fee)) (q (w 0xc5c18280d5083e 0x27443c83b700ce 0x57c42788fd131e 0x6e4b3818302c2) (w 0xd1c4e686791e59 0x1ffc36b88890ff6 0x6c5d98fa30276 0x3cc40c18067062e)))) (q (q (q (w 0xc1420f845b109e 0xedc0af88fd131e 0x259c0b0809d10f2 0xf840af884f01b2) (w 0x27b4552401b82be 0x1eda033c65d1a46 0x2c7c220401b8036 0x27600d8243083e)) (q (w 0x33cc1c6823b1f7d 0x92a0afc16d1e9e 0x180418141c9838a 0x1a5c4a18ef90d72) (w 0x299a2a4c6730592 0x392c18145a59df2 0x102428846b18d72 0xc0a397c6eb0e0f))) (q (q (w 0x7142d44739960a 0x152434b82510a5a 0x1e8400d843b0592 0x13943398efb0eba) (w 0x222604e816109c6 0x9440e280211f35 0x182247ec2c90d2e 0x22247c549678ba6)) (q (w 0x2b2a444c41f0036 0x2740b084e509c6 0x3dbc43c48899112 0x3daa444c01b1112) (w 0x10f405d80c30dee 0x1c7447e498f8882 0x263c339843b1ed6 0x116c01f89ff07b6))))))) (q (q (q (q (q (q (w 0x30c47f48fd883e 0x10fc69a8f5d0176 0xfc0f688fd142a 0x2134427845b13fe) (w 0x5840c1841f0ce6 0x3d8a0c1c8890036 0x381a47ecbef0b5e 0x1d341758c1b16c2)) (q (w 0xc3418783b71eae 0x714307474d8682 0x3bf417e82ff04a2 0x391c7ab874d01b2) (w 0x10ec0b0830f06e2 0x107c22d803f076e 0xdc600d8889109e 0x300c01082fd04a1))) (q (q (w 0x10ec20f8f1101b2 0xdc41db8f57007e 0x107c22d801b02c2 0x2740c18889109e) (w 0x58617e824c813b 0x60e35b86bd0c5a 0x107c00d809d1f15 0x2760e181308037)) (q (w 0xdea1b8c24f049a 0x358c2b1474d8766 0x263e4f6855e9113 0x1f12552c56313a2) (w 0x350442a87c313a2 0x46c3e080d50f76 0x25a467d8a4113ca 0x1abc3e387b70ca6)))) (q (q (q (w 0x2d4e7e187b695bf 0xa140b2897319f1 0x8d4422865907c6 0x210428b8d2496bb) (w 0x350441e89d10abe 0xbd454788351022 0x291c522828501aa 0x9844f2897302ca)) (q (w 0x8d467d8b5d0ca6 0x6c3e34b638036 0x2e2606e86fc9707 0xa1417a8b63108d) (w 0x194c130897302ca 0x8d400d88c116ba 0x6c56f8b529183 0x7cc0cf80ec95bf))) (q (q (w 0x8d44b98165050a 0x11540cfc25d0ca6 0x145c2b1425d818a 0x38bc18687c30a66) (w 0x5ac4f489e50f76 0x8d422a80ed0f82 0x26140c3811b0ca6 0x2e0c56f80c504ba)) (q (w 0x5ac61d8a4084bb 0x8d4357825d0512 0x67a12ecb830ca6 0x2794408419f818a) (w 0x27945474adf9c5e 0x20f42b185170a66 0x27a4461883515be 0x4d40768a6102d6))))) (q (q (q (q (w 0x67c4c281870236 0x314329823508aa 0x67c54f8288833f 0x97446080c50196) (w 0x67e5c18653046a 0x110212ec6ed1b49 0x29c07648c1862a 0x67e0cf87b6953f)) (q (w 0x69a56fc6e91af1 0x6e410e815f1caa 0x19b410089ed07de 0x191c141886512b2) (w 0x57e32982890476 0x1faa5a9c1371311 0x6c0cf8293051e 0x1fae2f2855e833f))) (q (q (w 0x2d7613380b50881 0x2d8e10b8167034d 0x188a5d9c41b0a29 0x241435182170bd6) (w 0x34d63758bee97ab 0x6e269fc5bd0371 0xf141994d639312 0x37561d484f89afb)) (q (w 0x24146828a2d1ac5 0x6960d281a903e2 0x14ea682c96d1351 0x17242af4d639aaa) (w 0x4ec0d24de98d72 0x1fe457687fa834b 0x1fc43fc83411c9b 0x20ec57b88369ccf)))) (q (q (q (w 0x2bb46b7883e9dfb 0x35bc4074f0d8a32 0x3bf428c8f0d0682 0x99c13182bf044a) (w 0x107c75288089adf 0x3c362e58c7e9dfb 0x3a5c4078e991015 0x35bc05a8efd9dfa)) (q (w 0x231c20f86ed1cce 0x20ba6b7cb83033e 0x310a733c6ed1d32 0x1fdc4168f118682) (w 0x107c6b78f31900e 0x8540d04d6f833e 0x5bc0074f3782d2 0x28b409c80c5154a))) (q (q (w 0x1abc79b897304ce 0x393e1748e4e954b 0x2a965c18aa51add 0x1f126b7cd5d1001) (w 0xc343e185191a4a 0x3494788883a9a4b 0x35bc3dd89cf083e 0x3cdc4b98b5c9a4b)) (q (w 0x107c6928d5d151e 0x2e0c0cf8aa50f82 0x13840858c4c951f 0x1fc440788111366) (w 0x3a0c32686ed1d2e 0x42e31e8263016a 0x3a5c3f88efd1021 0x193c326819f0216)))))) (q (q (q (q (q (w 0x2a3c31e8263016a 0x107c798410b9706 0x67c547864f0216 0x21543fd410b9706) (w 0x22cc7274a8f8ffe 0x3c841d24aa5861a 0x3574505884096bb 0x14d2505cb83154a)) (q (w 0xcf427183a50b2e 0x3ea4621884f1e42 0x110406f830d083e 0x282c41f8d5d108e) (w 0x67c20f830d151e 0x282e085811b1706 0x310c547c0411c15 0x10ec55b4aa584ea))) (q (q (w 0x3c4c6214c4d9412 0xc5c692c0df01ee 0x1a547b587090882 0x19cc4d984e5189a) (w 0x14ca384c17f083e 0x313679083a50626 0x25443848d5d1021 0x282c3f8880f1016)) (q (w 0x42c08d8b83033e 0x7747d48e188e13 0x9c4112826112e6 0x254606f841f04ea) (w 0x2e0c4e787090f81 0x35be71787f89417 0x2e405f82e912a1 0x35047188441016a)))) (q (q (q (w 0x46c20f8d6f01be 0x35024a8c30d0c9e 0x172435c4d6f81be 0xb447d2894d05d2) (w 0x203c33980b5113e 0xe943858d24929b 0x310c427834709c6 0xc5c06f817f083e)) (q (w 0x14644a685330626 0x25443f888111012 0x67c0bf87090dda 0x193408581350236) (w 0x3cc45c18a0b0c9e 0x67c20f8a0b0c9e 0x18dc639410b9706 0x27f2385cc150e13))) (q (q (w 0x1ba422080b505b6 0x42c5c1830d083e 0x31cc16d8a10929b 0x19fc6394951816a) (w 0x282e08d8c3893fb 0x190c356825f0b26 0x1ba426b8c7305b6 0x202c3748c091012)) (q (w 0x42c5c1894d0e16 0x3024513882c8e17 0x1fdc20f80df0dd2 0x67c085870b100e) (w 0x355c29d410b9706 0x14747d98c090c36 0x273c2e2470b8276 0x14ec31e81d7078e))))) (q (q (q (q (w 0x28bc13182670a7a 0xc46aa494d8276 0x3a508c53d0a76 0x13942718315006a) (w 0x2b4c2208c35018a 0x20ec41e82e91366 0x28be05a841f0ff2 0x1fec61ac5cb1b6d)) (q (w 0x28bc1a08c431002 0x3a644084a2f883e 0x202440587f1101e 0x191c28b89cf145e) (w 0x35744a68a110c72 0x1c2e21c870b0276 0x18e431e8a1104c5 0x231c374870a929b))) (q (q (w 0x10e4085813b129a 0x6ba085cb83033e 0x6be20f80b9017e 0x1b4039809b001d) (w 0xc1418b83990dee 0x6bc34a84411ed6 0x172c19d834d068e 0x1fec49a8e4d0ce6)) (q (w 0x5fc3ff87f71002 0x29a4374841f0f86 0x350c53b89b7091a 0x67e0cf8b830216) (w 0x13942718f1b1899 0x37c20f883f1366 0x138c70141af8a32 0xba45ab884f09ca)))) (q (q (q (w 0x172c4b981dd01be 0x98c130811b035e 0x383a0d7c519016a 0x398422181590422) (w 0x213c3e4841f13ea 0x172c1748b5701be 0x18f44db81af0f8a 0x6be53486e913ca)) (q (w 0x32c007806d1f55 0x98c221c973018a 0x1654505863d1d06 0x350c0d788471082) (w 0x29a437489e5136e 0x20d47338832835f 0x1ba43e1819f035e 0x42c6a18a7714d2))) (q (q (w 0x1b466d419f9706 0x1c2e0ee81b8835f 0x6e2505c2eb1099 0x9841338237026a) (w 0x313619d8c42945f 0x336e29d83211989 0x26dc31c8e830a7a 0x186a692c13b13ca)) (q (w 0x5642a9461b8722 0x166c7324d438b9e 0x2e0c692810a9aab 0x1ba45344d25833e) (w 0x349403a81a49aaf 0xeb2085c10b033e 0x1eda0cfc4c509aa 0xa545c1410b8216)))))))))) (q (q (q (q (q (w 0xf5c304410b8216 0xc145d041a58c1e 0x42c3db4ba1887a 0x349634083ac8217) (w 0x380e32686e30ccd 0x246a717c3331201 0x10245ea4e4d8402 0x17b432a8da097ab)) (q (w 0x16c419085409c9f 0x399627289b29cc3 0x281a39cc2eb0e71 0x399e2ca830d12da) (w 0x3bf6665843b0499 0x25ae164896b1339 0x259a789c10b0182 0x16c07b49678416))) (q (q (w 0x234c29682509e37 0x1a5c0858f318592 0x90c7d688410ce6 0x42c16486ed0dc6) (w 0x3d3e060810a9e6f 0x3c4e79b85951e25 0xe641ce83e706d9 0x2e0c78987c89e6f)) (q (w 0x3d5e2e485609e27 0xe927adc34115d9 0x3c4c3e04f739836 0x26741828bf49e27) (w 0xd9a5fac2c91d3e 0x1bdc3c04f8b8bda 0x5b44444f9b89d2 0x3e8e01088d29113)))) (q (q (q (w 0x2fd27d5c75d0a91 0xb247a78e9d0ce6 0x2fd637187cb0216 0x3c4a74ec2c914fd) (w 0x2fd63e48b8317ea 0x2a3a789c6390a79 0x117c427827307b2 0x1b1c4324a8f883e)) (q (w 0x3d3e0b68cf30506 0x363a7d6c9e9001d 0xd044e54fb1886e 0x32d408c4fb98b96) (w 0x12d4259870e9f77 0x149e29384409f7f 0xcca599cb330b51 0x102472a4fc18822))) (q (q (w 0x194c4444fc38c4a 0x228624688a09113 0x2fd65c18bf51b49 0x1ee261ec48d1879) (w 0x2fd41648fc590b6 0x1ee25fac7c90216 0xa4c6044fc781be 0x25641c681a69f93)) (q (w 0x29a43f8438d82da 0x374e1a68dd29f97 0x3d5a7e6c15b11fd 0x842204fcf8676) (w 0xeb27e8c24f1806 0x1c4438d4fd38b76 0x584138471181f6 0x3f5e74581309fab))))) (q (q (q (q (w 0x3f662208acb087d 0x3c927edc6fd1df1 0x2b2c25d85d10ef6 0x3c961718f849597) (w 0x3e1626b891b110d 0x3f7669a863f1919 0x39264698e4904a1 0x3f7e5c186e917e9)) (q (w 0x3f8608d83051971 0x2dd65bf891b16e9 0x1fe27f1c3fd1e59 0x36943dc4fe59b4a) (w 0x330c7f3cfdf1706 0xc043074fe98216 0x3fb67e487c29fd7 0x38aa7f7c48d18f1))) (q (q (w 0x1a3c3fd4ff18422 0x1a3e7f28da51002 0x221a7f2cdc91a65 0x200427d8fc5057e) (w 0x38c43478da50cce 0x1a3e7f687b889f7 0x1f2c3268ea71579 0x3fa47f383e109c2)) (q (w 0x3f7c5c18bf50216 0x218e09088628217 0x2af61f683e70a21 0x29325fac2e91cb9) (w 0x1fe2526c45d01aa 0x38c63348c090ca6 0x3d9a6b0cd611731 0x3f1625e81910e4e)))) (q (q (q (w 0x1e2a7efc0df1325 0x25ea7f3c2511aea 0x178c2b0497b94ea 0x14e4568853c9fd3) (w 0xca40a2853c95a3 0x3fce02885629fdb 0x1f4251dca3b17f5 0x374441a4bfb94de)) (q (w 0x3fd62f7855e9ba3 0x3fde3ec858b106d 0x3fe6194813d1971 0x248a7fdc0b51315) (w 0x229451084b10c7e 0x2b643c549238b5e 0x7dc4f94ad9887e 0x263e4c785629ffb))) (q (w 0x27327ffc1551fbd 0x105479e50018c52 0x259404e885a9e7b 0x1fe42f28a32813b) (w 0x216c3f24a339536 0x20bc2b8882c9537 0x232c7f088a2a007 0x1fc3))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,66527433515093),(17,114361021612165),(18,846777897163235461),(21,98967322140813),(27,3837138962656239214599),(51,76775645023141753464930473),(78,88255274563518880117227524),(80,155037179535383),(87,100067639189659),(89,7748447747163028619411),(112,47832917008403),(132,995409876858552456),(133,92915712581717),(146,3837377684775725506565),(153,10773389486384832880644),(156,846777897163497605),(159,101167217877125),(175,5152348603290450525030832210755734),(176,34638173454356),(193,572017632124248084),(195,1031427681043259561),(207,1810638),(210,508966138500735024),(215,8523301086745326813319),(216,220455974060076),(228,490925348289396781),(240,3837386668333064380454),(243,30239925592079),(245,8117540287063462060180),(259,9371761210254561247332),(268,1085481871150792844),(280,2687513416014545691168849047913743331199451140),(281,15089697890763104739346),(288,69825297047590),(302,136905372393641),(321,855785096552431766),(325,9076653869361651949718),(339,14610384303066133938244),(340,14905252968024146075666),(341,727940178971597763232290635782),(348,140754199961781),(349,9445881518899099820187),(359,4575067281746565644332),(367,1135011022027194523),(376,14757962747159199006766),(394,27203967239142594794635270),(403,990910679573143685),(411,1026937276696404133),(440,88255274419400942389723140),(442,572024230469156911),(454,571996610465446166234165280937),(466,224306412503116),(494,38387453479846891496267846),(496,51682885673015),(497,77076068485431715834437780),(498,572019280922140745),(532,14757823148216879308818),(545,60755496133656826820722837),(551,972894631594926228),(563,1121523314164293758),(568,999917878962077846),(571,118211393167510),(587,1810556),(592,1144052860663341242),(596,122608030015634),(606,727940178934492589958258294790),(620,9445881522748665798861),(637,42540427931292253134621145379811803189),(653,222108194734179),(658,970576426671532297112518983686),(659,3726688205987186515988),(676,1819524076835577909),(684,619042261483807790925434208406),(688,130857387475110),(690,495452590638030889),(722,1819524076835553324),(725,55528894341140),(781,42706561148373901544179663888843186345),(821,1139547611432943800),(830,633902378470199081030495633462),(839,1153058405146738742),(856,906210496653181138926179958844),(864,1157563659545469103),(865,9482775003198496850098),(874,1153061708313116862),(875,1139543212245418148),(888,213856219611140),(889,4827785482278566801817606686490711),(890,216055242866692),(891,218254266122244),(892,414377898519330836),(893,213858904293420),(894,222652312633348),(895,3318039),(896,224851335888900),(897,486445941139333188),(898,2656511300495478931460),(899,1153054010657964239),(900,139104933044405),(901,12483657775),(902,3173083187703512612868),(903,3320765255823988736044),(904,161084493742107),(905,2875675),(907,3318043),(908,3350811),(910,3252517),(912,3350821),(913,3186983),(915,3252519),(916,4612172457768235868181),(917,314470926191642830306598789182),(918,216057927548972),(919,1139543211775852751),(920,217707194990636),(921,14757656497436332810258),(922,222105241501740),(923,224854020571180),(924,69827176136751),(925,14905230450026009223186),(926,213861052039244),(927,216060075294796),(928,220458121805900),(929,3837386691973973729321),(930,9408947493957323702462),(931,8523251547150365327510),(933,3252549),(934,3837341644433029382212),(935,3318085),(938,3252551),(939,3285319),(940,3318087),(942,222657145061452),(943,218259904036963),(944,217709342736460),(945,224307217989731),(946,216060880781411),(947,722988418703555085364703068164),(948,504452641725202508),(950,3318097),(952,30225949715258441121996806),(953,9408979015306558619817),(954,3252585),(956,3763586205431351590988),(957,3318109),(962,3318111),(963,9445872506202152607909),(965,3984965149811403989012),(966,3984965149812410720297),(967,3837377668281373466665),(968,959382732597141638),(971,1139527817203187846),(974,1026930674324283433),(980,18135842856281024290144260),(982,18135842856281025699545094),(983,68915560935102388437680265),(984,8892362086603417518213),(985,1040455772025577638),(1013,9076883578784056729766),(1060,463922444504809545),(1061,8855473083358559150134),(1062,69827377741886),(1063,51682885672982),(1064,95118830026900),(1065,563009333223923780),(1066,4612194980716322824228),(1067,69825297276990),(1068,46733271195701),(1069,46733271162933),(1070,9408812373322977894598),(1071,3837386676579804168214),(1072,923346238124015764),(1073,314454301432251563378183651334),(1074,130857387319462),(1075,572024230469492798),(1076,1153061708313116883),(1077,990911774722244748),(1078,51682885394454),(1079,140202699505868),(1080,17114587340),(1081,77380587588826833606058132),(1082,34088551882774),(1083,1153061709319864540),(1084,50583374045204),(1085,9408839395470833500310),(1086,7969952822025367494789),(1087,1035932930072174726),(1088,1153060609405583580),(1089,495453140528439366),(1090,192970331111500),(1091,140204712886460),(1092,616563963369094323335022846086),(1093,4464621033075656753200),(1094,3837377677628765970468),(1095,9076838540038265970854),(1096,8523368657784919367830),(1097,572017632124526614),(1098,572017632124526662),(1099,972894631594926281),(1100,1153061709319864508),(1101,1148536115969572999),(1102,69827176415287),(1103,1112492474403037332),(1104,1153058409979543753),(1105,30240126828564),(1106,9445872508951536042172),(1107,140754200223928),(1108,7932928714643804070023),(1109,103366442524819),(1110,9076626847213796114495),(1111,990910679707459732),(1112,141304357945456),(1113,468429891147554852),(1114,1153060609606779061),(1115,1139529467276443796),(1116,972890232944377992),(1117,105015844151461),(1118,1153060609002676412),(1119,1071983718196240553),(1120,222854899770652609344622968838),(1121,140200551833772),(1122,66498779274588898083504276),(1123,1153058410314768553),(1124,1153060607593250925),(1125,47834460618772),(1126,950360688727212182),(1127,139102919516314),(1128,9445872498505303064781),(1129,382843355748802580),(1130,140204444410040),(1131,140754468667600),(1132,69823878703367138647023751),(1133,1040451374381867207),(1134,140754468946101),(1135,1144045712428294318),(1136,9445818464105330745541),(1137,1126021967399051411),(1138,572008835561537558),(1139,7932928714643804045462),(1140,9076816019291618558130),(1141,972894631259349140),(1142,69822679760934),(1143,3984965149814021595204),(1144,1031448573777617060),(1145,9076816018191502762162),(1146,45633759518740),(1147,201766424133708),(1148,33854018585810625662386222),(1149,9445881522749001547998),(1150,9445872508951536042180),(1151,2140029502323630850052),(1152,9298240002969432588484),(1153,76171182140342292813521032),(1154,139100905971886),(1155,76171182104325592368906373),(1156,32989040255012),(1157,30226466255621554296102916),(1158,554002134774620196),(1159,828762948898160788),(1160,1139536614974398660),(1161,1139536614974398628),(1162,4058752127206357917734),(1163,34088551882790),(1164,114362967769224),(1165,16980091054),(1166,13825794191),(1167,3837386693623106936873),(1168,9224412492627606724791),(1169,77380587593330981109145682),(1170,3837377660034230853670),(1171,508962286787174438),(1172,77078245480485829779841196),(1173,1139511873076895877),(1174,69827377856604),(1175,69822679785510),(1176,9335160511064878760114),(1177,68725181440053),(1178,8855464076159572877366),(1179,77380144857956366622785709),(1180,1153054011731607725),(1181,77380550699847784177729740),(1182,833265998501306502),(1183,140204578291884),(1184,68727664943149),(1185,563017031214342189),(1186,38388007008284184792236081),(1187,454914145604223049),(1188,130300517498972),(1189,68725651447861),(1190,74659618924862195027583140),(1191,247606748421128088847904817158),(1192,1139547607271907349),(1193,9076816018191838306482),(1194,8412616117598292582454),(1195,563017029805252677),(1196,1040455772025577641),(1197,81919790981188),(1198,846777897297813668),(1199,571996610207115187458072174742),(1200,1040433780048076967),(1201,105011884277870),(1202,46732935602212),(1203,572019282331631663),(1204,1121496924677243028),(1205,68726724927508),(1206,554002134774620228),(1207,468414498119122985),(1208,1080989261941514281),(1209,12685058222),(1210,68725651431484),(1211,563000536661000252),(1212,4169419070955336572998),(1213,75868507742891839291818125),(1214,105015575691437),(1215,1121499673590669445),(1216,828761849185280148),(1217,46732801359908),(1218,1121499673590669476),(1219,1121500773102297238),(1220,1139536614974136484),(1221,108307600261140),(1222,69825297104947),(1223,76775866424604137023193254),(1224,9445881522749001547966),(1225,30240126844950),(1226,1121531561441304760),(1227,391851654179504150),(1228,1031448573777313925),(1229,819754649997467782),(1230,68727664902197),(1231,454903698095939622),(1232,68725651243059),(1233,563000534983155732),(1234,1031445275444158597),(1235,9224480046622218576019),(1236,563017031214735452),(1237,1108007568553975958),(1238,1108009767241474203),(1239,83018967040070),(1240,125352715100269),(1241,69827377741879),(1242,1121515618052923526),(1243,136905372541112),(1244,140752388227165),(1245,114362430898309),(1246,1031448573240713380),(1247,990910679572062229),(1248,486445941139071012),(1249,1153054011731779789),(1250,1153054011731583152),(1251,468414496642506790),(1252,508946893288841254),(1253,4058752127208035762198),(1254,572024230469492830),(1255,136905708413112),(1256,136905372786872),(1257,1144046259566682280),(1258,17047216301),(1259,1121523316177813670),(1260,14362534021),(1261,77077544414117043620905126),(1262,9076770979996205965510),(1263,1108005919353659590),(1264,972895730301067411),(1265,495453140528439334),(1266,136905708085432),(1267,8412562077158187901096),(1268,9076694401758298259591),(1269,846777897162416149),(1270,1144046262788087982),(1271,38387490413869084560539692),(1272,468430991934283783),(1273,1071983720276615343),(1274,572019281996062758),(1275,38387564232378275183771710),(1276,1153042465383096521),(1277,1153060607324954825),(1278,140204713124021),(1279,69827377872990),(1280,1153054010255270095),(1281,140751985574093),(1282,140752186966231),(1283,563017031214735420),(1284,4612194982366663966756),(1285,69827377741871),(1286,9076626847213795205143),(1287,136904701575352),(1288,8449626715836416032917),(1289,8523251547150365376687),(1290,69827377725500),(1291,463922444504735766),(1292,544758000333760900843413717028),(1293,1108012517093662791),(1294,1035937873579024425),(1295,819750800968704151),(1296,9445872513900143747260),(1297,8855473099851636269140),(1298,8855401035659521876039),(1299,463918595878494230),(1300,1108012517093875847),(1301,77380661366797577248817318),(1302,1022420481855627428),(1303,6936804533563708219540),(1304,1153060607324954812),(1305,42540184490387458518461978606033485878),(1306,986407080079966358),(1307,1148536666665304214),(1308,1040457422433992870),(1309,1080989266169765993),(1310,8523224525002509566087),(1311,110512730914952),(1312,76775866172376166591283348),(1313,8449437547608159715461),(1314,9076874545743393079471),(1315,9076626847213997645974),(1316,8523251547150365401238),(1317,8523368653936024158343),(1318,3732416491513850012543034375987282),(1319,4685981960860727042096),(1320,9076816013242291151026),(1321,9408668240540769550486),(1322,544992186539229222),(1323,463926292795432998),(1324,1080961229026295973),(1325,9445872497403912102053),(1326,8892371093802672259207),(1327,96768231571591),(1328,1121500773102297223),(1329,1085493419445952713),(1330,1108016365720871110),(1331,69827377872958),(1332,140754200109240),(1333,77380661402831873436532908),(1334,309519165997544756919897989124),(1335,1080973869852729385),(1336,1130533264211607716),(1337,633901773564567414845756317716),(1338,125355601207437),(1339,136904701452472),(1340,140202699604172),(1341,9445872513899875238061),(1342,77380587633869427754893516),(1343,32989040254996),(1344,391859900516728852),(1345,8486403092793753395252),(1346,9445881516151260635312),(1347,77380661434359819607163062),(1348,14647106647829904506884),(1349,14647138180724011745284),(1350,8855473082259450224692),(1351,2069021206831636285093404989341700),(1352,8855464075059792781364),(1353,9372026978707803414633),(1354,8855464076159304409142),(1355,125357748330601),(1356,1080989268317249641),(1357,8412526000525768359991),(1358,1080990362527146085),(1359,117657878831238),(1360,9445818455310043119823),(1361,1148550410896343247),(1362,16949421718938938227745673810918129668),(1363,9408924972111030050985),(1364,454896551270432809),(1365,990909030103941189),(1366,563012082606710825),(1367,6936791013411460145173),(1368,105015105650824),(1369,1076457079709991048),(1370,68916889132204192324452500),(1371,4612172464368527310884),(1372,3136320334185749331972),(1373,31131979875570177766735876),(1374,140752254001351),(1375,633901773084911518939671339176),(1376,752158315597078564),(1377,218256749289476),(1378,15053052130835049431118),(1379,9261373529272213880982),(1380,8412688192242479177875),(1381,2576173062949090822032260378173484),(1382,34088551858197),(1383,37480722248671019093557292),(1384,76473007717332334281031812),(1385,4161200147),(1386,1117018059497611305),(1387,633902378470248625024578281678),(1388,42540427780243922374777202245349220372),(1389,8043627195131824849036),(1390,45633893752854),(1391,139105000169660),(1392,1153060607593251003),(1393,990910679573217461),(1394,1139529467276443829),(1395,9445872513899875115196),(1396,9335025395928628043977),(1397,8117540287063797440645),(1398,572019281996062790),(1399,34155991781788153232621605),(1400,69822679752751),(1401,454910296977907753),(1402,247725470047715335),(1403,572025879736918076),(1404,76170739305852197136924732),(1405,68916889244808477935108277),(1406,990910129817329812),(1407,68725651243067),(1408,161079661477892),(1409,9408965508355497582782),(1410,69827176046639),(1411,9150431836806961201300),(1412,191323345494095),(1413,1040453574143418569),(1414,68727664844845),(1415,25390246441303524251942918),(1416,9408979023553701462238),(1417,1139542110049312935),(1418,4685941425713019543593),(1419,118209782145156),(1420,563007134804648013),(1421,8389361723),(1422,563007134804615245),(1423,12080291861),(1424,468430992672219143),(1425,468430992873758767),(1426,486445941273698340),(1427,450407797197291540),(1428,105007051849766),(1429,9445881516150924902576),(1430,486445941273698372),(1431,468429892825489444),(1432,77380587498732848476881044),(1433,33853944789819433645621292),(1434,8523595835),(1435,3837314625581896466439),(1436,9076870067985376272585),(1437,468430992873545735),(1438,990910129817288852),(1439,1153060609606778989),(1440,468418346611163177),(1441,4612172464368527114300),(1442,108312969494662),(1443,37782769240639187515318308),(1444,74357461157846294518423702),(1445,468396903785209861),(1446,468429889805295621),(1447,105011884277854),(1448,972895727079120967),(1449,1139536614974136489),(1450,468429892288651341),(1451,69826370846779),(1452,9445881522749001572559),(1453,9408979020803646873781),(1454,3320796782122099712006),(1455,68725181653069),(1456,15053047628335000698926),(1457,8892159402078049992839),(1458,222105241526313),(1459,9335169511114757439652),(1460,9076883578784056795311),(1461,7969961829224622252167),(1462,50583642480708),(1463,1139540462862188716),(1464,3837377671030823256069),(1465,131400163344478),(1466,633901773749088904827306033321),(1467,8523368657784785150088),(1468,68916741670855888258367620),(1469,1035953266741813289),(1470,9445872508951535780027),(1471,9076883578782177681577),(1472,74357129233564152391712914),(1473,136346421878869),(1474,1121517267924459668),(1475,8523287566048020906046),(1476,1824005679384510468),(1477,1130504673687797908),(1478,9076798001593969074199),(1479,74357461301979076122427542),(1480,981902929958609095),(1481,68915708509054978114142356),(1482,117110136283270),(1483,68916741666347340694356100),(1484,74357461319984127709347974),(1485,972891882211819653),(1486,68916741666351189388239046),(1487,7969952822025031950483),(1488,567031247937240385521189560402),(1489,1080995317645164735),(1490,8191327264457543311495),(1491,8523395679932774531204),(1492,1148556459619680463),(1493,959367887847833774),(1494,68916557090809215412502669),(1495,140204444623064),(1496,1144046262788169902),(1497,140753663394008),(1498,4021863141561068068946),(1499,3837386691975651647561),(1500,4612154448320548937801),(1501,549493036985049138),(1502,1067478469435760772),(1503,792726454290939941),(1504,12027664488512367419431),(1505,277331515718200808123054522372),(1506,18611402971251436539972530031500501053),(1507,68726255427661),(1508,255033179546539802133392408580),(1509,468430992672694351),(1510,14462814868921438027822),(1511,631423775762676315618001911977),(1512,130300517253180),(1513,1148538315999994054),(1514,633901773564531378901443059881),(1515,1148554810150936802),(1516,1076486768202145926),(1517,121510330745036),(1518,14832804046),(1519,119859250946199),(1520,66498779297098099254927508),(1521,1153043564894740681),(1522,572025879736934494),(1523,4612194985665400447024),(1524,9445881522748464226476),(1525,1139548160853377244),(1526,1139529467276329108),(1527,9445872513900143747292),(1528,4612194982366663966773),(1529,3837377677628094857224),(1530,572013781216305193),(1531,9445818459157528420528),(1532,1067410293070250052),(1533,8855337967673156640840),(1534,508963389319012425),(1535,572019281996005438),(1536,1035937876733272169),(1537,247613700556333164107648778244),(1538,1085493419445756077),(1539,8855193826645483528232),(1540,140754200355000),(1541,129757876101284),(1542,129757876101316),(1543,9076770979996407218326),(1544,8523224525002711048342),(1545,9187519006128649724039),(1546,1139547611433148600),(1547,609136019573626447386241253544),(1548,572019281391935567),(1549,224855966539780),(1550,28413077566733106960474116),(1551,9335174030110769250488),(1552,9187518998432739565764),(1553,1148557009912316094),(1554,77380661294714143680905388),(1555,3837377684775725768740),(1556,1031445275242807497),(1557,120960709206164),(1558,544758000001881679439592751252),(1559,1035925232349929606),(1560,1153060608667197628),(1561,1153054011597332656),(1562,38387564205356127328329801),(1563,7969961830873688367239),(1564,508966138433806372),(1565,12147925126),(1566,1153058409979560137),(1567,1153054010657923273),(1568,52232909922324),(1569,47834259308599),(1570,9224480049372071608498),(1571,990910679573217413),(1572,544758000333941088814342766726),(1573,9445818455310043111625),(1574,109407246106679),(1575,139104395968732),(1576,9076870067985174880457),(1577,1148544913740783817),(1578,9445881521099398504670),(1579,8449437547608025669798),(1580,8117549289860844634245),(1581,120960709157065),(1582,1071983720075550921),(1583,1153061708312993982),(1584,1153061708514320574),(1585,8523368657784919343254),(1586,1067452079008948356),(1587,77078097838972647616594086),(1588,1153060608197435573),(1589,8449581680390569533588),(1590,8523368657784315347080),(1591,9445768893167844687974),(1592,1062975420436652196),(1593,139105000169653),(1594,9076770979996205965462),(1595,1121518367436087446),(1596,140754200355032),(1597,1139547609218302100),(1598,1076417492459208774),(1599,69827176546359),(1600,9076798002144061571207),(1601,1121518367436087431),(1602,628947897750357090497287733383),(1603,75264155684704446714396840),(1604,16712081623),(1605,1121523315976626311),(1606,1139543212245663908),(1607,69822679760918),(1608,69822679785494),(1609,8707894651363075236021),(1610,1153042465382195281),(1611,140754200232147),(1612,9335137999112780685444),(1613,633902378359595187678180262094),(1614,633902378359608698477062373582),(1615,1153054011731607721),(1616,81917643235378),(1617,67624126308374),(1618,8892303534860459868296),(1619,139105066508434),(1620,1130525566757953671),(1621,999920078052499657),(1622,9445818463005818888367),(1623,8449599696438547783828),(1624,990910679572709523),(1625,77380144857966262831538351),(1626,138554573168781),(1627,8449581680389965119635),(1628,127008962543780),(1629,69823015346224),(1630,1148538865957093530),(1631,9445872495206566863053),(1632,1071983719337238694),(1633,69824827285557),(1634,1135039063399170237),(1635,9076798003793396162695),(1636,508967238012370985),(1637,68726725247029),(1638,75264155698215245596508328),(1639,139104396026037),(1640,9445881516149314232496),(1641,103364428988549),(1642,9445818463005751771311),(1643,9445881516149381390512),(1644,4990042282019735149658621567631494),(1645,623994323798635246088541937828),(1646,9076798003793396162710),(1647,8449559153044570308740),(1648,1085486270942576776),(1649,8523224525001905701000),(1650,626473225859542464713911304240),(1651,1139543212245614780),(1652,7932955736241568268438),(1653,1148557009375502556),(1654,13503584177088541343783),(1655,1139529467276443844),(1656,140204713017557),(1657,8523224525002509721750),(1658,30829748465705265861550086),(1659,17249050750),(1660,846777347407683732),(1661,1031424932129874068),(1662,71637267500358471861739718),(1663,51682885427238),(1664,13758578836),(1665,1144046262788145329),(1666,37783101313563761207640132),(1667,77380587593334832286630057),(1668,8523251547150365376678),(1669,47834460635158),(1670,1148548762367180998),(1671,71939609680760917881831558),(1672,4685936904520669257750),(1673,1148550411634393254),(1674,38386715538020300621275180),(1675,140754200477909),(1676,8707894651362471149736),(1677,71335072983966311997833381),(1678,8707894651363075195048),(1679,76473745654667421699965096),(1680,727940178971584252433408524294),(1681,1040457421293019305),(1682,139105066926284),(1683,37783433377475084505653318),(1684,1842018980395655174),(1685,110016271317446433922424869),(1686,14631444681),(1687,1080990362527146057),(1688,51682885484599),(1689,9445872513898734149806),(1690,1139548160853319900),(1691,16617114660564635238629881849370001412),(1692,563000534513369133),(1693,131957436235919),(1694,391858251249369095),(1695,1139541013222080686),(1696,463918596079820822),(1697,4169432591651031146543),(1698,121504558719036),(1699,7047484994707095077028),(1700,1067410293070250020),(1701,1139536614974202029),(1702,136351858475049),(1703,1031441426817818788),(1704,1148557009375518910),(1705,4021858626415561875526),(1706,37783101318059662709833774),(1707,139104932667576),(1708,9261373532570748764310),(1709,140204444663992),(1710,17114800312),(1711,960679253549839124742575448108),(1712,4990064567660894311008860789604486),(1713,69219342056131922356371588),(1714,4990044759108665685488665401540742),(1715,9076838540037326160007),(1716,1031448573509214404),(1717,1148554810352263394),(1718,9076653871010986516646),(1719,463918596079820855),(1720,136903694672041),(1721,140754200477897),(1722,1153060607592603709),(1723,8855504633851362640020),(1724,140754468946108),(1725,140752254075087),(1726,995412079304810628),(1727,1153054010523689161),(1728,954875284611965093),(1729,1153060609002676400),(1730,139102651064468),(1731,1153054010523713741),(1732,468407899102953508),(1733,544996034964398118),(1734,544992186538844167),(1735,9224493560170953719986),(1736,544994935452770340),(1737,4612231016111485501508),(1738,112713163833498),(1739,1153060608130326709),(1740,1080994217999040653),(1741,77380587588826833874288788),(1742,1927051763317264497156337956864004),(1743,454892702778163205),(1744,1148557009711120606),(1745,140203907596508),(1746,140754199961769),(1747,4624934149143260406514033687306388),(1748,140754468692149),(1749,1153060606586691772),(1750,140752254075081),(1751,995412079304810661),(1752,626472924403035521866796695736),(1753,5839044627),(1754,56630687899667),(1755,4058752127208774099017),(1756,4058752127208975425609),(1757,990909025942659141),(1758,4462657519994195737160312458649670),(1759,47832446959624),(1760,1144046262788169905),(1761,9408979012556504359090),(1762,9445872508950931742893),(1763,139103053758670),(1764,16980353230),(1765,9445818455310043095241),(1766,54432000286740),(1767,51682885648403),(1768,9371972902526926135401),(1769,31133160660864922755940356),(1770,1144036915261587661),(1771,567505785891438668),(1772,4169432590551519699012),(1773,4169432590550513066057),(1774,66498779337646440900501652),(1775,66498779337646440900370566),(1776,9408839397120100843670),(1777,20771215885574268217015515326938398724),(1778,47832447107091),(1779,563017029335531597),(1780,74357461319966531831939134),(1781,37783101313563761207377956),(1782,9408979025203304448222),(1783,2535581007851702181247616450461702),(1784,139105000063164),(1785,1148536116573946006),(1786,140753663410381),(1787,508963937866604583),(1788,139102651064516),(1789,1153061707105034441),(1790,55617340012335922936791142),(1791,68727664771117),(1792,999917878961823879),(1793,17114800344),(1794,1040451924943102153),(1795,69826371084375),(1796,572017629976780822),(1797,30830486416546749686530052),(1798,382851053470777349),(1799,38386900045993434027507756),(1800,4464566973385440542788),(1801,1786065),(1802,1022438075987951764),(1803,1139547611097129129),(1804,30829305680793252013326340),(1805,8486529194685113376822),(1806,16322195845417701916852228),(1807,74357719596911461265621142),(1808,8412534982434108022821),(1809,76473819184913245789298838),(1810,1085498366040055973),(1811,247606143699950350403966746630),(1812,9445854463212917866550),(1813,17531416839961858464342022),(1814,572017631654699070),(1815,623994323798635252136325742724),(1816,1153058406153371702),(1817,9445872508952139899081),(1818,4058752127205888016406),(1819,999917878961954963),(1820,454892702778335252),(1821,828759099802173573),(1822,130306893258900),(1823,8781690619463803961513),(1824,418884249006489676),(1825,549710667369995835210221011076),(1826,4686022496006420889679),(1827,572004986935435337),(1828,2028451434957481460533086279319558),(1829,13503521126143398363185),(1830,139104261497021),(1831,1148557008704356559),(1832,47832917008437),(1833,1071983720276615337),(1834,963883583378350217),(1835,81917307691044),(1836,3837377660034230853640),(1837,30830929165428868883472390),(1838,463904850171043881),(1839,572025879736934462),(1840,1085493418036633764),(1841,46732801130504),(1842,572025877991907383),(1843,37783101295547712356819004),(1844,3837386668332997222408),(1845,4685972946511357853718),(1846,9445881521099197178046),(1847,130857387212871),(1848,954875284611965077),(1849,423386199232012307),(1850,140752388268240),(1851,391851654649405462),(1852,47833453936695),(1853,1139529467410686085),(1854,121501739794500),(1855,9076653869361651949734),(1856,201764276387884),(1857,1112492474403037348),(1858,224854221955118),(1859,31131795439656287464644612),(1860,9076653868811560468503),(1861,161082346160172),(1862,68726725238869),(1863,468414496642506788),(1864,2109625632865940832617375998296068),(1865,279808000370424894123485380652),(1866,69827377856572),(1867,454911396825079828),(1868,572025879736934455),(1869,2109625644049131880372248789434372),(1870,68723168157716),(1871,46733808074805),(1872,34156176249234388490338350),(1873,116004651442196),(1874,454910297112125460),(1875,105009199374389),(1876,255033179546553315131432206357),(1877,2140070035821533782020),(1878,810742502202318997),(1879,68723436593188),(1880,30226244885681618611650564),(1881,454910296508039221),(1882,314465485176787228646323568644),(1883,68725584339012),(1884,563005484866117705),(1885,572013783632502857),(1886,468429889603969032),(1887,46733271146532),(1888,16106528809),(1889,4464575992130506661895),(1890,1837538473331581004),(1891,8523726907),(1892,4685981953163004616783),(1893,468418346611146793),(1894,122060556402889),(1895,143617668984422448746939432964),(1896,508966138500743209),(1897,62126568210473),(1898,68726725271643),(1899,68726724976693),(1900,1153061708313116735),(1901,13429788191944442781740),(1902,14610393325660497461292),(1903,1153060608667254845),(1904,9076653868811761819798),(1905,27203708975711765798461486),(1906,1787940598146211846),(1907,37783396483986388941447241),(1908,68727060545581),(1909,508967238012370989),(1910,108307734503444),(1911,47832446869511),(1912,9445849980507434696916),(1913,30829748429675369062522886),(1914,4575301494218842415152),(1915,4612235519711716900941),(1916,222109872152620),(1917,563017029469773901),(1918,37782916742520988477333554),(1919,91813382119446),(1920,554003234286264358),(1921,4685981958661636603942),(1922,2287666511357753499685),(1923,468430992672546863),(1924,14942110420226847948804),(1925,564555066070044689668406050948),(1926,572024230469492791),(1927,47831507435527),(1928,463918595878494263),(1929,135805055565988),(1930,140204712886453),(1931,508963938873499696),(1932,1148557009710989502),(1933,40133650972679),(1934,15089900570890291265540),(1935,52232909922372),(1936,224855832305670),(1937,441403896880578610),(1938,222105577119788),(1939,14905212434527920979986),(1940,15053115169133661093947),(1941,572025878461669447),(1942,558497487125069900),(1943,572025877991931983),(1944,4612176966317813178388),(1945,1085486270942593220),(1946,68725651497020),(1947,69521204585161854402232454),(1948,68725584339004),(1949,8389492795),(1950,9445872508951535886512),(1951,626472015457704107058926485556),(1952,2089311044680134223620899460161575),(1953,140204713058485),(1954,9076838540037124972679),(1955,75866884406893704238850142),(1956,468400752277233669),(1957,17114833077),(1958,970576426634427123838486642694),(1959,77682892790150197620842646),(1960,29140078370836),(1961,1837538475210555468),(1962,4021858607171692167176),(1963,127006881923183),(1964,572019281391763503),(1965,4685981958111746515017),(1966,69825297096763),(1967,34156139369251540314693640),(1968,1148550411634647238),(1969,138004548853956),(1970,9408695262138332397718),(1971,1783487578738401321),(1972,13429788191944442880044),(1973,1783494178157273166),(1974,76473450452714097404715028),(1975,5704687637),(1976,9445881521099398504638),(1977,3320805789321354469380),(1978,1148550411634647206),(1979,3837314620635906121735),(1980,4058752127206894788649),(1981,17249050736),(1982,1157564204669861942),(1983,1148557008704356527),(1984,563003834994483255),(1985,567505785891422279),(1986,17114833070),(1987,69827377356839),(1988,1139511873076895765),(1989,77077839584549018143350918),(1990,391858251249393671),(1991,468426593351049284),(1992,14315123785353289572356),(1993,1085493419445690537),(1994,1085493417432424617),(1995,77380661434346622783234227),(1996,819754093932625941),(1997,38084668604601672442888196),(1998,222105442885678),(1999,1135006070466060309),(2000,67623992074276),(2001,3136216737647807332357),(2002,132503634845865),(2003,17115737497498642636922790982138871812),(2004,391858252457369607),(2005,38388006967739144836055093),(2006,74356280539203979342659716),(2007,1153061707239112815),(2008,5071218964876397398796687138766994),(2009,1040457421158785193),(2010,55528894382125),(2011,10847144917140509089798),(2012,38387564205356126590017558),(2013,9298240007367076315284),(2014,75564874335436931207626906),(2015,37782363340203724858834988),(2016,8892285521561394913412),(2017,633898146676360541526650388617),(2018,2292169807570558582705734958514182),(2019,12214525975),(2020,1153058409308151977),(2021,9445854463213789839414),(2022,255033179546521786635035754500),(2023,127004733988935),(2024,2028451434957481429006239620284422),(2025,1139541013222342862),(2026,247727119919136788),(2027,30225285519868054475153412),(2028,4575197900981179891732),(2029,4685756745689214271492),(2030,1139543212245614756),(2031,47832447229990),(2032,69823915083390494330757140),(2033,37480869791098411579719753),(2034,9445872513897794625710),(2035,5192923322689463487414233655967764),(2036,1085494517682454694),(2037,508966138500743229),(2038,1031448572972146821),(2039,140754200355017),(2040,279791980295349415884060155910),(2041,9076838540037124710535),(2042,9408947490108965511334),(2043,8855473075661977755750),(2044,1040457421494231173),(2045,108311895253074),(2046,1040457420286337199),(2047,463918594066391081),(2048,572019281996046430),(2049,8855473108647326589028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fd27f4c3571fd1 0x3fd632a81b912c2 0x1f1a488c3211221 0x178c1d650059fde) (w 0x40262db81b8a00f 0x18fc3418b690d5a 0x40143dd500b8d52 0x387e32e8e1ea00b)) (q (w 0x12ba802c6eb2009 0x178c628500d8202 0x187e0f8861e98a3 0x2eba807c48d1021) (w 0x15bc56c5011891a 0x30424688071012 0x194c373841f0cce 0xa5c3344ad9a00a))) (q (q (w 0x404c31b8d78a027 0x35ca56cc6e715b2 0x30f26bcc6e70ca6 0x1aa467e8dc907da) (w 0x123420a86370d4e 0x2b643f18d792026 0x2fa21f6c6e70872 0x1a9e48d82dd0bd2)) (q (w 0x94256cc56f1649 0x7f430f4b258246 0x30415f8b248c3f 0x33f4246880699fb) (w 0xfb437386530cce 0x35e60608b2499fb 0x35e44168fff0fed 0xfb415f900519fa)))) (q (q (q (w 0x189a1f6c7c70f6e 0x14ec1c78cfd8396 0x3474510438f9a32 0x1b9c2d786370c72) (w 0x35e66b987ba9a3b 0xe3c29c4fff8dce 0xfb468e8ffe871f 0x346467e853a9a3b)) (q (w 0x34640e5853a99fb 0x18fc26b8bee9fff 0x20342d78f3d1ffe 0x1aaa1f6c3ed1a3a) (w 0xfb2265c6810996 0x27ba1f6c7b50dd6 0x347635d86b705ca 0x3a92802c4d7110d))) (q (q (w 0x2da40dc50138182 0xfb280ac63f0d06 0x1edc3e0841f2026 0x14ec6d58d8087db) (w 0x1b9c510863f0a72 0x135c68f50178b5e 0x246a1f6c7c707da 0xb7480ccbe90bde)) (q (w 0x2440fa8222a037 0x1bf47ce501d8132 0x40860a78926a03f 0x1a9269fc6831a7d) (w 0x3462811c5bb09be 0xa5a812c6a50c7e 0x1eec6b98a690ca6 0x409e1da8ace94d3))))) (q (q (q (q (w 0x3582534c6e914d1 0xf0c53e50298012 0x6e42f889f2a057 0x1a0c2dd85bd075a) (w 0x246c35486ad0d02 0x164c305502d89ae 0x6cc4f98d190b92 0x395404b460b8a3a)) (q (w 0x275c2f8820307f2 0x5cc4f98ffd0c16 0x20d46048297205a 0xdbc20f84551d4a) (w 0x1f1406082130b1a 0x107c75287c08c17 0x2f5c2f78f84a05b 0x304816902f8a3a))) (q (q (w 0x34fc356460b8c16 0x212269fc91b0d52 0x3e12818c7c3083e 0x13846f68c230402) (w 0x182c3e5864d2062 0x40ac352460b8f6a 0x6e42e086ac9847 0xccc56845c19236)) (q (w 0x17c42dd83670012 0x5cc4f9902513ae 0x302414b8d3f0366 0x115421c902d0a3a) (w 0x26226f6c4d706de 0x3f623c3c5bd0f0e 0x40c427284e3083e 0x74429f49898d1a)))) (q (q (q (w 0x182c6f68988a04b 0xfb43db86e90182 0x135c69f43ed94d2 0x26262f789f28c17) (w 0xf3a534c5cd1d25 0x4741254ded80fa 0x3a461248e909d27 0x40ae05884ab086d)) (q (w 0x40b611d8921057a 0x1cd202ec05d031d 0x12047025031823a 0x378627a8de09c0b) (w 0x39ea59cc65b1671 0xa3c6084e7b88f6 0x2d6636f8b589823 0x376a2b7c56f123d))) (q (q (w 0x1bac6c1491f8afe 0x30f63768c3c9b07 0x2da26edc6eb1e79 0x15c45274b698cba) (w 0x39a62bc8e689e7b 0x2e3a494c6591251 0xa4c7a74b8f8cb6 0x1a9e36e86a6a067)) (q (w 0x3e5a79fcf3f0fd9 0xa3c1f14f97846a 0x7860ac81e087c7 0x2f527a3c6431e8d) (w 0xf547644bd58dd6 0x3a467a48e909d93 0x22aa6f1cab91bc5 0x2d8c2e1503585b6)))))) (q (q (q (q (q (w 0x11341e383350722 0x7540a482370372 0x114429b8c490012 0x98432186ab0c92) (w 0xb6c067826709ba 0x1ba4244866e8723 0x31266348d9696c7 0x1dc2634c56d1b71)) (q (w 0x1ba47f747718076 0x36e60328dbe9b2f 0xa44329848d0cd5 0x40de69685148cd7) (w 0x305660a86391b61 0x36c61f689fd0f95 0x2afe16d84d7157d 0x19ae1f6866b0f75))) (q (q (w 0x40e62d78c931441 0x9d261ec4e11879 0x40ee17487c302aa 0x1eec3dc8d9701be) (w 0x19ae3da8db10cd6 0x36e43dc86e90571 0x409e813860c9b63 0x40f62c6857b106d)) (q (w 0x4ba6d8cdb10f69 0x36c43354b019602 0xa4c3dc466b87da 0x40fe24687ba9b63) (w 0x4022820c7cb1c06 0x246c35486ad0d06 0x1ba46d28fcaa013 0x1eda7e5c66b1b62)))) (q (q (q (w 0x41047e590439986 0x1ba438488c69f97 0x231e3358fcb0e13 0x42c2b6857f09f5) (w 0x2d646e48cea89f7 0x1fec2b9868e9f97 0x42c27d87f71f96 0x1f84400864d0db6)) (q (w 0xa4c3748e2889f7 0xafc80244fb89f6 0x2b7a347c8351536 0x1f9a36dc85b057e) (w 0x1b6c79f8573205e 0x19fc326868d0216 0x13ec74b868f0f96 0x38c227dc66b118e))) (q (q (w 0x42c2b68db10dd2 0x15cc60a87fa8d1f 0x1ba46d28e310fee 0x10e4085868f1b62) (w 0x231c27d904306de 0x1f1c33587090cd6 0x18dc321828c8217 0xc147b186aa89f7)) (q (w 0x18fc6a5466b8962 0x24145be8a210372 0x382a347c61d03ee 0x182236dc5d10b96) (w 0xff47074709838e 0x179448248c79992 0xccc2088dab0c3a 0x14746058539028a))))) (q (q (q (q (w 0x226254dc5af0dd6 0x15d40c5489995ce 0x177e74085de95cf 0x376a5bec121049d) (w 0x13cc5f1468f8d1e 0x249c7848f9c982b 0x15c1cb4927a042 0x3c260fc8f749b63)) (q (w 0x3cfe28e85ed17ad 0x2cc434181d51b4d 0xb6c598cda90d5a 0x2d437484d718e6) (w 0x1ee26d3c3ed0216 0xb6c32182610522 0x15727b1c0b518e6 0x1ba41d685f1157a))) (q (q (w 0x3c446374fcb89ae 0x37c7e5903b201e 0x18fc6d4841f0d1a 0x1ba463986370cce) (w 0x1ab42dd860b0f6a 0x3d8c37484d705b6 0x27f46d383ed0216 0x2cc445a43ed87da)) (q (w 0x37c245ac2db09ae 0x135c6bb811912f6 0x22d645a86eb05b6 0x219a1f6c3ed0f8d) (w 0x37c552497b9e02 0x27f6070841f017e 0x42a552c6e718f1 0x16ec4384b1f963e)))) (q (q (q (w 0xa544a8810a9663 0x1cda085c3ed163e 0x1f1a1f6c2110416 0x1e743e8410b8216) (w 0x1ed42c287c092a3 0x1f5c2b587d8963f 0x19ac21f4c6f96f6 0x1f6a335c41f1196)) (q (w 0x342a6d3c5710af2 0x189419d81f31d12 0x19740b985e50ac2 0x25442c187d69b53) (w 0x36a420a879d8f3a 0x197426b900b120a 0x42c00d823518de 0x405481c49518dd6))) (q (q (w 0x36a632e851d1a96 0x37c63ef85791079 0x36a460084150d1d 0x6c37589510b5e) (w 0x42c330829b053a 0x1f142c587b48537 0x29bc6038bfa8d1f 0x6c14d868e92a3)) (q (w 0x132c1d6429b8216 0x163c4088c511222 0x6c68c81d10fbe 0x16bc605851d0216) (w 0x29be62883ac8997 0x1aaa5fdc6370d02 0xcca603c5af1cfa 0x1fea628c385077e))))))) (q (q (q (q (q (q (w 0x6a6d4c7cf0b16 0x3c460858e89963e 0x16bc7ff8a850995 0x132c36e8f110a3a) (w 0x74431b8c068997 0x302c20f8d190996 0x16bc28e8539060a 0x18dc3f541d19e22)) (q (w 0x2414258861f17de 0x14e41828923087a 0xeb2265c5af0a3a 0x187426184d30bce) (w 0x30046f8841519d6 0x401a30fc6eb0b5e 0x2fec30e8beb0986 0x14e454d8321082a))) (q (q (w 0x10e430f851d03a2 0x3c442d7810b0036 0x346c60541d18dd6 0x305c3dc461f8a3a) (w 0x32ec31c864705c2 0x8147ff81f70606 0x300420a8ddb0c3a 0xafc37585af0c3e)) (q (w 0x10546568dda950b 0x2a1426589051802 0x16bc37581d11246 0x42c00d841f1e22) (w 0x1a3c00d41d18536 0x74608581d10537 0x2c9c265c4e513f9 0x3fd2491c3e101be)))) (q (q (q (w 0x3f924fecfa5126e 0x138422d833b16fe 0x354462a865516b2 0x107c37587cb0cfe) (w 0x15ac41e4a8583a2 0x15ac3f34a9b906a 0x15ac3e14b278fca 0x2a143e0810b0036)) (q (w 0x116c60d8ec4950b 0xedc18b82311a16 0x304465843f060a 0x8c600d8583083e) (w 0x2a5c2a1810b0d1a 0x2a143db810b0036 0x8c440443178f82 0x6c34685830ad6))) (q (q (w 0xc5c59387c10216 0x8c6085801b150a 0x1bac2d784d71a0d 0x2a1611881d1062f) (w 0xc14128811b0dad 0x107c3358441057e 0x151422d466b8b5e 0x8c4060866a8a8b)) (q (w 0x1f8c1108dda8cd7 0x2a1433587e70aee 0x744085801b0462 0x132e26583e08463) (w 0x19ae4828ae10371 0x3dc06a8e2311b9 0x59410b81a700ae 0x1bac6e2828f0cd6))))) (q (q (q (q (w 0x107c7c4843f0962 0x1b5e0e88231051e 0x23762c1856b1011 0x237440385771059) (w 0x38fc6268a3291bb 0x150c0db82170bca 0x107c26b8dc50cd6 0x1b5c00d81d10dd6)) (q (w 0x2a02519c2310216 0x386c542c1d102fe 0x42c00d8a330dae 0x2a6e7a18a9a95c3) (w 0x342c26584e31f4d 0x2fc54d82e9109e 0xdbc06f8ae10172 0x6c51988dd1c36))) (q (q (w 0x132e36b82310216 0x18fc5108bd50759 0x3f7464684c309a6 0x8c437584cb0276) (w 0x2a74801423183a2 0x6c2be87c48997 0x1b5e08582310f82 0x3fd2510c63f0d51)) (q (w 0x230c68486470476 0x8040334a3382da 0x1fa42b887e69537 0x6b41608e268fcf) (w 0x221c54d828c953b 0x94412782bf044a 0xc142588cb90236 0x8c420f88cb087e)))) (q (q (q (w 0x3540b6865d1ca6 0x744691833b1a16 0x2b863db80c10dae 0x1f0a593c2310f89) (w 0x2c9c085801b0ae2 0x1d641a84ae195c2 0x116c4c6803f1df2 0x2b2c1d184e3109e)) (q (w 0xafc16388871002 0x162408d8251049e 0x1fec25883b71972 0x232c7f0843f060a) (w 0x8c400d841f0d1a 0x42c36b8ae10a86 0x3c92565c7b70182 0xedc070831b0e9e))) (q (q (w 0x10fc7e88021058e 0x3e3446588a314fe 0x1f125bfc41f044e 0x3045bf4bd58ae2) (w 0x2b2c69787e71096 0x1b5c29082310036 0x3eca565c10b15c2 0x74436b8acb1dda)) (q (w 0x5946a3828495c3 0x3c4c35086a30cd6 0xa3c11a813b0a82 0x107c4c5818705b2) (w 0x1a8656586d703a2 0x8e400789611acd 0x9947fc863d046e 0x1fec2c482db0fe2)))))) (q (q (q (q (q (w 0x33ec28e8b530276 0x89464746a3816a 0xb6c3b98265040e 0x1a3406f8c430676) (w 0x2d409d8521083e 0x8c436b8acb0d46 0x81e085801b03a2 0x2a3c11282db04c9)) (q (w 0x1dce05c80df017e 0x8c4351813b0a86 0x2b2c05a82070b12 0x6c57081d10dae) (w 0x2a1442542078216 0x8c400d82070d42 0x15c43b946a18216 0x212c697813b164e))) (q (q (w 0x2b2c35080b519f6 0x81c00d81d10dae 0x2022085c10b0462 0x199a0e8c80b0ae2) (w 0x133c6bf42078916 0x1a860918fe68463 0x16ac128812d0f51 0x1b5e06e845c8d47)) (q (w 0x58a3b9c6e91a2d 0x1a0453e498b8072 0x1b9c2d7838e950b 0x1ef21c7c51d154a) (w 0x2b2e327810b0ee6 0x121c568802f17d9 0x2b4628e832511e2 0x2b862d7861f19cd)))) (q (q (q (w 0x22da565cacb0f8d 0x114a593c0c7085e 0xbe1988999005e 0x21da5bfc10b0f79) (w 0x20ba53dc67f14f6 0x93a3c5c7e90f16 0xa325f6cfc50452 0x221c3e54bfb844a)) (q (w 0x34fa60bc4cf180f 0x48c6fe87c102e6 0xafc1268251044a 0x305e2a184cf182e) (w 0xfe451d8ed10f15 0x257c28885b70b7a 0x190c7a3828909c2 0x288435485930c82))) (q (q (w 0x1e2e267865d1862 0x89414481731235 0x305c3c582bf049a 0x198414e87bd0cba) (w 0x8ec38581628f17 0xa0c144872513aa 0x63c090814d0dea 0x1a3c3e282130322)) (q (w 0x257e17583748d1f 0x150c36f86eb0d1d 0x1a3e32e8661053a 0x1e2a25ec1210979) (w 0x3640858f0f0d1e 0x1edc56580d501e6 0x1e2e2438dac8d1f 0x305e03c80cd0231))))) (q (q (q (q (w 0x21b422f83d91c15 0x1f02626c6330456 0x93c09187bb15a2 0x1947878b7f189a) (w 0x150c34780f700be 0x93a347c7b50f6e 0x1fc46268ad11c42 0x150c079806500be)) (q (w 0x42c3f987e10f9e 0x3e7409086fc989b 0x1fec0ee8bed0f5a 0x1a843fb8ae10c16) (w 0x150c3c587f10b1e 0x1f3c3f08f51099e 0x37dc1da8d2a995b 0x3be40b1830312ce))) (q (q (w 0x1bd437e87a30e4a 0x20040c781211836 0x1b7c2c5821317da 0x3dc06c8cad1efa) (w 0x1fcc7878f51189a 0x2b2c34787cf0fc2 0x23c20b1c10b0a86 0x6f4307468f8a3a)) (q (w 0x40cc0af48f1838a 0x25620afc16d0526 0xbc2444c88900a6 0x340c0d142f18362) (w 0x2fb60f981b89597 0x3f22626c20b0d45 0x19746b24cad8dd2 0x32b43e34d0782da)))) (q (q (q (w 0x340c0d98f0a995b 0x351e5d8855e9a37 0x1fcc6b2c64f0ee5 0x58c0858cad0ffa) (w 0x32b626e86a88ffb 0x359e28e813d1331 0x13ec2af820105f1 0x19743548a210d06)) (q (w 0x2b2a6d6c4d702da 0x93c4ac811b07de 0x5b4112864710ca 0x143c1c585109597) (w 0x14c2308d0709c2 0x288406a89590676 0xe2e26b84551b5a 0x14442b086191b81))) (q (q (w 0x15c270833b0346 0x18cc07b886d08be 0x1a8c72987c08c33 0xbe41818b050402) (w 0xa3417082af0f96 0x46c30c80d501ba 0x93412882250c5a 0x5b426b838b057e)) (q (w 0xee4707438b8cba 0x26341ba85330a62 0x9163168631048a 0x259c7168e071589) (w 0x306c37b87310ba6 0x16ac16082451b3e 0xc0a122c0dd01b2 0x15f406e8245189a)))))))) (q (q (q (q (q (q (q (w 0x26431f8d46848b 0x68c0ea81d30d56 0x186610d816d0cba 0x341c510c073001d) (w 0x191c11e8acb1452 0x2a6c7294ac58cba 0x170c1e681149537 0x7cc17c8b6f056a)) (q (w 0x275460b814b0346 0x9440f98bbe9597 0x15c56582bf1236 0x2a6c3e0824501ee) (w 0x5b408587bd05c2 0x242122c7c50f96 0x4141e180ed0096 0xaf46bb85c30156))) (q (q (w 0x18640dc8b6f0d06 0x170e32e816d051a 0x6cc30cc2151e15 0x5b414689d90b86) (w 0x3ff451f45c38cba 0xfbc02983670406 0x19e6918e5300ce 0x170c16e86191235)) (q (w 0x276407b805700ce 0x2b14122828d01aa 0x135c22a838b0dd6 0x4062033c65d02da) (w 0x19fc36f86a503ae 0x135c0338245910e 0x133c12240678f6e 0x58c03387fc848b)))) (q (q (q (w 0x58e7ce86a280cf 0xbac1c5c2fd0d45 0x367c18888b28b87 0x247c3b04619825a) (w 0x1ff622e8a8b084a 0x1ee2459c3bf0669 0x8ec146406780ce 0xc046724ac59186)) (q (w 0x8a41264acb857e 0x159c3238d0896df 0x215c19d85c905c2 0x197422e84611126) (w 0x17247378e78977f 0x37c77f80df1c12 0x37c1138fd4982f 0x19e03387b7189b))) (q (q (w 0x3bbc0e182a11de5 0x9cc6df8a7f03ca 0x37c11388a31ca2 0x351e063800e99cb) (w 0x14426bbc2c714fd 0x36b626786811c26 0x1a9453e83c30a21 0x36b62678dad1b83)) (q (w 0x40226e2c4e10a42 0x19c46f44dfd82d2 0x360a6f4c6370c7e 0x157c2f183ad1f4a) (w 0x18dc31f86830d02 0x68c2f28fc29c37 0x19745ba8fa50372 0x92c08d82d50f72))))) (q (q (q (q (w 0x1aa435282bf03ae 0x11546e28dfd1c36 0x14c2710c36f099e 0x1a942c987c7152e) (w 0x91c6e28dfd1c36 0x14842678e210c62 0x121c3dd4dc586de 0x372c3dd4e2190e6)) (q (w 0x2d42908dc51c42 0xeb26e2c4cf09c2 0xcac2b18e2387ce 0x1a0c340845112c2) (w 0x38fe28e86370c82 0x69a737c5890c0d 0x158468782990092 0x183c2e482051ca6))) (q (q (w 0x1f1c3e285891cde 0x1a942c982d512c2 0x14441fc8e3f0d52 0x133c28e878706de) (w 0x157c1f783ac8f0f 0x11444b0832b0ac6 0x18dc32086830d02 0x1e1c3e04d0f8a3a)) (q (w 0x38fe18b87c08f0f 0x138403380b50f0e 0x32be2438cae8f0f 0x38862678e210f76) (w 0x2d46e287871c7e 0x2dcc379478780ce 0x2d3c31f86430ce2 0x3752379c7b90ce2)))) (q (q (q (w 0x25843798a7d074e 0x36b46cd82dd05aa 0x2d426786af08aa 0xcec2e4889485bb) (w 0x1ee4379cd231ca6 0x36f216ec06705ba 0x179419d862507f2 0x197448d8b751f4a)) (q (w 0xb543dc87c7152e 0x133c70d86a90f76 0x22dc21684f885ab 0x133c2438dcb1fd2) (w 0xc5c22a86af05aa 0x2d426782dd1bfa 0x1ed216ac78700ce 0xb7661885930f1a))) (q (q (w 0xb7415f878f0f69 0x190422883050f82 0x1f1c2678a3b1b82 0x1ed476587ba85bb) (w 0x1144182851107f2 0x182218bc4cf0c82 0x1f1410983030d6a 0x1a9415f85930f6a)) (q (w 0x2d44a883170d52 0x1f1c56884e1099e 0xb7627080b505ba 0x138416e84cf189d) (w 0x3bc5df42dd80ce 0x13e64e3814d062f 0x1eec10981231d1d 0x121c3da87c50f82)))))) (q (q (q (q (q (w 0x1f1c05a88731476 0x225619583ac8f0f 0x1ee43058173062d 0x2e245df43178f0e) (w 0x40240c8817316ca 0x1ee40918065166a 0x1ed458f87c10f76 0x2b8403380b7017a)) (q (w 0x2da48044787899e 0x121c45b86450f72 0x133c03380b50f0e 0xa7416e83170f8e) (w 0x42c3de82d500ce 0xcec70a895885ab 0xb761c18381060a 0x341c1bf83051c29))) (q (q (w 0xe9438080350686 0xb7622a82dd07fa 0xb7218bcdbb06fd 0x2dc05e80b501ea) (w 0x256216ec7bb0b12 0x1e5c45b835f0c8a 0x1f1416e8787890e 0x135c05a84e309ca)) (q (w 0x1bcc3fe87c085bb 0x1f143dd80ef07ca 0x2d416e8787017a 0x32bc46c879685bb) (w 0x19c16e87b88de7 0x1ad446342dd8f8e 0x47418182eb05ca 0x84c07a81910492)))) (q (q (q (w 0x1ff63da87c50f76 0x1f143dd821309f1 0x25443fe89510f6a 0x382c4d788cc89f3) (w 0x10742a1803502ee 0x231e05a87968ffb 0x231c1d683d10ff9 0x114c45b831f085a)) (q (w 0x2d427c836f090e 0x19c26b80b7017a 0xee430444f9853a 0x2a2c7bb86b51c1e) (w 0x2b4439886fd0fe2 0x1fdc17582e51df2 0x924091811d0606 0x3bc10980f50322))) (q (q (w 0x13e43fd87cf1b52 0x1f1c03380b7017a 0xb543758b7f05ba 0x121c568887285ab) (w 0x13e637a8f4c85bb 0xdfa3fec7490639 0xb543db48c78762 0x23661748c1685ab)) (q (w 0x47469b42d585aa 0x57c6d249af8246 0xb566b282d482bf 0x25c44058581100d) (w 0x11341af879092e3 0x1e46245839b073a 0x19142178a29001d 0x1e4422684530052))))) (q (q (q (q (w 0x2dfa3c8c64f0916 0x9143e542d585aa 0x26ba51dc7b905aa 0xd0c18b49af844e) (w 0x92c4d78e191f1a 0x2f405a80f505fa 0x89c06f8273016e 0x162472882e705c6)) (q (w 0x19c26e85430f8e 0x42c3de8a3b0f8a 0x1e1c67b82dc862f 0x19c05a88011022) (w 0x32bc43942dd85aa 0x1fc23c3c4dd090e 0xb7436f8787048a 0xeb2122c067016a))) (q (q (w 0xc5c12242dd91c6 0xc14493878e848b 0x114c54988350fbe 0x20442438caf0de6) (w 0x1b7c71046f3908a 0x9a414c84dd0de6 0xc5c05b80bd048a 0x91603380b505aa)) (q (w 0x210440586df0f0d 0x19c16a80b5048a 0x19e08587bd062e 0x21ba122c2d50f95) (w 0x33c462a8b590b6a 0x1bac122867f0caa 0x1a9c45e424580ce 0x13b469883ad0fe6)))) (q (q (q (w 0x31545ac82e109c2 0x207c33f86551aa2 0x42c03386eb048a 0x19e5bf8d6505aa) (w 0x109422e42458f6e 0x167c76e42d589c6 0x3d9c1fe860f0c1a 0x109c73943178ec2)) (q (w 0xbbc0a789168de7 0x164c1fc8ed08f0f 0xeb2439c6a50a2a 0x2bd2493c3bf07d6) (w 0x10441d649af81c6 0x27064e08aa89477 0x2d45554a938246 0x942555c6a10f1e))) (q (q (w 0x2d824dfc78f137e 0xcd46774ad18e6e 0x2bd66bd83ac95c3 0x2c3e128822b161d) (w 0x2d3e263842d0895 0x2d86113815504e5 0x25f230fc5af0c3d 0x2ef4225497d8366)) (q (w 0x14e25b9c6a5188e 0x198c5b944498892 0x2252331c6370c76 0x23f65f788fd0d02) (w 0x164c22883050f19 0x35245f5478d8c82 0x2aac55486410c62 0x1aa25b9c123099e))))))) (q (q (q (q (q (q (w 0x2dcc15f8c310f1a 0x1e3626786a1016a 0x11425b9c6410895 0x31525bac53f1d5a) (w 0x55452b4b8989da 0x3e9466a81b8977f 0x16bc31f868316a6 0x17a475386d499ab)) (q (w 0x13b465e82b10372 0x13b46d142b1885a 0x33de26784d9075a 0x133c44386a70f71) (w 0x13cc39746a78f96 0x2b82397c7cb099e 0x23f2570c4cf188e 0x37c4cb48fd99aa))) (q (q (w 0x335269bc15519ab 0x74266ac1550682 0xb847d741d19a5e 0x34be06f8e791396) (w 0x229468f863f1925 0x307e2d78bef183e 0x32fc570c64115c1 0x1dca649c4cf1846)) (q (w 0x325c63d4cbf8c6e 0x408c1d64c978912 0x33be44a8cef0c82 0x32fe2678cbf0d51) (w 0x40f440585751011 0x352605a80f69a3f 0x18626a8c4f31c9d 0x13842304da9817a)))) (q (q (q (w 0x144a697c0df1a5e 0x24e44614dad89e6 0x2aa415f8cac9b77 0x3ed47154cad8f6a) (w 0x27026e0c6331b7b 0x1aa443b82bf0b26 0x362a4e0c67f0246 0x3cf42e58ad90302)) (q (w 0x1fa44e088408303 0x73411149c1905e 0x37563388b3e9b8b 0x29364e6862b1499) (w 0x37f64e6862b1091 0x38d25b9cb730d51 0x19643dc4e1b82aa 0x164c30485c91322))) (q (q (w 0x3b6c306487790ee 0x3cf24c8c5cb1e7a 0x2cfa6eac9cd1baa 0x2a4e5558a930c82) (w 0x2aae57d8bad0231 0x48c5548b0f0f1d 0x17341a388828f1f 0x48c5b387ee95f7)) (q (w 0x7b42ed4b0f8236 0xfc72d45db8d6e 0x1fc259fc45b08ba 0x7a45e64b6799f6) (w 0x2eb66348a570e7e 0x2f3605e80b70e01 0x2412710c325072d 0x8d414782d9179e))))) (q (q (q (q (w 0x115c2a842d98cb2 0xa3c1c84bcf8c5e 0x28860368a209c6b 0x14bc08d83051189) (w 0x146435585931b22 0x36462b587c0918b 0x38fe3fd85890fe1 0x1f14727c5890f75)) (q (w 0x1a3c09d82449cdf 0x8c637582309ce7 0x1da24b7c34112dd 0x190450c4ea78762) (w 0x198458388c50236 0x1e343e04a198a32 0x30043da87b70dd6 0xc144b787ba8f1b))) (q (q (w 0x2dd68128b749d5b 0x1ed45ba8ead0f85 0x339c69a863f0c82 0x3004267878d0b5e) (w 0x2aec3808f288f1b 0x295c75e83111796 0xc461d885191d86 0x35fc3758c490f19)) (q (w 0x32b23c6c4cf0dd6 0x29ec5f487cf044e 0x31a43ef85c90cfe 0x1f343ed87d71eb6) (w 0x31a63c684cf0fa2 0x2702649cc930a29 0x1eda188c82f0622 0x1c043a8831d0246)))) (q (q (q (w 0x63c0c881570042 0x2d041d883110426 0xd040328db512de 0x2dc74843118216) (w 0x201c10986a11526 0x31a4188880b0fc6 0x3124267878d12a2 0x21ce33f88728623)) (q (w 0x1edc0ab81211d61 0x1f1410989c90322 0x1944b78b410762 0x42c1a08db50f6a) (w 0x1e344a883110a42 0x306c3a843118f76 0xc4662483108ea3 0x1f6c3eb8aed0fbd))) (q (q (w 0x19458781908faf 0x1f141098661106a 0x1b7c1a089510fae 0x3a3a4e0c78d0622) (w 0x381c1da8acf038a 0x3d6c1f28f3d1992 0x1f1410989c10b96 0x254434683410fae)) (q (w 0x1f5e18886df0f1a 0x381c4e0cec71e81 0x16642cb8aed0aa6 0x204428c85cb0302) (w 0x1f5c3e8880b100e 0xc4436f878d12a2 0x18341da873e8303 0x57410887251e7a)))))) (q (q (q (q (q (w 0xb9417582e91c56 0x381c314803d10ce 0x172c6db89cb0aae 0xd043ed87df07ca) (w 0x55c0108eb08faf 0x2d044e4819107fa 0xd046da806512de 0x42c3eb87c50426)) (q (w 0x1f5e29086df12a2 0x1dae39f876b07fd 0x33243edc3b51d92 0x172c1098e071e7a) (w 0x1f4440588111527 0xc4436f81810fae 0x6063e1878d12a2 0x182430685970ed5))) (q (q (w 0x1dae3188f068623 0x381c79e87db0c19 0x34b41ce47d78b96 0xc1402b8b4f0fb7) (w 0x121c091856f0322 0x16642cb89c0959f 0x3cf457689e31c0e 0x270610987ef151a)) (q (w 0x172c6ea8c950c19 0xe740248392951b 0x21cc54687ca961f 0x121c26787c50426) (w 0x2a363c687c490e7 0x270416d80cf1431 0x21cc36f84cf159e 0x84c3c681811b4e)))) (q (q (q (w 0x20d24e0c7b5151a 0x1b7c54689c11526 0x369c0c0836f10e6 0x2bd2439c7b50f1a) (w 0x121c1928b4f090e 0x30a432086a50b76 0x21ce43984cf0302 0x1f1410987d70f95)) (q (w 0x369c3da88730dbe 0x1f0c0c0836f0f1a 0x1e365418d2e8303 0x18d4392822b0de9) (w 0x1ace78386b302ba 0x375a3ebcadd144d 0x285c5138425123e 0x204457d8a5704da))) (q (q (w 0x3122439c2e91082 0x84580491f8dd6 0x30e45968303037a 0x33c44438593057e) (w 0x84479e49c1899e 0x381c1a68e2b1d42 0x172c5768afb13c6 0x39e250cc2eb05ca)) (q (w 0x295e06f82e91a22 0x1adc1a6862d1b79 0xbac17289e31106 0x116c6c68dc09507) (w 0x16aa546c54f08c2 0xd343598e2b017a 0x1ad44f18883179e 0x1ace17582e50a32))))) (q (q (q (q (w 0x3ed46c680d911fd 0x2cd44c688e50bb2 0x2f46cf48e58d7a 0x2042472c98d11ca) (w 0x2f2247fc6eb19ee 0x3ed447f8db51b52 0x23fe118872f044e 0x1e3648f878d0fdd)) (q (w 0x1bac11882e311fe 0x23fe35385191e0e 0x1bac1188e510f19 0x1a9a3c6c6a711fe) (w 0x29ec3f283ad0562 0x20d448f84d9110e 0x1bac267872f0f1a 0x109c7da8fda8563))) (q (q (w 0x58a353c45d10da 0x1a9c06c86fd01de 0x2a0c5468555069a 0xbac172851914ae) (w 0x405e85c282c7 0x58e52b86b302c6 0x23942e1c4e1189d 0x2dc20b1c163099e)) (q (w 0x31243db46a780c2 0xac40bf81630dd6 0x23720b1c7c10302 0x1bf20b1c1630462) (w 0x93479280b7017a 0x27c411382fd1f6a 0x220c1a68e1c8463 0xd3423042b193c6)))) (q (q (q (w 0x109c6e746b381ba 0xe2e05e838a8e5f 0x1e3611580b702c1 0xd343c6838b0561) (w 0xac628c8f071106 0x137416d80cf1189 0xd046da8e9a8717 0x58c26582308f1b)) (q (w 0x1f961c587e88463 0x8bc6eb849b0c69 0x1d2437884270de6 0xd041d780210632) (w 0x34bc53e8c39165a 0x42c67886df0b26 0x2bec4f884cf0a32 0xc641c587ee8633))) (q (q (w 0x121c57243198fca 0x190433f88730fde 0x58c26582310632 0x17245f487b88463) (w 0x5fc36f8a7b0562 0x58c26584cf0302 0x1ee2158c2310f96 0x133c44387b705b2)) (q (w 0x8c415882d98f96 0x34ec04a42318302 0xc0c10287b917d2 0x29ec61182bf1b32) (w 0x19fc67886df110e 0x39443e582b1899e 0x1f9218cc23102c6 0x2b4c4f8867f1382))))))))) (q (q (q (q (q (q (q (q (w 0x109e2438ecc8717 0x1f5c270838b1022 0xe2e26780df1a62 0xac44008e350fdd) (w 0x5fc11883190716 0x1f040b184cb0302 0x5fc50c87c48463 0x2c8c7f842b194ae)) (q (w 0x278c5ab834d0622 0x2bec5768f5b1c0e 0x5fc15887c50b96 0xd344e542b194ae) (w 0xac43e0431181ba 0x6040b184cb0462 0x133c47e8d3482c7 0x167c79e42318dd6))) (q (q (w 0x38ac39282110e7e 0x155c01e815d82ba 0x381c1a083e51396 0xac617582e50b96) (w 0x30a218cc5cb0e55 0xac418c438b9a9e 0x272c35a84608563 0x3e6a24dc0df1cf2)) (q (w 0x272c05e842507be 0x31344f88c43142e 0x167e6da834101be 0x33c436f8b310cf9) (w 0x389a33ec4cf1082 0x36dc18882110c62 0x2fa446185c910ee 0x221c53d82bf0f72)))) (q (q (q (w 0x36d429084cf0dbe 0x1cae1148a9c8d6b 0x167c33e86b50f95 0x33ba2cfc17f0462) (w 0x121c1928b4f1bf6 0x167c26786df0f76 0x167e3e581630302 0xc2e185806106fd)) (q (w 0x389c3cd82fb1321 0x3cf217dc72b0df6 0xbec10882c70392 0x154c318862910ce) (w 0xbee2e5872b02ba 0x9341b882a50e21 0xc11580b7014a 0x82c8138966854b))) (q (q (w 0xbee17d81ab8356 0x224c1a38457054a 0x330c0bf85211396 0xa962e58e070622) (w 0x172c703834705f5 0x19f6175815c85f7 0x18a4800886709ca 0x1cac17d85570aa2)) (q (w 0xc4470382a501b2 0x167c66187c50b96 0x8c4290817f0d1a 0x1bd2152c18102c6) (w 0x13a46eb877f0616 0x272c230842507be 0xd0406f89f11886 0xb6616c82fb9b6a))))) (q (q (q (q (w 0xc2e3f18f151021 0xe2c2cfc13b0f6d 0xb6626782d90616 0xc2e6578b670fc5) (w 0x33c3f184171c41 0x272c07b833b00ae 0x2cd40ae438b816a 0xd1c22c81ab1e06)) (q (w 0x19f20aec5cb1c0e 0x400443384e505ca 0x5742ab85510c52 0xc44703830b0716) (w 0x295c3e285cb0562 0x5fc34682a505b2 0x58c11884cf0a42 0x28843ed415d8302))) (q (q (w 0xc946148b4f085e 0x8c40ae81d1090e 0x1f0c0c08163099e 0x19aa0b1c24502bb) (w 0x58a0c0c90514b6 0x6ae0b180cf116a 0x58c26782db180d 0x39fa118c15d11b2)) (q (w 0x1ee2152c28f0cba 0x58c11882db19f2 0x5b415241ab8356 0x58c06781aa8463) (w 0x1aac29b82648357 0xac616d8162854b 0x1ed40328ec10321 0x339c58389510236)))) (q (q (q (w 0x58c26786610562 0x1eec0b180cf0356 0x21940fb81a28563 0x3c4b081b91452) (w 0xb6631e8239046e 0x133c68782db0549 0x58c09d8fb305b2 0x14741588d6716a6)) (q (w 0x58c067815d0356 0x34b41af8392854b 0x2f845a780c9001e 0x58c0a284cf090e) (w 0xc9429c8e730b7a 0x6ac28e82a50d1e 0x198c333415d82ba 0x58e374848916c6))) (q (q (w 0x6ae278848108dd 0x38a2152c28f0341 0x309a158c2932066 0x380a16cc1230b0e) (w 0x11ec237430b8906 0x35407b43118856 0x198e2f18a648717 0x10fa33ec41d08f1)) (q (w 0x16cc0a3468f91ea 0x1c460a78ece8d6b 0x16a23a4c5931339 0x18bc22d47d78772) (w 0x18223f2cbcb07aa 0xd9a3f4c5950b02 0xa242f1846913d2 0x9ca436c55f0ac6)))))) (q (q (q (q (q (w 0x2dc05e87111586 0x1540bc4873844e 0x2b5a43bc55f0aba 0x9fc2af48878dbe) (w 0x2316261850e9127 0x2396319822b1c91 0x11ba47ac0550519 0xc3459648fd86aa)) (q (w 0x247e78086b891ff 0x74e29d81d31a31 0x23f6277848111f9 0x38dc4a8cb9b001d) (w 0x12042028355174a 0x13bc5f1496189de 0x191423749918902 0x278e32b8da09383))) (q (q (w 0x23124f8c4130759 0x195c0d54a1989d6 0x288631b8ac68357 0xdaa52bc00901d5) (w 0xd84686436b88d2 0x3f3c22d4a5b8bda 0x4ac2984a7b93fe 0xb2c1618e0e8257)) (q (w 0x195c2788f188a63 0x29963278a649507 0x2a367b080551ee9 0x30aa549c2cd1d25) (w 0x42c3f94a9d819e 0x1e8c2d64ac78fea 0x80470f45ad8e6e 0x1d1e0d981730e8e)))) (q (q (q (w 0x338a567c2c90605 0xa44814ad78526 0x18b43a485409207 0xb24128824d0236) (w 0x2b76164824a8e93 0xb6616c862f1d49 0x302a572c6ed18f1 0x124c22d4af58b5e)) (q (w 0xedc3a64b01884a 0x2c8e1dd8e408e9b 0x278a442c88509cd 0x12c434d49e389e2) (w 0x2cc6182852d08a6 0x155a5a7c4d51955 0x10fa5a9c15b068a 0x13344fc4b678846))) (q (q (w 0x2dc64ba843e93f3 0xb625e5c2ed16ad 0x166c42942d98182 0x3ac23c4853860e) (w 0x154c5e08550979f 0x18b4348824c9783 0x26ae27889aa8d23 0x275c2af8e0313d9)) (q (w 0x104c28a4be18c9e 0x2fa62b48a4e97c7 0x143a603c4cf1925 0x2a72611c4eb0982) (w 0x251465d4a9d89a2 0x1b5a4a2c67305d2 0x12dc37e842509c6 0x1dec05e80c1016e))))) (q (q (q (q (w 0x2af655e83668daf 0x14ba624c03901ed 0x120c23748c99192 0x166c34a4c4d8ca2) (w 0x214e25a885298d3 0x324e05c80bf0df9 0x158c2ae81fd0bf1 0x32ae0328e62992b)) (q (w 0x3e82656c4d10895 0x338e4a182cd0252 0x112a673c64f1731 0x3b5422d4cef8916) (w 0x13bc6404cf1884a 0x343e2758c8099ef 0x1a1434389fd1a19 0x1b9462a85e10c7e))) (q (q (w 0x3436315845e93fb 0x2402462c6df1189 0x17444ff4d119ad2 0x18ac4a34d2f9e2e) (w 0x2dc37a4d358d2a 0x35a61ab8b9c9a9f 0x10f24d0c9a11551 0x16c3c6488d911a)) (q (w 0x193c4ca478d80c2 0x198e1b08662932b 0x14e26ccccd51021 0x84c5734da98b62) (w 0x36f61098ace95cf 0x30e26e0c62d140d 0xfcc2384dcf8b2a 0x3fcc5cc4dd587de)))) (q (q (q (w 0x196c1b089dc9bf7 0x361e2668d8693bb 0x43a70ec51d0f65 0x40a710c0a70156) (w 0x10bc5cf44a38946 0x38a61138adc973f 0x143271ac58f1d1d 0xb7c08c4e37890e)) (q (w 0xec418e42df8222 0xafc31788c8863b 0x3f8a464ce9f0882 0x13ac66e4e4987f6) (w 0x1024376850a9ce7 0x1d2429588349cff 0x6c465830504a2 0x3a4616480c1108a))) (q (q (w 0x38da264c4c90899 0x3242264e3789a2 0x6f41284e93885e 0x1b945954e9b837e) (w 0xe9c1f58d689657 0x31626b4c55d192a 0x22262cc3a909aa 0xb2c7df4ead8406)) (q (w 0x2f9c57b85d10586 0x387a758c5810426 0x1d1e234874713da 0x3af628c857b0aa9) (w 0x30e26a2cd450a21 0x16662cc8f3d037a 0x14ec29e83c71205 0xd9461b4903827a))))))) (q (q (q (q (q (q (w 0x3b0681589ac986f 0x183a762c22d0e21 0x2af2107c58d041e 0x1474532855f00aa) (w 0x24f255ec64f1ae6 0x3b262ae855f00aa 0x286e4ff8a1b08b5 0x6425fbc40f17ed)) (q (w 0x196c3314ecb8236 0x3b3e2d88c0c8cc7 0x331e5e98cc706d1 0x1bda756c3f51d59) (w 0xd9a76dc06100b6 0x217276ecf61151a 0xfac1f3885d90d2 0x27de2e589f69dff))) (q (q (w 0x3c0e35586110d51 0x3a783c01f1215 0x7f42b14f0b9ff2 0x17e432d835b0a3a) (w 0x13c444345f58bea 0xc8c03f83ce910f 0xc8e32b8b1080ff 0xc8a20cc419193d)) (q (w 0x1aea191c5e709ee 0xec1a945db8bb6 0x10f2588c37b0706 0x318a788c0bf1572) (w 0x39c1444c6386ca 0x3a78ac65f047a 0x31de6418c77014e 0x1bba29ac1c30a69)))) (q (q (q (w 0x13442864c838d5e 0x326e3428c9a9e33 0x3ca644a85b1079d 0x23ea26cc6dd09b1) (w 0x19fc3698d330402 0x311c63b8b848dbb 0x17e247dc42b08fe 0xf241994c478402)) (q (w 0x1c0c752402d805a 0x32e2381c30d0b2a 0x6640ce85630712 0x353a1c4c64f0a3a) (w 0xf4c3f24c77817a 0xabc0e68bec8fcb 0x25043168a92839b 0x3d740f68e8097db))) (q (q (w 0x138c703884d0bb6 0x1e6c2d34d338ce6 0x13443c545a78df6 0x12fc1d084b88f17) (w 0x19741af8f448973 0x23a621a88e8897f 0x157a479c43511e5 0x98413d88c3188e)) (q (w 0x353e11a865d205a 0x8d4130827f0165 0x27cc100828c9e83 0x353a7a1c65d02e6) (w 0xabc1d6836714c6 0x19743d9828d07de 0x6d400682350a3a 0x2a4219842f0c82))))) (q (q (q (q (w 0x9826a7c435015a 0x3d1e11a82af04f6 0xccc537ca6f0b89 0x95c29e853b078e) (w 0x19748168a4905a6 0x19040da800b0a3a 0x10d40568433085e 0x3d1c6a7855e9e9b)) (q (w 0x147432e80a91e9a 0xeb453183669a9f 0xa341f789ed01ce 0x1a2400687b30abe) (w 0x353c325893f056e 0x6dc32e851d046a 0xf1c5374f47836a 0x96c508853d0a76))) (q (q (w 0x3d0406480a71492 0xacc34482b71e8e 0x353c32589ad0d06 0x8d428e865d036a) (w 0x75c06282648193 0x5cc0dc81410a76 0x26b606482350a3a 0x1b2c29d85b3188d)) (q (w 0xa2432581b904b6 0x29c0548f43051a 0x1ecc1f780c9046a 0x197428e89ad0abe) (w 0x14ec0eb82648153 0x24446924a498282 0x31441c3850a9223 0xea42538ddf1202)))) (q (q (q (w 0x2444377868b0942 0x39c05683670c96 0x1fac5228f430522 0x2a452481b91312) (w 0x26b43d9855f07de 0x1974005800d0192 0x290a054c2350a3a 0x3260a28fed1422)) (q (w 0x9940dc843714a1 0xd9c50885b30756 0x240a28fed0a76 0x3c0c6be8538870f) (w 0x17e448285af202a 0x157c02983631e86 0x197425f81770f66 0x3c28e8d4b046a))) (q (q (w 0x241413244a18152 0x3fb44ec8a111e86 0x8d428e84a1028a 0x1f7c2c788108943) (w 0x171416981b89223 0x28441978a4904ca 0x3fb41c3853d0a76 0x27cc0bb800f028a)) (q (w 0x147432e855f0aba 0x3ef21c3c0a9046a 0x17bc461902b120a 0x352c2508dc30cfe) (w 0x12861c382350a3a 0x5145a284bf0665 0xea42e289010a76 0x197449f864b086e)))))) (q (q (q (q (q (w 0x128405482350a3a 0x3a4d6c3870bc2 0x14f40188a11097e 0x8d428e81411492) (w 0x184c28549f38152 0xea419985390c22 0x192c21b84a5093e 0xa44146848f056e)) (q (w 0x1ecc4f4805313da 0x147432e84bf02ee 0x3c1c380a9046a 0x27cc4d681b90152) (w 0x129424f850a935b 0x1844309864b075a 0x123c2e282b30bc6 0x2844148832f04ca))) (q (q (w 0x3fb4064853d0a76 0x19740dc89ad028a 0x12841c382350a3a 0x3fb41b340c993e6) (w 0x3d0c3d98053001e 0x147406481730be2 0x3261c380a9046a 0x10b444a8da90759)) (q (w 0x14c14682b70c96 0x6e411a855b06ce 0x32428e8b69180a 0x3a15bc5e30cba) (w 0x12860bb8387828a 0x1284252c999001d 0xadc2b184a182ee 0x1974064851d0152)))) (q (q (q (w 0x3c0a284a4856f 0x1474250855e894b 0x128632e80c90152 0x50452484470a79) (w 0x27b436588c30c96 0x1ecc0298f43051a 0x8d428e84a502ee 0x128432e80c90152)) (q (w 0x12fc7f6800e8193 0x147425080c9056e 0x2a425240c98152 0x163c1bf42b78a3a) (w 0xd947a244a180ca 0x178c2e246138cba 0x99429d83ad05a6 0x3c0188b45065e))) (q (q (w 0xe1c29e40318a3a 0x27cc0dc89530062 0x19742b1855d02e6 0x184c15b80a9046a) (w 0x1712018c51d0192 0x192c0b987eb0d3e 0xeb44a984310372 0x14ec508832f04ca)) (q (w 0x27cc00781450a7a 0xadc05482350cba 0xd841ad851d0c26 0x24c2018c0c90062) (w 0x104c04b40a98862 0xade00d87be8193 0x28f2169c68713b5 0x42c3ea438781d2))))) (q (q (q (q (w 0x42c3df469f8fa6 0xa323e9c7bd0f67 0x3872498c64b0d96 0x6e24d6c00f02ee) (w 0x32e44c48137158a 0x20408a49db8cba 0x230c08185bf16ea 0x27a414188cd0476)) (q (w 0x225426689db053a 0xc428e865d091e 0xeb41b2835f00a6 0x3ffc04748cd82ee) (w 0x8ec0dc85bf03a6 0x2f5c21b89891262 0x233424486e31f92 0x5dc018851d0cba))) (q (q (w 0x14c0248365075a 0x233600789ad009e 0xc465c8c651819 0xc4701829c935b) (w 0x24c6e2886093e7 0xa0c11d82f50206 0xefc1e489f313d2 0xeb40bb865d135a)) (q (w 0x13c0298049119a 0x218601880d3001e 0x26b632484db0895 0xa3446185bf1819) (w 0x19744308895135a 0x14c46683ad02ee 0x22544ed4861801e 0x14ec09b8ff4919b)))) (q (q (q (w 0x276c49883c70476 0x10dc729851d0cba 0xd940298861119a 0x218600783ad02ee) (w 0x5dc32e836318cd 0xf341e48c0c919b 0x27b40db868a9263 0x276e18688ee935b)) (q (w 0x18041ef849311f1 0xc0c35d86b903c6 0x2854339899d0776 0x103c1ce48f98592) (w 0x5743de440f863e 0x30346d78af493e7 0xeec47b4a458b5e 0x19cc50a86970d62))) (q (q (w 0xf7c33986990926 0x3ea247bca67109a 0x33b44414a518c66 0x151c13a488394aa) (w 0x26aa537c0df1cf2 0x3edc13949ab8cae 0x108c7524ac584e2 0x1c6c38f86f11926)) (q (w 0x1b725bac05b00c2 0x1112632c4d70dbe 0x2fc37b4c679e22 0x1b62676cf6b0172) (w 0x31f6338862918fa 0x2bc67258af11d01 0xb2c18181c10d2d 0x24b41da8d529a9f)))))))) (q (q (q (q (q (q (q (w 0x37c13a474d8e9a 0x1340fd81789aa7 0x15742b083f70cba 0x369e6d38ff69afb) (w 0x23121b5c05306d5 0x135c62748c589da 0x325e3748c96989f 0x225a65fc6e9197d)) (q (w 0x10c46874897890e 0x32b62448cac9a1f 0x17026d4c4f71dfd 0x160c5f944df89be) (w 0x2fce0058c588b83 0x30d24b7c57b12dd 0x13dc42e4c358ae6 0xb4e31f82d290bb))) (q (q (w 0x2f8218cc5730631 0xc344464be18a3a 0x31662b98fb8911b 0x2aaa6d7c65d0ab9) (w 0x19744364aab819e 0x1e36032878c90db 0xc5a6b4c64f1ad1 0x30446443178b1a)) (q (w 0x7ae06381ea9193 0x26404881f50111 0x203c2bb883a83eb 0x36466c887c29b87) (w 0x342a6e2c4151655 0x10fc1db80f70ee2 0x1f0a3b8c8cb083e 0xf644854bd597aa)))) (q (q (q (w 0x342c3b8884f0006 0x228c0c28ce49bbf 0x6c060822704e6 0x3bb43a4418581be) (w 0xb7a776c0c11d03 0x1f2271eccb51c7a 0x3746ef4eff8216 0x232c1db852b11ca)) (q (w 0x252c79c8251049a 0xdbc00d82c90182 0x304454a452b9dfe 0x132e26580d501be) (w 0x12cc7788c831bad 0xc1421e84b1096a 0xf6403a8417072e 0x342c427833b09c2))) (q (q (w 0x10e422a8a910996 0x1984085841f0036 0xe5e295829b1dfe 0x1e0c27488d90f71) (w 0x10f425a84b30e82 0x342c42783d9083e 0x9d417e86988997 0x382c54780410c5a)) (q (w 0x2a0405f80b90876 0x132c1828fb30fc2 0x150c42783d902fe 0xdbc685833b1a46) (w 0xe5c295829b1dfe 0x9d417484e88877 0x378c3a080410f06 0x2e841ec84b50966))))) (q (q (q (q (w 0x2fc05c8cfb1096 0x148400d841f016a 0x132e09d884f1a16 0x10fc62083b71bbd) (w 0x10ec3f384cb1196 0xdbc20f801b109e 0x1484295829b1dfe 0x110c67d443b872e)) (q (w 0x212c09d8187051e 0xc47e344438fce 0xa6c29580df0886 0x3c2a14dc3970036) (w 0xa6c3db4397847a 0x211a14dc52b0876 0x10f47b587ff11b2 0x342c19d83491ec2))) (q (q (w 0x3c8460d841f0216 0x16443ba8799017e 0xdbc29085fd02fe 0x6c14d80310a86) (w 0xc144658fb3060a 0x139439f43499f66 0x110e27689fc8877 0x132e59581931ee9)) (q (w 0x6163f781851001 0x42c7768fdf0ffd 0x3bec271843a8a57 0x1fb43f0867307c2) (w 0x614295843b8216 0x16443ca814d02da 0xdbc29085fd02fe 0x105426583490a86)))) (q (q (q (w 0x29ea295c01b0536 0x1ffc37c8f6b09ca 0x42c21d80c112ca 0x18b44b146f9883e) (w 0x35406e8fd1051a 0x1edc060841f1a16 0x3c2e4823b0136 0x394c25f81b90676)) (q (w 0x1be45b48d230cba 0x16443ba87950a3a 0x6c29085fd02fe 0x211a04dc54306de) (w 0x1dd63f786f99d22 0x4f4265852b0136 0x42c330811b026e 0x26e1a4829b082a))) (q (q (w 0x132e0858aa70ee9 0x61462984430759 0x14742a186610996 0xa6c04d8e610692) (w 0x42c77687fe8137 0x1e5404d83490876 0xa6c2fe817f0b22 0x150c1b7801b0a42)) (q (w 0x26c21d80c119ca 0x5fc2c887950692 0x6c290829b0bfa 0x18d20c2c54306de) (w 0x342c17080d517f6 0xd2620f867314ce 0x394c19d85c91dfe 0x614691816d0cba)))))) (q (q (q (q (q (w 0x16443ca87650136 0x17f41b7801b02fe 0x26e2a185210536 0x1de20c2cf9f1fb1) (w 0x381c33983491df6 0x10ee20f845b09ca 0x116c70384e5030a 0x150c290841f0216)) (q (w 0x172470e833b0062 0x61632e851d0abe 0x110e21e8f07087d 0x132e14d84150a21) (w 0x392c06a88ad14cd 0x396c0c482251a16 0x8400b85910c6a 0x1e4c3af87a50002))) (q (q (w 0x1cf43b0873f1216 0x19cc77d841f0036 0x3c9c7258ec68a57 0x18d404f80c10e66) (w 0x14ac3af87a51196 0x1d043b0873f0eba 0x286c27184e5053a 0x53477f86731df6)) (q (w 0x9a4018865d030a 0x17f41b7841f0cc2 0x14742a185210536 0x23647cc41858136) (w 0x3032295c8cb030a 0x150c59f8e8d0b26 0x30323b2c41f1e5e 0x62235acf130d6a)))) (q (q (q (w 0x7740a68737037e 0x3a5443b855f0546 0x1692308c5930c22 0x51c0dd8e250b92) (w 0x18d435a86110a82 0x8400b84cb0b22 0x12c43c9875f0022 0xe943b0875d1216)) (q (w 0x138427184430e7a 0x6c29583050eca 0xa6c20a85fd06de 0x26c28e85430a42) (w 0x3cbc0c286731df6 0x61608587c9083e 0x3b3a265c3571af9 0x242c465452b8642))) (q (q (w 0x1ac22c8c003013e 0x1ccc154c2a90546 0x1d7c3d286350b22 0x1d843a0873f0eba) (w 0x150c14d85fd11b2 0x19cc77d8f2f0922 0x132a308c41f06de 0x2cfc27083ad0bc6)) (q (w 0x150c14d841506de 0x107c79786731df6 0x3a340e38d328997 0x3cbc30884cb1e72) (w 0x614121852b1dfe 0x148414d85fd083e 0x26e04d851d0a86 0x3ce47468bc516d9))))) (q (q (q (q (w 0x61620f83a10966 0x14741d68c530f95 0x7c443b44cb8136 0x132a308c6210abe) (w 0x2e22265c29b0a56 0x3a42310c6e50d0a 0x1fbc08588470cc2 0x26c14d84cb0c42)) (q (w 0x34f479046b18062 0x379c3c4843f0c5a 0xf646eb84e9096a 0x211c20f83e11a16) (w 0x1ad640080df0216 0x132c24886210d62 0x1ad204dc29b0136 0x29bc49144cb8922))) (q (q (w 0x1ee4358c01b05d2 0x14841b784cb0e67 0x1d063168de68997 0x37946ce80bf0ee1) (w 0xf8400d8547069a 0x14421a6c0df1a16 0xa6c3728415098a 0xa9a265c4cb09da)) (q (w 0x13146d142a78dee 0xc1473e85108ecb 0x16cc61981cb0a82 0xaa411947719186) (w 0x1e9431a8eed0b22 0x1d8439f875d0ebe 0x3bec7978233874a 0xdbc20f883d0ce6)))) (q (q (q (w 0x26c290829b0bfa 0xaa626582690922 0x1cf44f785311abd 0x16963ae85a50bb2) (w 0x4ec67d8ffb0a81 0x164c3da87b70eeb 0x3bb42d282cb1d2a 0x6c2bc85210bfa)) (q (w 0x107c79786731df6 0xafc2c98e948b4b 0xa6a3bac1870eea 0x124415484cb0b4a) (w 0x16942a289fe8b4b 0x1f2c154841f0036 0x1b4a154c10b0f92 0x196434284ed0ee2))) (q (q (w 0x107c26582a90dca 0x29aa154c29b082a 0x61435a44cb9186 0xa6c2fe836f0dca) (w 0x20f22a2ceff0a42 0x61404d8801069a 0xdbc14d85fd0a42 0x33441d6434d9dfe)) (q (w 0xa6c5fb82a9069a 0xd3614d82210a8a 0x2e413987411ba5 0x342c5408547017e) (w 0x37c20f801b030a 0xdbc1a687cf0fb2 0x26c290829b0bfa 0x1484399434d9dfe))))))) (q (q (q (w 0x1ac21a6c34d06de 0x3efa2a3c52106de 0x9d414f8695029e 0x164c0dc8ca31a9e) (w 0x187449c82e103e6 0x13846fa45a58daa 0x33442f385a48d6b 0x15146f886b5075a)) (q (w 0x342c27083d90a8e 0xaa414d841507c2 0x1fe406f8eff02fe 0x26c00d834d0af2) (w 0x26e04d87c2869b 0xeb2265c6590995 0x30cc2f381cb1cc2 0x72e20a85b31272))) (q (w 0x106414d45458996 0x1fbc4b981868833 0x3bfc2a3c6611d22 0x17ac5fb83ac8b4b) (w 0x1f7c2d28419042e 0x15e41a682a90536 0x20cc01b0136 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(13,66527433515093),(17,114361021612165),(18,846777897163235461),(21,98967322140813),(22,116561655931021),(23,8449626720235536687237),(24,127008962437301),(27,3837138962656239214599),(46,3837251556495415623687),(51,1139537711398051893),(63,8707854109071898124421),(77,8449514075811375407189),(78,88255274563518880117227524),(80,155037179535383),(84,9335160511064878801074),(87,100067639189659),(89,7748447747163028619411),(100,112711754170504),(112,47832917008403),(132,995409876858552456),(133,16979255381),(146,3837377684775725506565),(149,3984965149814423920645),(153,10773389486384832880644),(156,846777897163497605),(159,101167217877125),(174,139102516093015),(175,9187518997881305768086),(176,34638173454356),(177,9335174022963339632840),(192,9445872497403442348197),(193,572017632124248084),(194,37783064384039669004410952),(195,1031427681043259561),(207,1810638),(210,508966138500735024),(213,1148536116573970630),(215,8523301086745326813319),(216,220455974060076),(228,490925348289396781),(229,77380661380307277961568429),(230,12819341489),(232,1080990367828877417),(233,8707894651362471116941),(240,468430989786751023),(243,30239925592079),(245,8117540287063462060179),(250,936861981587079302),(259,1153058410315030729),(263,4169450593403479105577),(268,1085481871150792844),(280,1040435979809628329),(281,1403860959534962038455838635740672368675078746820068311094),(288,69825297047590),(290,139103724535895),(302,136905372393641),(321,855785096552431766),(325,9076653869361651949718),(333,1080974419608395861),(338,6752323579278615953572),(339,309510702520629225838648279044),(340,8449595184586408255573),(341,727940178971597763232290635782),(344,631424684191034964569100369974),(347,117655865196629),(348,140754199961781),(349,9445881518899099820187),(359,4575067281746565644332),(361,9408970008105223291046),(362,69825095983126),(364,454910296507981865),(366,9224371956932157210771),(367,9298149904035225960588),(376,4648863265240792809516),(381,4649047937566741438519),(389,17114800343),(392,1108007568553976006),(394,27203967239142594794635270),(395,980486898678163469707078221865),(396,4685981958110806876222),(398,11953940565911451246596),(401,1148557009375387855),(403,990910679573143685),(411,1026937276696404133),(420,40877472962378112397180133461719687238),(422,8449514109347755122773),(437,1035947224730230935),(440,88255274419400942389723140),(442,572024230469156911),(451,8523364137141049639047),(452,75264155698207547941265545),(453,10133602312),(454,571996610465446166234165280937),(455,626472924403044530714580517032),(456,139102516609205),(459,69823915596854736243204230),(466,224306412503116),(494,38387453479846891496267846),(496,51682885673015),(497,9408699765738161119380),(498,572019280922140745),(502,224857711657009),(519,8892303538159263228040),(524,633902075353174308262374989909),(531,122060556378313),(532,14757823148216879308818),(541,334868258507801496757699671339953147256902),(545,247615816471723975772100722760),(548,8707894651365222981845),(551,972894631594926228),(563,1121523314164293758),(568,999917878962077846),(571,118211393167510),(587,1810556),(589,4685941425714160517175),(592,544975691784421417),(593,121508518387858),(594,8449626716384896630918),(596,122608030015634),(604,191323345494100),(606,5963285945831363350983996258435077),(607,1040455772226904199),(612,986407079945846932),(613,9445881516150320717996),(620,1148557009375371469),(623,1153060606586601646),(636,2109623154869799301617614323761156),(637,1130507972356915350),(653,222108194734179),(658,970576426671532297112518983686),(659,3726688205987186515988),(661,1085494519158907081),(664,38388006886672702141603886),(666,3984965149812410785837),(674,633902378027477223261332906167),(675,42207633991108964084392394261099372629),(676,1819524076835577909),(684,619042261483807790925434208406),(688,130857387475110),(690,495452590638030889),(695,463926291520200745),(712,2028463815869511285277479353606163),(716,4686017992406457950253),(719,125905424130100),(723,37480832969673354212917292),(725,55528894341140),(726,37480722248663321169739820),(736,4464566976134219612168),(737,139104395952223),(749,110621398517234025747955790),(751,38085258954455229361668140),(762,76775645059170552631640265),(773,140754468774062),(776,4990069521537040648312524694274216),(777,1040455773166428295),(780,3837377671029682503685),(781,42706561148373901544179663888843186345),(783,76473450461726243993059496),(784,140203907670235),(817,1085494519158989007),(821,9445872497403442348204),(830,9076798001593164415059),(839,414377898989232148),(840,563017579627978772),(847,1139528367697362984),(848,633901772789241148365995319316),(849,3726512548007116963846),(851,468429891483254789),(856,38387859335238111206113335),(857,56631157776391),(864,1157563659545469103),(865,9482775003198496850098),(874,1153061708313116862),(875,122408425127858525367083029),(877,314470926228392185669124931588),(878,9445881522749001416924),(888,213856219611140),(889,51682885427219),(890,216055242866692),(891,218254266122244),(892,76776087821504084867457077),(893,213858904293420),(894,222652312633348),(895,3318039),(896,224851335888900),(897,37783101295547712356818964),(898,2656511300495478931460),(899,1153054010657964239),(900,4169459613796068098093),(901,12483657775),(902,3173083187703512612868),(903,3320765255823988736044),(904,17531453724441157293981700),(905,2875675),(907,3318043),(908,3350811),(910,3252517),(912,3350821),(913,3186983),(915,3252519),(916,4612172457768235868181),(917,3689614556259667820550),(918,216057927548972),(919,6308945939),(920,217707194990636),(922,222105241501740),(923,224854020571180),(924,69827176136751),(925,14905230450026009223186),(926,213861052039244),(927,216060075294796),(929,3837386691973973729321),(930,9408947493957323702462),(931,5152326320369854208270711832109222),(932,1031432075196407828),(933,3252549),(934,4686036001855420047430),(935,3318085),(936,178676478173188),(938,3252551),(939,3285319),(940,3318087),(942,222657145061452),(943,218259904036963),(944,217709342736460),(945,224307217989731),(946,140203907596507),(947,722988418703555085364703068164),(948,504452641725202508),(949,468430990323638319),(950,3318097),(953,139104933036245),(954,567031853027434068035802669138),(956,3763586205431351590988),(957,3318109),(962,3318111),(963,571987392802971689),(965,17181614281),(966,31435871780660139847499785),(967,2109620688057955812204622354128902),(968,75264155657681749908463764),(971,1139527817203187846),(974,1026930677478531177),(980,18135842856281024290144260),(982,18135842856281025699545094),(983,68915560935102388437680265),(984,8892362086603417518213),(985,16980295765),(1001,16980295892),(1003,13429734148748914237484),(1005,981903479513055368),(1010,468430991934496847),(1012,4612194985665198686249),(1013,9076883578784056729766),(1022,14315123807345938309124),(1060,463922444504809545),(1062,69827377741886),(1063,51682885672982),(1064,95118830026900),(1065,563012081533165641),(1066,4612194980716322824228),(1067,69825297276990),(1068,46733271195701),(1069,46733271162933),(1070,77380661366789332052598982),(1071,3837386676579804168214),(1072,42374010715946587046437488984683856004),(1073,314454301432251563378183651334),(1074,130857387319462),(1075,572024230469492798),(1076,1153061708313116883),(1077,990911774722244748),(1078,4888632711090518013833922097856678),(1079,140202699505868),(1080,17114587340),(1081,119988027666791615414214677),(1082,34088551882774),(1083,74357719596934550942761128),(1084,50583374045204),(1085,9408839395470833500310),(1086,7969952822025367494789),(1087,1035932930072174726),(1088,1153060609405583580),(1089,7423673912400549873440004898406470),(1090,427891448395448396),(1091,9408979020254428192974),(1092,616563963369094323335022846103),(1093,4464621033075656753200),(1094,3837377681477190885412),(1095,9076838540038265970854),(1096,8523368657784919367830),(1097,74357719596934551144161431),(1098,1031444175731146949),(1099,117112082899145),(1100,9445881522749269713084),(1101,1148536115969572999),(1102,69827176415287),(1103,1112492474403037332),(1104,1153058409979543753),(1105,30240126828564),(1106,9445872508951536042172),(1107,140754200223928),(1108,7932928714643804070023),(1109,103366442524819),(1111,990910679707459732),(1112,141304357945456),(1113,1026935627428962436),(1114,1139536062198382740),(1115,1139529467276443796),(1116,972890232944377992),(1117,105015844151461),(1118,1153060609002676412),(1119,1071983718196240553),(1120,222854899770652609344622968838),(1121,140200551833772),(1122,140204712878296),(1123,3837287601237500936200),(1124,633901772789241148368143024181),(1125,47834460618772),(1126,9408879933364500881543),(1127,139102919516314),(1128,9445872498505303064781),(1129,382843355748802580),(1130,140204444410040),(1131,140754468667600),(1132,127002116546615),(1133,1040451374381867207),(1134,1035953272043544681),(1135,1144045712428294318),(1136,9445818464105330745541),(1137,1126021967399051411),(1138,247613700187344257582085865478),(1139,7932928714643804045462),(1140,9076816019291618295955),(1141,972894631259349140),(1142,69822679760934),(1143,3984965149814021595204),(1144,508963937866588197),(1145,9076816018189959184531),(1146,74356280566225577106915463),(1147,4686036006255144190012),(1148,572025878998401077),(1149,1121518367771648213),(1150,1108003719927685321),(1151,3984965150914137202761),(1152,9298240002969432588484),(1153,76171182104325590422462597),(1154,139100905971886),(1155,76171182104325592368906373),(1156,32989040255012),(1157,30226466255621554296102916),(1158,554002134774620196),(1159,828762948898160788),(1160,9371846801737359761513),(1161,1139536614974398628),(1162,4058752127206357917734),(1163,34088551882790),(1164,114362967769224),(1165,16980091054),(1166,13825794191),(1167,4685968447862754230310),(1168,9224412492627606724791),(1170,3837377660034230853670),(1171,131406270963909),(1172,9408965508355497320620),(1173,1139511873076895877),(1174,69827377856604),(1175,69822679785510),(1176,127008962617485),(1177,68725181440053),(1178,8855464076159572877366),(1179,77380144857956366622785709),(1180,1153054011731607725),(1181,77380550699847784177729740),(1182,833265998501306502),(1183,140204578291884),(1184,68727664943149),(1185,563017031214342189),(1186,572025879736582199),(1187,454914145604223049),(1188,130300517498972),(1189,68725651447861),(1190,74659618924862195027583140),(1191,247606748421128088847904817158),(1192,7969930299079226704006),(1193,9076816018191838306482),(1194,8412616117598292582454),(1195,563017029805252677),(1196,1040455772025577641),(1197,81919790981188),(1198,846777897297813668),(1199,69827176570927),(1200,118211393167543),(1202,46732935602212),(1203,572019282331631663),(1204,1121496924677243028),(1205,68726724927508),(1206,554002134774620228),(1207,463918595274473513),(1208,1080989268317118505),(1209,12685058222),(1210,68725651431484),(1211,563000536661000252),(1212,4169419070955336572998),(1213,38387564232378275183706150),(1214,12819284141),(1215,1121499673590669445),(1216,828761849185280148),(1217,46732801359908),(1218,1121499673590669476),(1219,1121500773102297238),(1220,1148544913941913775),(1221,10847144912193109417993),(1222,69825297104947),(1223,76775866424604137023193254),(1224,140751918457033),(1225,30240126844950),(1226,1121523315104096440),(1227,391851654179504150),(1228,1031448573777313925),(1229,819754649997467782),(1230,68727664902197),(1231,454903698095939622),(1232,4612140932571314167849),(1233,563000534983155732),(1234,1031445275444158597),(1235,9224480046622218576019),(1236,563017031214735452),(1237,140202162692246),(1238,76776087835077566113988807),(1239,391843407506776071),(1240,125352715100269),(1241,69827377741879),(1242,1121515618052923526),(1243,136905372541112),(1244,140752388227165),(1245,114362430898309),(1246,1031448573240713380),(1247,4462664967279476049690038114787364),(1248,9076820523440800456902),(1249,1153054011731779789),(1250,1153054011731583152),(1251,468414496642506790),(1252,508946893288841254),(1253,4058752127208035762198),(1254,572024230469492830),(1255,136905708413112),(1256,136905372786872),(1257,1144046259566682280),(1258,17047216301),(1259,1121523316177813670),(1260,14362534021),(1261,3984965149814021595209),(1262,1040450275608510671),(1263,1108005919353659590),(1264,972895730301067411),(1265,140204713033943),(1266,136905708085432),(1267,8412562077158187901096),(1268,9076694401758298259591),(1269,846777897162416149),(1270,1144046262788087982),(1271,38387490413869084560539692),(1272,14631444686),(1273,139096341798996),(1274,572019281996062758),(1275,4685981958661636407358),(1276,1153040266158514377),(1277,1153060607324954825),(1278,1148550411634589865),(1279,69827377872990),(1280,1153054010255270095),(1281,140751985574093),(1282,140752186966231),(1283,563017031214735420),(1284,4612194982366663966756),(1285,69827377741871),(1286,9076626847213795205143),(1287,136904701575352),(1288,8449626715836416032917),(1289,8523251547150365376687),(1290,69827377725500),(1291,463922444504735766),(1292,1153060607526371543),(1294,1035937873579024425),(1295,819750800968704151),(1296,1130522268155822230),(1297,8855473099851636269140),(1298,8855401035659521876039),(1299,463918595878494230),(1300,1108012517093875847),(1301,77380661366797577248817318),(1302,1022420481855627428),(1303,6936804533563708219540),(1304,1153060607324954812),(1305,9408879910273145995433),(1306,986407080079966358),(1307,1148536666665304214),(1308,1040457422433992870),(1309,132505782591694),(1310,8523224525002509566087),(1311,110512730914952),(1312,76775866172376166591283348),(1313,8449437547608159715461),(1314,76473450461726246140805320),(1315,9076626847213997645974),(1316,8449626698792509481108),(1317,8523368653936024158343),(1318,455617247499249269109257125975),(1319,4685981960860727042096),(1320,391853303447052295),(1321,9408668240540769550486),(1322,544992186539229222),(1323,100065692762245),(1324,1080961229026295973),(1325,1148544913740849359),(1326,8892371093802672259207),(1327,96768231571591),(1328,1121500773102297223),(1329,1085493419445952713),(1330,1121527164602982598),(1331,69827377872958),(1332,34156250045217882449068076),(1333,77380661402831873436532908),(1334,309519165997544756919897989124),(1336,1130533264211607716),(1337,633901773564567414845756317716),(1338,125355601207437),(1339,136904701452472),(1340,140202699604172),(1341,69821590973803184872153170),(1342,77380587633869427754893516),(1343,32989040254996),(1344,391859900516728852),(1345,140204712845502),(1346,77380587588826833874542796),(1347,77380661434359819607163062),(1348,14647106647829904506884),(1349,14647138180724011745284),(1350,1148550411634647175),(1353,562979093835259945),(1354,8855464076159304409142),(1355,125357748330601),(1356,1080989268317249641),(1357,76775645023141754001875113),(1358,14430150837),(1359,117657878831238),(1360,9445818455310043119823),(1361,1148550410896343247),(1362,1139547611097522392),(1364,454896551270432809),(1365,68916889244802979571605672),(1366,563012082606710825),(1367,6936791013411460145173),(1368,105015105650824),(1369,1076457079709991048),(1370,68916889132204192324452500),(1371,4612172464368527310884),(1372,3136320334185749331972),(1373,31131979875570177766735876),(1374,77380440005868694814818518),(1375,9445872501801690243240),(1376,752158315597078564),(1377,218256749289476),(1378,88859811125191751070040070),(1379,1139528367697477686),(1380,8412688192242479177875),(1381,76473782453516197484429373),(1382,34088551858197),(1383,68723637919792),(1384,33854018585804027250196524),(1385,4161200147),(1386,1117018059497611305),(1387,9187518980837935972488),(1388,486445391383175204),(1389,8043627195131824849036),(1390,68723033915428),(1391,139105000169660),(1392,76473819383089774087209160),(1393,990910679573217461),(1394,136905372786904),(1395,508963385493471268),(1396,9335025395928628043977),(1397,8117540287063797440645),(1398,572019281996062790),(1399,34155991781788153232621605),(1400,2576143351784017050432535127269420),(1401,454910296977907753),(1402,1139543212379906212),(1403,572025879736918076),(1404,76170739305852197136924732),(1405,4169432591651232735311),(1406,990910129817329812),(1407,68725651243067),(1408,51133398310982),(1409,9408965508355497582782),(1410,69827176046639),(1411,9150431836806961201300),(1412,191323345494095),(1413,1040453574143418569),(1414,68727664844845),(1415,972891882211803271),(1416,807168341448901064183173947460),(1417,1139542110049312935),(1418,4685941425713019543593),(1419,118209782145156),(1420,563007134804648013),(1421,8389361723),(1422,563007134804615245),(1423,125355600846953),(1424,468430992672219143),(1425,490943492714561614),(1426,454896551270359060),(1427,139102718173331),(1428,105007051849766),(1429,1148550411634475184),(1430,486445941273698372),(1431,468429892825489444),(1432,534854477731978009061391564837),(1433,33853944789819433645621292),(1434,8523595835),(1435,3837314625581896466439),(1436,1071983720276877513),(1437,468430992873545735),(1438,990910129817288852),(1440,468418346611163177),(1441,4612172464368527114300),(1442,108312969494662),(1443,37782769240639187515318308),(1444,74357461157846294518423702),(1445,468396903785209861),(1446,468429889805295621),(1447,122060287877321),(1448,972895727079120967),(1449,4058752127207096115207),(1450,468429892288651341),(1451,69826370846779),(1452,1148557009711145167),(1453,9408979020803646873781),(1454,3320796782122099712006),(1455,68725181653069),(1456,463901001746030614),(1457,139104932765880),(1458,222105241526313),(1459,50583239294995),(1460,1085494518957400239),(1461,7969961829224622252167),(1462,50583642480708),(1463,32989308690452),(1464,563000536660934676),(1465,77380587498748243787415740),(1466,1319610221861609481),(1467,8523368657784785150088),(1468,68916741670855888258367620),(1469,1035953266741813289),(1470,238718270792957957),(1471,16980279383),(1472,74357129233564152391712914),(1473,136346421878869),(1474,1121517267924459668),(1475,8523287566048020906046),(1477,1130504673687797908),(1478,9076798001593969074199),(1479,8523395679381877997718),(1480,981902929958609095),(1481,68915708509054978114142356),(1482,117110136283270),(1483,68916741666347340694356100),(1484,74357461319984127709347974),(1485,972891882211819653),(1486,68916741666351189388239046),(1487,972894630655205523),(1489,1080995317645164735),(1490,8191327264457543311495),(1491,8523395679932774531204),(1492,1148556459619680463),(1493,959367887847833774),(1494,2555860939762476901350322098241609),(1495,140204444623064),(1496,1144046262788169902),(1497,140753663394008),(1498,4021863141561068068946),(1499,3837386691975651647561),(1500,4612154448320548937801),(1501,549493036985049138),(1502,1067478469435760772),(1503,3800484190580187258921),(1504,807170154911494033511581073480),(1505,277331515718200808123054522372),(1507,68726255427661),(1508,255033179546539802133392408580),(1509,69826370822199),(1510,224853684822022),(1511,609133602644441523650286469254),(1512,130300517253180),(1513,1148538315999994054),(1514,131956831363177),(1515,1148554810150936802),(1516,1076486768202145926),(1517,121510330745036),(1518,14832804046),(1519,119859250946199),(1520,75264487748623469211140262),(1521,140752254075085),(1522,572025879736934494),(1523,4612194985665400447024),(1524,4685981960860659916848),(1525,1139548160853377244),(1526,563012079385419817),(1527,9445872513900143747292),(1528,4612194982366663966773),(1529,13758529669),(1530,572013781216305193),(1531,9445818459157327061168),(1532,1067410293070250052),(1534,508963389319012425),(1535,572019281996005438),(1536,1035937876733272169),(1537,247613700556333164107648778244),(1538,1085493419445756077),(1539,77380587588826833606058184),(1540,140754200355000),(1541,129757876101284),(1542,129757876101316),(1543,9076770979996407218326),(1544,1040432131384615062),(1545,9187519006128649724039),(1546,1153061706836598985),(1547,1040401338749927479),(1548,572019281391935567),(1549,224855966539780),(1550,28413077566733106960474116),(1551,77380587629366377950445736),(1552,9187518998432739565764),(1553,1153041915627364565),(1554,77380661294714143680905388),(1555,3837377684775725768740),(1556,1031445275242807497),(1557,120960709206164),(1558,544758000001881679439592751252),(1559,1035925232349929606),(1560,1153060608667197628),(1561,1153054011597332656),(1562,4685981958111545188425),(1563,8523368657785120546951),(1564,508966138433806372),(1565,12147925126),(1566,136905372541023),(1567,1153054010657923273),(1568,52232909922324),(1569,47834259308599),(1570,9224480049372071608498),(1571,1144046262788145343),(1572,21441953300487),(1573,9445818455310043111625),(1574,1121518367436062918),(1575,16980517086),(1576,954878033323925636),(1577,1148544913740783817),(1578,9445881521099398504670),(1579,8449437547608025669798),(1580,4685981958110806876182),(1581,120960709157065),(1582,1071983720075550921),(1583,1153061708312993982),(1584,1153061708514320574),(1585,8523368657784918950023),(1586,140204713099486),(1587,3394583758416938303494),(1588,563017031214661709),(1589,8449581680390569533588),(1590,8523368657784315347080),(1591,1035953269896061033),(1592,1062975420436652196),(1593,139105000169653),(1594,9076770979996205965462),(1595,216057591799814),(1596,140754200355032),(1597,1139547609218302100),(1598,631423777164660360175984369734),(1599,69827176546359),(1600,9076798002144061571207),(1602,628947897750357090497287733383),(1603,75264155684704446714396840),(1604,16712081623),(1605,1121523315976626311),(1606,1139543212245663908),(1607,69822679760918),(1608,69822679785494),(1609,222656809050118),(1610,76775866424604137023455430),(1611,139104932765844),(1612,9335137999112780685444),(1613,633902378211994207992644591822),(1614,633902378359608698477062373582),(1615,1153054011731607721),(1616,81917643235378),(1618,8892303534860459868296),(1619,139105066508434),(1620,1130525566757953671),(1621,382846104058011670),(1622,136903493566660),(1623,1031445275242733716),(1624,990910679572709523),(1625,77380144857966262831538351),(1626,138554573168781),(1627,8449581680389965119635),(1628,127008962543780),(1629,69823015346224),(1630,1148538865957093530),(1631,139104932765884),(1632,1071983719337238694),(1633,69824827285557),(1634,1135039063399170237),(1635,5172623584951930333818784113606856),(1636,508967238012370985),(1637,68726725247029),(1638,75264155698215245596508328),(1639,139104396026037),(1641,103364428988549),(1642,463918595274367017),(1643,9445881516149381390512),(1644,4990042282019735149658621567631494),(1645,623994323798635246088541937828),(1646,9076798003793396162710),(1647,8449559153044570308740),(1648,1085486270942576776),(1649,563012082606710829),(1650,3763527634444456624148),(1651,75264155684695099590377606),(1652,7932955736241568268438),(1653,1148557009375502556),(1654,4612104899927212204038),(1655,9187469457737461080260),(1656,563009333156831302),(1657,8523224525002509721750),(1658,30829748465705265861550086),(1659,9076770979996205965447),(1660,846777347407683732),(1662,633898146602641133520477913256),(1663,51682885427238),(1664,13758578836),(1665,1144046262788145329),(1666,37783101313563761207640132),(1667,69823804974946435258982534),(1668,8523251547150365376678),(1669,47834460635158),(1670,67625804152854),(1671,1108005919353659527),(1672,9298240002969432629444),(1673,1148550411634393254),(1674,38386715538020300621275180),(1675,140754200477909),(1676,8707894651362471149736),(1677,345766766479607484551960406334024570699908),(1678,38387896242240906133602348),(1679,1080990367828746281),(1680,727940178971584252433408524294),(1681,1040457421293019305),(1682,139105066926284),(1683,37783433377475084505653318),(1684,1842018980395655174),(1685,110016271317446433922424869),(1686,14631444681),(1687,4686036006805034360880),(1688,51682885484599),(1690,4612172462718655832137),(1691,463918595073040425),(1692,563000534513369133),(1693,131957436235919),(1694,391858251249369095),(1695,1153060608197492910),(1696,463918596079820822),(1697,4169432591651031146543),(1698,9445732879214299815996),(1699,117107988676740),(1700,9999400968),(1701,1139536614974202029),(1702,136351858475049),(1703,68727664525357),(1704,140204712976591),(1705,47832917008422),(1706,37783101318059662709833774),(1707,139104932667576),(1708,9261373532570748764310),(1709,140204444663992),(1710,17114800312),(1712,4990064567660894311008860789604486),(1713,69219342056131922356371588),(1714,139104932913365),(1715,1040457422299537541),(1716,42208039780443430966429943704715862214),(1717,1148554810352263394),(1718,9076653871010986516646),(1719,463918596079820855),(1720,136903694672041),(1721,140754200477897),(1722,1153060607592603709),(1723,30240126902292),(1724,140754200477768),(1725,140752254075087),(1727,1153054010523689161),(1728,954875284611965093),(1729,139104395829424),(1730,139102651064468),(1731,1153054010255253709),(1732,468407899102953508),(1733,544996034964398118),(1734,544992186538844167),(1735,9224493560170953719986),(1736,126459139006569),(1737,4612231016111485501508),(1738,112713163833498),(1739,139104932913353),(1740,76774168810668620150923305),(1741,77380587588826833874288788),(1743,454892702778163205),(1744,1148557009711120606),(1745,140203907596508),(1746,140754199961769),(1747,1080990365681393769),(1748,9445881502405955821775),(1749,1153060606586691772),(1750,1153061706836607183),(1751,1071983720075411639),(1752,936859236700815369),(1753,5839044627),(1754,56630687899667),(1755,4058752127208774099017),(1756,391853303446970388),(1757,77380661380312225092722871),(1758,563012079989465129),(1759,47832446959624),(1760,563012082606768179),(1761,9298194951023394496617),(1762,1148550411634417840),(1763,139103053758670),(1764,16980353230),(1765,9445818455310043095241),(1766,54432000286740),(1767,563012082741321764),(1768,9371972902526926135401),(1770,1076479072627450006),(1771,567505785891438668),(1772,4169432590551519699012),(1773,1139543212245459120),(1774,66498779337646440900501652),(1776,1148538315932745878),(1777,2535548814156867580247910194921476),(1778,47832447107091),(1779,563017029335531597),(1780,1130530511204114494),(1781,37783101313563761207377956),(1782,1062970472298815684),(1783,2535581007851702181247616450461702),(1785,1148536116573946006),(1786,140753663410381),(1787,508963937866604583),(1788,139102651064516),(1789,74357461319984127709347991),(1790,4685981958111276752969),(1791,68727664771117),(1792,999917878961823879),(1793,17114800344),(1794,127008291610825),(1796,572017629976780822),(1798,382851053470777349),(1799,38386900045993434027507756),(1800,4464566973385440542788),(1801,1786065),(1802,1022438075987951764),(1803,1139547611097129129),(1804,30829305680793252013326340),(1805,4058752127205888040982),(1806,1040457421293019302),(1807,8781690611767021191318),(1808,103364227653772),(1809,119860794851527),(1811,247606143699950350403966746630),(1812,68723168157732),(1813,17531416839961858464342022),(1814,572017631654699070),(1815,623994323798635252136325742724),(1816,1153058406153371702),(1817,9445872508952139899081),(1818,544975690307805220),(1819,122060086575305),(1820,454892702778335252),(1821,828759099802173573),(1822,9298240007367076249748),(1823,8855337975369738035254),(1824,418884249006489676),(1825,549710667369995835210221011076),(1826,4686022496006420889679),(1827,572004986935435337),(1828,4575301488171192819785),(1829,13503521126143398363185),(1830,139104261497021),(1831,109959283875945),(1832,47832917008437),(1833,1071983720276615337),(1834,963883583378350217),(1835,81917307691044),(1836,3837377660034230853640),(1837,30830929165428868883472390),(1838,463904850171043881),(1839,572025879736934462),(1840,1085493418036633764),(1841,46732801130504),(1842,572025877991907383),(1843,37783101295547712356819004),(1844,4464575966839121977352),(1845,4685972946511357853718),(1846,9445881521099197178046),(1847,131954818097257),(1848,954875284611965077),(1849,1108005919353659542),(1850,140752388268240),(1851,391851654649405462),(1852,47833453936695),(1853,139102651064453),(1855,9187564038278109397199),(1856,8449171783546856448020),(1857,1112492474403037348),(1858,224854221955118),(1859,31131795439656287464644612),(1860,1026913082138091605),(1861,161082346160172),(1862,68726725238869),(1863,468414496642506788),(1864,76775939698111790896029749),(1865,990910679572979859),(1866,69827377856572),(1867,454911396825079828),(1868,572025879736934455),(1869,29140346839060),(1870,68723168157716),(1871,46733808074805),(1872,34156176249234388490338350),(1873,116004651442196),(1874,454910297112125460),(1875,504452641725202501),(1876,255033179546553315131432206357),(1877,2140070035821533782020),(1878,16040190086),(1879,68723436593188),(1880,314474553079768622339805528105),(1881,454910296508039221),(1882,314465485176787228646323568644),(1883,68725584339012),(1884,563005484866117705),(1885,572013783632502857),(1886,3800484182883404423206),(1887,46733271146532),(1888,9076816015442857910427),(1889,4464575992130506661895),(1890,16624611785777595736539140),(1891,8523726907),(1892,74357719596934551144153265),(1893,743151116342337544),(1894,122060556402889),(1896,508966138500743209),(1897,62126568210473),(1898,68726725271643),(1899,68726724976693),(1900,1153061708313116735),(1901,218257957208073),(1902,77077913371533560258347208),(1903,1153060608667254845),(1904,9076653868811761819798),(1905,27203708975711765798461486),(1906,1787940598146211846),(1907,37783396483986388941447241),(1908,68727060545581),(1909,508967238012370989),(1910,1031393039983747125),(1911,47832446869511),(1913,30829748429675369062522886),(1914,4575301494218842415152),(1915,4612235519711716900941),(1916,222109872152620),(1917,563017029469773901),(1918,37782916742520988477333554),(1919,8322211925),(1920,554003234286264358),(1922,2287666511357753499685),(1924,9408924972111030116527),(1926,572024230469492791),(1927,47831507435527),(1929,135805055565988),(1930,968375087236694163),(1931,508963938873499696),(1932,122060287942864),(1933,40133650972679),(1934,15089900570890291265540),(1935,52232909922372),(1936,224855832305670),(1937,441403896880578610),(1938,222105577119788),(1939,14905212434527920979986),(1940,4888627757517009094939016997478540),(1941,572025878461669447),(1942,558497487125069900),(1943,572025877991931983),(1944,4612176966317813178388),(1945,1085486270942593220),(1946,68725651497020),(1947,69521204585161854402232454),(1948,68725584339004),(1949,8389492795),(1950,4686017992406793510960),(1951,1148554809681158351),(1956,468400752277233669),(1957,17114833077),(1959,77682892790150197620842646),(1960,29140078370836),(1961,1837538475210555468),(1962,4021858607171692167176),(1963,127006881923183),(1964,572019281391763503),(1967,34156139369251540314693640),(1970,9408695262138332397718),(1971,1783487578738401321),(1972,13429788191944442880044),(1973,1783494178157273166),(1974,76473450452714097404715028),(1975,5704687637),(1976,9445881521099398504638),(1977,3320805789321354469380),(1978,1148550411634647206),(1980,4058752127206894788649),(1981,17249050736),(1982,1157564204669861942),(1983,1148557008704356527),(1984,563003834994483255),(1985,567505785891422279),(1986,17114833070),(1987,69827377356839),(1989,77077839584549018143350918),(1990,391858251249393671),(1991,468426593351049284),(1992,14315123785353289572356),(1993,1085493419445690537),(1994,1085493417432424617),(1995,9445881522747390468275),(1996,819754093932625941),(1998,222105442885678),(2001,3136216737647807332357),(2002,132503634845865),(2004,391858252457369607),(2005,38388006967739144836055093),(2006,74356280539203979342659716),(2007,1153061707239112815),(2008,5071218964876397398796687138766994),(2009,1040457421158785193),(2010,55528894382125),(2012,38387564205356126590017558),(2013,9298240007367076315284),(2015,37782363340203724858834988),(2016,8892285521561394913412),(2019,12214525975),(2022,255033179546521786635035754500),(2025,1139541013222342862),(2027,30225285519868054475153412),(2028,4575197900981179891732),(2036,1085494517682479270),(2037,508966138500743229),(2038,1031448572972146821),(2039,140754200355017),(2047,8707894651362471190696),(2054,9224371956933029675195),(2056,140204444623049),(2057,454910297112125493),(2059,76473745654667421163258044),(2061,9445881522747994513591),(2062,8855373998672353263752),(2063,2250741493062791380996),(2065,1153060609606852813),(2068,4990064567660894311008860789604485),(2072,14905230449475850674213),(2074,139100570427539),(2075,1153042465517404361),(2079,16711884872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c0cd8d6d1f49 0x196453c8e6117ee 0x72c46187b50a8a 0xd34154829b0832) (w 0x64e00d809b0af2 0x85c0b2828f18ad 0x1f7c74885470fde 0x26c2bc81930dca)) (q (w 0x3bfc14d801b0cc2 0x3bb43db409b869a 0x3bfc04d834d0eea 0x6141194193883e) (w 0x3cbc3398efb0a42 0x15e43da41cb883e 0x9a400d81930396 0xa6c2fe809b069a))) (q (q (w 0x110a04dceff06de 0xc146d841939df6 0x342c19d88cb01ee 0x6c04d8d908397) (w 0x6142948b6c8467 0xaa600d84b31d1a 0x23e44ce85a31df1 0x2ed4496434d8ce6)) (q (w 0x238449d44198886 0x2674161873a8887 0x3c9a294c6731d2a 0x16a40e081c51d7e) (w 0x18d42c885290d26 0x1cf43ae875f0f36 0x3bec20c86b11ed6 0x107c1548f2f0ce6)))) (q (q (q (w 0x28c0e541c18036 0x3a2204fcf27013e 0x25643dc41cb8136 0x2fc7b98d0b0676) (w 0x18d428b85231196 0x236420f8bc71e5e 0x299a20cc6730036 0xd3477c809f1c96)) (q (w 0xaa439f875d0f4a 0x2f1c20f8f2f06de 0x236420c8673161a 0x17f41b782a90a86) (w 0x72c119829b082a 0x20ca04fc10b0f92 0xdbc085809f0382 0x150c04d829b0bfa))) (q (q (w 0x7c42af409f8466 0x70632a863f127e 0x138446183e10fed 0x24e40e08c551cda) (w 0x20d42f086e51656 0x27c04d829b082a 0x3f1c42741cb8466 0x315473684e11186)) (q (w 0x17843728b2b0382 0x1f2c119829b082a 0x3e0c621434d813e 0xaa420f880107c2) (w 0x2f1c1b7829b0bfa 0x72c085809f108e 0x1fbc09a82a48397 0x72c10e816d1d22))))) (q (q (q (q (w 0x42c3308dd1108e 0x8cc04d829b0036 0x24e204dc34d013e 0xd3404d85e10dca) (w 0x26e14d84150466 0x188449c84091475 0x1b4a04fc6e50bc2 0x6a40be887f0502)) (q (w 0xa434284ed0346 0x10441998009075a 0x3e5409b86270812 0x300446e821d0b66) (w 0x27e37281b3013e 0x26c00d85770f75 0x3b7454b417d8f86 0x26c22a84f302fa))) (q (q (w 0x3c2449f417d8036 0x27f462a86d50f3a 0x327a0d4c6e50bc2 0x1b940d48c010836) (w 0x6c04d809f02fa 0x1d941d6409f8872 0x27e0be809f0bce 0x27c37284110a21)) (q (w 0x39bc04f84d502fa 0x18d204fc01b0136 0x4ec6b1417d8ef2 0x6a0d4c51d1f66) (w 0x17241a441cb9cde 0x348c729865d0676 0xc5469488ca8467 0x138c11987f1074a)))) (q (q (q (w 0x107c53d8efb1e5e 0x3bfc11586310c5a 0x1be2119c16f006a 0x10ec77f42818216) (w 0x394c32e833b0b92 0xa6e29085431a46 0x29ec152c4e30eb9 0x3bec31a851b1c8e)) (q (w 0xa6c3f887ff0ce6 0x198408582810466 0x5bc2908543083e 0x29ec79782a48467) (w 0x19cc77d86350a36 0x148477f8543083e 0x27c119822702de 0x1edc04f87cb0136))) (q (q (w 0x2404d84390352 0x4c0c487b48467 0x7a4140c6f7003a 0x353c5688af10ec2) (w 0xd42a182e918fe 0x138c0be822d0ce6 0x19cc53d8f2f1df6 0xba40708543083e)) (q (w 0x203c2c787dc8537 0x72c2fe829a854b 0x148400d810b054a 0xa0214dc09b0466) (w 0x138c116876115e2 0x26cc63f8d4f11da 0xa6c0a68de505d2 0xd42a181cb0bfa)))))) (q (q (q (q (q (w 0x107c79786731df6 0x42c04d8233054a 0xc543e842818036 0x2d9413581888537) (w 0x1d746858021002e 0xa6c2c78e5b1bc6 0x12cc0be822d045e 0x150c14088cb087e)) (q (w 0x19cc77d8521006a 0x26c11982a51e5e 0x62620f801b0216 0x9ae3f880310fc5) (w 0x163c3e780310f99 0x3a04152428184d6 0xa6e00d82810216 0x1eac2ed84e30749))) (q (q (w 0xa0414d8d290553 0x19cc77d8f2f0312 0x150c0e585fd083e 0x26c11982a5006a) (w 0x8cc488801b0216 0x2a5c04f809b0036 0x2a5a0c4c09b0036 0xc52119c01b0136)) (q (w 0x12cc685817d0146 0x107c465843f06e6 0x28e00d85831df6 0x26c22a8d070f71) (w 0x1ed4119851d0312 0x107c7d4801b0b1e 0x9aa0bec09b0f76 0xe946218f211d02)))) (q (q (q (w 0x19cc7978efb1cb6 0x17f420f8811030a 0x14842a1809f0396 0x61604d817d0466) (w 0x107c79786730145 0x28c79082a88147 0x3bec20f8f2f0a86 0x5f40e585fd0ce6)) (q (w 0xa9a051c1850136 0xdcc0e5c0bf0172 0x20046218a81067a 0x163c05187df1a0e) (w 0x6c20f8455030a 0x14740c4809f0136 0xaa204fc17d0466 0x27c3e440a39ea6))) (q (q (w 0x15dc3e1409f8216 0x26c3dd809f0036 0x19d424986988137 0x5f60858814813f) (w 0x27c20c2c6ed1765 0xf3a0c4c5151af6 0x9ae04082338b72 0xa0626b82db0231)) (q (w 0xa6e005800d00ed 0x14f2152c6731351 0xa8413842a78652 0x147444742a38546) (w 0x13c464042a98cb6 0x1bac61843498cae 0xdce0638cb0869b 0x51409d8c510c21))))) (q (q (q (q (w 0x302c28e865b0aba 0xa54507413b981a 0x200457687f6879f 0xa9675882a487c3) (w 0x205a10cc41b0431 0x384a20cc10b02ba 0x135c21dc515140a 0x148e32f87f88a37)) (q (w 0xda2294c5ad0c0d 0x142c654846f081a 0x10363208637074e 0x27fa2a2c3d91e55) (w 0x6e21ebc3d707aa 0x151e323823b1f26 0x16460da81b70445 0x7b60f281ed0aad))) (q (q (w 0xc761c0831d06fd 0x24fa2d1c5871cb1 0x172c2b245a58bde 0x138c27283148bb7) (w 0x18461b38c948bd7 0xc9a358c575149d 0x55442f46b589a2 0x2d3c5c846f98af2)) (q (w 0x10b42608c288e67 0x5b41c6886c8e77 0xe9c0048e2e871b 0x1d0628e8c951732) (w 0xc523afc2910cd9 0x111421f84210846 0x1dd611a88e68ee3 0x2cb23bcc3590735)))) (q (q (q (w 0xeec55c47938ad6 0x1e5618684451d4a 0x171a3ccc5870e05 0xe020ecc1d9079a) (w 0x1e9c39f8edb118e 0x277a1e6c5dd0f4a 0x1b946e545dd86d2 0x168425a86948e7f)) (q (w 0xc2458e83828f3b 0x1e9e06f8d0a8f4b 0x114a3e6c4e11365 0x3efc634432d865a) (w 0x213416185310ba2 0x3ba418183750d72 0x324c39a47cf8ce6 0x6741e185408fa3))) (q (q (w 0x1f6619088b90726 0x9a415884691a45 0x16a474642b18d5e 0x2d023eec7a3074a) (w 0x86c0d047e18b1e 0x1f8e0b68a33026e 0x1f9e0dc893f1241 0x156e23c855b0db1)) (q (w 0x1f723f6c07d0129 0x2e342aa47dd8e6e 0x18cc20e862f04e6 0x212e17386fa8fdf) (w 0x5e00b80210321 0x19f2107c59d041d 0x19f64bc8ea50676 0xe0a427c9c118b9))))))) (q (q (q (q (q (q (w 0x36c78d485f80c2 0x166c7f5869690db 0xeac64d487f87fa 0x1cce2408732911f) (w 0x22b606f8e6b19fd 0x1542383c4f30e0d 0xedc4ab48b987b2 0x343c67b83ac918f)) (q (w 0xc5e37b83169197 0x308a470c51d1809 0x1a1436948e788f6 0xbb415649118caa) (w 0x26ba491c67b045a 0x1204427495794a2 0x2342427c65b06b6 0x5740be48d18dd6))) (q (q (w 0x1144245833482fb 0x3c144844451889a 0x215c60c8d1492c7 0x1c6038800e92f3) (w 0x12044f08395174a 0x2a6a4d7c35b082e 0x1f8e0b68d090fc6 0xcb24e0cc63001d)) (q (w 0x8bc762432d899a 0x27f627a888e93e3 0x15ba50dc0cd1a8d 0x3c40c6456f860a) (w 0x35c06d88631146 0x55448b8b6105da 0x218e08d8e5685db 0x17640ac81e103dd)))) (q (q (q (w 0x20620f3c2ef03ce 0x2f0a0f7c15d0216 0x7947e642ef8772 0xee6113887504e6) (w 0x28ce32b84f519b9 0x10fa527c3590725 0x13c42654a519f7e 0x29e61e585c694df)) (q (w 0xd561aa84ef07ed 0x29ee415809b103d 0x39c4f08e731721 0x312a540c65f0902) (w 0x121c4754a8f89d6 0x208c04d88169523 0x2a6e0e28250952f 0x208a553c2cd1d2a))) (q (q (w 0x5f441044198832 0x14ec19585c482fb 0x307a195c51d1972 0x3b243124af1948a) (w 0x2cb60198fc08c4b 0xccc29d81451a31 0xd9c1d389010b8a 0x157c2ae81b302ea)) (q (w 0x6a20bac51d10ee 0x6a628e8fb30c36 0xe3230dc2c110b1 0xa4c6d286170a8e) (w 0xeb21c6c51d16d2 0xf2c606454791e6 0x147401789070662 0x93405b8e26805f))))) (q (q (q (q (w 0x269c017800e8663 0x57a1e5c51d0c9e 0x171468c415f9112 0xa1c33286d28c2f) (w 0x230c324846508c6 0x193c4c487e7127e 0x26243f342878a3a 0x11962428c6c88c7)) (q (w 0x348c0af82b10e8d 0x1474149816d1ae2 0x385c30f90168563 0x10cc6c7461f8062) (w 0x14743098b45047a 0xe361c68d708e8f 0x51c1d380090c21 0x303465c890103aa))) (q (q (w 0x3a3a308c51d0c9e 0x2672444c58d0426 0x1edc42088f38ce6 0x22244798810920f) (w 0x1f2448387b70f92 0x7540a3802708ca 0x30342c98cb90236 0x23cc3ef44658062)) (q (w 0x164c3db87c908ca 0x2862232c031181a 0xeb43efc6e90906 0x22261b08c0d0b76) (w 0x119c324846b19d1 0x1abc4c487e71186 0x75428e888908ca 0x11c2232cc0d1972)))) (q (q (q (w 0x31e450786c504fe 0x193c2ae8563050e 0xfd404942878a3a 0x29641438c951762) (w 0x11942b1855d02e6 0xac0ea8147004e 0x14743278c0d1972 0x6cc30b402b8062)) (q (w 0xeb436180a913da 0x9fc4eb836108d6 0x193c63c8a0f04f2 0x283c44980310a3a) (w 0x193c58b832f0906 0xeb2054c02b0a3a 0x1ba43454279865e 0xf1c3258d19036a))) (q (q (w 0x9e400783330866 0x283c13b8e73112a 0xac018861318f2 0x2f5c2af8c5d0152) (w 0x1474327855d06c2 0x1afc4f642878906 0x34643a381b31442 0x31e4018851d0a76)) (q (w 0x32540d989ec88cb 0xf1c3748e030c2e 0x120c63c8dd508ca 0x193c01580a9050e) (w 0xae3dc80310a3a 0x17e45d883f50129 0x185c0d981cf0153 0xc428e86e9196a)))))) (q (q (q (q (q (w 0x2a2143c3c718f2 0x3ffc68c81d30366 0x1b8c018851d050e 0x118c30840a998f2) (w 0xea41e18437073a 0x2c28e8901005e 0x30340ea8147004e 0x1432017ccb90062)) (q (w 0x10d44748d8f094e 0xd5c1c2800f075a 0x147432783210652 0x10dc0058e2e83a7) (w 0x6d4345864b0796 0xd9c1d383ab0c2e 0x2f5c0bb827703a6 0xbc054855f0aba))) (q (q (w 0x193c63c8a0f0dd2 0x24a017c0310a3a 0xcc014853b039e 0xccc01686170067) (w 0x18441d383e707e2 0xc4244848d136a 0x193c2af81770aba 0x26d2054c02f0a3a)) (q (w 0xcc71741d387de 0xe9c1f583f50c2e 0xb428e864f192a 0x123424480310c22) (w 0x34641e386168067 0x184401989ed0366 0x2a4018851d091a 0xea44304033805e)))) (q (q (q (w 0x74c00680091c5e 0x122428e8bd71e7e 0x13b448840a9891a 0xf141df8510850f) (w 0x1b4c49f85bf0a72 0xa6c04843218dc6 0x1b243258089086e 0xeb4498832109fa)) (q (w 0x304c13b827b050e 0x357437180a90ac6 0x2f5c4c48489091a 0x147432780331e7e) (w 0xce3dc802b005e 0x2b7c0058ca7022d 0x36ac738833309ae 0xc140168e9f057e))) (q (q (w 0x3b2c65c40899026 0x2014032858d0112 0x1f541098489091a 0xcc12286e9104a) (w 0xc43db802b005e 0x112430f402b8f72 0x16bc5528c1f071e 0xbe018851d0dce)) (q (w 0x164c3db88f30f95 0x14746b58031181a 0x33f2019c02f0f92 0xb7a044c53b165a) (w 0x39c4016802f0062 0x1bb404485b30b62 0xbe28e848d0062 0x2a6344849f1b1d))))) (q (q (q (q (w 0x10dc49082b3021d 0x2c760802f0152 0x6e473883330476 0xb404485b30b62) (w 0x193c24684830dda 0xcc28e8b690062 0x1ee40158ae50912 0x1f8c25f83968057)) (q (w 0xa4c729838d0562 0xae28e87b90056 0x57a017c29314ed 0xce323895908d2) (w 0x193c7a786c7050a 0x36946b8816d0526 0xa1401982828113 0x35c40b682930c9e))) (q (q (w 0x311c1f98c4c8067 0x8044f689590c8a 0x2a601780890066 0xc34299857f0f89) (w 0x97c08d87c10f76 0x73424485170f7a 0x8044f689590c8e 0xa4c6b880330112)) (q (w 0x3a08bc02b005e 0x2b5c022808b1c42 0x7344ec89d50296 0x191c679802f0066) (w 0x256408b808b8526 0x224019820113da 0x2a6054802b005e 0x6e40a582af145d)))) (q (q (q (w 0x11400780a713aa 0x2a471d81a1034e 0x25643238cf302da 0x224019820113da) (w 0x226149802b005e 0x3b40538cf90115 0x11a40178033039a 0x1ef2045cd7100a6)) (q (w 0x1f143e087bb10aa 0x40d408687c908a2 0x52c1308293012a 0x3c08d80a713aa) (w 0xa4c0458e3b0342 0xe9c322803302da 0x11a41b383f107ce 0x3574029802f1ae2))) (q (q (w 0x22fc2af8e1f10ca 0x193c149816d0112 0x2554220402f8056 0xbc3dc40339f32) (w 0x14bc3178032805f 0x3a019c7f712aa 0x22e193808986e6 0x2a62f6836110b9)) (q (w 0x37ea086c4131405 0x13bc4ee84710c8a 0x90c14b411786c2 0x57e16587368297) (w 0x69e164862b0d2d 0xac3e08aad0f69 0x2ac450941cd805e 0x9843d78a7512e6)))))))) (q (q (q (q (q (q (q (w 0x806148823512d2 0x8ee0838ab112e5 0x279c53a88bb011d 0x2984148823b12ba) (w 0x28f402580451876 0xa4411a82011876 0x1ee401581cd0f6e 0x1f7c0c441cd805e)) (q (w 0x135c35041898906 0x120c28d42018dd2 0x80406088130477 0x25c412287b70dd2) (w 0x62441042019b2e 0x914374820109ae 0x62411d869e8313 0x1f24017802b0dd2))) (q (q (w 0xa4455f4189839a 0x1ee4017802b0312 0xbe0e687c90dd2 0x208440982d91009) (w 0x1dcc01741898d3e 0xbe32781cd0f92 0x26820e6c123137d 0x1f120e6c1cd0962)) (q (w 0xbd4509402f805e 0x9de58b89c08403 0x43a13dc5951bd5 0x191444842838946) (w 0xac614987b4850f 0xc862f0863f1cd9 0x6263db82450311 0x1f02194c9d1005d)))) (q (q (q (w 0xb243da8b250056 0x1ef40c480c10f92 0x1edc3278d170056 0xa4c01786ed0572) (w 0x3043de402b8652 0x1bb47f7802a8313 0x1ee40178c89005e 0xbe4b981188057)) (q (w 0xa4e2f183610ac1 0x42c194c9330f91 0xe161a18b5c86cf 0x11c1cd86151761) (w 0x9a44eb8ce703fa 0x1fa21c6c51d0056 0x2d7c387438f8426 0x16540d38ea4872f))) (q (q (w 0x1ba463c41a78182 0xf162ca8d048787 0xf2e215847f0895 0x6a628e89030351) (w 0xe642b089270735 0xd7c036816f07df 0x7437e44358116 0x9347da8f2501c6)) (q (w 0x245c1398de50496 0x138435e40e3844e 0x15842e482e908de 0xac327835b090a) (w 0x3540a68b8e8893 0x295a228cc91125e 0x191422444638016 0x18942818abc8893))))) (q (q (q (q (w 0x147401582690c9e 0xa92232cc791812 0x16041098be70ba6 0x9c44f88274854b) (w 0x6cc2fc887688cf 0x11fe2f68c5e88d3 0x13221a9c35306f9 0x2cc413d437d885a)) (q (w 0x32e213dc5951686 0x28a4525449f937a 0x12fe486899c894f 0x9a42428287190d) (w 0xe3453242878056 0x13266968b9a871b 0x84c17487cf0f79 0x1f2c3df87c90056))) (q (q (w 0xf3c3da87c50786 0xe345ce44fd8f6e 0x31e437684fc871b 0x25227ecc790dc6) (w 0x80e68185f90406 0x287c49e81fb0129 0xf2402282030ac2 0x1404610839b071a)) (q (w 0x11bc572830b022e 0x321c1ad82870c8a 0xf3c015826909fa 0x1edc327866d18f2) (w 0xeb42608ae28407 0xa1e3db8203112e 0xe3600784d11d25 0x11c2b083f31e31)))) (q (q (q (w 0x10141ab839b071a 0x1edc101887d050e 0x1e44068800e850f 0x10bc322864f094e) (w 0x339c26688da86af 0x10b469684a706ae 0x9a432782870c8a 0x80c3db83cf0056)) (q (w 0x11402883ee8407 0x114c12d8cb8850f 0x113412d832a86af 0x22545f0842d0366) (w 0x1474252836300aa 0x283c1ab8ae51d26 0xfac286425b8786 0x96c64a8a65190a))) (q (q (w 0x193c28e84a51c06 0x24a12dcae51d26 0x13c02a855f1a06 0xf243278a29192a) (w 0x191419a83a7077e 0x2b940678b7908a6 0x1edc101800904b6 0xf9c1f5855c80ab)) (q (w 0x1f3428640938c9e 0x24c3e587c90056 0x1914216832d075a 0x1540078aeb01a2) (w 0x380c3db8d651d26 0x24e1098cba80ab 0x110202ac4d100a9 0xdfc19e83430396)))))) (q (q (q (q (q (w 0x144a068c41f00ca 0x1b8c2788a051c26 0x72c15287ca8397 0x96e4058803100e) (w 0x19044ee8a310759 0x1f7c37482db18e6 0x96e402825b0f92 0x13c4195c19f0a1d)) (q (w 0x10f2054c6e30152 0x12c46e389dd083a 0x1f2437487df0876 0x1f2c3e2830d054a) (w 0x1ef412d87bf0f82 0xa96374851a84b7 0x14740ba90291c5d 0xcd602a87bc865b))) (q (q (w 0x53c06883071c1d 0x24c4e482cb0586 0xf3c3da858d0426 0xcd41e187c91366) (w 0x1edc70187cb0056 0x1e745ae8db881a3 0xcec1a18741105e 0x26cc27180d10f4e)) (q (w 0xac134864f1cca 0x19cc1e782030f6a 0x1f243db8e030f96 0x1efc19a80550786) (w 0xba410987ce81a3 0x34440588051006 0xf0c70187c90f96 0xf3c02a82030f6a)))) (q (q (q (w 0x11c2068c7b70056 0x266c36143359bf6 0x9e465c435788d6 0x28cc5d38363828a) (w 0xd941ab438d9e7e 0x2f5c3628335071a 0xac13483cf0c9e 0x21da19ac51d18f2)) (q (w 0x10cc6c786c1135a 0xd8c0078e430472 0x9a408b8c791ce6 0x322c32783cf0056) (w 0x6dc43b43578a3a 0xea46c789ad0d16 0x14740078e2f0472 0x193c01582690e82))) (q (q (w 0xea423485c4836f 0x6dc0a283630a76 0x45c645835708d6 0x193c28e83350e82) (w 0x45e1e7802b04d2 0xf3c3da845504b5 0x15410186e3022e 0x15606887b718f2)) (q (w 0x152068c6791109 0xaa02acae50786 0x1f2c2e4867318fe 0x119208bc51d1ad6) (w 0x2bc43e481170dda 0x1edc4e886ed052a 0x6de28e849e822f 0x363c2d289ad0e81))))) (q (q (q (q (w 0x10dc0db814104a6 0x3584006832d0752 0xac134851d052a 0x95c35642038c9e) (w 0x8e648985bb09a6 0x19ac35485f11a49 0x130c34e8fb084b7 0x3034129825704b6)) (q (w 0x352c11c83331972 0x358400680090406 0x193c28e802b04d2 0x135c55e4203852a) (w 0x154332820302ea 0x1edc0158269052a 0x95443542038c9e 0x344d684371b1e))) (q (q (w 0x74c1d48931036e 0x6a43a08175065a 0x30246ae86e90a0a 0x9a432781170406) (w 0x45e02a87b70056 0x45e08b848d00a9 0x45c0bac48300a9 0x6a625a89a8822f)) (q (w 0x251a0e9d03f00a9 0xcf420f8e9719da 0x37c22f81d30686 0x27aa0e9c02b083e) (w 0x399c3818a09057e 0x1efa101c57f061a 0x1ecc3e441d383a6 0x45c3e081d30473)))) (q (q (q (w 0x15424487bd02ea 0x45e2e88d5480ab 0x1efa0bacef311d9 0x154033c24300ce) (w 0x74e3748c790906 0xfac5d88bd30759 0xe240b4839b0c2a 0x333459c82a90fb2)) (q (w 0x283c015826906b6 0x8fc2a3425398f2 0xe6c0cc8296847f 0x9a41f983e90ac2) (w 0x19b401580550486 0x956327835b08de 0xc7c1e583c11841 0xac1b387bc84af))) (q (q (w 0x17e212dc7bf00aa 0xeac39d85611a36 0x10d41af816f00da 0x90c26886b50116) (w 0xa5c02a8e0315ca 0xac134825b132a 0xeb2045c0550486 0x381412b842b04aa)) (q (w 0x1f2c0cc844884ab 0x2b9470182971ad2 0xac134864f0cda 0x9545cb80550486) (w 0xd6c70284c904a6 0xeb2045c48d0116 0x120c5724199899a 0x24cc57c881884a7))))))) (q (q (q (q (q (q (w 0x1f2401582530592 0x1f2a129c05503a6 0x2a624182530152 0x13445c280b51d39) (w 0xac02a80a904a7 0x344a054c1d30f92 0x359c0444255829a 0xb2450a84b11916)) (q (w 0x15418587cb0a3a 0x2acc2af40898906 0x66c0ca819d17c2 0x193c71781b71262) (w 0x1474572808b03a6 0x1a5a045c483141e 0x22c09e853b0b26 0x147402a82c90112))) (q (q (w 0xa5c18587cb0ce6 0x1f240548483141e 0x154121802b04d2 0x36e2044c7bf03a6) (w 0x9cc0a7873110e6 0x1ff2045c22701be 0x345c3de40a98e7a 0x216c3e5864f0dc6)) (q (w 0x15401582c91986 0x35ec437402b8112 0x1f2202acbe30a1e 0x1a5a015c1d30056) (w 0x22a044c2cd0392 0x35ca045c2271526 0x66e37181958c9a 0x2d0a0cec2950f6d)))) (q (q (q (w 0xecc53441b79dfa 0x29f20e4c6090c1e 0x30ca0e9cc2915d2 0x237c0fb81b30b8e) (w 0x95e20a8b9d1276 0xdca12dc3050e91 0x37040db429589a2 0x1ba433341b78b2a)) (q (w 0xc9439d87da852f 0xeb469687788553 0xcb60aa8ae6863f 0x277a19ac2e31095) (w 0x195c44743578ca2 0xe2644a844a86c7 0x223a1c6c3a91509 0xf0e015864d09da))) (q (q (w 0xe321e4c1f70045 0x19c44a4438d898e 0x7aa1e5c6cf0c46 0x23a0f5c4db08fa) (w 0x2f407b43cf9d5a 0x56c3e843e980c2 0x1394720415b82b2 0x121c696850c87df)) (q (w 0x149c4c143f38e76 0x101606086310c5e 0x10be04b802300ed 0xd3a21ac09f09d1) (w 0xba4704443787a2 0x119654e87b68893 0x39fa234c0cf0f6d 0x1044468447d89de))))) (q (q (q (q (w 0x17a465986d0893f 0x133616489a2898f 0x331a26dc9870f6d 0x1eda274c3ab09ea) (w 0x33c01744fd92fe 0x11846d98eb4805f 0x2c1430640cf8e9a 0x2bdc19845038ba6)) (q (w 0x19cc4a182c50452 0x2dc07d80a48663 0x1c5c27184570456 0x1cc439a8a8b0dee) (w 0x33c1bb85030662 0xf9402d86731286 0x15dc24d40a58b12 0x71479e40cf8682))) (q (q (w 0x231c1fe838281f7 0xb5e16b87b686ef 0x1eda09ac1350f6d 0x98c3db425f84be) (w 0x4fe09f87b684c7 0x1eda145c28b0f6d 0xa443db426184c2 0x99613287b68523)) (q (w 0x1eda133c2670f6d 0x90c06941398272 0x32e06587b681a7 0x1eda062c0c50f6d) (w 0xa3c3db425984b2 0x8d611a87b6851f 0x1eda11bc2370f6d 0x5043db42d185a2)))) (q (q (q (w 0x5160a287b68283 0xa6214ec2430539 0x90c0a342998486 0xb6e16d87b6828f) (w 0x1eda22bc95d0f6d 0x24ac3db449b930a 0x146e4b987b68a2f 0x1eda057c243015d)) (q (w 0x943db42b98572 0x149e4c087b6804b 0x1eda299c9050f6d 0x294c3db45479482) (w 0x16ce52387b68b4b 0x1eda2ddca430f6d 0x2abc3db45e3945a 0x17e65ad87b68be3))) (q (q (w 0x1eda308cb070f6d 0x2c4c3db46159592 0x187e5d587b68c2f 0x1eda312ca610f6d) (w 0x2e4c3db464b956a 0x199661687b68c9f 0x1eda335cc730f6d 0x90c66f40b38166)) (q (w 0x1a7648787b68d17 0x1eda34fcccf0f6d 0x3a0c3db46a1972a 0x1b0677087b68d7f) (w 0x1eda361cf4b0f6d 0x30443db46c59f2e 0x61e0c387b68d93 0x1eda1f1c3e30f6d)))))) (q (q (q (q (q (w 0x25343db4717913e 0x1d1e45587b68e83 0x1eda1c8c3910f6d 0x40d43db4749916a) (w 0x1e467f687b68ef3 0x1eda122c2430489 0x6043db42318462 0x1ebe55587b68303)) (q (w 0x1eda16fc24305bd 0x12943db47b3973e 0x1f3652487b6894b 0x1eda3e7cc3b0f6d) (w 0x90c71e40318062 0x4ee09d87b68fa3 0x1eda140c2810f6d 0x2e2c3db47758eea))) (q (q (w 0x1d7e3af87b68fab 0xca3ecc8e10f6d 0x80c3db40338486 0x90e57187b68407) (w 0x260a017c02f0f6d 0x205a3dbc4410c66 0xa9a3edc81b0056 0xf7c44242a78a3a)) (q (w 0x1f7e33986b9109a 0x1f8e0618fa304a1 0x9423f4cc411109 0x12a444747fd823a) (w 0xefc2a0484b8206 0x2df21dfc5b10c4e 0x2c147714855817a 0x39143048ed50542)))) (q (q (q (w 0x3bdc4ff8a671d2a 0x27141d6485d8ce6 0x21ce0ae8b7e90cb 0x21de3ed810b1045) (w 0x21c424384d11d99 0x30541d6487d9522 0x1c3c18983c49113 0xf162ca8e8d1f7e)) (q (w 0x3a448c3e30461 0xa1409c80ab00a2 0xf8c11a828f0d82 0x12045bb48938cb2) (w 0x8dc1688264913f 0x34b470283629157 0xd8e2788513187e 0xe2623d842b0711))) (q (q (w 0x1a84252864518d5 0x1ecc1c9839d0092 0x29c640800e894b 0x195c2158e7b116e) (w 0x22d623d89ab09e2 0x314a0afc2c302bd 0xd6c32d846f0c8a 0x10cc7008950917f)) (q (w 0x23461ad865b08de 0x236e388805d0df9 0x16542ce8e8b0265 0x4a60948dce8267) (w 0x2a023b2c4ed0ec9 0x120435a41eb83d6 0x12042158b6b001e 0x10ac44b41eb83d6))))) (q (q (q (q (w 0x39cc5c8847491bf 0x3ae24088cb01d6 0x120423b8a350759 0x11b4766435d86ba) (w 0x3c24088df06ba 0x3ac0638481064e 0x237c0f5842b018e 0x3ae2688481115e)) (q (w 0x285474a809f1645 0x9bc318874283d7 0x1a1427a86ce86bb 0x32646fc446d8cae) (w 0xd36075834d1cf6 0x37e463a8e731129 0x2ce227ac42b08f6 0x18f413148af8bea))) (q (q (w 0xd760aa835c8c7b 0xd741708faf1ef1 0xa0e141811886bb 0x11d623a84ff08f1) (w 0x3d5227fc41b085d 0x2d1c44648cb823a 0xb1c779488d861a 0x16a2395c72b129e)) (q (w 0x1a644ce88df8776 0x172c41248e18592 0x23ce2ca8d3491d3 0x309a19ac3351f21) (w 0x16547eb49018236 0x1a6469c869b0cee 0x3b5c09188de9207 0x404a0d6c1ad1d5e)))) (q (q (q (w 0x32941d648df9572 0x1a2c0078a6300da 0x26941b98645085a 0x293a1b9c3250896) (w 0xdca203c3ad080e 0x1e44007437389a2 0x31ac1be8645080e 0xdcc3d9846911d6)) (q (w 0x10b41d64373864a 0xdce2438372880f 0x1d12225c05311e9 0x2f442a0468b8c72) (w 0x1b4646186d08e8b 0x30023c8c0c7196d 0x31823d9cc6f06e6 0xec38048f58dca))) (q (q (w 0x133c1c690368e03 0x194c3af438d8dd2 0x92c0e286088ebf 0x38aa482c2c70422) (w 0xb045b749078082 0x18240e38302921b 0x3efc79a42118422 0x1204766490f8e1e)) (q (w 0x30412d8e9e9223 0xbac7ac49138592 0x3a542ce890e9243 0x1e40658118924f) (w 0x6f60de89089257 0x13c42408d2d11a1 0xfec30348d19c0a 0xc1408d87b69213))))))))) (q (q (q (q (q (q (q (q (w 0x1ede06085390a76 0x120c1ab8d0f06d1 0x37dc78043578ca2 0x388a281c5cb0a06) (w 0x1904237850b081a 0xe0c1a28ee4881b 0x10f45af874d0846 0x24b43eb85a9088a)) (q (w 0x1d4c5e047d78aee 0x2d5c35c872d0c52 0x2c140ef8f009263 0xac1d5835683bf) (w 0x24f601a877086af 0x1cd44a3c5d914cd 0xf443a49499df2 0x256c132494d922e))) (q (q (w 0x3bfc20f8192929f 0x259c72283c48327 0x165433989411e76 0x2a0c72686ac92b3) (w 0x256e26b86df13c6 0x19c43148bf90d55 0x71e0e3853492bb 0xf4e1c183d30b81)) (q (w 0x371a29ac6930889 0x2a1c36e851f12a6 0x278c2fc86c50bc2 0x147e278865716b2) (w 0x130c3b883d10759 0x172261c4b109a6 0x27ec1d6405d8b1e 0x134e2408a191322)))) (q (q (q (w 0x1cd22e0ccd51005 0xdbc0b145f991b6 0x58e3e987c7099e 0x3862362c94d1de5) (w 0x5743e948db929a 0x58e0b189698f7e 0x2dcc3548dab15c1 0x37c7dc4973899e)) (q (w 0x19641f1828492ff 0x3be472f4981846a 0x138c272875d1282 0x172c3398a4d1dee) (w 0x3b1c1758e0e9307 0x172c72f8be51dee 0xf724c2c6731282 0xf761eb85d709ca))) (q (q (w 0x25ea4c3cb0d1df1 0x1e8c3eb497b8b96 0xb0c349815f0e62 0x6de16481b68faf) (w 0x21ea0c3c1870f69 0x2354278827d10d2 0x2e8a43dc6e30906 0x235443d827d1baa)) (q (w 0x25a43dc02b0906 0x11c402680470a02 0x229c07489d30512 0x194c4f48c890906) (w 0x23fa280c291046a 0x4c380456d8ada 0x23e2009c38306f6 0x11ac7b2470185d2))))) (q (q (q (q (w 0x35c06d86f088d7 0x398c01c8ac491ab 0x1c6c39188d51326 0x42c415409d813a) (w 0x3e2c2b1410b903e 0xd6c0d545638abe 0x23fe113809c8e47 0x58c438873f1009)) (q (w 0x13662678ceb09b2 0x133c0b18d7f1009 0x170c44e49958dd6 0x20ac4ca8bef0ce2) (w 0x1bac26787f509b2 0x170e6f387dc89b3 0x97a2cfc59f0f69 0x8dc15e47dd8c92))) (q (q (w 0x26562c5801a857b 0x6a3d9c7b31b4d 0x5344cb499b8ae2 0x37c2ae855f0676) (w 0x95619d8254932f 0x1a2c1708e7904ea 0x19542f080df132e 0x12fe09184be934b)) (q (w 0x2b42150c2a116ad 0x263463f89a787be 0xed4068498d8c5a 0x24944c581909353) (w 0xac41149258246 0xa140b2851a9317 0x1f7a4d6c28f046a 0x26f625989b5896a)))) (q (q (q (w 0x1f2c3e4809b142a 0x1ad624386b4937f 0x1b623f6c4130fd9 0xeb44388115095a) (w 0x102c209819f0bee 0x1ec52f8091043e 0xeb24e0c04d008e 0x274647a841b1232)) (q (w 0xeb41be8509111d 0x25c438840b0836 0x12b449440c98192 0x21ac43881b303ee) (w 0x234209802f0222 0x23623484d1001a 0x24a4256c6850759 0x368c11181f707ee))) (q (q (w 0x24403d807d10e2 0x134423480c9011a 0x3884141408d8cb2 0x3260da82d700f6) (w 0x1ef2141c4870529 0x15c51f42959706 0x84c4e4818f0f76 0x24a636a86e50f8a)) (q (w 0x13b427987ed0759 0x136c3e385791252 0x30bc17a81fb03fa 0x1f0c3da814d02f6) (w 0x135401787bc83fb 0x13cc3df83ad0136 0x1ec17a84f109da 0x1f3c08c47ed9186)))))) (q (q (q (q (q (w 0x1f3c14d8ada9253 0xa6e03d82d70122 0x11c46f9850510d1 0x11dc14d83f507e2) (w 0x1ef4205809b0f7e 0x131426a84d1075a 0xb5c03d87ed1252 0xa4446182f30f8e)) (q (w 0x19640fe82891eca 0x15043e041fd846a 0x1eec19987c511e6 0x1ac45d81cf043e) (w 0x102c0428109012a 0x128c1d687bd021e 0x125c26284d509a2 0xb5c004800d0962))) (q (q (w 0x13c048410980f6 0x32046f085090092 0x15d43e3801b0f7e 0x223c25587c50dc6) (w 0x1ef425481031b46 0x1ec084802f022a 0x230c17982f505ae 0x343e187b50cb2)) (q (w 0x27441118096805f 0x38046f086d30a12 0x6c49f87bf09e2 0x146c2bc87bd1382) (w 0x1340b887c7011a 0xa3426d844b008e 0x1ed43e181fd005e 0x3a017c659046a)))) (q (q (q (w 0xf8c0b5813f018a 0xa3c36082890b4a 0xbe32c8235005e 0x1f1c71b801b0f79) (w 0x14341fb86e306d6 0x102c04385f30a22 0x32f41d6851b09e6 0x2ac0568d010226)) (q (w 0x1efc4ec800f153e 0x189404682948093 0x124225804b008a 0x13e3df8659046a) (w 0x15e43e382911ab9 0x22ec24d87c6815b 0x1ec3de808f0136 0x230c179808d05ae))) (q (q (w 0x13c0258053008a 0x1ed405687bf0092 0x2d443c40498f86 0xa443718c250192) (w 0x1ef4279809b0f8e 0x131426a84d1075a 0x3572025c2350962 0x5944c0404f851e)) (q (w 0x26c3de84690c3e 0x124147804f0f8e 0x12611a87bf0096 0x1b642848ead0791) (w 0xb44425868509d2 0x368c088886b0a36 0x32c278892b1222 0x14fc3e0404b80f2))))) (q (q (q (q (w 0x1a2c3dd802711e6 0x17cc1aa89bb0122 0x23d43e284f1010e 0x88c01140279186) (w 0x43c36c88931d5a 0x1714013851b127e 0x13140cf8e1311ea 0x230c3e4804b0962)) (q (w 0x1e40648bf30502 0x3a43de800f0196 0x12423284f101ce 0xe3a013c02f0cb2) (w 0x1f1443987c91eae 0xac3e387c10f7e 0x1443da80270062 0x8ca017c0ed00a6))) (q (q (w 0x365426a80810822 0x1b3c16b8bdf10e2 0x28ac31f88c305e6 0x3b402880530ace) (w 0xbc2f086210dca 0xcaa017c0270cb2 0x123c46686cd0d8e 0x3eb40d785e31b5e)) (q (w 0x187c06587cf026a 0x8041f188c30a36 0x8d4017828f0462 0xbe013802b0cb2) (w 0x230c28d885104cd 0x99a024c27d05ea 0x80428d8e2114ea 0x29c4488031046a)))) (q (q (q (w 0x13e5a783ac8097 0xeb2029c68b0abd 0x14c27684f31a02 0x9fc327851b0bde) (w 0x2ac44880490096 0x196411a802f014e 0x4072017c0270062 0x1b9432580250a0e)) (q (w 0x8d41008c250a36 0x12603c88910062 0x128c2f686870db1 0x1e4495810f033e) (w 0xb4c1b083ac8097 0x146c2f786d90d0a 0x230c024827f0096 0x3c0658bf30192))) (q (q (w 0xbc27880e701d2 0x1eea017c0270cb2 0x26c4ed87bf11a2 0x1f1c25884d10f7a) (w 0x3f400740498056 0x46403d81b91256 0x1f242ca80490226 0x5cc3e7851b0e92)) (q (w 0x1f1c58f87c102ee 0x1263e280310056 0xce43df89af0f75 0x1ef4005809b13b6) (w 0x135426884a30b2a 0x43c08c87c90962 0x1f1c58f87c10e92 0x1eea005c0310056))))))) (q (q (q (q (q (q (w 0x1f243df87991136 0x11a43de8f850136 0x1ec00580b50f9e 0xbd446187ed0a36) (w 0x1f140248f6505e6 0x1f1c36487b5046a 0xc401787c10056 0x24dc6f9400b804e)) (q (w 0x13c45378869043e 0x12637286210bc2 0x1ebc3f68b490a35 0x1ef4268878b1cea) (w 0x106c02487bf0136 0x8d43e3800b0dca 0x1b24018802b0cb2 0x151a005c027005e))) (q (q (w 0x25ec7bd40278ca6 0x15e40a682e10302 0x1dd414585b30f6a 0x3a4454865f0f86) (w 0x115c00787d3070e 0x1de428b839105b6 0x12611a87c9092e 0x11e47df8c931d45)) (q (w 0x13841ef85d90e6a 0x21345338d4f053e 0xa2c2d982e105f2 0xe1c07489e90f86) (w 0x1f2c3398235006a 0x271c42787ba8097 0x1ed40bd8031163e 0x14e0a6809b0f7e)))) (q (q (q (w 0x3c06284330165 0x1efc3ba80530272 0x32c66940538136 0xad402980e7001e) (w 0xafc04d87bf05f2 0x172434689bf0602 0xb8442684e114ce 0x14e00587cb0092)) (q (w 0x3c03c8025011d 0x16cc0ff81f301ce 0xb844df82bf00a6 0x26c3df804b0d1a) (w 0x9600587cb0092 0x364410c89590f89 0x14e3e08a1303f6 0x12c408d8d891429))) (q (q (w 0x24ac13387b5163e 0x1e4029851b0272 0x53400780cb0b76 0x94145828501ce) (w 0x8d404d87bf0096 0x9600587cb0092 0x1ecc4c184ff0f89 0x7ec0f887c30cca)) (q (w 0xa1450989ad00a2 0x187c26887cb0092 0x11a42a3823504c2 0x1ef423287bf0016) (w 0x138c1f7404b804a 0xeec02582e1109a 0x1efc15f8a151d2a 0x1ef4234846504c2))))) (q (q (q (q (w 0x1f2c0248235004a 0x2c0472040258016 0x3a541a083bb07ba 0x121c15f87bb142a) (w 0x1344234844d0e2e 0x1f0c3df809b0f7a 0x9431d865d0cbe 0x9600587cb0092)) (q (w 0x194c4f28a270f75 0x1efc20f802b0f86 0x3c23480e90f7a 0x8d427e82610e8e) (w 0x12601287c701aa 0x1f0c12e8e5f0f89 0x114217404b8056 0x1f1420d89b7012e))) (q (q (w 0x7fc0f9804b1cbe 0x1f0c00587cb05c2 0x31643e240458056 0x1efc4f287bb09fe) (w 0x194c06a800f01ce 0x384a025c02b0f86 0x276420b805186ae 0x7c40fd804b0046)) (q (w 0x1143128285135a 0x12428d82db0f92 0x1f1c32982350f96 0x1efa011c0250016) (w 0x1f2c3e187c50632 0x25c20b85010f76 0x11c026816b14b2 0xb84015800b001e)))) (q (q (q (w 0x146c24d80c50196 0x9c14485b3139e 0x2c11a865309b6 0x8e01287c70046) (w 0x1e4a012c3a109cd 0x7aa013c5a1118e 0x21342ec85d70a62 0x1bda022c6730d72)) (q (w 0x383c3988b4d0e5e 0x11417582ff05ca 0x19cc7618b0d004e 0x3a344da40278af2) (w 0x17fc5334045925a 0x351425882fd125a 0x1842023c3f90a22 0x1ed405a80f51d96))) (q (q (w 0x2c7c01887c28093 0x1f1c14787b50af2 0x1eea025c0230522 0x1f7c2708eb91222) (w 0x2f1c04d87bf109a 0xd6c4f0800e809b 0x1f0c03f8cc102ee 0x1adc68e83ad0b92)) (q (w 0x120448884e109d6 0xf441eb8af30f76 0x3a5479c890f0b26 0x13417582fd05ca) (w 0x2c3404d87bf0836 0x642026cbc70ce6 0x1fa475b80f50a5a 0xc041e8884d0fbe)))))) (q (q (q (q (q (w 0x285449683ad05fa 0x13425884c509aa 0x139a026c09b178e 0x213402487851882) (w 0xbf4180894907a2 0x2c6c6ff83ad057e 0x12c426284d5142a 0x14e3e3809b0ce6)) (q (w 0x176448887d70f75 0x353c02289bf09c2 0x19cc346884d14ce 0x11604d87bf0f96) (w 0x12043d88b1719d1 0x62c3dd8057029a 0x2ccc0e28e350322 0xb9450a8e95096a))) (q (q (w 0xb8417582fd05fe 0xc43e18053008a 0x26c3df804d0f82 0x12c14787b5046a) (w 0xa443e3800b0f96 0x1eea022c7c50046 0x2ccc1b981c51c6a 0x12da026c7c50f82)) (q (w 0x1cdc3bd80a30746 0x1340138b0d1df2 0xb9450a8e950776 0x19cc17582fd05fe) (w 0x46c30840278f7a 0x1eec15f83011c6a 0x1384272842703d6 0x11943df8027109a)))) (q (q (q (w 0x1143de84d108d2 0x2c3e5828f0f6a 0x9e01182910f8e 0x9943e082bf15ed) (w 0x38d43e1811b0062 0x1e2c3df87bb130a 0x12c11a846908ca 0x1ed410987c70f96)) (q (w 0x9c2fe86ef051e 0x2c34680230522 0xb942cd8926808b 0x397c35882eb05fa) (w 0x25643e080310f86 0x84c69780450f7a 0x12c14787b5004e 0x9e011800b0f96))) (q (q (w 0x39cc1d6891d1231 0x1eec20b848118b6 0x5340c789c900ae 0x3b4c58b82e1051a) (w 0xeb2022c65f0426 0x1bac27584ef117a 0x392449e404d989e 0x2b2c3dd800f07f6)) (q (w 0x233c340891101fe 0x125c3e4849109d6 0x164452f828c80a7 0x3143e78103056a) (w 0xb6c11a8281022a 0x215c33c8fd880af 0xf43b88ef50d76 0x1eec03289c701ee))))) (q (q (q (q (w 0x1f41d683d118b6 0x12417e805300ae 0x1f1458b8213008a 0x197c23287bd009a) (w 0xb6c439892b0f7e 0x1f2c01387c9092e 0xa443da87c70096 0x8d40058023051e)) (q (w 0x8e6c287bc8017 0x2262013c6eb1179 0x57456340458cfe 0x3b6c1c040498fea) (w 0x14e03080a48097 0x390202bca710d55 0x1b941b140798766 0x193468b407f8902))) (q (q (w 0x1e542b640878dca 0x28e18688c8811b 0x21da052c6e30785 0x15a457d40a78832) (w 0x2ce32b89fc815b 0x27e2062c6e50e0d 0x13dc45f40c9890e 0x39e24083628197)) (q (w 0x29ba076c02b1939 0x196436840fd8dca 0x40e2bf8e6681ff 0x77a084ce651dfd) (w 0x174c08b410f83c6 0x44e32a85628223 0x156a08bc56b1105 0x19cc39c41198caa)))) (q (q (q (w 0x5962c183d28273 0xf720b8c6df0a3d 0x160c3d24173868e 0x5ee31b840c82ef) (w 0x1ed20c0c21b0f69 0x4d43da418b843a 0x6be11087b4826b 0x1ed20efc2170f69)) (q (w 0x65c3da41e3842a 0x1d603a87b4832f 0x1ed2037c06f0f69 0x1b43da406980d2) (w 0x7ae14787b480db 0x1ed20b3c1670f69 0x5bc3da416982d2 0x5b60b687b482df))) (q (q (w 0x1ed209bc1370f69 0x1cc3da413d827a 0x5ae0b587b480e7 0x1ed20cec19d0f69) (w 0x68c3da41a18342 0x5e60bf81788347 0x51a0a4c17f0291 0x5fc03b414782fe)) (q (w 0x7c60bf829c80ef 0x3a520a5c17f0295 0x14f20bfc2cd1196 0x7540a341f38b3e) (w 0x7320a3c53d0a72 0x7e40bc41cd8592 0x15b429a8eb282f3 0x3cc20eac0c1061a)))))))) (q (q (q (q (q (q (q (w 0x18cc59b41f98182 0x3af20fdc24b0f1e 0x7a44c641fd941a 0x7fe1388275045a) (w 0x45c2128f1d0f55 0x45e6da8341175a 0xba463f8b0d03fd 0x362c41941ff8ce6)) (q (w 0xd041f48e188403 0x5412742158082 0x68a10bc0bd01ee 0x105444f4219826e) (w 0x363401c8e628437 0x23619f808c843b 0x6e210fcb3709f1 0x11f2110c18b03be))) (q (q (w 0x173448442238906 0x26402180948463 0x310c2a689928087 0xcc204ac62f01be) (w 0xb1400080bd0f5a 0x116403280528133 0x3eac339874d06ee 0x1f242fe8e6f09c6)) (q (w 0x14e3dd83e510e6 0x250c60e80990e1d 0x166c4ce40998ce6 0x282c33983e50132) (w 0x17fc01083828133 0xb244ce80bd04a2 0x250c3988edb0dee 0x26416a80dd166a)))) (q (q (q (w 0x14c4ff8a0b0e5e 0x39bc3e487bb0ce6 0x29a029c5fd10e6 0x26622a824502ba) (w 0x2542119c15d1005 0x14742fa83eb094e 0x9161ad865b1672 0x8ac743803d09f1)) (q (w 0x48c71c861901ee 0x93a125c99f00ca 0x3da12ec0b70456 0x73201fc03b007e) (w 0x17341e241cd8b0a 0x165456c8553023e 0xb9c2ba81550a32 0x1b4007427d85c6))) (q (q (w 0x2ca4581406d80e6 0x3de43a185c90c62 0x5bc2b0407382aa 0x4f44cc416f86be) (w 0x674336427f8a3a 0x2ffc5a889f68503 0xa2e0f48ef28513 0x51a146c2b10cd9)) (q (w 0xecc6eb41478c8a 0xa562cf869c851f 0xa6e174894511ed 0x7e010801f1145) (w 0x117214ec2c516dd 0x181a14fc45f07b2 0x3872107c20f0bbe 0xbac4a342d182da))))) (q (q (q (q (w 0x1405b87a885a7 0x194c245828c85eb 0xc940a38cee85f3 0x14cc1e084c6828f) (w 0x19fc2da80450d4a 0x5be2f0816e808b 0x245218cc1690fd5 0x2554464432b82aa)) (q (w 0x360c6c043318fee 0x18fc1108539191a 0x16bc4528bef0566 0xd1e2778aa08567) (w 0xd56004806f079d 0x34e47180d31b35 0x29cc15f83051d3d 0x3aca1b1c0c1114a))) (q (q (w 0xcc3fb85931dbe 0x3362019c7f106c6 0xdae32b84f10692 0x1a9c1c087e5022d) (w 0x15dc1a0878d1772 0x24e40e043878a32 0xece2f08b2b0383 0x16fc0a1832f14e1)) (q (w 0x11342278bda8287 0x7543fb432f8d42 0x1b4a1e0c7f30ff2 0x335a1e1c8f5095a) (w 0x343c2ee43c98812 0x239c6c383ac879f 0x30721e9c47b1402 0x2124319842510aa)))) (q (q (q (w 0x143c2608d2c87af 0x32443884870a26 0x16f409b853a8193 0x5ac0748774826f) (w 0x18c41b840e983d6 0x1fcc00d87f487bb 0xf961f683a487c7 0x542108e490705)) (q (w 0x7c45184450882 0x2f6423740c38186 0x1b4c36a86411952 0x1c743cf43ed8cae) (w 0x1141d643ef8262 0xfc624a8f22808b 0x1b7c632902310e1 0x135c19883f58cfe))) (q (q (w 0xcc632b87ff0dbe 0x278c26b83eb0a21 0xfde27886df110e 0x135c02a440b8f92) (w 0x102c24787c90dbe 0x2ff4470440b8cc2 0x1c6c390873d0f46 0x12d40e286310262)) (q (w 0x25ac348824d04a2 0x3ce43f180c11296 0x18320eac1d50592 0x1bec1fd820b0baa) (w 0x714098871b0e7a 0x30430d896b04a2 0x3ce441b810310a6 0xb243f181d50592)))))) (q (q (q (q (q (w 0x37320eac1d10816 0x102e5fe82310d26 0x26c40283f7101d 0x29a41a58550881b) (w 0x714536863111ca 0x25ac1268251096a 0x30430d894b1d3e 0x3ce440581b70fc6)) (q (w 0x103440481d10592 0x1b0c3e441d583aa 0x1a4047434b83aa 0x146c3e781070106) (w 0x1f404283ac811f 0x2167098043012e 0x25c03d80830371 0x2cc1e785090086))) (q (q (w 0x195c03480850756 0xda416e8bce8087 0xeac1d486850862 0x11d428840838cae) (w 0x104c00780ab0162 0xeb41b48bf31a02 0x1f3c07487b8812f 0x7ac14a87c08157)) (q (w 0x2ae08180ab0f72 0x2ae055800b0ff5 0x21434381010579 0x1f3c034808f0086) (w 0x17dc1f58090811f 0xaf458181051a76 0x78c28d81b9127e 0x13c4034808f0302)))) (q (q (q (w 0x10c465e408f8f9e 0x1a40218085056a 0xe0c1878006810b 0x9c407c80f30e2a) (w 0x3cec11682ad0c0a 0x1e5698f390cee 0x784398833f0095 0xc0c10280848097)) (q (w 0x2dc4258808f05c2 0x6e2042c0b50f9e 0x22ac021818103c6 0x1832021c7c10b3e) (w 0x3ce4534890f07f6 0x153c139408f90a6 0x16743168c7d0c12 0xb8c170808f1282))) (q (q (w 0xfec025409185ce 0x18ac11888c08097 0x167407780db01ae 0x3ce404780911282) (w 0x25a047c2e705c6 0xf941e8819f0106 0x195c27887c3011e 0xb8c42982691e72)) (q (w 0x214081804303a2 0x18045a940438156 0x243a003cf3b000e 0x3ba442980070096) (w 0x1f0c181820b15a6 0x1f140e880ab0086 0x61c101882c800f 0x1f02021c7f903d6))))) (q (q (q (q (w 0x10c77387b9030e 0x14644804043857e 0x61c3e7882f04ce 0x20dc3fd80e903d6) (w 0x10e15f81d10086 0x37bc3b88e8d0391 0x9d2025c86d0816 0x12c041c0ef02b6)) (q (w 0xb2c16182fd0602 0x1f140e880430f86 0x1e1a581d5000e 0x1c021c09b0f7d) (w 0x12e1bc8440800f 0x1e3de80070f75 0x1bc402d8b211cc5 0x18c411581310e36))) (q (q (w 0x304759824d04a2 0x1f0c07e81bb0fc6 0x23e5ac8dc8810b 0x1c042885b0661) (w 0x370c04782b2810b 0x195c00386e511ba 0x23c04287ba811f 0x1ab2042c09b0f7e)) (q (w 0x1b9419185b71b92 0x6e415a88ce811f 0x9c04785e9075a 0x1f2454189e30646) (w 0x1c042808f857e 0xf02042c09b0f7e 0xb240608e9f04b6 0xfbc4704091810a)))) (q (q (q (w 0x252c1288691012f 0xb243f180c11d66 0x17f407e81bb0157 0x242058c085000e) (w 0x24604280b11266 0x1f8c4b581f905dd 0x3f40dd80c11d3e 0x17f4048885b0fe2)) (q (w 0x24604282c9000e 0x2ac058ca9b12d5 0xb2404888050182 0x26c00385fd010a) (w 0xc8c6e482b2810b 0x1c3e486e502e2 0x2040ed4091810a 0x4d434283ad0b72))) (q (q (w 0x1b9447a8a6b0da6 0xbda040c65709e2 0x11b465e85e90576 0x13c43728431098a) (w 0xf241d640ab8cae 0x2ce372859f077e 0x1ee207ec2d70101 0x41604281018016)) (q (w 0xeb42e385e70c45 0x8146fa841b0166 0x29ac17080ab0606 0x41e32b84f10dca) (w 0x41c0c5897d01f9 0x9a43468085000e 0xf2a07ec091020a 0x368c1d684b10bce))))))) (w 0x1b946fa841b035e 0x9a432b84f10156 0x20f 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,77077876473532466422816808),(5,1499188),(9,123616502338691271628070930),(11,468412297619251205),(13,66527433515093),(15,37936842579973),(17,139102650531924),(18,1576312102153994317),(19,139104395829436),(21,2040039),(22,116561655931021),(23,140200014700596),(24,127008962437172),(25,42540427911500629040688523485844521013),(27,3837138962656239214599),(31,4764893191),(33,14362288213),(34,633902378470275652669387948084),(35,9445732834683944575057),(36,1139528365683712054),(37,3136315832235188191241),(38,139104395911356),(39,999918978540880073),(40,136903627776200),(41,7379269653164534194229),(42,140754602918104),(43,76473265985273360310304932),(46,4464440855001540378631),(51,139103724814389),(52,9195020328),(54,110510717607976),(55,9195003944),(56,110510717608070),(57,5172633486054134205238603736866857),(58,13490004008),(59,900795251014271017),(60,418884249006514254),(63,140203907539145),(64,631422265749131460596541587496),(65,31132976080824298297982997),(66,631418941092492055080581111848),(67,140204444623061),(68,563017027187785773),(69,37782141925220649498222633),(70,255046176606008900353307754500),(71,1148550410560045117),(72,5172583966336832357594676981309480),(73,572019279110004777),(74,463925193283657781),(75,2535603291679656972519812790263812),(76,1139477233024032821),(77,8120885333),(78,252569994295902161459332055044),(79,68725852823612),(80,155037179535383),(81,633901772789241148368143065141),(82,140204444614875),(83,1139537163924963430),(84,30226466282644251840389124),(85,9408924965513020825782),(86,508963389520404559),(87,100067571884085),(88,562982942327283732),(89,77077913362520311138254888),(97,307043285734484034884947320837),(98,140203907580111),(100,140754602860745),(101,9408879927867479810249),(103,4686017986907825840183),(104,4686026989708967002188),(105,2854839792710486962992855717823243780908679221),(112,47832917008403),(113,3726634149045950914598),(115,140754602877129),(116,968374534258720808),(117,14430150857),(118,77380661420850671200747726),(125,38387859393793699971702821),(126,5172583966336832357593025297743912),(127,9445881521099196784812),(128,442420),(129,4612194980716322824252),(130,631418941092492055080581120040),(131,77077913299455069525565480),(132,572004987136761911),(133,1144053407936053374),(134,17181638861),(135,572014334193311791),(136,38388006967750691788636218),(137,77077544414125840653402246),(139,20937795382504169216770676038438559748),(140,5172633488774476053746941877870742),(146,3837377684775725506565),(148,4612194981816908029997),(149,3984965149814423920645),(153,309519165997400627436425879556),(155,1139536614974136360),(156,69827377463343),(157,4888650045273899197649841059971124),(158,125905155432488),(159,101166680678452),(160,125905692565556),(161,1130529414310109317),(162,125905155432500),(163,616563358684819084082625814569),(164,1026915284114505769),(165,101717039816745),(174,139102516093015),(175,224858516987950),(176,34638173454356),(177,139103523487817),(178,36573732668494825799581704),(179,96218475716648),(180,127005338427432),(181,100616522227752),(182,127005875298344),(183,9408924972109150609448),(185,572025879065714767),(186,2576118576963230112882884507664390),(187,4612231009512804917256),(188,860287595594170409),(189,633901168695797712713644966103),(190,1139536064412590180),(191,38388006927186405009727496),(192,11879686184),(193,572017632124248084),(194,136905372696792),(196,14227513365),(197,132503030833192),(201,302087596125729434168235507784),(202,140754603155657),(203,101716705206312),(204,121510666346702),(205,17114800329),(206,136901613223976),(207,1810638),(208,828759099600830504),(209,792724804889280552),(210,508966138500735024),(211,4612194980716322824245),(212,4612235519711112765517),(213,1148536116573970630),(214,110016861775403971802210345),(215,16174686248),(216,220455974060076),(219,4612194982366664106037),(222,270246217769164845),(224,633902378396466156728017879217),(227,468429891147636781),(229,140204444418263),(230,65289853135181856356343849),(232,1080990367828877417),(233,5192923331761425184929978863206601),(236,138554371768461),(239,132503030849576),(241,11879702568),(243,4685941425712012869679),(245,101717106917416),(246,468430990793498671),(247,1139542655241158743),(248,136351857418281),(249,1031448572635545640),(250,936861981587079302),(253,17282012684000832248559776867069272100),(254,40877493286893090377056287892615536663),(255,38388006963242143821783062),(256,76170738909532131192266790),(259,1153058410315030729),(263,1405117107468425925369971755242266612084359209),(264,508967238012223533),(266,1764750396223819852622602906550290),(267,29140413759493),(268,8449401514412288835624),(269,1085494518219350152),(270,36573806527532011868184583),(271,17282032966409830625524029471575834628),(272,132503634845736),(273,1121528813132112079),(281,9334953287748799856712),(282,12282388532),(283,12550823988),(284,14362312789),(285,140754468937943),(287,9076816011044274528403),(288,69825297047590),(289,990910679573217332),(290,628946084029577262529404018834),(293,257522056241772224847162974228),(297,9187446939733618778165),(298,1148550411633352743),(299,42540448221151261524202161870651097289),(300,103916265185332),(302,3557064723),(303,846777896962129972),(304,846777896961998900),(305,828760198978109492),(306,846774597487591476),(307,846777896022474804),(309,8892321549808993599661),(315,69823436044574058253271172),(316,1031444175261311109),(317,534854477731978015660810477628),(318,309519165776233371478971047977),(319,1040457422299242536),(320,1121531561641410600),(321,14295834771),(323,69823509836049005923197063),(324,534855082268683806469490794558),(325,33551454891329966674599942),(326,1121531561642483752),(327,4649007399672738357326),(328,136901614297140),(329,1085494518219399334),(331,139104933036248),(332,136351858475061),(333,572025878998384695),(334,68723436593172),(335,47834259382294),(336,69826370838587),(337,33539064520726),(338,139104932790487),(339,1040457421494190213),(340,1031443076219478152),(341,727940178971597763232290635782),(344,136901614297128),(345,633901773564567414846831263784),(347,117655865196629),(348,140754199961652),(359,4575067281746565644332),(360,1040457421293019176),(361,69827377815599),(362,69825095983126),(364,454910296507981865),(365,16980090932),(366,9224371956932157210771),(367,9298149899635568771125),(374,4685941425712012894249),(376,4648863265240792809516),(378,2213848004917117214724),(380,1121513418693992488),(381,4649047937566741438519),(389,17114800343),(392,1108007568553976006),(394,27203967239142594794635270),(395,21103786568223535939442643953273323524),(396,9076883578784056729640),(398,802216581217963555740656402436),(399,8043753305820552560775),(400,9445881516150925058238),(403,990910679573143685),(404,138544169803829),(405,4058752127206357917737),(406,508963386433019940),(407,7969952822025702654004),(408,5172546823601074825702578816729141),(410,30225470027841188217004036),(411,1026937276696404133),(419,9445818454210263048399),(420,1148536666665402503),(422,1139543211306033340),(425,54168150451399864465723891528436350982),(426,1076457077361123368),(427,136903896260808),(430,633902377325937933076073472041),(433,77380587593330983256629301),(435,47834460512309),(437,77077507475602247387824328),(440,88255274419400942389723140),(441,132506520821961),(442,572024230469156911),(443,37783433377475084505653256),(446,120411020501140),(450,222855504344242882754292277269),(451,2555893131644070396427414712950838),(452,8449599697538193727694),(453,10133602312),(454,76473745650163272048615625),(455,563012083211083817),(456,139102516609076),(459,309512213788597724866498904108),(466,224306412503116),(473,9445881521649154318544),(476,255033179546553311831286497284),(481,77380661402831873436647614),(482,2535581006341135234067634657280044),(484,1153061708514320560),(485,42540468488705584999568901700238418012),(486,20937612838342158098752098853233999890),(489,140753663353045),(491,255044061059634071797563301929),(494,88255274626568174516207620),(496,76775202080543825650565174),(497,7896161326732369788982),(500,40135731363845),(502,633902377621617325143594959038),(504,53882311630898),(505,1031446375224221897),(506,140204713099493),(507,1148557009308401879),(514,55531981676597),(515,117112150016204),(519,8892303538159263228040),(524,1139537163924217958),(532,14757823148216879308818),(538,12913288373875587530812),(539,12028209428465325760518),(541,140752254075095),(545,77380550699847784177729733),(548,69826370789398),(552,69823657405496341939281973),(561,12215050373),(562,14430150708),(563,2287643987311497232388),(564,14295408692),(565,631414407583770546413858341030),(568,999917878962077846),(575,1153061707843231934),(587,1810556),(591,1139543211775819981),(592,544975691784421417),(594,69218973125758446107918388),(604,191323345494100),(606,5963285945831363350983996258435077),(607,4612172464368526991401),(609,9335047843548825288710),(612,981903479513071749),(613,9445881516150320717996),(614,68725651185684),(617,140754468659401),(620,9335137986469269258326),(623,1153060606586601646),(634,9335160512713877790870),(637,1130507972356915350),(641,4685981958661636489263),(653,12685000756),(657,1112515566226948150),(658,970576426671532297112518983686),(659,828760199582089268),(660,20605326119329653072569700807524859948),(661,1085494519158907081),(664,38388006886672702141603886),(674,69827377619015),(676,1819524076835577909),(684,619042261483807790925434208406),(688,130857387475110),(690,495452590638030889),(695,887265758219247657),(716,4686017992406457950253),(719,125905154768936),(721,3726571094802407170056),(723,37480832969673354212917292),(725,55528894341140),(726,37480722248663321169739820),(736,64080447601123426092638249),(737,20771662165439751099645084773223088172),(749,4685981958111746252841),(751,38085258954455229361668140),(753,1022420481855488052),(757,314465485176818752197870370822),(760,6936714396142232043541),(764,17281444704722641977908873823422398468),(773,140754468774062),(777,1040455773166428295),(778,8412688192242478899252),(779,1139542110049198132),(781,5704736821),(784,140203907670235),(798,1112490274037334068),(817,1085494519158989007),(821,139105000169524),(830,40878264097677729542994321149417562132),(839,414377898989232148),(847,139104396025908),(849,3726512548007116963846),(856,4685981960860659482665),(857,56631157776391),(858,14295834757),(863,1112492474402897972),(866,2068959301668795535373010177687591),(874,1153061708313116862),(875,122408425127858525367083029),(877,314470926228392185669124931588),(878,9445881522749001416924),(888,213856219611140),(889,51682885427219),(890,216055242866692),(891,218254266122244),(892,4464575975085928947734),(893,213858904293420),(894,222652312633348),(895,3318039),(896,572025878998343733),(897,37783101295547712356818964),(898,2656511300495478931460),(900,4169459613796068098093),(901,12483657775),(902,3173083187703512612868),(903,3320765255823988736044),(904,17531453724441157293981700),(905,2875675),(908,3350811),(910,3252517),(913,1148544913002610889),(915,3252519),(916,4612172457768235868181),(917,16949685340738627529944577614423408646),(918,216057927548972),(920,217707194990636),(921,999918978473730247),(922,222105241501740),(923,224854020571180),(925,125908779966665),(926,213861052039244),(927,9408924967162623992009),(928,74659618924862195027443764),(930,8449491581454282096700),(933,3252549),(934,4686036001855420047430),(935,3318085),(936,178676478173188),(938,3252551),(939,3285319),(940,3318087),(942,222657145061452),(943,136903694671924),(944,217709342736460),(945,224307217989731),(946,17114734811),(947,722988418703555085364703068164),(948,504452641725202508),(949,468430990323638319),(950,3318097),(952,3394583758416736583686),(953,139104933036245),(956,139100570148916),(957,3318109),(962,3318111),(963,571987392802971689),(968,1031443076219478163),(971,1139527817203187846),(974,563017030409297997),(979,47834460635191),(980,18135842856281024290144260),(982,18135842856281025699545094),(987,1062975421308117045),(998,8449626697142906290228),(999,10000318516),(1000,9298240007367075987509),(1002,1130504672546816052),(1004,1085494519158644788),(1005,116556286443604),(1006,950362887817560116),(1007,4686035994159442657342),(1008,544979540276461609),(1009,46733271146501),(1010,468430991934496847),(1011,77077544414123640489361580),(1012,3505268730307247964180),(1015,609133602643964089856338354214),(1022,270245117720600596),(1060,463922444504809545),(1062,69827377741886),(1066,29140413915141),(1067,69825297276990),(1068,46733271195701),(1069,46733271162933),(1070,4686036006805437251688),(1071,468418346611146757),(1072,42374010715946587046437488984683856004),(1073,90719708962869),(1074,9445818464106001842352),(1075,572024230469492798),(1077,990911774722244748),(1078,40135865565191),(1079,140202699505868),(1081,16979533911),(1082,34088551882774),(1085,9408961005854911881399),(1086,140202028376212),(1087,4612235519711314026569),(1088,1153060609405583580),(1090,427891448395448396),(1092,9445881503505534517449),(1093,4464621033075656753200),(1094,37782769240634789804351524),(1098,1031444175731146949),(1099,117112082899145),(1102,69827176415287),(1103,1040449725382860936),(1104,1153058409979543753),(1105,30240126828564),(1107,140754200223928),(1109,102815344263220),(1110,572018181410316326),(1111,76775645023141755612676297),(1112,141304357945456),(1113,1026935627428962436),(1114,140204712845525),(1115,1139529467276443796),(1116,4058752127208774164559),(1117,105015844151461),(1121,140200551833772),(1122,140204712878296),(1123,68727664648261),(1124,633901772789241148368143024181),(1129,382843355748802580),(1130,213858702778372),(1131,140754468667600),(1132,127002116546615),(1133,2068959300762027352157247196250116),(1135,250089580487348015605687042052),(1137,1126021967399051411),(1140,8855400995527280353366),(1141,972894631259349140),(1142,69822679760934),(1143,3984965149814021595204),(1144,508963937866588197),(1146,140203907473598),(1147,4686036006255144190012),(1148,572025878998401077),(1149,1121518367771648213),(1150,1108003719927685321),(1151,30831298131823994318684164),(1153,20771479574223626224264158461368246276),(1154,4169459613795531243565),(1155,21460573363691889757585447),(1157,30226466255621554296102916),(1158,3959857172),(1159,309510702373046261654355296300),(1160,122060556394697),(1161,125902470684725),(1163,34088551882790),(1165,16980091054),(1167,4685968447862754230310),(1168,69826572435503),(1169,571990141984759834),(1170,5963285945833097349437124338106409),(1174,69827377856604),(1175,69822679785510),(1176,21103725755664602350500046195415957548),(1177,68725181440053),(1178,8855464076159572877366),(1180,1153054011731607725),(1181,77380550699847784177729740),(1184,68727664943149),(1185,563017031214342189),(1186,572025879736582199),(1189,68725651447861),(1190,34088551882759),(1191,56826081301418733940015156),(1193,9076816018191838306482),(1194,8412616117598292582454),(1195,391853303446970375),(1197,140204713017559),(1198,76472675504762084393787460),(1199,69827176570927),(1200,118211393167543),(1201,279256165937225769),(1202,46732935602212),(1203,572019282331631663),(1204,16980295801),(1205,68726724927508),(1206,554002134774620228),(1207,463918595274473513),(1208,1080989268317118505),(1209,77380587534777040806412476),(1210,68725651431484),(1211,563000536661000252),(1212,314470925601283958557255327788),(1213,4685981958661636341798),(1215,38387564205356126590017591),(1218,4686036006805034557527),(1219,14905541237437658603583),(1220,1148544913941913775),(1221,136903559790678),(1223,76775866424604137023193254),(1224,140751918457033),(1225,30240126844950),(1226,544997683157966889),(1227,9076870067985173897271),(1229,544997684231725141),(1230,68727664902197),(1231,454903698095939622),(1232,4612140932571314167849),(1233,563000534983155732),(1234,9408924972110559502391),(1235,33854018585813373099032620),(1236,38387933162751200804347982),(1237,140202162692246),(1240,125352715100269),(1241,69827377741879),(1243,136905372541112),(1244,140752388227165),(1246,4686035995808710172734),(1249,1153054011731779789),(1250,1153054011731583152),(1251,468414496642506790),(1252,508946893288841254),(1253,4058752127208035762198),(1254,572024230469492830),(1262,1040450275608510671),(1264,972895730301067411),(1265,140204713033943),(1271,38387490413869084560539692),(1273,139096341798996),(1274,572019281996062758),(1275,4685981958661636407358),(1277,1153060607324954825),(1283,563017031214735420),(1288,8449626715836416032917),(1290,69827377725500),(1291,463922444504735766),(1292,1153060607526371543),(1293,14295408774),(1294,1035937873579024425),(1297,8855473099851636269140),(1298,8855401035659521876039),(1299,463918595878494230),(1307,1148536666665304214),(1308,1040457422433992870),(1309,132505782591694),(1314,76473450461726246140805320),(1320,309510702520629220342969499668),(1322,544992186539229222),(1325,1148544913740849359),(1326,8892371093802672259207),(1329,1085493419445952713),(1331,69827377872958),(1333,77380661402831873436532908),(1340,1135037413527888044),(1341,1144031967324389497),(1343,32989040254996),(1345,140204712845502),(1348,14647106647829904506884),(1350,1148550411634647175),(1351,9445818454210464374985),(1352,117111747322004),(1353,562979093835259945),(1354,8855464076159304409142),(1355,1035945576267456614),(1356,1080989268317249641),(1361,1148550410896343247),(1363,572025875709927444),(1364,454896551270432809),(1366,563012082606710825),(1371,4612172464368527310884),(1373,31131979875570177766735876),(1376,752158315597078564),(1377,218256749289476),(1382,34088551858197),(1383,68723637919792),(1385,4161200147),(1386,1117018059497611305),(1388,486445391383175204),(1390,68723033915428),(1398,572019281996062790),(1399,34155991781788153232621605),(1402,1139543212379906212),(1403,572025879736918076),(1406,990910129817329812),(1407,68725651243067),(1408,51133398310982),(1409,9408965508355497582782),(1410,69827176046639),(1412,191323345494095),(1413,1040453574143418569),(1415,972891882211803271),(1416,807168341448901064183173947460),(1418,4685941425713019543593),(1419,118209782145156),(1420,563007134804648013),(1422,563007134804615245),(1424,468430992672219143),(1425,490943492714561614),(1427,139102718173331),(1431,468429892825489444),(1433,33853944789819433645621292),(1434,8523595835),(1436,1071983720276877513),(1437,468430992873545735),(1438,990910129817288852),(1441,4612172464368527114300),(1445,468396903785209861),(1447,122060287877321),(1450,468429892288651341),(1452,1148557009711145167),(1456,463901001746030614),(1457,139104932765880),(1459,50583239294995),(1462,50583642480708),(1466,1319610221861609481),(1467,8523368657784785150088),(1469,1035953266741813289),(1472,74357129233564152391712914),(1475,8523287566048020906046),(1492,1148556459619680463),(1495,140204444623064),(1499,3837386691975651647561),(1500,4612154448320548937801),(1501,549493036985049138),(1502,1067478469435760772),(1503,3800484190580187258921),(1504,807170154911494033511581073480),(1507,68726255427661),(1508,255033179546539802133392408580),(1509,69826370822199),(1510,224853684822022),(1514,131956831363177),(1518,14832804046),(1522,572025879736934494),(1523,4612194985665400447024),(1524,4685981960860659916848),(1525,1139548160853377244),(1526,563012079385419817),(1528,4612194982366663966773),(1529,13758529669),(1530,572013781216305193),(1534,508963389319012425),(1535,572019281996005438),(1537,247613700556333164107648778244),(1539,77380587588826833606058184),(1541,129757876101284),(1542,129757876101316),(1543,9076770979996407218326),(1547,1040401338749927479),(1549,224855966539780),(1557,120960709206164),(1561,1153054011597332656),(1562,4685981958111545188425),(1563,8523368657785120546951),(1564,508966138433806372),(1566,136905372541023),(1568,52232909922324),(1569,47834259308599),(1570,9224480049372071608498),(1572,21441953300487),(1573,9445818455310043111625),(1577,1148544913740783817),(1578,9445881521099398504670),(1587,3394583758416938303494),(1592,1062975420436652196),(1595,216057591799814),(1597,1139547609218302100),(1599,69827176546359),(1604,16712081623),(1607,69822679760918),(1608,69822679785494),(1611,139104932765844),(1616,81917643235378),(1621,382846104058011670),(1622,136903493566660),(1623,1031445275242733716),(1629,69823015346224),(1631,139104932765884),(1633,69824827285557),(1634,1135039063399170237),(1636,508967238012370985),(1637,68726725247029),(1642,463918595274367017),(1645,623994323798635246088541937828),(1648,1085486270942576776),(1649,563012082606710829),(1650,3763527634444456624148),(1652,7932955736241568268438),(1655,9187469457737461080260),(1656,563009333156831302),(1658,30829748465705265861550086),(1663,51682885427238),(1668,8523251547150365376678),(1670,67625804152854),(1672,9298240002969432629444),(1673,1148550411634393254),(1675,140754200477909),(1679,1080990367828746281),(1680,727940178971584252433408524294),(1683,37783433377475084505653318),(1685,110016271317446433922424869),(1686,14631444681),(1687,4686036006805034360880),(1688,51682885484599),(1690,4612172462718655832137),(1691,463918595073040425),(1692,563000534513369133),(1694,391858251249369095),(1695,1153060608197492910),(1696,463918596079820822),(1697,4169432591651031146543),(1700,9999400968),(1702,136351858475049),(1703,68727664525357),(1704,140204712976591),(1705,47832917008422),(1706,37783101318059662709833774),(1707,139104932667576),(1708,9261373532570748764310),(1709,140204444663992),(1710,17114800312),(1719,463918596079820855),(1721,140754200477897),(1722,1153060607592603709),(1723,30240126902292),(1724,140754200477768),(1730,139102651064468),(1734,544992186538844167),(1737,4612231016111485501508),(1740,76774168810668620150923305),(1743,454892702778163205),(1744,1148557009711120606),(1745,140203907596508),(1748,9445881502405955821775),(1750,1153061706836607183),(1754,56630687899667),(1755,4058752127208774099017),(1756,391853303446970388),(1757,77380661380312225092722871),(1758,563012079989465129),(1759,47832446959624),(1762,1148550411634417840),(1764,16980353230),(1771,567505785891438668),(1772,4169432590551519699012),(1773,1139543212245459120),(1774,66498779337646440900501652),(1778,47832447107091),(1779,563017029335531597),(1780,1130530511204114494),(1782,1062970472298815684),(1785,1148536116573946006),(1786,140753663410381),(1787,508963937866604583),(1788,139102651064516),(1790,4685981958111276752969),(1793,17114800344),(1794,127008291610825),(1796,572017629976780822),(1798,382851053470777349),(1799,38386900045993434027507756),(1800,4464566973385440542788),(1801,1786065),(1802,1022438075987951764),(1804,30829305680793252013326340),(1805,4058752127205888040982),(1806,1040457421293019302),(1811,247606143699950350403966746630),(1812,68723168157732),(1813,17531416839961858464342022),(1814,572017631654699070),(1816,1153058406153371702),(1817,9445872508952139899081),(1818,544975690307805220),(1823,8855337975369738035254),(1824,418884249006489676),(1826,4686022496006420889679),(1827,572004986935435337),(1828,4575301488171192819785),(1831,109959283875945),(1832,47832917008437),(1834,963883583378350217),(1838,463904850171043881),(1839,572025879736934462),(1844,4464575966839121977352),(1850,140752388268240),(1851,391851654649405462),(1852,47833453936695),(1853,139102651064453),(1858,224854221955118),(1862,68726725238869),(1863,468414496642506788),(1866,69827377856572),(1868,572025879736934455),(1869,29140346839060),(1870,68723168157716),(1871,46733808074805),(1872,34156176249234388490338350),(1874,454910297112125460),(1875,504452641725202501),(1876,255033179546553315131432206357),(1877,2140070035821533782020),(1881,454910296508039221),(1885,572013783632502857),(1891,8523726907),(1894,122060556402889),(1896,508966138500743209),(1897,62126568210473),(1898,68726725271643),(1899,68726724976693),(1900,1153061708313116735),(1901,218257957208073),(1902,77077913371533560258347208),(1908,68727060545581),(1909,508967238012370989),(1911,47832446869511),(1913,30829748429675369062522886),(1914,4575301494218842415152),(1916,222109872152620),(1919,8322211925),(1920,554003234286264358),(1926,572024230469492791),(1927,47831507435527),(1929,135805055565988),(1930,968375087236694163),(1931,508963938873499696),(1932,122060287942864),(1935,52232909922372),(1936,224855832305670),(1938,222105577119788),(1940,4888627757517009094939016997478540),(1942,558497487125069900),(1943,572025877991931983),(1945,1085486270942593220),(1947,69521204585161854402232454),(1949,8389492795),(1950,4686017992406793510960),(1956,468400752277233669),(1960,29140078370836),(1967,34156139369251540314693640),(1970,9408695262138332397718),(1971,1783487578738401321),(1972,13429788191944442880044),(1973,1783494178157273166),(1974,76473450452714097404715028),(1975,5704687637),(1976,9445881521099398504638),(1978,1148550411634647206),(1982,1157564204669861942),(1983,1148557008704356527),(1984,563003834994483255),(1987,69827377356839),(1990,391858251249393671),(1991,468426593351049284),(1998,222105442885678),(2013,9298240007367076315284),(2015,37782363340203724858834988),(2019,12214525975),(2025,1139541013222342862),(2027,30225285519868054475153412),(2028,4575197900981179891732),(2036,1085494517682479270),(2054,9224371956933029675195),(2056,140204444623049),(2061,9445881522747994513591),(2063,2250741493062791380996),(2072,14905230449475850674213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c535818b0101 0xafc32b84f10dca 0x414042800701fa 0x1e04d87bf0122) (w 0x1ef2040cdc90db9 0x7a47154007800e 0x2462e48b02810b 0x3f614e8b3312d5)) (q (w 0xa74126876b05e1 0x41e1898dd8820b 0x3b341cd84c50e65 0x4d6240841700ea) (w 0x3a340d283970c1d 0xc14323894e82b7 0x4d20b8c5410a76 0x164c0b8418789e2))) (q (q (w 0xadc0c3800682e3 0x61c03f8bd4830f 0xc143a24007800e 0x1c021407f92ee) (w 0xafc0b840078f7a 0x11142108e4882e3 0x72633e81879d4a 0x11aa0eace3f07c5)) (q (w 0x4dc46187e70c92 0x5b470e89890a3a 0x7864a68e2683b7 0x34fa0fcc9130661) (w 0x30c0ee880f0dbe 0xbf425889170e56 0xc0008021088a 0x23fc499885b12ca)))) (q (q (q (w 0x148406081f9044e 0x7763e285431c9e 0x7e63fb81b70661 0x23fc06a830d0391) (w 0x24cc17e80c310ea 0x7e43dd80c110b6 0x2a6427886550a86 0x135c46441c983ba)) (q (w 0x24cc18688b1107e 0x72440587fb105e 0x72600381dd1532 0xb7c0dd833503c1) (w 0x12c43e88541005a 0x1f8c650807f0176 0x38a41648e9d0236 0x195429083f50f92))) (q (q (w 0x7240ea8227000e 0x58c0db87c8805b 0x20942c4802d1042 0xb604d81c9100a) (w 0x76c03fc9130f91 0x34a0e4c02d000e 0x1ec0c083ad06aa 0xbcc461901b09be)) (q (w 0x278c6a88f7f1b92 0x13c436f867f1506 0x1f240d387c080f7 0xb400381c900f6) (w 0x22c4051883e80f7 0x3acc22282c90962 0x2a6403d882f061a 0x1ee3dd81c90182))))) (q (q (q (q (w 0x218424788c500fd 0x44c2f6800d0012 0x198428e8e1d0abe 0x26003816d0caa) (w 0x1b7c6a88dc91191 0x20840db830d0f92 0x201441285890012 0x1c04d802d00f6)) (q (w 0x10cc143800e8013 0xd6c3918a370992 0x10c016c4811c0a 0x28ea004c0070012) (w 0x315431f83b314b6 0x1ee31086e509e2 0x2600380090086 0x28440dc823704c5))) (q (q (w 0x14743ec859f0632 0x6e411f800e80ff 0x14ac153831918a6 0x195428e87d90b3e) (w 0x1b7c04040d382de 0x3544040416f89e2 0x20627886550dbe 0x4620dbc0070f92)) (q (w 0x10c40d182f708c6 0x6cc0da81cf0d0a 0x1714199802904f2 0x14ec29e8a5b078e) (w 0x13c428e80310b3e 0x1c0048081005a 0x2dd40b2873c8063 0x1c0c00e812f0e36)))) (q (q (q (w 0x12d45a182cb111a 0x24d43fb8e8d1a6a 0x2a643fd89550fe2 0x3c09f88c2803b) (w 0x5b478a80e91a12 0xb400e823503d6 0x6dc00380090062 0xb8406a8118803b)) (q (w 0x19240a6826f04e6 0x9940d182250c86 0x73c0eb83330052 0x14f450883c70b8a) (w 0x1c28e859f0a76 0xbf43188acc8063 0xc3408187031b26 0x1f140168a990f82))) (q (q (w 0x74018802d0f76 0x13c40168081036e 0x760218009000e 0xb63728b590089) (w 0x2cc069819700fd 0xc631086551eea 0x76415a82af0229 0x18741108a791ee2)) (q (w 0x10444e289390766 0xb40188ba9075a 0x742f086210dca 0x1ef400480070caa) (w 0x18ac7c68ef2800f 0x338c50380e31dae 0x2b7419a82c90b2a 0xf1c6624009844e)))))) (q (q (q (q (q (w 0xb60ab805c803b 0x35419d8d590da5 0x39745b0835d05c2 0xcec03940318cae) (w 0x195c23984710c82 0x17605d8b66808b 0x1724304859312b5 0x1f2427886571b42)) (q (w 0x1ce00385790426 0x2fb46de8f6f0209 0x15e403986af0592 0x1b7c1944073800e) (w 0x15e427880730062 0x10c3e187c5000e 0x32ac06b87108063 0x35d43044073938e))) (q (q (w 0x172417082131da6 0x35444f18a831b92 0x1c2c580310dbe 0x27243dd40318f92) (w 0x12c4178891103ca 0x2fb46de894b10b2 0x13c435782130592 0x264a03fc031000e)) (q (w 0x3c9438886fd006e 0x36f43f180bb05c6 0x2a4c10982c91d3a 0x162c03f82270062) (w 0x1efa018c7c5000e 0xc401bc007132a 0x20604d882480ff 0x242018c03100fe)))) (q (q (q (w 0x55413a8e1b05c2 0x2460d283fe80ff 0x3d4139822f1805 0x272402f805901e6) (w 0x56a02cc1551cd2 0x39a42e780150266 0x3ba4109832b065a 0x5676982c30b16)) (q (w 0x84c00a827d00b1 0x7d200ac1550fde 0x19040d5405980ee 0x13c437c807f0676) (w 0x116278804501aa 0x2d3c70280cb0759 0xc408040778902 0x203c0328e6880ff))) (q (q (w 0x39a43e140bb9076 0x1c03f821300ca 0x32c00a88088197 0x195c01882130176) (w 0x1c2c5807f09e2 0x1143e1401587ee 0x162c03f80150902 0x12c0c84015800e)) (q (w 0x172408d80b51992 0x1074581825f04c2 0x12e10986410c92 0x1b1c08d8ac10acd) (w 0x195c324804b04be 0xd9406a8df30426 0x178c13387cf1a92 0x46c03284f10b16))))) (q (q (q (q (w 0x1f52025c2131c6a 0xb841368b031a92 0xafc28d8ed30bde 0x271c71a811b0096) (w 0x1fc278803100ca 0x1c10980150b16 0x3543ee8df28097 0x99c3e78d4906ca)) (q (w 0x3b4c2f78ed88197 0x46c06582bf0a36 0x1eec0328e350096 0x5427880310426) (w 0x1c03f82691a9a 0x8dc4a940318cc2 0x13c403b80308097 0x12040224015802a))) (q (q (w 0x543e240318af2 0x23144fd8888802b 0xf6c66440458dbe 0x1de03283fb0702) (w 0x540408015006d 0x3c438d8766802b 0x1ef201bcb4b11aa 0x3d7c1074015802a)) (q (w 0x1a6c147845c80ff 0x18ac33a8ed1034a 0x84c16589410b3a 0x32e78b84348103) (w 0x17e02f8f491b7d 0x1c4437982fd0195 0x3c943c282e30426 0x1bf2065c0df0102)))) (q (q (q (w 0x32c6f2818f1dde 0x17c06f80811e4a 0x17c233858b0426 0x37c2c582130102) (w 0x32e53183ac8103 0x2c5c4e3814d1ec9 0x18fc5318143101e 0x7c401740d38c86)) (q (w 0x8040a6828509f6 0x17841d6883b01a6 0x1b5432186850b92 0x13c436987ff0996) (w 0x1b9433086571506 0xb8400a88f5000e 0x1a62017c09b0f7e 0x104417e80d39372))) (q (q (w 0x1b4c3388685075a 0x23d4372865709e2 0x10c01782e1002a 0x3dc40e08dc4805f) (w 0x38e20a86e50bc2 0xc641d80310175 0x97c0a0833704d5 0x1a542588c4b1a9a)) (q (w 0xebc2fe86611666 0x15943e140bb8822 0x34c15f82c90176 0xeb4018841104d2) (w 0x178432186710d0a 0x29ac36a86d30b92 0x1b9432b8a8309e2 0x1efc003801511ea))))))) (q (q (q (q (q (q (w 0xbc17082e305ce 0x1a14065402f8136 0x1b4c5bd8a1d0c7e 0x1c32b84f100f6) (w 0xc600a88f50dca 0xc454b80e31009 0x5400385790b1e 0x195c2788a6a8063)) (q (w 0xbc0dd87bf0dca 0x54170809b0062 0x3dd45468178805f 0x5404783028177) (w 0x23e00d87bf005e 0x13c432b86e50785 0x353445d825e8197 0x12c432186870796))) (q (q (w 0x10242f380c50d9e 0x37d406580ab075a 0x1984181800b057e 0x195c00380150dca) (w 0xbc0478acf09e2 0x1fda017c01b0f7e 0x39c50e408f8176 0x1b940038579152e)) (q (w 0x36ea055c02f002a 0x188404788051a5a 0x163c05585e100f6 0x5437280070b0a) (w 0x23e017809b0062 0x2ac03d80bb1041 0x26c018808f04d2 0x54003802f0b0a)))) (q (q (q (w 0xbe1628afe800f 0xf240cf84f11b45 0x5400386e5040a 0x7ea003c09b0f7e) (w 0x1c3de40318246 0x18844e183ac800f 0x3a03dc5e10dca 0x3c62034c06900de)) (q (w 0xdac18883e708f6 0x195c003847b0856 0x1bc075800680df 0x2cf4431853c80df) (w 0x34e4387408f912a 0x2bc62240ab9c82 0x195c0478685095e 0x23e28e80070856))) (q (q (w 0x22ca057c65702dd 0x23c229850d08c6 0x27744d58b0b09a2 0x1bc003842b08f6) (w 0x1f2474e80b50f72 0x10ac23d89dd015e 0x23e3dc800700de 0x3d941b2823d001d)) (q (w 0x5b432b8b1708f2 0x2be05787c88197 0xb243e080cd04f5 0x2c5c13f80af0f8a) (w 0x23c23d89dd1356 0x2be003842b00de 0x3c365823d0ab1 0x2c5c06586130abe))))) (q (q (q (q (w 0x2bc54c827f0a3a 0x10ac32b808f02da 0x23e003806f1616 0x11ec1a489dd065d) (w 0x1c037808f0856 0x23e561899280df 0x1c03786e507a5 0x1f841fc8f1880df)) (q (w 0xc4419d847b00de 0x3ac3dd80070cae 0x407a037c4f1000e 0x1e1c1748963129a) (w 0x2a4c5548b32815f 0x34e01587c28197 0x9442d580211215 0x16bc3db40e991a6))) (q (q (w 0x1b9c11d41018a3a 0x45624182a48207 0xd5a08cc6ed07a5 0xeb2099c6ed151e) (w 0x88c3768133021a 0x1f0a09fc4830267 0x1f2c27087c517ca 0x1f2401588fb09e2)) (q (w 0x36a40bd80ec8283 0x1b8c05284f10a16 0x4fc0a087bc81db 0x68a0a0c4b1022a) (w 0x120c21d4143827a 0x25a0adc4b10dd2 0x3c5c4424097861e 0x4ca0b2c57517ca)))) (q (q (q (w 0x592099c4830962 0x11543e187c50426 0xac07641658056 0x1b8c02a40ed8906) (w 0x120c0bcc7cb02df 0x12cc258813302ca 0x5040ad87c9096a 0x50615887b88267)) (q (w 0x1f0c3e28e990cda 0x4fc24186510056 0x59407687ca82cb 0x56c3e48133027e) (w 0x1bac1e940ed8962 0x3b607687c68267 0x127c50c83470759 0xb343fe413f8dd6))) (q (q (w 0x13ac277838882b7 0x5ee187885e82cb 0x21aa0cbc33f09cd 0xd847e941ab801a) (w 0x133c0b2813e836b 0x1bac159413f88f6 0x2f220dbc4d70266 0x6ee1138ad30c36)) (q (w 0x63a0e0c4830f8d 0x235a0e4c151021e 0x1f1c0e086e900a2 0x19b4129814080a3) (w 0x70402887c90ca2 0x252c40b41418f8e 0x7564a5881e839f 0x75474c894b0fe5)))))) (q (q (q (q (q (w 0xac33682b1039e 0x70407687c90ca2 0x73e0a087c700a2 0x3b40e7894b1031) (w 0x72c0a080510f92 0x592028c1c10f8e 0x23ea0a0c4ef0332 0x1f1c1ab814109a2)) (q (w 0xb2450a88348283 0xa5c3e487c5155a 0x70432880ed0282 0x1f1a0a0c7c700a2) (w 0x252c3de4115822a 0x3b408a81998f92 0x21ec0a541158282 0x13c437183ed114e))) (q (q (w 0x70402881150056 0xb2450a40518f8e 0x121414b41158f92 0x1f0208ac1150ca2) (w 0x3b408a4141955a 0x4563e587c700a2 0x14408a86e301cd 0xb6441a40518f8e)) (q (w 0x142073c811103e 0x66208ac7c70232 0x1f1c02881150206 0x13944e6405181da) (w 0x397c0748ef881db 0x3a63ae80c10592 0x40e104814f1391 0x45628e816d0abd)))) (q (q (q (w 0x19cc50a8b230d2d 0x9440e280968233 0xb244b588d31d66 0x666268873e812f) (w 0x157c3228ddd1c29 0x19642f0816d1a26 0x7162b9897e8383 0x81c31b863b03a5)) (q (w 0x73e329828c8397 0x68a0e9c6e30191 0x34420eacd3f03c6 0xc941ce8cef0c8a) (w 0xc9c0a341d78916 0x14dc03481d4828f 0x59c31d8881195a 0x72c603860b0cce))) (q (q (w 0x122459386e909ae 0x1dca034cc971436 0x1a45b1814b0ca6 0x3bfc3de87c70f92) (w 0x2f72034c0510f7e 0x75c1cc8f3706b2 0xac192879100da 0x34c3e3414b8916)) (q (w 0x75670187ca82cf 0x1f1c24480d31d32 0xb9448341d780d2 0x73c3fa41d985d6) (w 0x4620edc7c700a2 0x1f2c6fe84e509c6 0x10e416481db01a6 0x1a43e3848903ae))))) (q (q (q (q (w 0x1f1c24484d102de 0x76c0e787f083b7 0x73e3e3848903ae 0x1efa0ebcd991079) (w 0xfe466441db80a2 0x172c6fe84e10a1a 0x13440b784d10f96 0x1eec0158d1f0912)) (q (w 0x1f1c0e781db02ce 0x20b457b883c82df 0x73c74c87ca839f 0x122470182c90056) (w 0x5bc028868d0296 0x7620e7c0690f8e 0xf8472f89f50252 0x73c3fc87f71002))) (q (q (w 0x14417c814b1c06 0x1224034868d0056 0x502028c16f0f8e 0x5bc0348051028e) (w 0x1f1426887c70912 0x4a63948ab680a3 0x1ee20a0c0510f79 0x18c461a414786ce)) (q (w 0x30416480e9049a 0x3b44a584b3096a 0x356c3e540e98ce6 0x34c07482b10ca6) (w 0x1a43e38141028e 0x173466440ed83b6 0x25bc06c831507f6 0x12cc78787bb1a82)))) (q (q (q (w 0x34c3de894b0182 0x347c034805103b6 0x34e3e3802b01da 0x1547098dad033d) (w 0x59c07487bc80ab 0x3a6034805103b6 0x3b62468e03103d 0x3b44a584b102f1)) (q (w 0x1234034805101d2 0x1463e287c701a6 0x14424484d10309 0x76a034c7bd0f8e) (w 0x19a2069c069028e 0x1f1c06986530562 0x3a63e380510dda 0x1f245b189b71005))) (q (q (w 0x4e43d640ed9dfe 0x51e37682068283 0x36420f85eb1091 0x59c6a0896f1e1e) (w 0x3a40ed80690182 0x1eec37688a08297 0x12c40a580510f8e 0x3bfc06082c91346)) (q (w 0xeb20a5c1db00d2 0x7a42aa416f9e52 0x52e0a587ca82f3 0x61647a85e71b75) (w 0xeb426a85b11bd9 0x1f0420d8765030a 0x25bc182814b0dc2 0x1f1c03482d902ce)))))))) (q (q (q (q (q (q (q (w 0x34c07481db00a2 0x3a60a3881080d3 0x1a40a586e11af1 0x1f1c069865300a2) (w 0xe4c587836c80a3 0x1cc4779808e80d3 0x34e077824c811f 0x4520a3c1bf0e11)) (q (w 0xfc1c0414b8cba 0x1bc3df41bf80b6 0x106441d41cf80a2 0xff42128dd683b3) (w 0xe04621846107f6 0x3d44c981e5042a 0x339406f8e51016e 0x1f820edc0510b12))) (q (q (w 0x148a0eec33d07f6 0x3cc43a41e18cb6 0xc1453f838305fa 0x16246c28df9016a) (w 0x1ee20f1c7c900a2 0xdec19d8c0f162e 0x1f246fc8e7b060a 0x1442c481e303c2)) (q (w 0x2cd477941e388f6 0x21b44768d771242 0x143405a87cb09c2 0x89c3e484cf1b0a) (w 0x30dc50d41eb88f6 0x1f0c3e48d850f72 0x11ec0f183f903d6 0x37dc1fd88de83c7)))) (q (q (q (w 0x27448b8405020e 0x21b417e82c7011e 0x1624113885b0186 0x23e028861b0182) (w 0xbf41808ef510ad 0x30474f8441088a 0x30e04787b8813b 0x147416881b50f6d)) (q (w 0x238c09e800e836b 0x184c29e84eb0d02 0xc343e0851d036a 0x1f2a09ec7c3060a) (w 0x6fc261813d013a 0x30c06080510b12 0x60c2e48114827b 0x78406087cb0f82))) (q (q (w 0xc340c341b58f86 0xfec1fe87e9036a 0x30404780c3027a 0x1efc0f187c90f7a) (w 0x35419d8c0e811f 0x2d418280f70942 0x19423d8d851bf2 0xafc18280568187)) (q (w 0x3b4c22080e70b26 0x79421189210c12 0x33d43868ef503d2 0xf403984c30ee2) (w 0x1ef40608cab0c36 0x46c4e3807706de 0x84c71a8121023a 0x30a02bc0510b12))))) (q (q (q (q (w 0x35c05740738cb6 0x1cc3df40af9922 0x14404787c300ae 0x12c421d40578f92) (w 0xb2437787cb142a 0x11ec34680510cc2 0x244c41a408f8f7e 0x1ef2061c81f034e)) (q (w 0xbfc1728d2f121e 0xb2447c887f0272 0x23c2c486731286 0x23c061805100ae) (w 0x3445ff405780ae 0xbac4af83fb07fa 0x942047c5890a06 0x30e0288e9b01f6))) (q (q (w 0x20cc26881651e31 0xfe406180b51b0a 0x16247758599028e 0x34623d85cb00a2) (w 0x35e42c8fd704a1 0x31fc4fb8679032d 0x154a073c5cb05d2 0x219a07dc551120e)) (q (w 0x18c4314824d05fa 0x1cd43c280e701f6 0x39e2c48ec70306 0x486028808f0b96) (w 0x2d406080230f91 0x62406141218242 0x1624090814701a2 0x142068c5cb00a2)))) (q (q (q (w 0xc72073c5cb01ce 0x3d437e834515da 0x39c06080bd016e 0x3b1c2c487350e9e) (w 0x1efa073c5cb00a2 0x30a068c05701a2 0x3443e540c3828e 0x250c16980e681a3)) (q (w 0x15c06887cb0ce6 0xd140ab855681a3 0x30e2e580c281cf 0x332479e83fd1a55) (w 0x1e8c072825d0426 0xa8439a87370dfe 0x19407b80c30f5a 0x16242e580e705da))) (q (q (w 0x38d2061c051011e 0x1bf41098ec72062 0x23c06180bd016e 0x1442c485cb01ce) (w 0x15e06880570f96 0x15a02cc1ab00b1 0x180407d4057839e 0x18c40828acf0416)) (q (w 0x1c9c25e86f6811f 0x29ec0ae88468187 0x79456740d188aa 0x39e3988f671392) (w 0x2a43b08a8906fd 0x162400d83770153 0xdbc029410580a2 0xfec1c0405380a2)))))) (q (q (q (q (q (w 0x6c0bb8e41067a 0x166c03f41218b12 0x414054867707fa 0x77403285890036) (w 0x3b6c3bb407f80a2 0x332c33a84b70242 0x2fc42ca8a070612 0xb2402885890036)) (q (w 0x15c02987ca8153 0x4a46788e4080a7 0x14642ca80ad1772 0x1441a085890036) (w 0x4863a8831c820b 0x14c00a815d0f91 0x1fda094c05100ae 0x25aa09ec7f91816))) (q (q (w 0x46c09e41478b2a 0x25ac12885930b2a 0x60410c413d8592 0x34430842d0fce) (w 0x44c4c485ed1caa 0x147413f811505a2 0x1f02006c16d0caa 0x1f0c09e800d028e)) (q (w 0x15c22a836f19ca 0x4a40288053002a 0x1abc0ed87b88227 0x3405487c0827b) (w 0x44c05b813d0f86 0x14c00a845506de 0x36094805100ae 0x3dc06c80c301cd)))) (q (q (q (w 0xa740ad8db91e1e 0x5603280510b12 0x16603e8bf300b1 0x117431a8c1b0ec5) (w 0x1fc33a8425013e 0x38d42d18249048e 0x2dc05e806500a2 0x1abc00680150426)) (q (w 0x36094805700a6 0x2c043188bfd1c81 0x25ac266824d0b36 0x1441a085890036) (w 0x349c72040158592 0x343404f89750b9a 0x6c50b8a271396 0x14e02883410b12))) (q (q (w 0x2aa03fc0f10241 0x17342e78d27058a 0x34340298633084a 0x162400d8a271396) (w 0x1fa029c0510682 0x14c00a80bd020a 0xd0402885890036 0x1f14006812900ae)) (q (w 0x39ec5938276801b 0x6b200ac47b0856 0x22c5e6802f0f46 0x1e82017cdb912ae) (w 0x3b5c0d683bb0dae 0x364061879e80a7 0x3dc12583bb0b52 0x3c3c2668f5112d6))))) (q (q (q (q (w 0xbc03280510b1e 0x3be41dd86d680af 0x23e450a817f1d2a 0x30404b408b8592) (w 0x1c3c0f68a66812f 0x3aec3a68aa713de 0xa741a0857702e6 0x4c3c4409f80a2)) (q (w 0x3c7c44284e707fa 0x2c5c27a40139f1e 0x1f22054c65f1cf6 0x34a055c00d069a) (w 0x89c0558c91057e 0x6bc0d040ab8f7e 0x89c476814d0187 0xa640c488a30236))) (q (q (w 0x14400686610156 0x29144aa84448157 0x1fcc06080330962 0x1ffc3fc8f7d0266) (w 0x17f41b780ab0fea 0x1bc3e54033801a 0x14406cc7bf0157 0x1fd4037880081cf)) (q (w 0xce01980e681e3 0x4163e481330019 0x1bac3de80a30f81 0xdbc37582b30147) (w 0x340b682931b92 0xcc3e181050f92 0x1bc41140338f7e 0x1a0c1104105907a)))) (q (q (q (w 0x2ef44598beb0c4e 0x37e42678e7b027e 0x1f241b787bf0dd6 0x1bac52282b28227) (w 0x1442c1836f0f82 0x343e181130f92 0x1bc41440338066 0x2643e44113908e)) (q (w 0xce02880330133 0x12840a6833b1471 0x303408d8305031a 0x1942c785af15ea) (w 0x2be42a80ae8243 0x1442c784d70145 0x1efc02880730242 0x1f24019800d0f86))) (q (q (w 0x1ce319821e8067 0xce02880990065 0x19cc5828f87031d 0x1ee438080328243) (w 0x33a476d838a8253 0x93439882250456 0x2d4226413d954e 0x23e417082e5027a)) (q (w 0x1f0c215847b02da 0xb2450a84b10272 0x25e3398096827b 0x17f404b813d0f79) (w 0x1a8c01f837e827b 0x8ac2968edb0b06 0x93412887311666 0x26741dd8139154e))))))) (q (q (q (q (q (q (w 0x1441648a150ce6 0x4a409e87be827f 0x168a094c033001a 0xeec1728b3305fe) (w 0xb244ce88f9142a 0x163c032817f0242 0x19cc00685fd0252 0x462090c0510066)) (q (w 0x3bc31982d51c8e 0x4fc36b8ef90112 0x28541dd88f905ca 0x226339899d0592) (w 0x222094c5fd012e 0x484094858f0036 0xcc028800d0bfa 0x48602880d90113))) (q (q (w 0xc82094c0890f95 0x1954728899705c2 0x62c07f413d8bc2 0x157c5d4863f10ca) (w 0x4f43dc816d022a 0x19542f086e50c42 0x1a3400687c30252 0x2aa207fc0330242)) (q (w 0x3b72039c12300e6 0x1c3e084d1018a 0x2dc3e180730f96 0xb240178057017a) (w 0x115407f858f00ca 0xdbc01980890242 0xbe028800d0bfa 0x60a019c2271d51)))) (q (q (q (w 0xcfc2a78401004a 0x3b6c00f838306fe 0x1cc45e4876d0f0a 0x2b4c0e182c11f3a) (w 0xba44518a7f125e 0x1442bb822703ce 0x36341ee8b20804b 0x3b6c07b80e50002)) (q (w 0x15e38e80510aee 0x1ce3e4834d0f79 0xdc415f82ab011a 0xc002822b05ea) (w 0x1bfc38e872700ae 0x15dc00687350e62 0x1ca002c051005e 0x19e415f8bb71fb2))) (q (q (w 0x1ae418186290c56 0x176408782eb0d7a 0x144017800d0aee 0x342fe8025000a) (w 0x163df802f121a 0x28a012c1330f91 0xc1425887c91eda 0x943de8e9f087e)) (q (w 0x15dc1268633001a 0xb1c3df8051005e 0x407c0694005800a 0x79c1748c8f129a) (w 0x9605b80bd044e 0x1d3c37e83450639 0x3409987bc80af 0x1406087bf0f92))))) (q (q (q (q (w 0x1ce14e813e800b 0x1efc05a8c2b0f79 0xb2450a84b1012e 0x342fe800500e6) (w 0x1243ff400581ce 0x1ce4f987c88093 0x1442bb801b013e 0xe042728ea68113)) (q (w 0x3bc07a8a1706fe 0x15dc2fe8ebb0112 0xc72044c0510682 0x1c7c378874f00b6) (w 0xf4042405b8e36 0x18cc6db8555144e 0x15dc098824f0c62 0xee201ec0510682))) (q (q (w 0x228c53f83e90386 0x23614e8db501be 0x18c46db80850aa9 0x84128824f059a) (w 0x15dc000806106fe 0x186028829d0682 0xf4042c2cd0161 0x2341c3806100b6)) (q (w 0x15dc00d8341053a 0x17f403980511b6a 0x22402885770036 0x10945db83cc807b) (w 0x310c50b89cb03da 0x15dc06f8e51012a 0x16e0288db50682 0x10941ef81790799)))) (q (q (q (w 0x285c51389cb0c5e 0x1446da83410aee 0x1fc63b852480c3 0x2f402d806101ba) (w 0xd042fe8089007a 0x1402885770036 0x3a3a002c02f001a 0x139a01ec11d1d36)) (q (w 0x153c0c186b90cf2 0xbf41808785138e 0xd1419f87ad1f3a 0x15dc03281c9007a) (w 0x18c4590405b80a2 0x172039c7ad049a 0x1bdc18e84011612 0x1db43bd802d002e))) (q (q (w 0x3e7418087310e9e 0x1f8425083b1121a 0x724039824b00b6 0x19407b803d05da) (w 0x1cc16480510aee 0xf403280f70392 0x17f406c80510aee 0x14028802f001a)) (q (w 0x1cd44cf8056805b 0x19402885771576 0xf605b80bd0182 0x1274273871301f1) (w 0x19ec76382ad0bae 0xb041148b3505ca 0x4741068e8e80af 0x15dc0e48057007a)))))) (q (q (q (q (q (w 0x36405b806500a2 0x14017802d00a2 0x17f475d8768805b 0x1f843f2896f0762) (w 0xf602883410aee 0x3444588e751039 0x375c58084cd13e6 0xf5c27083f90036)) (q (w 0x1f843f2896f0762 0x14401e83410aee 0x45c03f40578bfa 0xf40308057017a) (w 0x6c3f087e50762 0x14016834112de 0x17f4028802f0aee 0x6f465d4005801a))) (q (q (w 0x61405d400d858e 0x1b9476e840908fe 0x1fd459c87f6805b 0x183a017c7f10ff2) (w 0x245a01ec5ad0122 0x137457e405791b6 0x16e4158811103e 0x24ba02ec16d0f71)) (q (w 0x227a030c2e90d8a 0x20844038e051a5a 0x201a039c02f0296 0xbc039814b00ea) (w 0x200c00a87f0805f 0xd6c02e8560802b 0x1763e487bf002a 0xbf417f8aef04a1)))) (q (q (q (w 0xffc3f486790d76 0x27420281070eba 0x17242e8802f00ba 0x2c2c00a40738f86) (w 0x208426783f2802b 0x1f243de8015100a 0xe7c1ea852880ff 0x138403f8c4109ce)) (q (w 0x1ef400a87be80ff 0xc0434740158f92 0x31043ae84bb1e2e 0x1fc00a8405020e) (w 0x184039818309c2 0x1cd43b7877d0f12 0x563e1890d0e6e 0x1f0a02bc2e900ad))) (q (q (w 0x2dc02b80c100ba 0x201202bc015017a 0x1f243de8d850f2e 0x3b1c39a86fd006a) (w 0x2f405b80570b92 0x5600a80b50182 0x15e41a806f1041 0x56028801501b1)) (q (w 0x183478b89a906e9 0x259c2e9892105d6 0x5406c805d8416 0x1eea00ac051000a) (w 0x227a030c00501d6 0x1ce7028d2d00ea 0x30a03fc80b104a 0x53407788a30236))))) (q (q (q (q (w 0x9a44978c910532 0x1b2044c0510cc2 0x1ee4240821b13c2 0x23603f87bb06b6) (w 0x9c71985e51235 0x2343df40278dd6 0x143e1807f0112 0x1bc420407f802a)) (q (w 0x134c4084089904a 0x14408986eb00de 0x20ac0648006811b 0x224375808d100a) (w 0x14028807f0226 0xb443f94015802a 0x13845c3407f902a 0xba44978451029a))) (q (q (w 0x60c27081348113 0x1fc060802f0b92 0xd6c044857d01d6 0x9c1d6408d80a2) (w 0x9e3f98e0512c2 0x1bac4fd84c90671 0x4042408e051e66 0x3ac1ad87c5004e)) (q (w 0xd6c044808d0f92 0x1400a87c30f76 0x4140398810802b 0x14028806f002a) (w 0x5602880990f7e 0x16a013c0050f75 0x35dc05a80c10112 0x1440378455000a)))) (q (q (q (w 0x9c00a87c306b6 0x12ec3a5877680b7 0x1adc1db831b1882 0x49c34788d30b92) (w 0x94403f802f0c5a 0x11543e185ab049a 0xd6c0758189058e 0x1400a87c3004e)) (q (w 0x14422a80d900b6 0x19c0ec40158f92 0x1f240288015005f 0x5411380ae802b) (w 0x16e028845501b2 0x215a033cdc90a29 0x139c7ec863302c2 0x249401e839f0742))) (q (q (w 0x1cc43b687850e4e 0x162c109805d0e6a 0x235a02ec051121a 0x12047028d2d0dd6) (w 0x11543de805d0f8a 0x9c075818901d6 0x16c00a80050f86 0x9e22a805101b2)) (q (w 0x3d4403080c11005 0x3ac0c4405b800a 0x9c00a805b1ea2 0x1f24028802f0f92) (w 0x201477f8802802b 0xbe003810a804f 0x30401f821d14a9 0xbac48f405b80a2))))))))) (q (q (q (q (q (q (q (q (w 0x1762bc85d902a2 0xe9433c8bbb1139 0x175c2a58403077a 0x22e2030c92f044e) (w 0x31fc49886bd0c52 0x169c030407385d2 0x6425c80730b96 0x1db43bd801f1b3e)) (q (w 0x24347ce8e850dfa 0x29fc0f38ad3129a 0xba400680251146 0xd3a00cc455044e) (w 0x7e07d8d210bae 0x407282170c62 0x1cd43ac86ff0006 0xe486872d0e4a))) (q (q (w 0xfc5908c490aa9 0x18c411586fd004b 0x1bec38d800306e2 0x3da001c90d0e6a) (w 0x49c012870d0e0a 0x93412886310456 0x7a001c003058e 0x1cb439287350eb2)) (q (w 0x115400c8002803f 0x8e05a8022804b 0xe452a4025804a 0x7c59d803f01ee) (w 0x14422a890d0b56 0x6401280230a32 0x1e0200cc005002a 0xf645e084e70eaa)))) (q (q (q (w 0x1af431486790aa2 0x8e2ec82eb0d72 0x110421084e710ad 0x1cd401085d70f0a) (w 0x344b281bb00e6 0x186c060802305d2 0x7e2d5801e804b 0x94001851900b6)) (q (w 0x8c00c80c10c36 0x6600a800508aa 0x204c03984d911d1 0x361348cc3001a) (w 0x7a01cc4870551 0xaaa00fc519121a 0x1c943a98407086e 0x2d463b88b711d6))) (q (q (w 0xd401c8821003e 0x2c9c35a806d001e 0x344028813090e 0x8a006c05113e6) (w 0x36028800d13e6 0x8c001805b003d 0x3404d80c1004a 0x1400a80510032)) (q (w 0x360ef860a8007 0x6640381b71015 0x1bac20a899100cd 0x1400c84810f8a) (w 0x14400185710ad6 0x346ed4019802a 0x5740f780270dd6 0x15c400c817d0f7e))))) (q (q (q (q (w 0x5402880030ad6 0x2a44034003800a 0x1ef2006c8030fe2 0x15bc6fc401981d6) (w 0x2fd400c8803001a 0x222c1da803c801b 0x15e410985cb0d62 0x37241b187c0803f)) (q (w 0x7c3e286eb1322 0x3d4439a876d0f76 0x17400680c10c36 0x97437e401f80a2) (w 0x48c28c812500b6 0x186c7a88735003e 0x15e402e800d0182 0x8cc402400d80a2))) (q (q (w 0x344f987be803f 0xc006804300a2 0xe0028051002a 0x1bc40880eb103d) (w 0x121c022882a801b 0x34017801f02ba 0x3bfc06c400d80a2 0x14001800d00a2)) (q (w 0x1bc40840038f92 0x1c40f400d900a 0x7e0e087c4802b 0xb5422d80dd06a1) (w 0x8e1d184e3084a 0x12dc06087e301ad 0x166c3ac877b0046 0x2bdc74a85491286)))) (q (q (q (w 0xb243398139142a 0xc142be8bf0804b 0x134465784530f82 0x1f02017c48700a2) (w 0x164c2ca811b18e2 0xbc05a896b04a2 0xbe04d80150592 0x9601287bb00a2)) (q (w 0xd602885711309 0x9ec2688caf0f81 0x93201cc487016a 0x25ac4868085011e) (w 0xf602885710592 0x5401e80390f75 0x942b8899b006a 0x34f2012c2c900a2))) (q (q (w 0x2470c89430c56 0x1e2004c2e7044e 0x241447883f10b9a 0x242b880950066) (w 0x264c10b8903016e 0xd9c74e82e305ce 0x89c7148e5101be 0x2602882c9004a)) (q (w 0x1f0447c86d7130d 0x285474a83bb0ce6 0x28542588caf0592 0x26c3de80b50592) (w 0x12da012c7bb00a2 0x1cdc3ad877d0046 0x26c012890d010a 0x285474a83bb0272)))))) (q (q (q (q (q (w 0x1f2a011c0510592 0x1ee426887c3003e 0x394417080e2803f 0x7c3e187cb0f8a) (w 0x26c00a80b50f76 0x29743e1402580a2 0x31c036800f0f8a 0x1eec243801f019a)) (q (w 0x26c00a802519ca 0xc004802300a2 0x3bc16a401f800a 0x26c16481730232) (w 0x1acc3d4402380a2 0x2ccc096870f09c6 0xb4c486808504a2 0x285474a83bb02e6))) (q (q (w 0x8e00480230592 0x1f2c0cc8aa310dd 0x1f14548848709a2 0x5405a87bb004b) (w 0x4032019c0510136 0xeb411084e10d12 0xcec1ac81a308b6 0x33841cd816b088e)) (q (w 0x1054036800f081e 0x121c35a87c5018e 0x46c3dd80250f72 0x93412884b10c66) (w 0x540198e9d099a 0x8c02882c90136 0x140018009003e 0x1eec00c87be8013)))) (q (q (q (w 0x30400480050033 0x14b409c80d6803f 0x2144b588d304a2 0x2400c82c90fc6) (w 0x66001801f000a 0x1f2a00fc0eb0f7d 0x3400f8023800e 0x14400280090032)) (q (w 0x1400f87ba8013 0x162c1098d2e8033 0x4e409180fd1f7e 0x12d4042890d04a2) (w 0xb2402880c1099a 0x6400180090f7a 0x7e16481408033 0xce33989431e1e))) (q (q (w 0x7e7878085003d 0x18cc16a8f2f0231 0x7c02980cb01de 0x28544ce81390776) (w 0x14404d86730592 0xd407a808a803f 0x7c01980510b16 0x6600180090032)) (q (w 0x73200fc05101b2 0x14404d8015090e 0x1f041b987c48067 0x14404d80150066) (w 0x26841dd80308067 0x26c2c282c9097e 0xc004801f00a2 0x1f40b74031800a))))) (q (q (q (q (w 0x1d9426880c5075a 0x202c01888070836 0xc00280331022 0x7c04d80150012) (w 0x7a004c0510032 0xc0288019005e 0xe00287bb0012 0x17ea002c6e50191)) (q (w 0x10cc47e400983ee 0x120432d88af048a 0x7e1d98c548033 0x7a017c19f05b9) (w 0x1b9403d840909e6 0x2ffc22c89f6803f 0xce001804a8063 0xc5c36d40358372))) (q (q (w 0x9d42e882a30082 0x32ec16a8e7915a6 0x17c06f82e90892 0xa2201cc58b0426) (w 0x172c174844901aa 0xfe0018464807b 0x1f2401f815d0f7d 0x12e001800a808b)) (q (w 0x14600184691b09 0x1f1a029c0030501 0x96465f405b808a 0x1760018c9716c6) (w 0x17e001819d0cd1 0x16e02d805d0f91 0x1cec2438d2d0949 0x14f202ec003064a)))) (q (q (q (w 0x16c3468c0b003a 0x3c6200ec0030b3e 0x11943df40619c26 0x11a413240678006) (w 0x153c4044079844a 0x31fc46c8e7704ea 0x1ee06f867305d2 0x202a03ec3730f75)) (q (w 0xa2a03fc07d00ba 0x353c13a822d0686 0xba463f8c8f1cee 0x21606f8673019e) (w 0x1f0a044c57705f5 0x22400fc7cb003e 0x1f1402d807f010a 0x1e431a407f80ce))) (q (q (w 0x57c0d887630852 0x2b4c1ba82bf0586 0x25144d989411cbe 0x10e4290867305d2) (w 0x364001805b0b3e 0x1ee042807a80f3 0x1474605801d1f75 0x11a42cf805b0d1a)) (q (w 0x22426887c30006 0x17f402e807b0f76 0x1f1c03f807900b6 0x17601c8080803b) (w 0x1e602d807d0f8a 0x7a03dccd50f85 0x1e466a807b11b2 0x16c033805d0f8a))))))) (q (q (q (q (q (q (w 0x3b4200ec7c7003a 0x743dc401f9aaa 0x11a431e401d8096 0x742cf819d00a6) (w 0x1e600e84890006 0x1ee00184d10485 0x1cec696407d8c76 0x1fe0018325094a)) (q (w 0x1384234837d00c1 0x1224001805b1366 0x21c0eb405b803a 0x1e400e802b06e6) (w 0x152030c06700b6 0x1fc0eb80a50dc6 0x18402d801d0056 0x74244807900ce))) (q (q (w 0x2e001800b0f72 0xc50a81711259 0x5542ba8f00803b 0x25ea02dc5cb1e1a) (w 0x1c2030c2e902aa 0xc131406780d6 0x1c6001826480d7 0x96203cc00308d1)) (q (w 0xc097407f8006 0x21600182348103 0x512043c003046d 0xc16d408b8006) (w 0x23e00182b8811b 0x17c2048c0030a4d 0xc30a40958006 0x26600182ce812f)))) (q (q (q (w 0x19aa04ec0030c2d 0xc34f409f8006 0x2a600186be8147 0x1de2057c0030e81) (w 0xc3e640b18006 0x2ee001813a816f 0x1f6205ec0030ebd 0xc1c840c18006)) (q (w 0x31e00182908187 0x7ca065c0031155 0xc0ce40cd8006 0x346001859e819f) (w 0xda059c0030165 0x8b42e140038006 0xb4c2a28d4f0c66 0x55458a82e911da))) (q (q (w 0x3c4a01bc5790ce6 0x1c2a069c0a919b6 0xb2c4d340338066 0x23dc4268a670586) (w 0x12d4019870e81ab 0x24b47468f3b075a 0x26cc2c985b107be 0x299c2e480bb1a9e)) (q (w 0x30428e800b05d2 0xce32d86630ce6 0x18cc116800314a1 0x1f7a001c26f04ea) (w 0x2ee25a84b305d2 0x1aea051c0a30f91 0x7206bc6790926 0xba400587bd137a))))) (q (q (q (q (w 0x115406880a3003b 0x38e64487c681bb 0x1f0a06ec0dd0156 0x14843de8033006e) (w 0xce06e80a30016 0x19cc34c8301138d 0xce01980e2806f 0x9bc508822500d5)) (q (w 0x271c0c682ff0236 0x2aa06ec0650016 0xce64487c70066 0x5542bc82d30005) (w 0x26cc1ef86731a9e 0x3a001c2e914ce 0x37a47f4835f005e 0x379c3f4402f8ac2))) (q (q (w 0x23b413a863301de 0x14ac017814d0157 0x22c0688003152e 0x1ef404d8521003a) (w 0xf7c27086730b92 0x25a43e48a671366 0x2c0038a7b05d2 0x76068801c805f)) (q (w 0x35428e814f01b9 0x3534001858f152e 0x26c0178805003a 0xba44b487c90f7a) (w 0x1484330800714f6 0x26da001c0330016 0xbe3e3801d819e 0x1bb406780af00bd)))) (q (q (q (w 0x50a045c0d10016 0x8840dc802902d2 0x28442d880cb0666 0x14740608c0b019a) (w 0x209c4068d6f1072 0x344017808b1036 0x30601980030016 0x1f1a065c1551aa5)) (q (w 0x30f44d940dd8006 0x204a06ec0a301ba 0x2ec01b40e38b82 0x38c0aa88050af6) (w 0x1f0c17480cb0016 0x30406e87c70056 0xde01980030146 0x21140d787650165))) (q (q (w 0x752017c02f0116 0x20e2045c7c7091a 0x20344228cd5005a 0x33543dd402d904e) (w 0x2ce3df80a38f86 0xbc045802d0056 0x1f140198003006e 0x194424180528007)) (q (w 0xe00187b8805b 0x262017c58d00c1 0x63c0c8814f0386 0x181c7b4843c8067) (w 0x1bec1fe83070f36 0x19e419f81590e1e 0x219c4fb897b0c56 0x172c5e582e90422)))))) (q (q (q (q (q (w 0x1f0c2b8803c806f 0x1f1c001803d8902 0xdc039408b805a 0x25ec10887bd02b2) (w 0x2c29082e91d32 0x383201bc0030b96 0x1dfc3c486f51e42 0x15441ec888509ce)) (q (w 0x36c314862b0cf2 0x382435c8ad317fe 0x115401b40738b96 0x22c00185fd03a2) (w 0xb43e340378f86 0x2846474037806e 0x8b416189230e32 0x1c2045c70f074a))) (q (q (w 0x2212038c1b9010e 0xeb412083fd0922 0xcec1b0814d06f6 0x17242e8855d0abe) (w 0x3aaa043c65b08aa 0x21c10884491796 0x1eec2c482e912ce 0xccc00883050b26)) (q (w 0x2c068853b078e 0xc2fe86af0032 0x4601b851d019a 0xd840b480350759) (w 0xd632d855d0abe 0x1c604e816900e1 0x1c44c781f70345 0x444218137006a)))) (q (q (q (w 0xa4508865b005a 0x34429d83c70666 0x17f435780190016 0xdc28e80cd0006) (w 0x8940a688ec8023 0x17140d980b7131e 0x3341e380110d1a 0x196c00c8a110a76)) (q (w 0x2c06880370a3a 0x4635780030bfa 0x44001805b0f85 0x6600c87ba8053) (w 0x1dc201ac0030bfa 0x46c59a80951dea 0x3a3c03b803302a6 0x1ef401a80651392))) (q (q (w 0x2c2c58ed3057e 0xc10982e90d5e 0x1f1a019c0110052 0xa401980358056) (w 0x12044c8804e8067 0x17f437780191012 0xd4a00cc4e10006 0x17e40008063002e)) (q (w 0x126431a822f0032 0x1d8c76881110922 0xb0c0af80470eb6 0x174c2708ed31dd2) (w 0x299c377884d1a5e 0x17f429086610b16 0xba434684550d5e 0x19cc0088f0d0426))))) (q (q (q (q (w 0xa2008c0030066 0x1ef2008c011006a 0x5e00880430016 0x3c4c05486e919b5) (w 0x33c029866f0c72 0x2c401881b091a 0x18e4069401981a2 0xa606880cf00a6)) (q (w 0xa2019c0170f8d 0x3a644044029891a 0x1a34019802b0052 0x17f400b80190472) (w 0x1f6a00cc0110006 0x209a014c00b00b6 0x12c40c940359316 0x138427184e51d9a))) (q (q (w 0x1484019848d1366 0x8e43398f0d006a 0x5c00180190052 0xac40440378022) (w 0x19cc7868037101a 0x5c00c80290472 0xd200bc0030022 0x1f0a00cc6611d32)) (q (w 0x1ba43e48019038a 0xac06780af00be 0xc00580d10066 0x6600b836f0022) (w 0xac3e4802f014d 0x4400b80190066 0x5ea014c00b0006 0xb0c165871107fa)))) (q (q (q (w 0x24c56989c90a62 0x40c17482131366 0xa466a88170b1a 0x64019802b0f7e) (w 0x5c00880030016 0x4600a881a8007 0xc008809b0f8d 0xc06c400b8016)) (q (w 0x1f2a005c00b0f8e 0xc00580cf1aba 0xe00187ca802b 0x35cc059800b0616) (w 0x5400186e30c9a 0x12c3dc800b0056 0x2d543ab8b108007 0xf7c2738f2d0f06))) (q (q (w 0x35c4ae889d18fe 0x2e18682e90962 0x23ba00ac0030f81 0x1ee200bc3130b2e) (w 0x12c02440198096 0xbe04881488053 0xc418817d1065 0xba40f480aa8067)) (q (w 0x19cc63f89b307be 0xde067866e806b 0xc21580971701 0x1f24046804c8087) (w 0x14647c080828093 0x22c06a87e90842 0x21341ef8035178e 0x543398d4f14ce)))))))) (q (q (q (q (q (w 0xfc3de403585d2 0x1efc00c8049006a 0x2c6463340198f8a 0x7fc2a78e78806b) (w 0x1ee422482e9115a 0x12600c8fc7002a 0x6402488730f91 0x153c53340498096)) (q (w 0xba406f8e7704ea 0x1243e3404d8032 0xc017806a8093 0x1f240b180ec805f) (w 0x13e00180cf08aa 0x38c43f98d410fe1 0x1343e14053811e 0x33c0158fc700a6))) (q (q (w 0x23c01b8489003a 0x64024804f0dda 0xde0018162803b 0x5400c8bbf0fb5) (w 0x133c03f86a8809b 0x1f4103404f98f6 0x14e02484890dda 0x14c3dc802b0145)) (q (w 0x14e00e80490032 0x199c31b809f0f91 0x16e024848d0dda 0xf1c22180091865) (w 0x1a3412b83a700d2 0x1abc246841500b6 0x1bb4015801908aa 0x2600180530092)))) (q (q (q (w 0x9e3e48037004d 0x12401580cb1011 0x16e1748019003a 0x138c3d3879d0709) (w 0x13408489b31b72 0x74330801500b6 0x14c00480270ce6 0x13600c84550092)) (q (w 0x1fc43fc895512dd 0x14c004804d0fe6 0x74024802b0032 0x1bb404740098006) (w 0x263e280090092 0xc144ae401980c2 0x19c2708395113a 0xc0b18804803b))) (q (q (w 0x1fdc00c882c8093 0x1d45bb404d8006 0x24240803d082e 0x1ef403987c2807b) (w 0x14e00482e9007e 0x10f45b6801312f1 0x71c0058445002e 0xc34004857d057e)) (q (w 0x3cc70c82748017 0x5ec70883830076 0x31fa009c30d15a6 0x4c301860512da) (w 0xc3400583030416 0x150c01f87bd0f76 0x2b4c3e4803d00a6 0x2400a857d05d2))))) (q (q (q (q (w 0x2c400e40138f72 0x34b424084971222 0x1ef200bc35b1c0a 0x5c3dd80510016) (w 0x3b4c56982bf0f86 0xba400c87c9002a 0x4c6a6800915aa 0x2e3e387b90006)) (q (w 0x1e2427389b11da9 0x174c2e8829b02be 0xba474c884d14ce 0x4e001800b0012) (w 0xb2c01f83c50fe5 0x3a5472285d30586 0x1fdc54a893510ba 0xc33980090bfa))) (q (q (w 0x12c3e3800b0026 0x1fcc00c87da8017 0x194414b87c88027 0xb400540178906) (w 0x1fdc786882c8033 0x288a00ec0030012 0xfc2e985d1078a 0x17f457b8be70596)) (q (w 0x84c2ca8f3b0b02 0xac00c801d0012 0x12c00580170ce6 0x1c6c040400b8f7e) (w 0xba401840178df6 0x172c2be800b0892 0x2c22a80330012 0x2c22a80290cc2)))) (q (q (q (w 0x242e88e2c8033 0x3a84095401d8016 0x18c41168ef31c32 0x323c13a80410ba6) (w 0x37c73c82d50892 0x15f400e80e10032 0x2c22a80330012 0x2c01c82e90cc2)) (q (w 0x2c22a80290012 0x18c400081748033 0x231c597852f002e 0xb0c16585d31c1e) (w 0x24b474a8a67109a 0x19cc00585950afa 0xba400c80091d32 0x460b882c8003))) (q (q (w 0x640048e990016 0x7a000c00305d2 0x138c76982c3008e 0x213469785d309c2) (w 0x42c5821314ce 0x17f4377800b05d2 0x198400c868d0012 0x602587b90d5e)) (q (w 0x20b400485750099 0xc00088310056 0x2d8c72f87c88033 0xba44168019019e) (w 0x2441887f70056 0x2200ec0030002 0x43e3401f9d32 0x16c0cf0053))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040505),(1,229),(2,140203907522761),(3,17114497145),(4,1040496),(5,1040470),(6,900789202827526216),(8,136353669955668),(9,64079783626441306889945129),(10,100),(11,2140029502325107499012),(12,100064081772585),(13,66527433515093),(14,117110203211876),(15,69827377815607),(17,14228111481),(18,959377231481651312),(19,117661972889724),(20,2031743),(21,2040039),(22,12416180264),(23,828760197904236585),(26,309516445619311729872850157574),(27,16980295753),(31,1761493),(33,74357129233564152593186998),(34,14295203961),(36,139102583849046),(37,183),(39,77380587633874374550503609),(42,140754602901720),(43,1026889992394014806),(44,544759511417509707145412771881),(46,4612231016110545625129),(54,110510717607976),(55,17114521721),(59,508963937799708713),(60,1745045),(61,14497259730),(63,12685090965),(66,1499315),(68,4649124498760406736951),(71,17181909175),(82,140204444614875),(86,508963389520404559),(94,16711876791),(97,16980287672),(98,140203907580111),(99,16711622839),(100,140754602860745),(103,16711622696),(108,8456708182),(116,76775977132095673730056264),(120,819724409534857270),(134,17181638861),(137,1134976383652405334),(174,139102516093015),(177,139103523487817),(179,983142),(202,140754603155657),(205,17114800329),(210,508966138500735024),(212,4612235519711112765517),(229,633901773859764859622353707209),(233,140204444393673),(235,76775275948592059533156393),(254,40877493286893090377056287892615536663),(284,14362312789),(298,1148550411633352743),(299,42540448221151261524202161870651097289),(321,14295834771),(335,47834259382294),(389,17114800343),(399,8043753305820552560775),(442,572024230469156911),(446,120411020501140),(454,76473745650163272048615625),(455,563012083211083817),(482,2535581006341135234067634657280044),(664,38388006886672702141603886),(690,495452590638030889),(749,4685981958111746252841),(751,38085258954455229361668140),(858,14295834757),(891,218254266122244),(946,17114734811),(1086,140202028376212),(1099,117112082899145),(1114,140204712845525),(1141,972894631259349140),(1144,508963937866588197),(1178,8855464076159572877366),(1181,77380550699847784177729740),(1184,68727664943149),(1194,8412616117598292582454),(1207,463918595274473513),(1208,1080989268317118505),(1209,77380587534777040806412476),(1234,9408924972110559502391),(1241,69827377741879),(1243,136905372541112),(1283,563017031214735420),(1298,8855401035659521876039),(1356,1080989268317249641),(1386,1117018059497611305),(1388,486445391383175204),(1403,572025879736918076),(1422,563007134804615245),(1441,4612172464368527114300),(1495,140204444623064),(1523,4612194985665400447024),(1524,4685981960860659916848),(1564,508966138433806372),(1611,139104932765844),(1642,463918595274367017),(1663,51682885427238),(1675,140754200477909),(1688,51682885484599),(1691,463918595073040425),(1696,463918596079820822),(1697,4169432591651031146543),(1702,136351858475049),(1707,139104932667576),(1710,17114800312),(1719,463918596079820855),(1737,4612231016111485501508),(1756,391853303446970388),(1771,567505785891438668),(1824,418884249006489676),(1898,68726725271643),(1919,8322211925),(1949,8389492795),(1973,1783494178157273166),(2056,140204444623049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x122403d863b0cd9 0x25ca016c02d0052 0x325c374807f0396 0x242fe8d4d0912) (w 0xb40618003099e 0x242ed87c28063 0x2fa43fc40338056 0x742ca802b0066)) (q (w 0x2410980310f92 0x7600087c7005a 0x11543e48d57004d 0x14c2013c0cf0016) (w 0xba4339800906ea 0x6a457b800b1366 0x2400a801f102e 0x9c3dc86730056))) (q (q (w 0xf1200fc01d0052 0x2f9c16585d30ba2 0x3bfc2ca8f3b15ee 0x84c00c85810026) (w 0x2c004801d003e 0x364000c04b0002 0x402280228013 0x322009c7c70017)) (q (w 0x243e340198dbe 0x403c8024803b 0x19d458e8e40803f 0xb2c4a088f10d36) (w 0x842ca8f3b002e 0x364c61c80ad1a86 0x6c28c801f0b2a 0x404487bb0ad6)))) (q (q (q (w 0x15ac00d80110f72 0x400e80150026 0x1f2a009c04b0f8e 0xc7c00740178002) (w 0xdf447586b500da 0x1c24380790506 0x954230400f802e 0x37c4d284e119fe)) (q (w 0xff476a8dd6803b 0xbf430781a51a62 0x390200fc0010602 0xc243158675053e) (w 0x7c5a18a070d36 0x37c3e087c50b2a 0x2a643e487bb0006 0x10e40ae87c3003a))) (q (q (w 0x5c0098003000e 0x1f1c3dc8009001e 0x26dc420400f8096 0x357441a40138002) (w 0x5a00ec0010006 0x3e00780cf1aba 0x1ad46a68649005d 0x3c243807900f6)) (q (w 0x7e00088110cc2 0x225c49d85c90ac9 0x20f431b863b009e 0xac00980e90dda) (w 0x20d4400801f108a 0x3c4088841082a 0x1402580010006 0x2062002c7bb0f8a))))) (q (q (q (q (w 0x4440f88032022 0xeb2002c001000a 0x1d9420d80c500b2 0x36e405a800f09a2) (w 0x243dc800f06de 0x13c432b80428027 0x7e1b787bf08f6 0x1ee40078cd502cd)) (q (w 0x143de8013003e 0x345a002c04b002e 0x1f12009c64d0dc6 0xac4164005800a) (w 0x3c56a85810aea 0x643e4401f8006 0x2e0058001108a 0x121c005838d0f91))) (q (q (w 0x122005c0030bfa 0x203c40688b502ba 0x400588110026 0x1743dc400b800a) (w 0x3c00280090033 0x211403c887c8013 0x26000800b0012 0x12c00481d3002d)) (q (w 0x17402587f08013 0x2044009880d001a 0x4002800b0012 0x20c2004c7bd001e) (w 0x2e000800300ae 0x3c6a680c3108d 0x58c089400d8002 0x86000800300de)))) (q (q (q (w 0x8442188b5104d 0xdc3e4400d801a 0xe3a006c00d08aa 0x53c79d80770bbe) (w 0x6440c7811f02aa 0x194109801f01e2 0x8600780010b2a 0x2c010803f104d)) (q (w 0x64007400b801a 0x14006800b0f8e 0x12c00080110012 0x4c01f882a800b) (w 0xc2c3df400b8002 0x2c0008005103e 0x2f4400400b800a 0x4c24481d7001b))) (q (q (w 0x1ef400780010056 0x241b780050016 0x362004c439000b 0x211441a85850036) (w 0xc00780050002 0x2c00387c68017 0x47c1e240078012 0x154c2e785cd15b2)) (q (w 0x7c2ca851902aa 0x165479d8005001e 0x1c18580168017 0x201a009c7bf0023) (w 0x20b43718cd5032a 0x4c003802b106a 0x66000800f0006 0x12345d7810d04ad)))))) (q (q (q (q (w 0x4411c868d0056 0x2400280070dda 0x35bc00240098006 0x6c00487ba8037) (w 0x2c42040098026 0x2400c80110472 0x8e200dc0050002 0x1400c80110016)) (q (w 0x289424680548017 0x1b8c0528d370016 0x1c00880090036 0x1a004c00f0026) (w 0x3dac01a400ba022 0x2fc19e83430dee 0x1946dc837f0172 0x4411c830d0b0e))) (q (q (w 0x1400780130032 0x640ca88088033 0xac004883d0dc6 0x32004c001000e) (w 0x4003848d0016 0x35041a081fc8017 0x20440428653018e 0x4002800f1002)) (q (w 0x54186896e8003 0x1eec002800f0026 0x5a005c0090016 0x72006c0070336) (w 0xc00387f7018e 0x255449a852e802b 0x146400086e3011e 0x2c0068971002a)))) (w 0x4c00380110472 0x14001800f0012 0x402587f88003 0x3802b0012)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h58 h59 h64 h76 h79 h116 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u12 Z783 12) 16) 32)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u72 := (R (R (R Z3897 u8 8) u15 15) u79 79)
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u112 := (R (R (R Z3972 u15 15) u48 48) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4064,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),(R (R Z2035 u8 8) u48 48),Z2863⟩,⟨(R u78 Z293 78),Z1376,(R u112 Z2254 112),(R u121 Z3137 121)⟩,⟨(R u78 Z654 78),(R u32 (R u16 Z1620 16) 32),(R u112 Z2469 112),Z3327⟩,⟨Z990,(R (R Z1843 u44 44) u164 164),Z2660,Z3753⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4125,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u72 Z1227 72),(R u57 Z2070 57),(R Z2908 u116 116)⟩,⟨(R u1 Z417 1),(R u21 Z1449 21),(R u101 Z2310 101),Z3199⟩,⟨Z897,Z1750,Z2541,Z3496⟩,⟨(R Z1037 u116 116),(R u37 Z1875 37),Z2770,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4164,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1282 u81 81),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨(R u12 Z475 12),(R u32 Z1501 32),(R u112 Z2356 112),Z3240⟩,⟨Z927,Z1773,(R (R Z2593 u116 116) u122 122),Z3561⟩,⟨(R u21 Z1080 21),(R u101 Z1933 101),Z2799,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u12 Z156 12),(R Z1337 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3052⟩,⟨Z528,Z1553,Z2382,Z3295⟩,⟨(R Z960 u17 17),Z1808,(R Z2643 u116 116),Z3665⟩,⟨(R u21 Z1131 21),(R u37 Z1973 37),Z2837,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1189,(R u112 Z2045 112),(R (R Z2881 u64 64) u184 184)⟩,⟨(R (R Z352 u69 69) u79 79),Z1391,(R u112 Z2261 112),(R u121 Z3150 121)⟩,⟨(R u78 Z715 78),Z1724,(R u112 Z2478 112),Z3353⟩,⟨(R (R Z1010 u28 28) u148 148),Z1848,Z2664,Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1242 57),(R Z2086 u33 33),(R u57 Z2923 57)⟩,⟨(R u65 Z441 65),(R u21 Z1458 21),(R u101 Z2317 101),(R Z3207 u122 122)⟩,⟨Z901,Z1754,Z2553,Z3505⟩,⟨(R Z1041 u116 116),(R u101 Z1891 101),(R Z2776 u53 53),Z3823⟩⟩,⟨⟨(R u65 Z118 65),Z1305,Z2154,(R u121 Z2944 121)⟩,⟨Z495,(R u32 Z1513 32),(R u78 Z2362 78),Z3251⟩,⟨(R Z932 u81 81),Z1783,Z2606,Z3632⟩,⟨(R Z1102 u150 150),(R u101 Z1938 101),Z2806,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u72 Z173 72),Z1341,Z2205,(R (R Z3100 u116 116) u122 122)⟩,⟨Z558,(R u32 Z1560 32),(R (R Z2406 u15 15) u48 48),(R u112 Z3302 112)⟩,⟨Z969,(R Z1814 u97 97),Z2648,Z3689⟩,⟨(R u21 Z1142 21),(R u101 Z1986 101),Z2841,Z4046⟩⟩⟩,⟨⟨⟨⟨Z35,Z4113,Z35,Z35⟩,(R u32 Z1197 32),(R u112 Z2051 112),Z2887⟩,⟨(R (R u72 Z401 72) u80 80),Z1424,Z2276,Z3168⟩,⟨(R (R u78 Z719 78) u80 80),Z1728,(R u112 (R Z2485 u80 80) 112),Z3441⟩,⟨(R (R Z1015 u28 28) u148 148),Z1859,Z2670,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4145,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1254 57),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),Z2329,Z3225⟩,⟨(R Z906 u17 17),Z1758,(R (R Z2563 u58 58) u178 178),Z3521⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1906 37),Z2791,Z3868⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2168 u122 122),(R u121 Z3028 121)⟩,⟨Z505,(R u78 Z1532 78),(R u112 (R u78 Z2368 78) 112),Z3259⟩,⟨Z943,(R Z1788 u33 33),(R (R Z2615 u59 59) u179 179),Z3641⟩,⟨(R u85 Z1107 85),Z1958,Z2814,Z4022⟩⟩,⟨⟨(R u72 Z180 72),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2218,Z3105⟩,⟨(R u12 Z567 12),(R Z1579 u15 15),(R u112 Z2414 112),Z3317⟩,⟨Z979,Z1819,Z2652,Z3703⟩,⟨(R u85 Z1156 85),(R u101 Z1997 101),Z2851,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4120,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u72 Z1218 72),(R u72 Z2056 72),Z2895⟩,⟨(R (R u72 Z405 72) u80 80),(R (R Z1443 u76 76) u96 96),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1734 u33 33),(R u57 Z2490 57),Z3449⟩,⟨Z1023,(R Z1868 u116 116),Z2766,Z3800⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4151,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 Z1271 121),Z2117,(R u121 Z2936 121)⟩,⟨(R u12 Z463 12),(R u85 Z1490 85),(R (R Z2352 u14 14) u48 48),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z923,(R Z1763 u97 97),(R (R Z2588 u116 116) u122 122),Z3553⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1911 37),Z2795,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u12 Z149 12),Z1326,Z2188,(R u121 Z3038 121)⟩,⟨(R u12 Z516 12),Z1544,Z2372,Z3263⟩,⟨Z954,Z1798,Z2632,Z3649⟩,⟨(R u85 Z1112 85),(R u37 Z1969 37),Z2824,Z4027⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z1370,Z2222,(R u57 Z3117 57)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1603 u79 79) u96 96),(R Z2434 u79 79),Z3322⟩,⟨(R Z983 u81 81),Z1831,Z2656,Z3746⟩,⟨(R u85 Z1166 85),Z2011,(R Z2856 u117 117),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4103,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1171 85),(R (R Z2036 u8 8) u48 48),Z2869⟩,⟨(R u72 Z332 72),Z1388,(R u112 Z2255 112),(R u121 Z3138 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u112 Z2472 112),Z3328⟩,⟨Z992,(R (R Z1844 u44 44) u164 164),Z2661,Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4126,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1230 u96 96),(R u57 Z2074 57),Z2909⟩,⟨(R u1 Z420 1),(R u21 Z1452 21),(R u101 Z2311 101),Z3204⟩,⟨Z898,Z1751,Z2544,Z3498⟩,⟨(R Z1038 u116 116),(R u37 Z1879 37),Z2771,Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4165,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1288,(R (R Z2142 u58 58) u170 170),(R u121 Z2941 121)⟩,⟨Z479,(R u32 Z1504 32),(R u112 Z2358 112),Z3242⟩,⟨Z928,Z1774,Z2594,Z3602⟩,⟨(R u21 Z1081 21),(R u101 Z1934 101),(R Z2802 u117 117),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z157,(R Z1338 u122 122),Z2197,Z3088⟩,⟨Z532,(R u32 Z1554 32),Z2394,(R u112 Z3296 112)⟩,⟨(R Z962 u17 17),Z1810,(R Z2644 u116 116),Z3666⟩,⟨(R u21 Z1133 21),(R u37 Z1974 37),Z2838,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1191 32),(R u112 (R u72 Z2046 72) 112),(R Z2882 u184 184)⟩,⟨(R u72 Z391 72),Z1392,Z2263,(R Z3155 u117 117)⟩,⟨(R u78 Z716 78),Z1725,(R u112 Z2482 112),Z3359⟩,⟨(R (R Z1011 u28 28) u148 148),Z1849,Z2665,Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4132,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1245 57),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨(R u65 Z443 65),(R u21 Z1461 21),(R u101 Z2320 101),(R Z3209 u122 122)⟩,⟨Z902,Z1755,Z2557,Z3506⟩,⟨(R u21 Z1044 21),(R u101 Z1895 101),(R Z2777 u53 53),Z3825⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2164 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u78 Z502 78),(R u32 Z1515 32),(R u78 Z2365 78),Z3252⟩,⟨(R Z934 u81 81),Z1784,Z2607,Z3635⟩,⟨(R u85 Z1103 85),(R u101 Z1939 101),Z2811,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u72 Z174 72),Z1355,Z2211,(R Z3101 u122 122)⟩,⟨(R (R Z559 u76 76) u79 79),(R u32 Z1562 32),(R u112 Z2409 112),(R u112 Z3304 112)⟩,⟨Z970,(R Z1815 u97 97),Z2649,Z3690⟩,⟨(R u21 Z1143 21),(R u101 Z1987 101),Z2842,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1200 32),(R u112 (R u72 Z2052 72) 112),Z2888⟩,⟨(R u72 Z402 72),Z1429,(R u37 Z2278 37),Z3178⟩,⟨(R (R u78 Z720 78) u80 80),Z1729,(R u112 (R Z2486 u80 80) 112),Z3443⟩,⟨Z1016,(R Z1865 u116 116),Z2753,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4146,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1256 u17 17),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨Z455,(R u85 Z1482 85),Z2335,Z3227⟩,⟨(R Z908 u17 17),(R Z1760 u97 97),(R (R Z2565 u58 58) u178 178),Z3522⟩,⟨(R u85 Z1060 85),(R u37 Z1907 37),Z2792,Z3872⟩⟩,⟨⟨(R u65 Z129 65),Z1316,(R Z2169 u122 122),(R u121 Z3029 121)⟩,⟨(R Z509 u76 76),Z1533,(R u112 Z2369 112),Z3260⟩,⟨Z944,(R Z1791 u33 33),(R (R Z2616 u59 59) u179 179),Z3644⟩,⟨(R u85 Z1108 85),(R u37 Z1959 37),Z2815,Z4023⟩⟩,⟨⟨Z183,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2219,(R u57 Z3106 57)⟩,⟨(R u16 (R u12 Z570 12) 16),Z1592,(R u112 Z2416 112),Z3318⟩,⟨Z980,Z1821,Z2653,Z3742⟩,⟨(R u85 Z1157 85),(R u101 Z1998 101),Z2852,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4121,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u72 Z1220 72),(R u112 (R u72 Z2057 72) 112),Z2900⟩,⟨Z406,(R (R Z1445 u76 76) u96 96),(R u37 Z2290 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z883,(R Z1735 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3488⟩,⟨Z1026,(R Z1869 u116 116),Z2767,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1274 121),Z2135,(R u121 Z2937 121)⟩,⟨Z469,(R u85 Z1493 85),(R (R Z2353 u14 14) u48 48),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z924,Z1765,(R (R Z2589 u116 116) u122 122),Z3557⟩,⟨Z1076,(R u37 Z1913 37),Z2796,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u12 Z150 12),Z1328,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨(R u12 Z520 12),(R u78 Z1545 78),(R u78 Z2373 78),Z3291⟩,⟨Z956,Z1799,Z2639,Z3651⟩,⟨Z1128,(R u37 Z1970 37),(R Z2829 u53 53),Z4030⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z1372,(R u112 Z2250 112),(R u57 Z3118 57)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 Z1608 32),(R u112 Z2462 112),Z3323⟩,⟨(R Z985 u81 81),(R (R Z1839 u44 44) u164 164),Z2657,Z3747⟩,⟨(R u85 Z1167 85),Z2017,(R Z2858 u117 117),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4104,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R u112 Z2042 112),Z2875⟩,⟨(R u72 Z333 72),Z1389,Z2257,(R u121 Z3143 121)⟩,⟨(R u78 Z702 78),Z1712,(R u112 Z2473 112),Z3351⟩,⟨Z993,Z1845,Z2662,Z3755⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4129,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1235,(R u57 Z2076 57),(R Z2910 u116 116)⟩,⟨(R Z429 u137 137),(R u21 Z1455 21),(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨Z899,Z1752,Z2547,Z3500⟩,⟨(R Z1039 u116 116),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2774 u53 53),Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4166,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1293,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨(R u78 Z491 78),Z1507,(R u112 (R u78 Z2359 78) 112),Z3245⟩,⟨Z929,Z1775,Z2600,Z3610⟩,⟨(R u21 Z1083 21),(R u101 Z1936 101),(R Z2803 u117 117),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u12 Z161 12),(R Z1339 u122 122),Z2200,Z3097⟩,⟨(R Z538 u15 15),(R u32 Z1557 32),Z2399,(R u112 Z3298 112)⟩,⟨Z967,Z1811,(R Z2645 u116 116),Z3668⟩,⟨(R u21 Z1140 21),(R Z1983 u167 167),Z2839,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1193 32),(R u112 Z2048 112),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u72 Z395 72),Z1393,(R u112 Z2266 112),Z3158⟩,⟨(R u78 Z717 78),Z1726,(R u112 (R Z2483 u80 80) 112),Z3427⟩,⟨(R (R Z1013 u28 28) u148 148),Z1853,Z2666,Z3769⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1248 57),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨(R u65 Z447 65),(R Z1470 u157 157),(R u101 Z2322 101),(R Z3210 u122 122)⟩,⟨Z903,Z1756,Z2560,Z3517⟩,⟨(R u21 Z1046 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2778 u53 53),Z3854⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2166 u122 122),(R u121 Z3026 121)⟩,⟨(R u78 Z503 78),Z1518,(R u112 Z2366 112),Z3257⟩,⟨Z936,Z1785,Z2610,Z3637⟩,⟨(R u85 Z1104 85),(R u101 Z1941 101),Z2812,Z4017⟩⟩,⟨⟨Z177,Z1358,Z2215,(R (R Z3102 u116 116) u122 122)⟩,⟨(R (R Z560 u76 76) u79 79),Z1566,(R u112 Z2411 112),(R u112 Z3307 112)⟩,⟨Z971,(R Z1817 u97 97),Z2650,Z3694⟩,⟨(R u21 Z1144 21),(R u101 Z1995 101),Z2849,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u72 Z1214 72),(R u112 Z2054 112),Z2893⟩,⟨(R (R u72 Z403 72) u80 80),Z1435,(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R u78 Z721 78) u80 80),Z1730,(R u112 (R Z2487 u80 80) 112),Z3446⟩,⟨Z1017,Z1866,Z2764,Z3794⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,(R u121 Z1265 121),(R u121 Z2109 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z459,(R u85 Z1487 85),Z2346,Z3231⟩,⟨Z920,(R Z1761 u97 97),(R (R Z2567 u58 58) u178 178),Z3524⟩,⟨(R u85 Z1062 85),(R u37 Z1908 37),Z2793,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1322,Z2170,(R u121 Z3036 121)⟩,⟨Z512,(R u78 Z1536 78),(R u112 (R u78 Z2370 78) 112),Z3261⟩,⟨Z945,Z1796,(R (R Z2618 u59 59) u179 179),Z3645⟩,⟨(R u85 Z1109 85),(R u37 Z1960 37),Z2816,Z4024⟩⟩,⟨⟨(R u72 Z186 72),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2220,(R u57 Z3111 57)⟩,⟨(R u16 (R u12 Z576 12) 16),Z1597,Z2420,Z3319⟩,⟨Z981,Z1822,Z2654,Z3743⟩,⟨(R u85 Z1158 85),(R u101 Z2000 101),(R Z2853 u117 117),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4122,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1221,Z2064,(R Z2906 u116 116)⟩,⟨(R u1 Z408 1),(R (R Z1446 u76 76) u96 96),(R u37 Z2291 37),Z3192⟩,⟨Z894,(R Z1737 u33 33),(R u121 Z2516 121),Z3491⟩,⟨Z1029,(R Z1870 u116 116),Z2768,Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1277 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨(R u12 Z473 12),Z1496,(R Z2354 u14 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z925,Z1770,(R (R Z2591 u116 116) u122 122),Z3559⟩,⟨(R u21 Z1077 21),(R Z1931 u166 166),Z2797,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z151,Z1331,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨(R u12 Z521 12),(R u78 Z1546 78),(R u78 Z2374 78),Z3292⟩,⟨(R Z957 u17 17),Z1800,(R Z2641 u116 116),Z3661⟩,⟨Z1129,(R u37 Z1971 37),(R Z2830 u53 53),Z4032⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z1373,Z2251,(R Z3129 u53 53)⟩,⟨(R u78 Z650 78),(R u32 (R u16 Z1609 16) 32),(R u112 Z2466 112),Z3325⟩,⟨(R Z988 u81 81),(R Z1841 u164 164),Z2658,Z3749⟩,⟨(R u85 Z1168 85),Z2023,Z2859,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4106,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u32 Z1187 32),Z2043,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u72 Z336 72),Z1390,(R u112 Z2260 112),(R u121 Z3144 121)⟩,⟨(R u78 Z714 78),Z1723,(R u112 Z2475 112),Z3352⟩,⟨Z1001,Z1846,Z2663,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1239 57),(R u57 Z2080 57),(R Z2911 u116 116)⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),(R u101 Z2316 101),(R Z3206 u122 122)⟩,⟨Z900,Z1753,Z2551,Z3501⟩,⟨(R Z1040 u116 116),(R u101 Z1889 101),(R Z2775 u53 53),Z3821⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4167,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1296,Z2152,(R u121 Z2943 121)⟩,⟨(R u78 Z492 78),(R u32 Z1511 32),Z2361,Z3246⟩,⟨(R Z930 u81 81),Z1782,Z2604,Z3613⟩,⟨(R u21 Z1085 21),(R u101 Z1937 101),(R Z2804 u117 117),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R Z164 u8 8),(R Z1340 u122 122),Z2201,(R (R Z3099 u116 116) u122 122)⟩,⟨Z554,(R u32 Z1558 32),(R (R Z2404 u15 15) u48 48),Z3301⟩,⟨Z968,(R Z1813 u97 97),Z2646,Z3670⟩,⟨(R u21 Z1141 21),(R u101 Z1985 101),Z2840,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4112,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1195,Z2049,(R (R Z2885 u64 64) u184 184)⟩,⟨(R (R u72 Z400 72) u80 80),Z1422,(R Z2273 u76 76),Z3166⟩,⟨(R (R u78 Z718 78) u80 80),Z1727,(R u112 (R Z2484 u80 80) 112),Z3428⟩,⟨(R (R Z1014 u28 28) u148 148),Z1855,Z2667,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4144,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1251 57),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),Z2325,Z3211⟩,⟨(R Z904 u17 17),Z1757,(R (R Z2562 u58 58) u178 178),Z3519⟩,⟨(R u21 Z1050 21),Z1905,Z2790,Z3866⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2167 u122 122),(R u121 Z3027 121)⟩,⟨(R u78 Z504 78),(R Z1525 u14 14),(R u112 Z2367 112),Z3258⟩,⟨Z941,(R Z1787 u33 33),Z2613,Z3639⟩,⟨(R u85 Z1106 85),Z1957,Z2813,Z4018⟩⟩,⟨⟨(R u72 Z179 72),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2217,(R (R Z3104 u116 116) u122 122)⟩,⟨(R u16 (R u12 Z566 12) 16),Z1571,(R u112 Z2413 112),(R Z3312 u96 96)⟩,⟨Z972,Z1818,Z2651,Z3696⟩,⟨(R Z1154 u151 151),(R u101 Z1996 101),Z2850,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4117,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1215,(R u112 (R u72 Z2055 72) 112),Z2894⟩,⟨(R (R u72 Z404 72) u80 80),(R (R Z1441 u76 76) u96 96),(R u37 Z2284 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z722 78),Z1732,Z2488,Z3447⟩,⟨Z1020,(R Z1867 u116 116),Z2765,Z3795⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4150,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 Z1268 121),(R Z2112 u97 97),(R u121 Z2935 121)⟩,⟨(R u12 Z462 12),(R u85 Z1488 85),(R (R Z2351 u14 14) u48 48),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z922,(R Z1762 u97 97),Z2586,Z3525⟩,⟨(R u85 Z1066 85),(R u37 Z1910 37),Z2794,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z141,Z1325,Z2181,(R u121 Z3037 121)⟩,⟨(R u12 Z515 12),(R u78 Z1543 78),(R u112 (R u78 Z2371 78) 112),Z3262⟩,⟨Z946,Z1797,(R (R Z2619 u59 59) u179 179),Z3647⟩,⟨(R u85 Z1111 85),(R u37 Z1961 37),Z2823,Z4026⟩⟩,⟨⟨(R Z191 u76 76),Z1369,Z2221,(R u57 Z3112 57)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1600 u79 79) u96 96),Z2425,Z3321⟩,⟨Z982,Z1825,Z2655,Z3745⟩,⟨(R u85 Z1159 85),Z2009,(R Z2855 u117 117),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4123,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u72 Z1224 72),(R u57 Z2067 57),(R Z2907 u116 116)⟩,⟨(R u1 Z414 1),Z1447,(R u101 Z2307 101),Z3193⟩,⟨Z896,Z1749,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3495⟩,⟨Z1036,(R u37 Z1873 37),Z2769,Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1280 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨(R u12 Z474 12),Z1500,(R (R Z2355 u14 14) u48 48),Z3239⟩,⟨Z926,Z1771,(R Z2592 u122 122),Z3560⟩,⟨(R u21 Z1078 21),(R u101 Z1932 101),Z2798,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u12 Z155 12),(R Z1336 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨(R u12 Z522 12),(R Z1548 u96 96),(R u78 Z2375 78),(R u112 Z3293 112)⟩,⟨(R Z959 u17 17),Z1801,(R Z2642 u116 116),Z3663⟩,⟨(R u21 Z1130 21),(R u37 Z1972 37),(R Z2832 u53 53),Z4033⟩⟩,⟨⟨(R u78 Z291 78),Z1375,Z2252,(R u121 Z3132 121)⟩,⟨(R u78 Z651 78),(R u32 (R u16 Z1614 16) 32),(R u112 Z2467 112),Z3326⟩,⟨Z989,(R (R Z1842 u44 44) u164 164),Z2659,Z3752⟩,⟨(R u85 Z1169 85),(R (R Z2033 u8 8) u48 48),Z2862,Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
