import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (lf 810742502202318980) (lf 47834058006599) (lf 15906480301)) (node (node (lf 7379382255801213173892) (lf 116558702215196) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226767) (lf 15906513101) (lf 2039929)) (node (node (lf 99516339626117) (lf 12214362166) (lf 99516339626117) (lf 99516339626117)) (lf 1107989974220161174) (lf 12618104419007622332438) (lf 3178765)) (node (node (lf 102815008792731) (lf 136354743648356) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 52232909938719) (lf 3457353))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (lf 819750800968704134) (lf 127008023044231) (lf 16040960209)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 11879686289) (lf 16040714439) (lf 2056379)) (node (node (lf 47830433718279) (lf 125357211287616) (lf 47830433718279) (lf 47830433718279)) (lf 8254890043) (lf 119311441666201) (lf 3490077)) (node (lf 10478164998020038606868) (lf 12819325111) (lf 59930162274341) (lf 3473749))) (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (lf 1532079) (lf 7969930299079227113608) (lf 811091)) (node (node (lf 14161207443) (lf 15435874339) (lf 14161207443) (lf 14161207443)) (lf 837769598330101906) (lf 1712273) (lf 139105000063164)) (node (node (lf 100615582834823) (lf 876611) (lf 100615582834823) (lf 100615582834823)) (lf 33539064504349) (lf 8255168603) (lf 3260715)) (node (lf 1302685) (lf 565315) (lf 108203214782563847118798886) (lf 3277151))) (node (node (node (lf 13745036271621) (lf 117657945423896) (lf 13745036271621) (lf 13745036271621)) (lf 11611185293) (lf 1695939) (lf 8121147495)) (node (node (lf 46732801155093) (lf 16644374648) (lf 46732801155093) (lf 46732801155093)) (lf 1499191) (lf 1531274456545771588) (lf 3227907)) (node (node (lf 1261038683667218452) (lf 117661971955796) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 139100906021045) (lf 14832853205) (lf 3277117)) (node (lf 811043) (lf 97926681079912863791333380) (lf 876643) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 56629748359175) (lf 9298226494919463764140)) (node (node (lf 9887797121270329483268) (lf 10469859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 15906611405) (lf 2040054)) (node (node (lf 6641530511650192507012) (lf 117659958689846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953558581) (lf 972895731106496662) (lf 3490067)) (node (node (lf 102815008776339) (lf 136354877866086) (lf 102815008776339) (lf 102815008776339)) (lf 35738356211743) (lf 1810649) (lf 3195211))) (node (node (node (lf 13221568645) (lf 3309953) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 8486466157489704943750) (lf 15973843152)) (node (node (lf 11879456905) (lf 136350046027806) (lf 11879456905) (lf 11879456905)) (lf 1466419) (lf 44535523123217) (lf 8389615709)) (node (node (lf 47832446984211) (lf 136352327729216) (lf 47832446984211) (lf 47832446984211)) (lf 12819341499) (lf 14564368537) (lf 3490079)) (node (lf 12684861589) (lf 12819292319) (lf 13134568224772871192612) (lf 3408215))) (node (node (node (lf 79187223900077411688054791) (lf 138548129792016) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1417261) (lf 972891882211803272) (lf 2056439)) (node (node (lf 1220629) (lf 12080971828) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 5704933395) (lf 137455464202430)) (node (node (lf 118208171532435) (lf 16643981379) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311925) (lf 14698569883) (lf 3375413)) (node (lf 1581215) (lf 1614019) (lf 131407143297191) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 15771828248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15906218125) (lf 1053962173398220994) (lf 7986798647)) (node (node (lf 46732801122309) (lf 12080144436) (lf 46732801122309) (lf 46732801122309)) (lf 34638307581975) (lf 1531274456545656852) (lf 3326211)) (node (node (lf 10268893333) (lf 15772319828) (lf 10268893333) (lf 10268893333)) (lf 139101174472885) (lf 121510733455517) (lf 3408193)) (node (lf 55528894275589) (lf 125908377215173) (lf 1925347) (lf 3342701)))) (node (node (node (node (lf 106662426886276) (lf 3309947) (lf 106662426886276) (lf 106662426886276)) (lf 100617059377319) (lf 118211393167559) (lf 16040911055)) (node (node (lf 918828892453732493) (lf 11275583518) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783081) (lf 5436465223) (lf 2056315)) (node (node (lf 1237015) (lf 15772074038) (lf 1237015) (lf 1237015)) (lf 66524816023607) (lf 1108003719927611542) (lf 3375385)) (node (node (lf 981871590655615122) (lf 16912449643) (lf 981871590655615122) (lf 981871590655615122)) (lf 11732417495893935505438) (lf 1859683) (lf 3342667))) (node (node (node (lf 13221666949) (lf 11275468816) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 12101532530700077023300) (lf 15973613744)) (node (node (lf 1812111379) (lf 12214255651) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 14027448521) (lf 8389501021)) (node (node (lf 84022336846697872777953286) (lf 14227767363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819325083) (lf 14564270233) (lf 3309861)) (node (lf 10551816850382935736334) (lf 4362592317) (lf 129757741858980) (lf 3539287))) (node (node (node (lf 11208351879) (lf 11275534360) (lf 11208351879) (lf 11208351879)) (lf 3020201997) (lf 647235) (lf 2056419)) (node (node (lf 29139004465171) (lf 1597608) (lf 29139004465171) (lf 29139004465171)) (lf 11363464594523139899412) (lf 14698586323) (lf 137455464202430)) (node (node (lf 118209782210711) (lf 116561655005256) (lf 118209782210711) (lf 118209782210711)) (lf 33538661785629) (lf 68725718605909) (lf 3522869)) (node (lf 1581213) (lf 1613893) (lf 1108016365720617126) (lf 3391845))) (node (node (node (lf 110512261111943) (lf 10469269532) (lf 110512261111943) (lf 110512261111943)) (lf 4228243495) (lf 7315529805) (lf 16712130775)) (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (lf 93696104703966975552176150) (lf 972894631594852500) (lf 3514795)) (node (node (lf 972861642219094152) (lf 126458199326806) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100905971885) (lf 14832803997) (lf 3547567)) (node (lf 95119098552453) (lf 117111747289221) (lf 68726792429613) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 118210990497927) (lf 16040714415)) (node (node (lf 43433863667727) (lf 10603749406) (lf 43433863667727) (lf 43433863667727)) (lf 106114751766697) (lf 5302181903) (lf 2072827)) (node (node (lf 17044108140551) (lf 13087801408) (lf 17044108140551) (lf 17044108140551)) (lf 66524279119897) (lf 119311441764505) (lf 3522841)) (node (lf 1286173) (lf 12953575607) (lf 1053968771944571074) (lf 3293521))) (node (node (node (lf 1543577607) (lf 9664225296) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 12101532530700077006856) (lf 974899)) (node (node (lf 10134659219) (lf 13422362659) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 14027432137) (lf 14020088513050138345532)) (node (node (lf 118207768879251) (lf 15301640259) (lf 118207768879251) (lf 118207768879251)) (lf 9224227824150620029082) (lf 1794139) (lf 3309863)) (node (lf 10671579279) (lf 12953575601) (lf 1892455) (lf 3277149))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 1695949) (lf 1859763)) (node (node (lf 29139004497941) (lf 15302197348) (lf 29139004497941) (lf 29139004497941)) (lf 103366241173652) (lf 14698569875) (lf 25770786880)) (node (node (lf 7896026205551422750854) (lf 13422649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 95509714830349899919622172) (lf 51132995575837) (lf 3506487)) (node (lf 864778000343957648) (lf 46734143692805) (lf 66527500755017) (lf 3539301))) (node (node (node (lf 92919001391241) (lf 105563585773596) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 7315496973) (lf 2023607)) (node (node (lf 117108525703317) (lf 15772057652) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 52232641372183) (lf 3457287)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 9298023808194401697948) (lf 139103053717709) (lf 3227975)) (node (lf 125905424130181) (lf 8412634141899923931268) (lf 15906676941) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026915284316102788) (lf 56630151028807) (lf 139104127590605)) (node (node (lf 15944059559941) (lf 117658213859356) (lf 15944059559941) (lf 15944059559941)) (lf 16040583343) (lf 14832738501) (lf 8121032761)) (node (node (lf 117108525670533) (lf 13087719478) (lf 117108525670533) (lf 117108525670533)) (lf 1107986125593821334) (lf 12618104422856248573974) (lf 3244301)) (node (node (lf 120407194837147) (lf 138553766936676) (lf 120407194837147) (lf 120407194837147)) (lf 35738356244535) (lf 52232641437727) (lf 3490121))) (node (node (node (lf 78582687194285503361908741) (lf 3178881) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1035923583082487942) (lf 7896134315035445444742) (lf 16040960177)) (node (node (lf 9346855575561) (lf 125354929586206) (lf 9346855575561) (lf 9346855575561)) (lf 12953460905) (lf 16040714383) (lf 16846119099)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 4228341787) (lf 136903762043033) (lf 3522845)) (node (lf 10478164998020038557708) (lf 12819325087) (lf 13134568226422340206660) (lf 3490133))) (node (node (node (lf 2617434119) (lf 125353990062096) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 936859236700815496) (lf 811059)) (node (node (lf 12013756563) (lf 1925155) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 1728595) (lf 139104999932092)) (node (node (lf 118207768879239) (lf 1925187) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860085) (lf 6376087579) (lf 3309867)) (node (lf 12953313433) (lf 581699) (lf 108203214755541699262988326) (lf 3293535))) (node (node (node (lf 40133315338245) (lf 125354526933016) (lf 40133315338245) (lf 40133315338245)) (lf 15906218149) (lf 1794255) (lf 8121147479)) (node (node (lf 29139004465157) (lf 16912810108) (lf 29139004465157) (lf 29139004465157)) (lf 31339772796967) (lf 1531274456545771540) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 125358553464916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 139100906021021) (lf 16980353243) (lf 3277119)) (node (lf 1351717) (lf 117111747322053) (lf 1007723) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 56630687948871) (lf 1957999)) (node (node (lf 9887797121271134789636) (lf 136349911810076) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416622097) (lf 15906480269) (lf 16712122584)) (node (node (lf 7822122132367603810436) (lf 125356540198966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772813337) (lf 1108004270019068054) (lf 3522835)) (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 35738356146207) (lf 1810641) (lf 3244363))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (lf 97318121808009) (lf 1646665) (lf 15973843120)) (node (node (lf 7674638247921714299016) (lf 138549069316126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 44535388905489) (lf 8389615677)) (node (node (lf 47830836371463) (lf 138551351017536) (lf 47830836371463) (lf 47830836371463)) (lf 12685107355) (lf 119311307448473) (lf 3522847)) (node (lf 8117414155484147122316) (lf 12819226783) (lf 13134568226422339960868) (lf 3424599))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 647245) (lf 2023651)) (node (node (lf 15944596496403) (lf 12215189558) (lf 15944596496403) (lf 15944596496403)) (lf 11363464596172608782372) (lf 6107619411) (lf 16779231422)) (node (node (lf 118209782145171) (lf 16644595832) (lf 118209782145171) (lf 118209782145171)) (lf 35738221912093) (lf 16846119067) (lf 3391797)) (node (lf 12953297049) (lf 1630403) (lf 1108016365720846534) (lf 3162467))) (node (node (node (lf 9740205143286557491204) (lf 136349643374616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 8707709976289488437388) (lf 1679437) (lf 7986667575)) (node (node (lf 83417800140907063963435012) (lf 13087703092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 93694038668630720082395158) (lf 121510330671253) (lf 3350935)) (node (node (lf 10268893321) (lf 136353669906516) (lf 10268893321) (lf 10268893321)) (lf 139101174472877) (lf 139103053766813) (lf 3440961)) (node (lf 10773132750418740527108) (lf 117111478853765) (lf 2056427) (lf 3162479)))) (node (node (node (node (lf 1089541) (lf 3342715) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 127007486189767) (lf 16040911023)) (node (node (lf 17043571204103) (lf 98966650126366) (lf 17043571204103) (lf 17043571204103)) (lf 11879702697) (lf 6376005711) (lf 8389615707)) (node (node (lf 17044108140563) (lf 136351656640566) (lf 17044108140563) (lf 17044108140563)) (lf 66524279136281) (lf 14564384981) (lf 3408153)) (node (node (lf 981886983952629915) (lf 16913358972) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691405495) (lf 6913040483) (lf 3391821))) (node (node (node (lf 13221798021) (lf 98965710602256) (lf 13221798021) (lf 13221798021)) (lf 92919873962120) (lf 12101424440460528091144) (lf 15839396016)) (node (node (lf 5570207763) (lf 12885426211) (lf 5570207763) (lf 5570207763)) (lf 3691405331) (lf 14027448521) (lf 8389500989)) (node (node (lf 84023517438318590189256710) (lf 14228676692) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16845889723) (lf 16711884953) (lf 3326245)) (node (lf 10551960982613777399830) (lf 4362592313) (lf 125909249589412) (lf 3391835))) (node (node (node (lf 11208417415) (lf 98966247473176) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 745551) (lf 2056403)) (node (node (lf 46731190509587) (lf 13423149128) (lf 46731190509587) (lf 46731190509587)) (lf 11363464596172608667668) (lf 14295916691) (lf 8389599297)) (node (node (lf 118209782145159) (lf 117661166649416) (lf 118209782145159) (lf 118209782145159)) (lf 68723570810925) (lf 51133398294557) (lf 3359031)) (node (lf 1253521) (lf 46734412161093) (lf 9076870067985174806694) (lf 3424613))) (node (node (node (lf 92919001325701) (lf 11275567132) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 6241755205) (lf 16712130743)) (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (lf 93696104730989123407757334) (lf 990909030104334484) (lf 3547567)) (node (node (lf 1269787) (lf 14362173526) (lf 1269787) (lf 1269787)) (lf 139100905971869) (lf 16980353229) (lf 3178821)) (node (lf 125905692598437) (lf 125907840311429) (lf 13429720636300764741676) (lf 3342703)))) (node (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (lf 127004935774343) (lf 127007083520135) (lf 16040911055)) (node (node (lf 96217938927759) (lf 13087522846) (lf 96217938927759) (lf 96217938927759)) (lf 97318390276241) (lf 7449862223) (lf 16980599003)) (node (node (lf 30238650343447) (lf 109964048269376) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023577) (lf 14564384969) (lf 3244315)) (node (lf 51129237069845) (lf 12953575599) (lf 1876069) (lf 3375445))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 110514274869385) (lf 1007715)) (node (node (lf 10403094675) (lf 14227767331) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 1712333) (lf 139105067180221)) (node (node (lf 87421443301511) (lf 15302418532) (lf 87421443301511) (lf 87421443301511)) (lf 1548349) (lf 6376104027) (lf 3326247)) (node (lf 12819095707) (lf 12953559217) (lf 57731273252903) (lf 3342685))) (node (node (node (lf 13745036271623) (lf 13087473688) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 1679555) (lf 1728691)) (node (node (lf 46731190542357) (lf 15436415078) (lf 46731190542357) (lf 46731190542357)) (lf 99517749035156) (lf 1744981) (lf 3162371)) (node (node (lf 1253401) (lf 15772221512) (lf 1253401) (lf 1253401)) (lf 106115557187765) (lf 68725718556701) (lf 3522871)) (node (lf 303139) (lf 55530236715013) (lf 66527500738633) (lf 3359079))) (node (node (node (lf 110512261177481) (lf 10469531676) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 100344827939109294114897932) (lf 16577781975)) (node (node (lf 99516071190661) (lf 136351522422836) (lf 99516071190661) (lf 99516071190661)) (lf 135801968320663) (lf 12618104422856248672326) (lf 3490055)) (node (node (lf 10404369013426501156891) (lf 126459138850916) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9298023808194401632412) (lf 139103053717661) (lf 3342663)) (node (lf 125906229502117) (lf 8412670170696942895236) (lf 15906676909) (lf 3506547))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 56630687899719) (lf 139104127590573)) (node (node (lf 24740957921293) (lf 125354795368476) (lf 24740957921293) (lf 24740957921293)) (lf 16040452239) (lf 15906480325) (lf 1693419988264484920)) (node (node (lf 117110136348821) (lf 109963377180726) (lf 117110136348821) (lf 117110136348821)) (lf 1107989974220062870) (lf 135804116066455) (lf 3457297)) (node (node (lf 120407060603027) (lf 15435915366) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244511) (lf 1576312102422429726) (lf 3539273))) (node (node (node (lf 10000343173) (lf 3211649) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652230) (lf 8486430125394151096454) (lf 16040730801)) (node (node (lf 10035389073414974177288) (lf 126454441230366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 11879653521) (lf 1071971074416623758) (lf 2072701)) (node (node (lf 30238650327059) (lf 12885778496) (lf 30238650327059) (lf 30238650327059)) (lf 8254906427) (lf 14564368585) (lf 3359007)) (node (lf 10537361557) (lf 105015642808479) (lf 13134568226422340206628) (lf 3539285))) (node (node (node (lf 4764917767) (lf 126453501706256) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 972888033719779464) (lf 679987)) (node (node (lf 14161240211) (lf 16643981347) (lf 14161240211) (lf 14161240211)) (lf 31339638579237) (lf 5839167571) (lf 139104060407996)) (node (node (lf 118209782161559) (lf 1597547) (lf 118209782161559) (lf 118209782161559)) (lf 35738221977645) (lf 104576584825608357357961242) (lf 3326251)) (node (lf 1302681) (lf 680003) (lf 108203214782563847118569510) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 126454038577176) (lf 40133852209157) (lf 40133852209157)) (lf 12684992653) (lf 1925327) (lf 8121147447)) (node (node (lf 46731190509573) (lf 100067638165556) (lf 46731190509573) (lf 46731190509573)) (lf 31339772698647) (lf 1531270608053633044) (lf 3260675)) (node (node (lf 1261038683667218440) (lf 126458065109076) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 106115557138605) (lf 14832853149) (lf 3350935)) (node (lf 55528894341157) (lf 125907840344261) (lf 1941739) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 10846928735012479320070) (lf 56630687883271) (lf 1648378493627121710)) (node (node (lf 112711552966797) (lf 138548935098396) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 8707854109071898083468) (lf 16712122584)) (node (node (lf 7822230218758660702340) (lf 126456051843126) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 66524279136309) (lf 9076770979996205891734) (lf 3178773)) (node (node (lf 120409073868947) (lf 16643981419) (lf 120409073868947) (lf 120409073868947)) (lf 34638576148511) (lf 1777873) (lf 3260747))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (lf 792726454291169416) (lf 40136939708425) (lf 130857723101360)) (node (node (lf 1204243) (lf 1376291) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 1513254010252525640) (lf 68727732019293)) (node (node (lf 47832447049751) (lf 13422362691) (lf 47832447049751) (lf 47832447049751)) (lf 16845873339) (lf 136903762026649) (lf 3178789)) (node (lf 1302559) (lf 7084410014100092207262) (lf 130307497681093) (lf 3473751))) (node (node (node (lf 11208302727) (lf 86871619387416) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 630851) (lf 2023635)) (node (node (lf 29138736029715) (lf 12886278208) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608782356) (lf 5839151123) (lf 16779165886)) (node (node (lf 100615985488007) (lf 16912449603) (lf 100615985488007) (lf 100615985488007)) (lf 68723839311917) (lf 1126020867820241050) (lf 3424565)) (node (lf 1286297) (lf 1728707) (lf 1108016365720846502) (lf 3309923))) (node (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 5436448837) (lf 2040055)) (node (node (lf 99516071190675) (lf 109963242962996) (lf 99516071190675) (lf 99516071190675)) (lf 93696104730989123407855654) (lf 990910679573217476) (lf 3391749)) (node (node (lf 10268876937) (lf 138552693194836) (lf 10268876937) (lf 10268876937)) (lf 139101174472861) (lf 14832804045) (lf 3506497)) (node (lf 10773348923200854310916) (lf 125907571875973) (lf 1941613) (lf 3211631)))) (node (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 113812943986823) (lf 1958095)) (node (node (lf 25840603766799) (lf 100066161770526) (lf 25840603766799) (lf 25840603766799)) (lf 12953460911) (lf 7449747535) (lf 8389615675)) (node (node (lf 30238247673875) (lf 138550679928886) (lf 30238247673875) (lf 30238247673875)) (lf 35737953542169) (lf 119311441764553) (lf 3473689)) (node (node (lf 981886983818403986) (lf 138555109113976) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953575611) (lf 106993846205060452603936802) (lf 3539277))) (node (node (node (lf 7231862348606289805445) (lf 100065222246416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96768366002312) (lf 12101532526851584983048) (lf 1007735)) (node (node (lf 1812127763) (lf 548899) (lf 1812127763) (lf 1812127763)) (lf 12282405043) (lf 1712335) (lf 8389369917)) (node (node (lf 87421443301523) (lf 14362001475) (lf 87421443301523) (lf 87421443301523)) (lf 12550824091) (lf 136903761928345) (lf 3211559)) (node (lf 10551960982613777367054) (lf 4362575929) (lf 1062975421309026468) (lf 3178845))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 745539) (lf 2056371)) (node (node (lf 46732801122323) (lf 14228455508) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 14698602707) (lf 25770819704)) (node (node (lf 6715326495144419672198) (lf 125357748158536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570810909) (lf 68725718605853) (lf 3408183)) (node (lf 1581209) (lf 55530505183301) (lf 66527500755045) (lf 3457381))) (node (node (node (lf 110511187370117) (lf 98966515908636) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 7315497029) (lf 2023655)) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (lf 93696104730988573316399126) (lf 990910679573102740) (lf 3358983)) (node (node (lf 17044376608787) (lf 15772336214) (lf 17044376608787) (lf 17044376608787)) (lf 139100905906333) (lf 14832738461) (lf 3227973)) (node (lf 99517145063557) (lf 125908377182341) (lf 13429788191944845393964) (lf 3482023)))) (node (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 127008023109831) (lf 16040911023)) (node (node (lf 783713206245908614) (lf 109961766567966) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879686313) (lf 14027448519) (lf 16980598971)) (node (node (lf 47830836387863) (lf 116561118134336) (lf 47830836387863) (lf 47830836387863)) (lf 4228358203) (lf 16711885015) (lf 3326235)) (node (lf 51131384569883) (lf 12953575583) (lf 55531981545509) (lf 3391829))) (node (node (node (lf 4764803079) (lf 109960827043856) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 114912455598217) (lf 1007699)) (node (node (lf 14161191059) (lf 14362001443) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 1712329) (lf 139104127525053)) (node (node (lf 100615985504407) (lf 15435874371) (lf 100615985504407) (lf 100615985504407)) (lf 35738222026805) (lf 8255152219) (lf 3162411)) (node (lf 12819095703) (lf 106115624304816) (lf 56631493189671) (lf 3211615))) (node (node (node (lf 40133315338247) (lf 109961363914776) (lf 40133315338247) (lf 40133315338247)) (lf 15906250925) (lf 1794253) (lf 1126035161941164210)) (node (node (lf 29138736029701) (lf 1376363) (lf 29138736029701) (lf 29138736029701)) (lf 846776247694688404) (lf 51132995625029) (lf 3187075)) (node (node (lf 31337759301653) (lf 136352864600136) (lf 31337759301653) (lf 31337759301653)) (lf 139101174472891) (lf 68725718491165) (lf 3522875)) (node (lf 319523) (lf 55531042086981) (lf 893035) (lf 3408231))) (node (node (node (lf 110512261243017) (lf 13087506460) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 14027432133) (lf 16577781943)) (node (node (lf 117108257235077) (lf 138550545711156) (lf 117108257235077) (lf 117108257235077)) (lf 855784546461073558) (lf 12617996332616565440534) (lf 3178761)) (node (node (lf 10404369013426501148690) (lf 15301697636) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9298010295745849426076) (lf 139103053652125) (lf 3375433)) (node (lf 125905692565637) (lf 8412670172895966150788) (lf 16980484301) (lf 3252619))))) (node (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 47833655336967) (lf 139104127393965)) (node (node (lf 42333143965709) (lf 126454307012636) (lf 42333143965709) (lf 42333143965709)) (lf 8781505959783715618958) (lf 13758931085) (lf 16712122584)) (node (node (lf 117110136283269) (lf 116560447045686) (lf 117110136283269) (lf 117110136283269)) (lf 9076653868811560468630) (lf 1108004270019068102) (lf 3522833)) (node (node (lf 120409073885339) (lf 15772467302) (lf 120409073885339) (lf 120409073885339)) (lf 35738356211759) (lf 14832836817) (lf 3162443))) (node (node (node (lf 11074084997) (lf 3244417) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 8486466154191170060422) (lf 15906513073)) (node (node (lf 10035389090457605750792) (lf 10604077086) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7084346957107568115856) (lf 1712209) (lf 8389615725)) (node (node (lf 47830836371475) (lf 15772155968) (lf 47830836371475) (lf 47830836371475)) (lf 94905178124558541550665754) (lf 16711885013) (lf 3440927)) (node (lf 12684861595) (lf 12819292335) (lf 13134550210374361710628) (lf 3359063))) (node (node (node (lf 4765048839) (lf 136349106503696) (lf 4765048839) (lf 4765048839)) (lf 128655344124076) (lf 972891882211819656) (lf 13651140118577370775602)) (node (node (lf 7748434236364146507923) (lf 16912449571) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834789) (lf 6107603027) (lf 16779231470)) (node (node (lf 100615985488019) (lf 1925315) (lf 100615985488019) (lf 100615985488019)) (lf 35738221977629) (lf 14832853147) (lf 3309873)) (node (lf 1302673) (lf 811075) (lf 108203214782563297027211302) (lf 3342687))) (node (node (node (lf 40133852274697) (lf 10201423896) (lf 40133852274697) (lf 40133852274697)) (lf 15906349229) (lf 1794243) (lf 7986798679)) (node (node (lf 46732801187861) (lf 105565196386356) (lf 46732801187861) (lf 46732801187861)) (lf 34638307680295) (lf 12544200348022960848916) (lf 3293443)) (node (node (lf 1261038683667202056) (lf 14227955796) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 106115557138589) (lf 139103053766869) (lf 3375425)) (node (lf 55528357404677) (lf 112713432342661) (lf 1958123) (lf 3195245)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 10847144907794593103878) (lf 98531217785703672605851654) (lf 1958119)) (node (node (lf 918828891648401540) (lf 10603487262) (lf 918828891648401540) (lf 918828891648401540)) (lf 1369121227842879504) (lf 1695823) (lf 2040024)) (node (node (lf 7822230220957683957892) (lf 12214689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953558553) (lf 1108004270018969750) (lf 3277079)) (node (node (lf 837756402579759250) (lf 16644923512) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307647519) (lf 14765719760) (lf 3293515))) (node (node (node (lf 11074183301) (lf 86871082516496) (lf 11074183301) (lf 11074183301)) (lf 96768366002340) (lf 57729259986953) (lf 130857723101360)) (node (node (lf 1543675923) (lf 12080021539) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 1513254010252525584) (lf 68727731888189)) (node (node (lf 47832446984199) (lf 13423370312) (lf 47832446984199) (lf 47832446984199)) (lf 12819325107) (lf 16711885001) (lf 3227941)) (node (lf 52228882915351) (lf 1581121) (lf 129757741859012) (lf 3490135))) (node (node (node (lf 13355786375) (lf 10200834072) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 876621) (lf 2023603)) (node (node (lf 46730922074131) (lf 1376323) (lf 46730922074131) (lf 46730922074131)) (lf 11363446580124630417428) (lf 14430150867) (lf 16510730430)) (node (node (lf 118208171532423) (lf 16913031292) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311901) (lf 1810525) (lf 3506485)) (node (lf 1286289) (lf 1859779) (lf 1108012517094375590) (lf 3375461))) (node (node (node (lf 110511187370119) (lf 86871887822876) (lf 110511187370119) (lf 110511187370119)) (lf 3288719399) (lf 6241787981) (lf 16712130791)) (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (lf 93696104730989123407855638) (lf 990910679573217428) (lf 3416479)) (node (node (lf 14563877013) (lf 125358687682646) (lf 14563877013) (lf 14563877013)) (lf 103915996946589) (lf 16980353237) (lf 3522881)) (node (lf 99517413531813) (lf 125908377247941) (lf 68726792429645) (lf 3244399)))) (node (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 127008023060679) (lf 1958063)) (node (node (lf 43432789811215) (lf 105563719991326) (lf 43432789811215) (lf 43432789811215)) (lf 11879702673) (lf 6375989319) (lf 13946297033705294348346)) (node (node (lf 47830433718291) (lf 12885450816) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023605) (lf 136903762043093) (lf 3490073)) (node (lf 981886983952621714) (lf 106115691372719) (lf 15504023779) (lf 3178833))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (lf 96768365985928) (lf 12101532530700077023240) (lf 974931)) (node (node (lf 82814444134824463330082835) (lf 1597475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 14027432137) (lf 68726792364093)) (node (node (lf 100615582834835) (lf 14362894422) (lf 100615582834835) (lf 100615582834835)) (lf 16845856923) (lf 9150562459341049888920) (lf 3260711)) (node (lf 10671579287) (lf 11806208975238779568176) (lf 129757741613220) (lf 3244381))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 12175328519692063703106) (lf 1859795)) (node (node (lf 15944596496389) (lf 14362673238) (lf 15944596496389) (lf 15944596496389)) (lf 103366241173668) (lf 14430134419) (lf 25770819648)) (node (node (lf 7895918115861830975622) (lf 126457259802696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 95507501207548606221221916) (lf 68725718556749) (lf 3473719)) (node (lf 1581201) (lf 55531042054213) (lf 57731273498697) (lf 3506533))) (node (node (node (lf 110512261111941) (lf 100066027552796) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 7315628109) (lf 2023639)) (node (node (lf 99516339658901) (lf 12080472116) (lf 99516339658901) (lf 99516339658901)) (lf 105015642841239) (lf 1761367) (lf 3383707)) (node (node (lf 32437673631771) (lf 136353804124246) (lf 32437673631771) (lf 32437673631771)) (lf 7084401006900703232156) (lf 16980353181) (lf 3260741)) (node (lf 125906229469349) (lf 7822338331541218279556) (lf 16980484325) (lf 3359091)))) (node (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 127005875298439) (lf 118211393151111) (lf 16040714415)) (node (node (lf 927837191354310790) (lf 116558836432926) (lf 927837191354310790) (lf 927837191354310790)) (lf 12953460909) (lf 16040730831) (lf 2056411)) (node (node (lf 30238247673863) (lf 117660629778496) (lf 30238247673863) (lf 30238247673863)) (lf 4094124083) (lf 14564384921) (lf 3440925)) (node (lf 10478020865789331144716) (lf 105015911309471) (lf 57731139018789) (lf 3424597))) (node (node (node (lf 2617368583) (lf 116557896908816) (lf 2617368583) (lf 2617368583)) (lf 1925293) (lf 972891882211819716) (lf 1007667)) (node (node (lf 10403111059) (lf 15301640227) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 14027399313) (lf 139105000063196)) (node (node (lf 118208171548823) (lf 15436636262) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311931) (lf 6376087635) (lf 3244331)) (node (lf 12953313437) (lf 1597507) (lf 108203214782563847118798918) (lf 3244383))) (node (node (node (lf 40133852209159) (lf 116558433779736) (lf 40133852209159) (lf 40133852209159)) (lf 12684992677) (lf 1925325) (lf 2023543)) (node (node (lf 46730922074117) (lf 1925288) (lf 46730922074117) (lf 46730922074117)) (lf 103366241058964) (lf 51132995510293) (lf 3195139)) (node (node (lf 1261021641035644936) (lf 138551887888456) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916399665309) (lf 12839492372788972978204) (lf 3178813)) (node (lf 417827) (lf 55531042021381) (lf 909419) (lf 3457383))) (node (node (node (lf 6198790635083801870468) (lf 109961632350236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 14832771277) (lf 16577650871)) (node (node (lf 117110136316053) (lf 105565330604086) (lf 117110136316053) (lf 117110136316053)) (lf 1107989974220161190) (lf 12618104422856248672278) (lf 3211529)) (node (node (lf 87421711769747) (lf 15772450916) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808193998979228) (lf 9298154428528259072156) (lf 3408201)) (node (lf 125906229436549) (lf 1630279) (lf 16980484269) (lf 3375481))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x232a34bc5e30d2d 0x193c18249978622 0xad418042fd85fa 0x4040fa82de860b) (w 0x266e26284fe9333 0x26761ca839b048d 0x13f24cfc8190fa1 0x1e9c27ec5030c6e)) (q (w 0x140e0b287110dee 0xaac4d0c0e10599 0x269633b85069347 0x1d4a4d3c8210f4d) (w 0x26a638887539042 0x26ae155816105de 0x206440b49ad81c2 0x1b7439681ec935f))) (q (q (w 0x17324d8c0030db6 0x5824d9c64f0cb2 0x194c36349b58246 0xc41fc49b78c9a) (w 0x1afc27684ef0bee 0x63a4dcc4d10d36 0x1c420d2c1a50176 0x59427f89bb934e)) (q (w 0x191427f49bd80ce 0x194c27749bf8c72 0xaac17749c18d7e 0x1afa4e2c12d1387) (w 0x131427149c78d32 0x272e33b850a9393 0x19ac4e6c12d0a01 0x193428749cf898a)))) (q (q (q (w 0x143e20885098a12 0x274608383eb09e1 0x1cda4e9c0d90599 0x17dc47947378fe2) (w 0x17dc4b149d591fa 0x192435f49d792da 0x24ac0e488aa93b3 0x27762c985be93b7)) (q (w 0x277e299853112b9 0x277c435852f10b9 0x278e34c86c293c3 0x1e6a4f2c0ff09dd) (w 0x24a24f3c7a71042 0x27ae45489e98392 0x271a4f6c8190ed1 0x27c646c89ef8bee))) (q (q (w 0x23524f9c4bd0b1d 0xda44f149f58a52 0x27e64f384e493ef 0x1fdc32349fb89f6) (w 0x71445446f78dee 0x1a641b886c28fef 0x27fe1d5824693fb 0x2806298852912a1)) (q (w 0x272a3a6c8050e99 0x280e47888ef099e 0x754502c1c5112d 0x1f7c3fa87ac940f) (w 0x282e3a987489413 0xea417e4a0d85da 0x284632085a6941f 0x284e33c83a90601))))) (q (q (q (q (w 0x16ba50ac8190f39 0xc341674a178bee 0xedc4f6874a9433 0x287650988fe9437) (w 0x1e7a50fc4170a19 0x288e38f8a21900a 0x13b2512c1a309ce 0x14c448d4a2787c6)) (q (w 0x28ae34c86c09453 0x7bc0fb897f048d 0x28be3a98766945b 0xedc3b5874d05a5) (w 0x28ce0f782469463 0x13d251ac299048d 0x14c443f4a3787c6 0x28661558a189473))) (q (q (w 0x1b12346c6730d19 0x1bc43904a3b8bee 0x1d0c3e2878e8de3 0x91a390c23908ae) (w 0x19c43454a3d8c2e 0x290610b8302947f 0x3d4521c2b905b1 0x291e15183bc948b)) (q (w 0xb7a524c4190021 0x185c3154a4b83de 0xda43614a4d8bee 0x8e43758744949f) (w 0xc345068a188e8b 0x1d2c40c8800941b 0xaac3328a0c94a3 0x294e33c8300941b)))) (q (q (q (w 0x13ba52ac3730d85 0x11f42234a578af6 0x9641234a59888a 0x297640c874a94b7) (w 0x1b124a5c94b0021 0x1d3a52fc57d0bfa 0x298e3d18a618f92 0x29963ea87f50f41)) (q (w 0xb62533c5a709ca 0x84417e4a6986e6 0x29b61d0824694d7 0x1a223d1c7c90f45) (w 0x7544734a6f8cda 0x29261e58a4894e3 0x8da539c1d5123d 0x17b43624a758546))) (q (q (w 0x200e402880294ef 0x139453cca151001 0x29f641087da94f7 0x196c1814a7f8f9e) (w 0x1a6c2a64a818c9a 0x2a162b9858e9507 0x1392543c6790605 0x1d0c11c4a898c8a)) (q (w 0x2a2e336868a8e87 0x8d2546c56f13c5 0x15dc52a4a8f8436 0x2a4e24286289523) (w 0x61626c81850a99 0x8da54ac29d046d 0x18ca54bc29903de 0x1d5254cc5ff053a)))))) (q (q (q (q (q (w 0xaac3a582ef0dde 0x2a6e3328a19061a 0xc0a44dc89b0021 0xad45344a9d8cfe) (w 0x2a7e151823494d3 0x206a3a6c74d1035 0x27b440b4aa1900a 0x27b61f485b2902f)) (q (w 0xb32351c6a30cb9 0x1a643634aa38c8a 0x2a9e3fe86e0954b 0x91a554c0030e7e) (w 0x1e2a555c36106e2 0x2a9e22b8003154e 0xb2a519ca3305b5 0x1ff43c54aad8556))) (q (q (w 0x2ac615a82da955f 0x2ace3ce88190efd 0x2ad60c1856b0a99 0xc2455bc2ab05d9) (w 0xd8c1ba82469573 0x2af60fb85b09577 0x31a374c6eb0dd1 0x20343c346eb8572)) (q (w 0x168a55fc4570e02 0x1e743e884e10c82 0x1f243d747d18dde 0x290a561c7591583) (w 0x3c45344a4381e2 0x2b1e15d8246958b 0x1972534c10114d1 0x19bc3444ac98d36)))) (q (q (q (w 0x24841eb891a8cdf 0x127430084689597 0x2b361e586310c56 0x2b3e318825d0c51) (w 0x271228bc5170d0d 0x2b3c30449c58cd6 0x1a841234ad18c52 0x2b5656182f095a7)) (q (w 0x1c623c1c7c90f05 0xf5c27047198de6 0x2b6606d887495af 0xa510ca211035) (w 0x59a370c6e30dc2 0x9dc1de46e38e26 0xf5c43f4adb84fa 0x19142714add910a))) (q (q (w 0x129c3144adf859e 0x18c4240860895c3 0x13543514ae38c56 0x23b41eb88f295cb) (w 0x242c1eb890495cf 0x2bae01983fa95d3 0x1972576c2b505ad 0x1bcc3ad4aef8666)) (q (w 0x2bc610a82468eb7 0x38418582ab059d 0x1bce379875095e7 0x8e23a8caa90471) (w 0x1e2c22b473f8e7e 0x2aa61ad82468f17 0x2bd61b7835f048d 0x28ca57bc92710f2))))) (q (q (q (q (w 0x28ce2f58655065a 0x60e34f81830a99 0x1c4a57cc05902cd 0x1dfa3a5c74b1032) (w 0x36c43f4afb933e 0x2bfe12f82d895fb 0x1e02580c0e1059d 0x2c0e38a87818fea)) (q (w 0xb0256cc0e115b1 0x2c0c0b342c18186 0x1bbc3ce84e8960b 0x2c2630285b0960f) (w 0x1394585ca150e25 0x1b7436d8002961b 0x1bbc3ce84e28db7 0x26d44dd85008dbb))) (q (q (w 0x1bbe262866b0246 0xaac56acad50a01 0x2b4a587c66b0246 0x2c2c0b04ad38bd6) (w 0x138a589c4e31623 0x77c5804b159616 0xc3c4664b1783b6 0x8644664b199196)) (q (w 0x2c7606481609637 0x2c7e335838905e5 0xbaa590c6990d91 0xe04175c2f30c72) (w 0x2c8e08e889485e7 0x10ca592c06502cd 0xfd42d94b2787a2 0x2cae32285009653)))) (q (q (q (w 0xb32596c0dd02cd 0x592530c71714c2 0xfd427a4b039606 0x134c15e865c965f) (w 0x2cce1d186d09663 0x1df258dcb1b11fd 0x19ac56a4b359042 0x2cde06484e295ab)) (q (w 0x2cca59cc4cf0a15 0x4442804b338d42 0x2cf61aa88789677 0xbd459fcac30a01) (w 0xd9455442f58cd6 0x2d0612f837a9553 0xde61bc823d06fd 0xb321bfc5330d1d))) (q (q (w 0x14bc3474b439416 0x2d1e06d86ee968b 0x1f3a5a4c4cf09e1 0x12043154b4b9042) (w 0x19042df4b4d8c62 0x36c43b4b4f8a02 0x2d4e2ad89c896a3 0x147451f4b5581b6)) (q (w 0x2d5e12c82d6947f 0x1c825acc55b09c5 0x57a5adc17702f2 0x140ab4b5d9616) (w 0x2acc21c4b5f800e 0x36c5ae84e49567 0x2a8655087d296c3 0x14325b1c4d50a0d))))))) (q (q (q (q (q (q (w 0x2d9633f814b09ae 0x1b2a5b3c14b1295 0x2dae33f8b698732 0x2db64cd89e709c5) (w 0x139258acb1502bd 0x287444b4b6f9596 0x2dc65048500943b 0x47450e4b738b8a)) (q (w 0x80c16b4a1d8222 0x1f725bac23d056e 0x15c1814b779032 0x78c16f4b7980aa) (w 0x2df632085c296f7 0x17025bfc5970b99 0x279c2804b81840e 0x199c20289c91707))) (q (q (w 0x1f842e149c9898a 0xbd43d786430f92 0x1ae217ac6670a02 0x288627387af9442) (w 0x1f5a3e9c8050fa5 0x29942d14b858f92 0x2e260bc81a0970f 0x1f7a5c5c5ed0d81)) (q (w 0x2ddc3ce47df8fea 0x131457384e496ef 0x1e6c2704b8d8856 0x81c0888302971f) (w 0x138435885aa9723 0x1f525c9c79b0f9e 0xca45a047d58fea 0xb625a0c2db05b2)))) (q (q (q (w 0x3243618b958caa 0x2e5e27084e50a9e 0x78c32a8b8b0b55 0x1b3a5c5c2df05b2) (w 0x14025ccc2ff04fe 0x269c3ff4b7d96fa 0x6060c083389737 0x2e7633c839905fd)) (q (w 0x169a5cfc5131671 0x9c16f4ba187a2 0xce41234ba3804a 0x29e653c84e2974b) (w 0x1e9a5d3c5f70d81 0xf5c28085a71696 0x296a5a5c593080a 0x2d644454a5b84f2))) (q (q (w 0x13c25d4c0c901ee 0xa42d94bab81fe 0x2ebe32c82d6975b 0x2eaa5d8c65905b5) (w 0x12f43184bb3899e 0x1ba63748002976b 0x6840d1808516b5 0x2d6e20285c4810b)) (q (w 0x1c7c27d81af0341 0x1e7c40c88050f52 0xe9c536471f8f3a 0x1e7e120837a8f3b) (w 0x1b22536c1ff05b5 0x66c0d94bb78c16 0x1e6c39384e509c2 0x1e9c3d58821100a))))) (q (q (q (q (w 0x66e26283d709fe 0x1b24393c27f05fd 0x1e9e33c8699074e 0xad4182827d0605) (w 0x201625a86308f57 0x192434e87ab048d 0x2eee2c985c09773 0xb6a5dec67d0609)) (q (w 0x140ac4aff95fe 0x1dc43b74159800e 0x2efe3ce83048edf 0x10145e0c5930b85) (w 0x2efe33c8bbe9787 0xc125e1c6671785 0x2aaa5e2c3990cf2 0x1b223d3c2b50f4e))) (q (q (w 0x12f42234bc795a6 0x2d765ae84e89793 0x190438b8b850b4d 0x10d25b0cb6102be) (w 0x42a3edc7db166a 0x13ba59ac00b000a 0xd741234b858ade 0x39c5ac4bcb86d6)) (q (w 0x8ec120837c979b 0x2f3e2cb85ca86fb 0x13ea5b6c4c516d9 0x1dc43954bd1880a) (w 0x2f4e20d8bc88e57 0x1b3c365861715a5 0xbbc1c086ca97ab 0x1dd25ebc63f0d22)))) (q (q (q (w 0x1dd61f08457155e 0x2abe15a813d1425 0x183c59989ff17a9 0x4b448a49ff8cea) (w 0x19442da4bd99156 0x1b2a5eec6bf17b7 0x2f7e56982470746 0x1b3636686490d9d)) (q (w 0x1b3e4af83d71305 0xae01582610405 0x1092130c3cb0851 0xf3c2cc44258796) (w 0x108e1e584228853 0xfda1fec3c907f9 0xf241fc43f78792 0xfee1e483fa87f3))) (q (q (w 0x109a287c51b0a1d 0x179430444278796 0x18261e48aea8b33 0xb0228bc6710a2d) (w 0x19cc34442c1866a 0x2ece28c8bb295d7 0x17ca2fac5dd0be9 0x77410645f38bba)) (q (w 0x83e0ee820e841b 0x103a1f0c3c107c1 0x76c0f5440f8786 0x18362ef860c83d7) (w 0x7b22cac5e10b29 0xc2c4d141ed83b6 0x2a3e0388a8e9347 0x2c7a5e1c5d71785)))))) (q (q (q (q (q (w 0xc2c5874b1f825a 0x2b3611f8acc961f 0x26e250ec1231439 0xc2c4d649b988ce) (w 0x2dce3338b72935b 0x2d825ebc63517ad 0x199c5a54b6181b6 0x26c60ed89b09697)) (q (w 0xa373c6e70005 0x1b9400146df8dbe 0x8e37680228007 0x122372c6f50091) (w 0x1be402446ed8df6 0x1bd638480b68093 0x8e205bc70b016d 0x1d0411c46f98e7a))) (q (q (w 0xc9e3ae83268473 0x115a37dc78708ad 0x1e3422b47098f12 0x1cf63c784568e17) (w 0x11ea22bc79108ad 0x1e5423d47418f26 0x15163d9854488f7 0x16523aec7cd0b29)) (q (w 0x1fe432345958f96 0x191e3fd86468f0f 0x1a5a3c4c8130d2d 0x208439246979022) (w 0x1b9641086e48e4b 0x1d02011c8190045 0x20642a247419032 0x1e1e40c87868a8b)))) (q (q (q (w 0x122382c7f50e09 0x1f2438b40498fea 0x1ca63e487288e2f 0x1bd2376c7c90dd9) (w 0x1dc439146f58f92 0x1c1e3b887068e47 0xc9a05bc771016d 0x20343f543278ee2)) (q (w 0x1be640686f88ee3 0x165237dc80d0df5 0x203c3f34595901a 0x1b7e40786de8f1b) (w 0x1cba384c80f0e11 0x1ff43bc472f8ffa 0x1dde3f887768ef3 0x8e2001c7f10005))) (q (q (w 0x1fc438542398fe2 0x1e3e3e287988e17 0x1b9a3c8c7c50f85 0x1f1439e46e78f8a) (w 0x1cce3b287328e7b 0x1cea38ec7650e39 0x251c008473b8eca 0x118623080108ecb)) (q (w 0x421e6c3cd0021 0x22dc00843c98792 0x1e564a280108f27 0x421dfc3bf0021) (w 0xf3c00843cb8796 0x116e22d8010879f 0x42233c4670021 0x24ec008479991a2))))) (q (q (q (q (w 0x1f0e49780108f67 0x423e2c9330021 0x253c00847c99232 0x1f3649b80108f97) (w 0x423f3c9030021 0x216c00847eb927e 0x1fd647580108fe3 0x423fcc83b0021)) (q (w 0x3c234401190fa 0x260048468801f 0x1d72006c00d08d1 0x7842ca446983c2) (w 0x117622e89b88b2b 0xf323aec5d71695 0x26dc30a800d0012 0x4dc3e447fb89a6))) (q (q (w 0x28bc1db47fd8282 0x1fea406c389138a 0x270426885e50bfa 0x2f4a3fdc56f09de) (w 0xfac1e6480f80de 0x15bc27784f509a6 0xd1c1a4888c9023 0xabc15687509027)) (q (w 0x20861f484489033 0x9c101483b897a 0x252a42dc2db15fe 0x263c004800d001e) (w 0x22de4cf85a490fb 0x23460a081370791 0x23ae0a081371295 0x240e1c4812d05dd)))) (q (q (q (w 0x246610c867d0b9d 0xdda497c75b05dd 0x1afc319869d053a 0xdea499c5f70d8a) (w 0xb6c2d882b70bf6 0x24de0fb8bb105be 0xd545e6871f1391 0x156c20284c501ce)) (q (w 0x17e425d86288e3f 0x8cc12c82049277 0xb6249fc21b151e 0x19543508aff06f6) (w 0x251e52882cc928b 0x7dc4a7c2b905b5 0x28be3ce8a529373 0xc5c0738a7b0d09))) (q (q (w 0xc4418b88e494f7 0x23b420288f4951f 0x2f86307862a9697 0x2a9436582830759) (w 0xc5c47e4be38d32 0x1d025f2c6850da6 0x15741ea80870956 0x160439e455d8bde)) (q (w 0x7d416d47418b06 0x22725f4c2b517cf 0x24125f5c8a30bb6 0x25425f6c90b0bb6) (w 0x266a5f7c9630bb6 0x12d42c74bf18cc6 0x23b42ed88f297e7 0x260c2ed895e97eb)))))))) (q (q (q (q (q (q (q (w 0xf7c0418a2497ef 0xbfc1d08a5a97f3 0x183c4d982350466 0x1c7a5fdc2190cf2) (w 0x183c4d9471f8cce 0xd1c184880c97fb 0xaac5a189c4901b 0x30061c4830917ff)) (q (w 0x300e0a081370fe9 0x183c602c2190b99 0x302633c8597180f 0xadc605c02f05ad) (w 0x131c5534b7596ea 0x36c2744c0d8992 0x2c165828438981f 0x59c608cb0b09d1))) (q (q (w 0x285454482cc9827 0x1a643654c1594ba 0xbc1318202982f 0x1b0c32a82d705b2) (w 0x2dd416c4c198d8a 0x4543704b75856e 0x60615b81809837 0x1d4260ec60b0d8d)) (q (w 0x135455a47518562 0xacc1774ab58d36 0x1392610c115183f 0x305a611ca150192) (w 0xe7444a4c258cee 0x44c0b04c278732 0x18dc1774c29819e 0x28543a984e30c8a)))) (q (q (q (w 0x46c0b087130e22 0x30b632282ee9857 0x1b0a617c54f166d 0x41c1df4c318d3a) (w 0x10444d24c3381ea 0x30de06586e6986b 0x24006800f0f91 0x30ee2a784e29873)) (q (w 0x76c0f085a5117d 0x306e08f8c1a987b 0x1d8a61fc11b05dd 0xe4618e83910472) (w 0x13823b1c15316cd 0x28aa5b3c3c50782 0x1f942fa4c418bfe 0x141a3f2c5dd0df6))) (q (q (w 0x17d2621c67b082e 0xad416c4c45849a 0x31261d48c16988f 0x2aaa625c60f1549) (w 0x2f52626c5e704fe 0x313e1cc83bd06ca 0x31462f783dd0fa1 0x201a629c0450b85)) (q (w 0x1a142d288078faa 0x303262ac6610b26 0x2d9c27184e907ba 0x316624d85be98af) (w 0x202a629c04318a5 0x1a140b28c5b8e32 0x317e307863098bb 0xef2630c5930b45))))) (q (q (q (q (w 0x19543614c638732 0x1d143f44c6585ba 0x168a622c5dd188a 0x183c3664c6788ee) (w 0x31ae20b85ca98d3 0x164c6294c6d8c1e 0x19845e04c6f8cc2 0x31c601983c89783)) (q (w 0x1eca639c5ff0405 0x31d6004800f001a 0xc1263bc6611775 0x1e0c4044c798cfe) (w 0x30e64938c3898f7 0x11c623684710fa1 0x31f62ee85e10b45 0x310263fc6151549))) (q (q (w 0x81c1834c4186e2 0x320e00783ca9903 0x1732642c60f0b99 0x2f52643c613043a) (w 0x19e41cc8c4f053e 0x2400687cc989f 0xef2644c975001e 0x195c2e54c8b872e)) (q (w 0x323620b860f0a22 0x1a64620879d0d95 0x324626384e0991f 0x10e2649c99d17a9) (w 0x2f1a64ac7150f02 0x325e14f8295133a 0x2d3264cc3db0869 0x183c64b8c9b8c1e)))) (q (q (q (w 0x14542678c42993b 0x327e61588a89887 0xfe2650c417088d 0x328e27784f10906) (w 0x2f7a652c69d0d81 0x31046128aa50506 0x32a630985d0994f 0x91c55585ff0d81)) (q (w 0x32b61e884349957 0xfe2657c00d18e1 0x19442e64cb18012 0x1b1c32885ca9967) (w 0x1f8e3ad87e2996b 0x2bd465bc3ab17a9 0x26a41754cb986de 0xe2408d89a982ca))) (q (q (w 0x32f60a88a129977 0x32fe14f8295048d 0x33062f385eb0d8d 0x1b32661cc411339) (w 0xd94554899d0c3a 0x4441ff8510998b 0x33264cf85a2998f 0x320e20884191905)) (q (w 0x2742665c0f50795 0xf9c2244ccd899e 0x29641fe8444999f 0x10a62f4842894b3) (w 0x33462238029087d 0x13c2669c3fd087d 0x302c16c4cd581ea 0x335e3058bba9817)))))) (q (q (q (q (q (w 0x336620c81530a11 0x32f266dc4d70799 0x18545684cbd856a 0x17f42bc89c699bb) (w 0x185c1d586c899bf 0x41457a82d899c3 0x339608d88a099c7 0x1b046058c7305ad)) (q (w 0x2d62639c6490c9e 0x100c62c4ce781b6 0xf542f785a298b3 0x33ae5b3893099d3) (w 0x2ccc14e8293048d 0xe24177462d8c5a 0x12141fc4ced8236 0x33c60f1823099df))) (q (q (w 0x8c2316c60f0c59 0x82c1784cf3844a 0x1cfc3738c1b19eb 0x12442df4cf78e86) (w 0xffc2184495892a 0x33ee3f6860c99f3 0x33f610883a705fd 0xf0c1e084311259)) (q (w 0x340610882fe99ff 0x31b2681c25303d5 0x37c2744c6d8cee 0x19a467b4d0587be) (w 0x341e250842499ef 0x148e33885230d15 0x3426001870f0261 0x238a685c6791641)))) (q (q (q (w 0x1b4c4704d0d8da6 0x28bc1318a2a9a1f 0xb640b48aed056a 0x237c3d382b511be) (w 0x1a36299868c9a23 0x2332689c5f70d7d 0x238418b8d1583aa 0x344668888c90d1a)) (q (w 0x23344cb837f11c1 0x343a4cbcd1103aa 0x238c0ea88cd06fe 0x19045104997932e) (w 0x18f435c463b8c76 0x1f5c3d184e69443 0x18ec35c85a30c7a 0x343e24e84228c77))) (q (q (w 0x344633a860f192d 0x18ca68bc3d70869 0xb942e14d198bf2 0x29f427d84fd0c82) (w 0x19343454d1b934e 0xc0c02681709a3b 0x34862f685a29a3f 0xf32691c1450a15)) (q (w 0x4b45f84d2580de 0x234c2ec88da9a4f 0x34ae5d885b29a53 0x34b636d877307c1) (w 0x34be16d8aff0405 0x34c62fd81fb0b61 0x1c9a699c5970b61 0x199c4cd47278506))))) (q (q (q (q (w 0x34de1038bc29a6b 0x88a607c3d7181d 0x15ec4f14d3980a6 0x14c3cc4d3b86da) (w 0x34f618082ff0172 0x1a2269fc2530fc9 0x1e2a6a0c5f713b2 0x28242e14d438e5e)) (q (w 0x351e1e884ec9a8b 0x2b4a6a4c4cf09d9 0x1e7436686cb0e4e 0x35361eb8a669a97) (w 0x311a6a7c9f711c5 0x34f615a8c0b1a7a 0xd946a8c6791a95 0x214418988cb056a))) (q (q (w 0x13b26a9c8df132e 0x2d3a6aac52507d2 0x1a3a5a7c9a714fa 0x354c4708d578a4e) (w 0x48c5e288ca9ab3 0x234c033815f0222 0x2a2c0eb852f1062 0x131427187a50e32)) (q (w 0x356446a855b01b6 0x354c4708a3f11ae 0xd9c1b4887311c6 0x2b4a6a9c99710a2) (w 0x34f25abc65516ae 0x238269ec3990cf2 0x232c1898d5994de 0x265c4288d531a7a)))) (q (q (q (w 0x354e13b82229a7b 0x2d144694d5b85fa 0x357e3be84369abb 0x18ca6b0c56f0d89) (w 0x2bac4704d63897a 0x232418588cb0632 0x34f64cb88511a7a 0x2c626b2c1d110e5)) (q (w 0x233418d88e115d6 0x265e4cb88511a7a 0x1d4258cc10114d9 0xbac1778c210412) (w 0x14ec29f84e28ea3 0x7740ef82ec9a7b 0x35a609185009acf 0x10cc6b5c0671071))) (q (q (w 0xf041e184a70982 0x73c6b581648867 0x35b63a987fe9ad7 0x35be276803109dd) (w 0x21ea6b8cc1102c1 0x1c640b04d73839a 0xb6415c8c709aeb 0x3640b04d7785be)) (q (w 0xf141e18d689af3 0x75442c4d7b8cd6 0x35fe53182cc9afb 0x27926c0c6170d99) (w 0x74443d4d838a52 0x361e27280db1b0b 0x36261e083c50f36 0xe041ce8c2b1131))))))) (q (q (q (q (q (q (w 0xc4c2ad86770d96 0x293c4a64d8b81b6 0x152c0e8887b1b16 0x269c6bd89350a8e) (w 0x331416f4d899b12 0x233c49c893d03ee 0x1ffc34285db0bb2 0x24b449a8d69134e)) (q (w 0x30cc27785250a26 0x250c1e18d891262 0x19942a38549078a 0x14944964cc58626) (w 0x32449e84ef0bb2 0x1aac5eb82cd0cea 0x1ea43ad86f30f0e 0xf0c0918d690f62))) (q (q (w 0xc4c33283c7078a 0x2fc0aa4d898556 0x152428989cb0392 0x363e3ff86849b1b) (w 0x35a46c48d91934e 0xc4c33283c50786 0x151c2a48d8d126a 0x75442c8cc511d2)) (q (w 0x362653789491202 0x1bcc37b86ab1345 0x38427287a50f36 0xf041e28d891262) (w 0x23a41558665078e 0x24040ea8859198a 0x163a6c4ca6f1292 0x1b0a6c6c4bd0a36)))) (q (q (q (w 0x364e37989a30676 0xf1407084e50f4a 0xc40844d958782 0x152427784ed0176) (w 0x35a449a4d978a8e 0x269c6cb8d998a26 0x21ec06c82cd0e92 0x24c4361833b06da)) (q (w 0xf0c6c4894d1b2a 0x19942a3854b078a 0x331447482ab0626 0x252448081d510b2) (w 0x46c44c4cc594de 0xb341a3887a9b13 0xefc47481030556 0xc4406480bb1866))) (q (q (w 0x24e42ed85a29867 0xf1c1e085ed0bee 0x1a1440385a29b2f 0x1b1c33a893d0baa) (w 0x19941e383c10c2e 0x17dc12389390622 0x1afc19582670bda 0x151c2a589430d86)) (q (w 0x36760fb82dc9b37 0x24b26cfcd9b1299 0x367c4804da1897a 0x331448b8a6f1292) (w 0x368e36989489b3f 0xf0c28f89cf1269 0xf141e189cc9b4b 0x245c3698d9e939b))))) (q (q (q (q (w 0x33165378949198a 0x1a644a18d811955 0x186c20985ca9b3f 0xb7a6d4c6751b4f) (w 0x183c3634dab83ee 0x1b4c4a64dad8cea 0x7340e281909b5f 0x31ae33d8c6a9b63)) (q (w 0x36ce36989e31299 0x36ca6d1cda31299 0x7340e281930656 0x1fee3fd894c9b67) (w 0x36ce48b8cc51b65 0x24f46cb86750c59 0x1b4c2ec894d119e 0x20046d286851132))) (q (q (w 0x1e8450a89a70faa 0x24c44968b670f36 0x250c29485310b0e 0x18b62a783110cca) (w 0x2f842d882270b99 0x24f42cb86750c1e 0x176c2ec8939119e 0x1f544008d970d0a)) (q (w 0x36965b387a1142a 0xcc46dac6150d99 0x36de0c88193001e 0x25342bb8573038a) (w 0x36da6dcc9430da6 0x2d9a6dbc5770ae6 0x36ee33289cd13ce 0x36f60078009077d)))) (q (q (q (w 0x36ca6dfc1f5119d 0x36ce66289171b72 0xb326e0c56f1261 0xd9c0ca4dc381ce) (w 0x7546d94dc58656 0x371e13182009b67 0x5c26e4c36d0d89 0x19ec50f4dcb80fa)) (q (w 0x37366d588ce943f 0xefa6c8cd911ad1 0xfa42784dbf9b7e 0x12f46888c5e9b9f) (w 0x74419581929ba3 0x36fc06182d90392 0xa8c1174dbf998a 0x2f0446782071ba7))) (q (q (w 0x175434287ff14fa 0x375649c86650786 0x10d4467805914e9 0x176c34288090f06) (w 0x29d649c83c10786 0x24b46ea8dd11279 0xc4c332894314ea 0x37446e28dcc9ba3)) (q (w 0x21644808cc51b7e 0x30c16d4dcd9b66 0x302a061cdbf1b9a 0x37140808195066a) (w 0x331406180bb077e 0xcd60e481908187 0x24b449a85db1b21 0x24b26c8c5250a26)))))) (q (q (q (q (q (w 0xf0c6c84dbf9b2e 0x36461898665078a 0x3232669ccd119a5 0x1b02646c67b0222) (w 0x64a6e2c69906d6 0x324c11e81d10392 0x373666289430cee 0x36126e2c6051b89)) (q (w 0x361635582cd01b2 0x24c406c8d3b10f5 0x374615589a3059a 0xd44361857710f5) (w 0x1e243a28dd10676 0xc941388d85129a 0x1bcc3c382ef0d22 0x48c3d887a90eb6))) (q (q (w 0x373449a8b0f1ad2 0x250445a83c50786 0xc4c3328455078e 0x24041558db310b2) (w 0x3682061c0c311d2 0x36bc48b44338866 0x1a6454844558186 0x36dc19589e2916b)) (q (w 0xeac6cf4b0f8326 0x1a6458781891956 0x24bc3d841899286 0x2c3e2ec893c925f) (w 0x115466288b50311 0x2b046cc84ee8313 0x33b44d687591262 0x15dc44c83890236)))) (q (q (q (w 0x2ec1e283c302fe 0x13ba0bfc2ab018a 0x24d42a789310a26 0x1e8c6b481a109ca) (w 0x1d243a789a70de2 0x21ec1a380d9059a 0xf041e283c302fe 0xaac06280bb02e6)) (q (w 0xc4c332818911d2 0x245c4808db310b2 0x24e2062c4550186 0x30cc27983f51b22) (w 0x24d46b487b10de6 0xf141e18d6f0a26 0x344c49c417f8cca 0x27020c4c56f1b22))) (q (q (w 0x30cc0c488111b7e 0x1ec43d486f3133e 0x194c26789351ad2 0xf141e1856f02fe) (w 0x20020bfc3bf0cca 0x17f435f46f19846 0x65c0e081949023 0x21ea611cc250662)) (q (w 0x38406d88e91522 0x35a43d48a1509ca 0xf0c34c8c23126a 0x24c433283c1078a) (w 0x36cc42c8cc502fe 0x115406189171202 0x267c2d440c3818a 0x5fe34c8ce0818b))))) (q (q (q (q (w 0x1f620cbc1c1032d 0xc2c17744558de6 0x13c22d4c2ab0236 0x1b2a611c4ef0906) (w 0x16fa19bc3370662 0x15b427a4c338c16 0x36165378948998b 0x15428540c38186)) (q (w 0x107c2844d918a0e 0x644006814f1b33 0x367e00585770ae6 0x16ca6d0c5f70b61) (w 0x3842724db387ee 0x24e26dbc3c1078a 0xb6c0f181f70eba 0x139406486890c9e))) (q (q (w 0x233c09183c1078a 0x1ea450a8db711d2 0x216429389311af6 0x1a3c297892d0a66) (w 0x17dc2fe83f89b7f 0x36fe6df893c9b9b 0x163a6e8c06702c9 0x36fc49a4dd78866)) (q (w 0x36fe4808a3f0cde 0x376615583090599 0x376e34e854b0329 0x6526eec4b30891) (w 0x376c361832b1b36 0x2524061800b0ade 0x63a6cdc9011b7e 0x245c361832b0392)))) (q (q (q (w 0x2c6ed856f1b36 0x27e46bd4d9b8186 0x27e61e083c501b6 0x36e26bdc87b1afa) (w 0x7140c74db98a8e 0x376c361800b0656 0x35ec48b8db90016 0x24c443d89f910b2)) (q (w 0x36e60e288989af7 0x25240618d9b1af5 0x7346bdc9011b7e 0x24c40c4858e9b37) (w 0x10cc54888e91b6e 0x1ea450a85770d32 0xf146b487ad0f02 0x1b0a6efc6650786))) (q (q (w 0x377c42c4de18ca6 0x36fc4a48d7b1b36 0x36544744d7b9202 0x151c2c48d9e9b37) (w 0x378e1988c249b3f 0x272a0cac00b032a 0x53c0ca8de58a92 0x53e0058de3031e)) (q (w 0x23a40cac677194d 0x53c28989311b2a 0x376c6cf8de3031e 0x53e42c800b1286) (w 0x15dc34c8a911b35 0x21642898931194f 0x30c6bd8935029e 0x194c6c84d959202))))))))) (q (q (q (q (q (q (q (q (w 0x69c3614d9b8c92 0x36546cd85771b3f 0x30c6bd8935029e 0x2c6d8414f9202) (w 0x53c28f81431bca 0x53e0618d7b126a 0x368a6bdc2ab0f0d 0xb326cacdbf029e)) (q (w 0x151c4f94da38556 0x365448b800b066a 0x365448b81d10186 0x1c543c08dd6866b) (w 0x75c41c806702ca 0x74449681910a8e 0xcd40e488990236 0x75442c83130016))) (q (q (w 0x25240618d95122e 0x24c219ac9011b7e 0x146c292893513f2 0x24c46c585369073) (w 0x362e4a488591072 0x1ffc33a8b0f0d09 0x24d46b489a71926 0x20e44968d8b0a26)) (q (w 0x6440c7854b047a 0x250c1e181d110f6 0xc4c4a68665078a 0xcd40e4894910b2) (w 0x53c6ca891703aa 0x2404061800b1b7e 0x1b4c6ef894c8187 0x21ec0e88917029f)))) (q (q (q (w 0x149449a893113f2 0x35aa0c8c9010a36 0x24d219ac1c11b12 0x25320a7c513029e) (w 0x53c49886d3194e 0x1a640c4414f9202 0x1afa0c4c6d3129a 0x1a646d28d970a9e)) (q (w 0x1b4c3d0894d0faa 0x62449880db09ca 0xf041e2814f10f6 0x24b448083130cca) (w 0xf146c3414f8322 0x317a0c4c9310782 0x233c49e854b8546 0x10ce21986850bb2))) (q (q (w 0x1eb44d387810ffe 0xf0c28989351ad2 0x24b41898665078a 0x1e0440084329073) (w 0x20e40c487a1142a 0x24b448083130cca 0x53e0a789170322 0x1ffc4d389cf1b71)) (q (w 0x24d433283c30d0a 0xc4429489310a3e 0x53c42c81d5122e 0x7dc16d41899202) (w 0x17dc55e89328323 0x16340e686d3129a 0x24e4467893d0b2e 0x18b40c485db0bb2))))) (q (q (q (q (w 0x14c449681d5122e 0x53e480814f10b2 0xfdc11980571791 0x3ec07f816d077e) (w 0x12142fb893701da 0x7340fb85b10b66 0x6260a788cf03aa 0xf14219cb0d02c1)) (q (w 0x1b4c48b462d8782 0x36c43d81d11073 0x2404189811b0c5a 0x2af60e4883893f3) (w 0x2024fcc9f91132 0x75c11b822f009a 0x2ca436989170546 0x25344fc893113da))) (q (q (w 0x233c0fb85b10bee 0x35520c4c18910b2 0x133c6c149f9899e 0x2c3e0a789f2961b) (w 0xc4416d86f10d09 0x754467891703ee 0x24c4587892d0bb2 0x19941e083c513ca)) (q (w 0x195c32c814f1202 0x1bc60c48597127a 0xcd427280db10f5 0x202c4008719142a) (w 0xf041e285d90d0a 0x24b219ac3130cca 0x165c49e833513e6 0x53c37888590312)))) (q (q (q (w 0x46c6ba43359202 0x2af434288991016 0x16b42ec86bf129a 0x13bc276892d0192) (w 0xc4c19a89311aaa 0x165c49e86f110b2 0x19940c486510cae 0x8920c4c14f1202)) (q (w 0xcd611b82330526 0x35a44e68db910b1 0x13ba2d6c3c50786 0x35f448b46f189a6) (w 0x1a144e6c3110626 0x75441c49e58cca 0x17d403388591073 0x1ccc3c787e9095e))) (q (q (w 0x7ac22684510e62 0x168c67f843504a6 0x20244cf87830b4e 0x24b42ed89e51002) (w 0xf0c0c48939161e 0x24041e383c10002 0x15bc6d740018586 0x1a144008a1519d6)) (q (w 0x6262a78665139a 0x24b46ea8c431279 0x24d40c4891714ea 0x33ac2d385ad03c6) (w 0x1ffc50a899f134e 0xf1c1e086851002 0x166c4e6854f0cca 0x11362c5854a8313)))))) (q (q (q (q (q (w 0x2d1c3168c8d1269 0x15bc43d893101b6 0x24044e683c30aee 0x36ec6e044519b5e) (w 0x32843698935129a 0x21640e2807d1132 0x233c226891708a2 0x176c2ea892d127a)) (q (w 0x162c2a7814f0312 0x28aa0c4c9010002 0x18cc314827b1556 0x62449c89430bee) (w 0x9ee6d780010b16 0x19243278aa91749 0x17ec4ce8c930c2e 0x11364a186330c62))) (q (q (w 0xee45ab82b70671 0x250c14a83bb197e 0x24e413d8917089a 0x4061858b0312) (w 0x6260068dbc8003 0x62213dc5f71949 0x9e431741899286 0x11460a18d98889b)) (q (w 0x16ca257c4d31b9d 0x2e9c49c454b8b2e 0x16b449a45f58bb6 0x233c49e807d1942) (w 0x2e9c25e89390baa 0x16b62fa892d0cca 0x35a449a8af91941 0x1e9438c85ad10b2)))) (q (q (q (w 0xf041e283c309ca 0x24f4498830d0cca 0x12f45d389390baa 0x21622d6c5f5125a) (w 0x17d607080e71ae6 0x200434286990b59 0x13943cd8a15134e 0x19941e083c50bea)) (q (w 0x449888e9061a 0x13922d6c901029e 0x18b61e083c51afe 0xaac2d6833b0bea) (w 0x44748901061a 0x3846be45ad9262 0x1e6c35586f68beb 0x245c2fa84e50c5a))) (q (q (w 0xf142d6894d0da6 0xaac33283c70782 0x44748901061a 0x3243fd45ad9262) (w 0x1d6438b81610da6 0x245c44c8ced0236 0x7340e881c110b2 0xc34155814f0cca)) (q (w 0x16b400088e91202 0x18b634f854c8beb 0x30e2d680c309a2 0x163a399c6190c61) (w 0x30c5f981890976 0x3645a140c3829e 0xe0442c88990b52 0x185436688390392))))) (q (q (q (q (w 0x6243698355122e 0x15bc2b0856d129a 0xc3415586650186 0x16b400088e91202) (w 0x1b32000c5f510f6 0x1e1c3aa40c3893e 0x16b60ea8916829f 0x17d627686530d7d)) (q (w 0x36423c7c47d0902 0x36fc4a447e989aa 0xd2416540018002 0x226626b8a1e8ff7) (w 0x18c2480c3731475 0xfa421f49cd8966 0x18aa4f2c4110966 0x18543144a1f8c32))) (q (q (w 0x2af630a863094eb 0x2c3e0368073077d 0x8ca5a1c4250a0d 0xfa46a44b578436) (w 0x310e26a850a974b 0xc0c17e82bb14b5 0x233c10c8233046a 0x44a185d9127a)) (q (w 0x2c3c15e8302991b 0x176449e88cf0432 0x371c2d74ca58002 0x1122653c6570b66) (w 0x19f449e4ceb897a 0x352610c823299ff 0x16bc12f86591a95 0x1a642fb8ba70b6e)))) (q (q (q (w 0x245c369894d0cf2 0x352e000894303aa 0x347a257c0ef095d 0x20043424d1f8282) (w 0x1a145cd85009ad7 0x35f633183c50786 0x1832646cca51919 0x19543654ca584e6)) (q (w 0x36261d48a131b0f 0x1a2a6a5cd4b1b09 0xb243c3468b8a5a 0x12f403e84488593) (w 0x176c49688cf1b0b 0xdfc4a48d4b1272 0xdfc41c89489b17 0x15cc30386be9073))) (q (q (w 0x135461281890f3a 0x1a644e58509083a 0x24d449e81450a3e 0x44a186630cc2) (w 0x13b26cac37f1292 0x29ec4984d978ade 0xf140e6887b1b2e 0x36541bf89490782)) (q (w 0x36666c58839129a 0x267c2bb8d21138d 0x1a1453d880110f6 0x34861e383c1078a) (w 0x13445f985fd0311 0x3484498856f138e 0x24e40ea89171b32 0x36541bf89491a96))))))) (q (q (q (q (q (q (w 0x6266c58839129a 0x16b2690c56f138d 0x25240c485ad862e 0x39c6b9418986fe) (w 0xf144008a1509ca 0x62429489310782 0x16b62d686849b17 0x14c449685db1b16)) (q (w 0x20e44a68d950312 0x352c49c837f1292 0x323e33c8c8e8313 0x23a44a18839129a) (w 0xc0a0c4c0010312 0x3fc16d48398432 0xa401881709a97 0x365626b89ca9b17))) (q (q (w 0x19ce4a486730d15 0x19ca345c67f1671 0x40ea89170da6 0x176467f8c8c8ce7) (w 0x1e745ea4b398002 0x1a642b786bf0bfe 0x253400089430cf2 0x352446746738ce6)) (q (w 0x91a646c0290066 0xbf415d8cff8506 0x250c10c81f30606 0x2c3c1194d998002) (w 0x17341818d99057a 0x62446888cf0432 0x32342cb80010cfa 0xb6a587c1890002)))) (q (q (q (w 0x8da646c1f701da 0xa746b14d9984b6 0x28bc4968da58bf6 0x21ec48b8a7b1672) (w 0x323447481cd03aa 0x250c46883bf057a 0x62400083c1078a 0x252433086731262)) (q (w 0x2c3c49e88cf06fe 0x29f43ff85ac9673 0x176410388e90b86 0xcc49682331562) (w 0xf0c01483ed0062 0x19840c48001078e 0x24f4467837f1292 0x7cc3ce45ad961e))) (q (q (w 0x85c03682fd0466 0x233c2d688d11672 0x16b60c480011286 0x10ac1fd851f1b15) (w 0x5142d686730312 0xdfc4a48663126a 0x105c2844b0f8002 0x514587892d0a42)) (q (w 0x198c3308935127a 0x24f61bf89490002 0x13940738ab111d1 0x1ea40e68a1510f6) (w 0x24d463880310a02 0x5140a0813711a2 0xf041e283c30222 0x19cc49881890002))))) (q (q (q (q (w 0x120c2c7487b927a 0x362c1fe847d11a3 0x16b4339853110f6 0x2ac4000487b8312) (w 0x21ec1fd80310c12 0x6260c486730b5a 0x35ca1fdc99f1ad5 0x23a40ea891714f6)) (q (w 0x24c41e083c50312 0x252449685db127a 0x16b443d893906fe 0x81c2e341898ce6) (w 0x19e41d483068b5b 0x19ce0fb8ab08c13 0x26d243dc0770465 0x12d466e492d81c2))) (q (q (w 0x26fc178493988b2 0x2400787c4927b 0x602587c969001a 0x1e745e341818746) (w 0x336a59cc679053a 0x19ec284850b0842 0x7dc15b82d6978f 0x28d61488a3499b7)) (q (w 0x2aec30982930c55 0xa4c11a4cdd8d8a 0x19f417f4d73842a 0x128402782609b5f) (w 0xff26d8c43f0892 0x172a275c03109d6 0x19d42e84db98cea 0x239a6dfc60f1b7b)))) (q (q (q (w 0x36c070887914aa 0x371e01982009b83 0xb5411b82770465 0x9cc1064dd59556) (w 0x2462106c5bf0b86 0x3a43744dd78b2e 0x3c3f84ddb81aa 0x377e4348009001a)) (q (w 0x2a0e2b184d51505 0x378e329864d0d95 0x379625884b70019 0x1a12685c79d1a15) (w 0xca41234de78632 0x37a636186bf04ce 0x2d8a40cc8190599 0x846844deb8cee))) (q (q (w 0xb3416982ab055e 0x147c2844d0989be 0x15b45134ded828a 0xbc40238500944f) (w 0x202c3ff875b134e 0xae43c94def825e 0x76c0ef87fa9be3 0x1a5e39e86968ff7)) (q (w 0x1b403989b90f25 0x37d662d86849be7 0x13143ae4df782c2 0x2f0c50484fc8ebb) (w 0x96c1164df9880a 0x2dc65b885c29bf7 0x170a6fec3971a01 0x7840ee8667080a)))))) (q (q (q (q (q (w 0x38060838be69bff 0x3332520c1531481 0x1b4c4624ccd8a2a 0x38161eb85a69c07) (w 0x1e4a5f4c0fb17d1 0x22ca703c141026e 0x2fa47034e098da6 0x2aa470488c69c0f)) (q (w 0x2ac40f78bbe9c13 0x1e4a705ce071186 0x382c706c0ed01f6 0x19e47038303042e) (w 0x10a45774e07856a 0x230c0f781f7048e 0xad419482d695df 0x316e62d81669c17))) (q (q (w 0x91c16b83711c11 0x230c05e8aef1c16 0xc0c10c83050f56 0x2bbe57588c5056a) (w 0x382c123825b1815 0x1e4c0fa8025046e 0x1eac182821715de 0x2bbe15a88c30606)) (q (w 0x38260fa80250465 0x12c11981ef0f39 0x230c17c8e090f26 0x1b4c4634e0b8172) (w 0x22fc2db85f71c1f 0x198418d8df70baa 0x384415188b29c23 0x7d40188025046e)))) (q (q (q (w 0x14c10c87931182 0x44405c8e0b05fe 0x2bac46282b515de 0x2bbe0648e07109e) (w 0x2bba703c39714d5 0x2aac7074aef8cf2 0x382e57588c51186 0x383e10b80bf02ad)) (q (w 0x2bbc15a8e0b05b1 0x33f615a867919fa 0xad44618aa905b1 0x2bbe67e88b315de) (w 0x22cc57782111739 0x2dfa577c2b519fa 0x2bbc4564b7f843a 0x33f60ea88b295df))) (q (q (w 0x17f45154e0b8da6 0x12841b0800d1c23 0x14245f18aa50fd2 0x384e57788c30cee) (w 0x384a70ac5231189 0x384e0ea8143038a 0x7dc70bc5f71a65 0x176c2ec88bf1182)) (q (w 0x35dc1b08be29c33 0x5c42828449027e 0x22e403e8bc9097a 0x384c70688ad1c32) (w 0x3092282caef03aa 0x1994709cd670702 0x1d4c6c74e1b8622 0xc4433285051c36))))) (q (q (q (q (w 0x2bbc45881d51166 0x71444745059c2a 0x35b41784d8f825a 0x38560ef81dd0d0a) (w 0x38765778d8f1161 0x2bbc458866b1c29 0x22f470e868f118a 0xc4467e45058a0a)) (q (w 0x231457788b10a0a 0x38346bb45058d1e 0x35cc40784491556 0x22e446084bd00fa) (w 0x231446185db0baa 0x375270ec5050d1e 0x22e45d88baf00fa 0x230c2fb8e190b62))) (q (q (w 0x231470e88bf03ee 0x141645685050d1e 0x24006800f0f25 0x230433a86ca9bab) (w 0x359c3488dff0702 0x1ffc3ad878714fa 0x77c342880b1002 0xc44262866503c2)) (q (w 0x22c44568e1919fa 0x22e429988c515de 0x22f429488bb0a62 0x22f2282c5050a3e) (w 0x77470d82f10246 0x37fe189866503be 0x46c45e8195111d 0x21c406d8161136a)))) (q (q (q (w 0xc4c46186991522 0x213c6ff87590e2e 0x386e57788b10a0a 0x23043c9807117a5) (w 0x2e142ea80f5115a 0x2e942678ccd117e 0x163a5d2c5250ade 0x2f4e29284bd0ade)) (q (w 0x22b2666ce1b1176 0x333445c8e199c32 0x37fc3a987ff0d0a 0x141442783130cca) (w 0x223a666caef1162 0x199470a811b0392 0x213c57788b10626 0x37fe66688b30a0a))) (q (q (w 0x22fc1e880c50ea9 0x48c6aa8d9705e2 0x293c2f688bd0ca6 0x15bc6b08525174a) (w 0x7840ed81df03ba 0x141442783130cca 0x22cc1b48aef1162 0x37fc70c88b9199a)) (q (w 0xef467f8630818b 0x22b451a84bd0bfe 0x37fc70c88b91186 0x293c34e83690d8a) (w 0x223a5d2cccd1166 0xef40e483811856 0x21c406d88ad0546 0x22ec5d2854f0aee)))))))) (q (q (q (q (q (q (q (w 0x33344598369018a 0x213c57788b10626 0x29bc46240c58a0a 0x48c17840c5818a) (w 0x183c33a8b208a0b 0x33360918e14974b 0xfda67fc00507f1 0x171c4604dff890a)) (q (w 0x380a70cc60b0c1e 0x3144638e0394de 0x37ca70eccfd1c37 0x336c1234df39c1a) (w 0x8542fd8e0d9552 0x165c0fb822f0b62 0x176c45f88ad0546 0x22cc53788c51186))) (q (q (w 0x8547064e1f9c36 0x230c15185fb045e 0x7dc2d88e1b1166 0x2e8c6f84e0d8b2e) (w 0x86c10a8aa905ae 0x22cc461822f046e 0xef44594df19c36 0x26c0404e219c36)) (q (w 0x35cc2e88287009e 0x388455482150c26 0x22b41518df103ea 0x1d6c4478d670702) (w 0x1a1470a880b0236 0x1994461842b1c3e 0xc4c33d8e1b1166 0x29bc4628e1d109e)))) (q (q (q (w 0x32a204dcaef1162 0x7bc57145d1842a 0x2aa430785cb175e 0x230c1518e0d0ba2) (w 0x22cc20b867b018a 0x22b404d88b91c36 0x22c43328ccc8137 0x174653788c515de)) (q (w 0x183c64d84bd15a1 0x22cc15180c51186 0x223a64dce0d1c36 0x3854427812d0386) (w 0x326c45c8e1f0ba2 0x231457788b10cca 0x22f470d88b314de 0x213a04dc8ad0136))) (q (q (w 0x22cc18981c383aa 0x2bbc458809b1c36 0x336a04dca6f118a 0x1b46f9435b86b6) (w 0x2ec45d68792911f 0x8bc11b804d1372 0x22cc461835b146a 0x28824dcc1f71c36)) (q (w 0x26bc2db8b590bda 0x304c38983d1142a 0x21c419d855b02ce 0x3d445d80f105ae) (w 0x32401287930572 0x223c42783131372 0x8dc1178059009a 0x230c0fb835b146a))))) (q (q (q (q (w 0x29bc4628aef1162 0x386c45980c5118e 0x19dc64940c5915a 0xa8c71083651186) (w 0x1d6c6b38381115a 0x22cc33286851016 0x17542e888bd1c36 0xc4c04d88c1117e)) (q (w 0x2bbc4588a6f118a 0x386c45981c3018a 0x316296868e8137 0x2314296c31719f9) (w 0x26c45788bb018a 0x1e4e15188ac8ba3 0xd5443881cb1165 0x76c2e887fb0596))) (q (q (w 0x77c04d88af14ba 0x22bc18a87fa8ba3 0x14946e747fb8136 0x1fec0e888b2911f) (w 0xc6416780d910e2 0x77c52e8aeb118a 0x22bc2e8884f03b6 0x74443849b98136)) (q (w 0xc2c1678aef81b2 0x1fec45989b91162 0x76c0ef85d1109e 0x174652e809b115e) (w 0x8da3fdc6151399 0x86c21149b983e2 0x18c46dc85cd096a 0x22cc33a860f1a22)))) (q (q (q (w 0x22b445f85970da6 0x22e42ec85db1182 0x22fa4e6c4f71186 0x23046d885d507d2) (w 0x1e4c3184bad8c1e 0x13dc36988b3175a 0x14944e684bd1176 0x22ca3c9c8bb139a)) (q (w 0x70e18b83190386 0x1a144e6c09b115e 0x1e4e2e888010f26 0x77c0ee830b0a09) (w 0x22c2282c09b115e 0x1d542828bad95d6 0x17463c988c50ba2 0x23142e880c5109d))) (q (q (w 0xbc2062c8bb0f26 0xc3434245d19b1e 0x326e1bf88c48f27 0x326a654c1cd10e1) (w 0x282c2824c9b9c16 0x26c45781db15e6 0x326c42780c5199b 0x1aa42714d67975a)) (q (w 0x1d243a786f70f46 0x359c4628319162e 0x131464d884f01c2 0x22bc0f081df018a) (w 0x2ce431840c58136 0x230c5d2860f074e 0x175445c88c1097a 0x22c406288c70bb6)))))) (q (q (q (q (q (w 0x200434287530a0a 0x22bc18c8b1714ba 0x344c45f4b398136 0x22b245fc691118e) (w 0x138c2a788bf1672 0x77c37b80c501c2 0x131404d88af03c2 0x15dc53b8c3c9673)) (q (w 0xcec0738871174e 0x1bcc4cf82cb059e 0x77c342880b1002 0x22bc06288c703b6) (w 0x14b44574c3d8136 0x14c4675452d8136 0x176c45c8c9b80fa 0x13942a783d1117e))) (q (q (w 0x39c65448bf89c6 0x14b461e88bf1953 0x1bdc34880c5115a 0x26c45781e103be) (w 0x231459c884f098a 0xb3c654884e915b 0x1d244e688bf962e 0x22bc0ed81df115a)) (q (w 0x22fa456c8c50136 0x26c45781db03be 0x1bcc04d88af0386 0x22b646288ad0f4a) (w 0x2eb4666884f06fe 0x355c45d48ad915a 0x15ec36148bf915a 0x77c0ee85d0939b)))) (q (q (q (w 0x37845c245d1909e 0xcec59cc5290ade 0x297450c82cb0192 0x76c0ef85d10eaa) (w 0x31446388ad1176 0x26c45788bf118a 0xd1c67e45d1909e 0xcec59c80f910e2)) (q (w 0x305a07cc09b115e 0x278c4e382670f3a 0x2ce62b788c30cf2 0x22b445d80c5118e) (w 0x2dfa2e8c5d11162 0x2ce44584b7f8cfa 0xb2c3a487530a0a 0x77c2b789e30676))) (q (q (w 0x231c45688bb03b6 0x174404d88af018a 0x22bc45f88c50386 0x1a2446240c58136) (w 0x316062865f0cc6 0x22f20e1ca6309c5 0x3752282c0c5147e 0x4e444c45d19186)) (q (w 0x22c433282f09133 0x77c0ee8111028a 0x141446280c5117a 0x3e465488ba915b) (w 0x76c07cc2cb059e 0x22fe0ef809b115e 0x14b6282852d1189 0x2ae43aa8a5d117d))))) (q (q (q (q (w 0x141446281dd0cca 0x230255cc09b115e 0x141446286611896 0x2ce606288bd0cfe) (w 0xffc3638a7d1c31 0x1a6445f85090e92 0x2ae4458867f1672 0x31445e81e103ba)) (q (w 0x22fe0ea88b30a5a 0xe040628c251179 0x297407c48bf917e 0x14b445f88ad0eaa) (w 0x26c45781db03be 0x3e606288bd0a3e 0x22ea296c03307ed 0xb2c58b833b139a))) (q (q (w 0x231418c81db03be 0x22b604d88af0a0a 0x2aec45dc5ff0d89 0x15dc61283a70f3a) (w 0x22fe06288bd1186 0x1a647098a0b1159 0x22f445f88b10cca 0x3e44278319018a)) (q (w 0x26c4578505118a 0x17f425d8632915b 0x170421788b8917f 0x23046b186610b8e) (w 0x28c4144860f0bfe 0x1e74459834702ce 0x182c50688b116d6 0x77460b86c70702)))) (q (q (q (w 0x1d2453e81e11186 0x364167874f0e2e 0x213c18c88ad10e2 0x77c28288c501f2) (w 0x19dc0ed809b115e 0x3e634c80c5117a 0x77e26785131709 0x231a0f0c36d14bd)) (q (w 0x33f407cce0301f2 0x22f433b86ca885f 0x2bbc50645c7818a 0x7741c083991162) (w 0x22bc28288c503b6 0x1804319409b8136 0x1b3430a85d10976 0x31445e86771926))) (q (q (w 0x171c3508cbf0d3e 0x230c217884f0136 0x216204dc0f91166 0xf1c23440c58312) (w 0x6261e3859481f3 0x3120edc48309d5 0x14ac25741dd9b6e 0x10be2908898878f)) (q (w 0x203a234c5251075 0x17545e044af8a62 0x14162ea8c7689d7 0x301a2cac5d518dd) (w 0x198c34245c78cea 0x1e3e23f878e8ba3 0x2792407c67f1481 0x159c22e483b8a2a))))))) (q (q (q (q (q (q (w 0x213e335890288bb 0x315242cc6991289 0xc3c67648718baa 0x22b63358d689133) (w 0x24e2457c30b1259 0x1449f48b188ca 0x22e633a8c9c9167 0x2d3a45ec66316d9)) (q (w 0x19ac6f748c18cce 0x23160728bf89187 0x24f2463c6691a35 0xae464649038cd6) (w 0x22ce03888b2925b 0x314245cc45f1171 0x11bc23849398aae 0x11140188a5888df))) (q (q (w 0x2384038894a88e3 0x26c06b8c36927b 0x24062bb8900927f 0x29524a2c00f195d) (w 0x15ec0828373172a 0xb2616484e4820b 0x379c18c8c151001 0x379c18c89468af7)) (q (w 0x27360f482ce928f 0x34b24f2cab309c1 0x298c1694a0b8136 0x1b042a7833b09c6) (w 0x1c0cb4a0d8d7e 0xae01582030356 0x65e34d856b14a9 0x1b12518c4290cb9)))) (q (q (q (w 0x269c4814a41890a 0x120c29649038ea6 0x17dc6a085af0b62 0x133408b850094b3) (w 0x169a559c667080a 0x312222ac2cf08aa 0x26ec4cd4ab98cf2 0x3ec3fe49bb82c2)) (q (w 0x198c333898895df 0x2ce620285be962f 0x48c0b14b4f8b26 0x25fc63a4b858626) (w 0x1a6433c865c975b 0x158c2b98bac9783 0x99c6f48bd497f3 0x278c35f8aa50c2e))) (q (q (w 0x1a644bf8c7f17f2 0x12f4292858e97f3 0x245455788aa980f 0x8ca557c8fd10da) (w 0x43a61bc06d042e 0x2a9a087c00b000a 0x34d427d81170816 0x1ef42c24aa78136)) (q (w 0x140261ec7090f7b 0x332a624c667080a 0x13542884c51820e 0xacc1784c558cee) (w 0x1c340754c6f8252 0x1742075c09b0db6 0x2e6e5f8870d9736 0x24225f8c3f909e5))))) (q (q (q (q (w 0x25da63ac6630cca 0x31de63a89130cd6 0x365a646c6770a21 0x8645ce4c9d8a26) (w 0xbb402181329953 0x15c284413385de 0x105c5b14caf80a6 0x160427f4ccb8cf6)) (q (w 0x1dec2074ccd823a 0xf406f86e919db 0x26c614816502c2 0x1ffc38c89a7115a) (w 0x47426285d11016 0xab44d04cfd8626 0x346e30286be9343 0x2002696c11d02c9))) (q (q (w 0x26c0424d358fa2 0x1b6e04d86da810b 0x1b7a001c09b0005 0x26c60646df8136) (w 0x1ba604d86e8981b 0x1b9a370c09b0dc1 0x26c3a146e78136 0x1d1604d87448e87)) (q (w 0x1be239fc09b0e7d 0x26c11c46f98136 0x315e04d8c568473 0x3112390c09b0e41) (w 0x26c1c84c458136 0x306e04d8c1a8723 0x1d4267bc09b19ed 0x26c68447518136)))) (q (q (q (w 0x206604d88189a13 0x215204dc09b1bb5 0x23ac1814d4195d6 0x8646a489b300e6) (w 0x17544864d678cfa 0x2c40d94d699216 0x26cc18140af815e 0x30162cb8c048163)) (q (w 0x1bf26c7c09b08ad 0x2a92034c0690db6 0x14f434b46fd8cda 0x1a5e50a878718ae) (w 0x26ea6a6c5931a99 0x36c6dbc66b0246 0x376e37484569bab 0xb5c5d182b90fe1))) (q (q (w 0x330c52388509bc3 0x21326f7c36910d2 0xe641ce8855138a 0x52c2854df18702) (w 0x18ca6f9c4d70cfe 0x382e25e8e038bee 0x1e4a520c4831481 0x9c1174e0d8cca)) (q (w 0x195435f4e13846a 0x386606c88809c2b 0x2bc46de4e1b81c2 0x1a2e0a2868a9c3b) (w 0x2f1e5e384250a11 0xb2c166801d1361 0x7f60fe85b69c3f 0xdda4ddc11d1375)))))) (q (q (q (q (q (w 0x173a710c23b0482 0x388e33d821b0842 0xbf45178211158d 0x389607d8a6c958f) (w 0x376a713c3471b85 0x19f441c4e2987a6 0x13d401284409073 0x48c1774e2b87d6)) (q (w 0x38b6155866b0616 0x2b7a717c2a311bd 0x202c40086f3142a 0x179c25e862895bf) (w 0x14b42d84e318bca 0x17a42f2845f0b5e 0x330633a8cc088bf 0x108a602c67d1809))) (q (q (w 0x1de42074e33809e 0x153c4e447798f16 0x4dc0a087649c6b 0x38de07081628ecb) (w 0xc0271cca1509c1 0x35e269cc2ff1a72 0x1b2271dc74f0e2e 0x1ba46764e3d8cea)) (q (w 0x38fe01883f699db 0x390617886451159 0x390e2d88dc70b5d 0x264a722c12909fd) (w 0xcec16e4e478da6 0x154c2ac878a9c93 0x25fc51685b09c97 0x17a42f282450486)))) (q (q (q (w 0x48c61688ac848b 0x1ffc4d3880b0eb6 0x30b62678c9c945b 0x32762b784cf1add) (w 0x1b42540ca810a15 0x1692726c5e70bd6 0x1b1a12ac24f04aa 0x393e2f385eb0cee)) (q (w 0x10c41eb845f12fd 0x25a44ad88090f06 0x19e43b283029ca3 0x23e443482b517d2) (w 0xc4418b831b1222 0x17942f586be8ecb 0x15bc72885d08bd7 0x25d420287650bd6))) (q (q (w 0x256c25385d91c9e 0x1b4c4c98e310c52 0x38bc49385e50bce 0x263a2f5ccc1130e) (w 0x17ae2f5876594de 0x263e03981f50465 0x264e206812f16f9 0x1b2a2f5c5eb11bd)) (q (w 0x391a46fc6790752 0x38bc49385e51a42 0x391e32782d696fb 0x88e02682290445) (w 0x8a665782f90449 0x17a42f282270b61 0xffc5e445e98bd6 0x81c4c384eb1ca3))))) (q (q (q (q (w 0x90c66085eb0446 0x394e02b84248447 0x14c44ba840512b5 0x74c1534e558a3e) (w 0x38bc11f897f0bd2 0x37b4112423f8486 0x256c2028975195e 0x13ac1ff8e550446)) (q (w 0x175434287ff14fa 0x17ac1038243047e 0x8fe66089870cc2 0x163a153c1450a11) (w 0x2b5c218854f094e 0x1f743f08a150f06 0x25d45e184c5080a 0x256c72983d7054e))) (q (q (w 0x2df44b4820708ca 0x9142ea83111222 0x265c2f5831711f2 0x261c7178927047e) (w 0x1f92153ce311982 0x11dc12984930da6 0x168c21884fb0a76 0x1e0c5608ad70b4e)) (q (w 0x1f743f08a15133e 0x256c27584c507ae 0x147c2988e5512ea 0x9142ea8593054e) (w 0x8fc4cb831711f2 0x81c71789271286 0x33044c386610bd6 0x14da11fcb7d12d2)))) (q (q (q (w 0x8fc5be86811c9e 0x8a428442459c62 0x10144ba86771c9a 0x88c275895b1ca6) (w 0x175434287ff14fa 0x17ac10384650486 0xc6c66089870cc2 0x38bc493823f10d2)) (q (w 0x2df422f4223848a 0x88e718822312fe 0x1d92114c1e30595 0x179c31542238446) (w 0x3122111c2230bca 0x1b9c39c423f934e 0x78c1694243841a 0xc540708c14848b))) (q (q (w 0x168c57d8430854f 0x11961c08e2c88bf 0x168a2f2cc7b086d 0x30522f3c5a71a06) (w 0x7aa2f4c0e107ae 0x154464845eb8e62 0x48c106476587ae 0x164c330859509f2)) (q (w 0x15ee070857a89f3 0x1f9608b81210dd1 0x48c01e803b1c81 0x23e602386e890d3) (w 0x37220bdc32302f5 0x40c59743238aee 0x10ee21d85b68207 0x2f22488c4a713c9)))))))))) (q (q (q (w 0x82c4c9492780fa 0x4cc001870e9287 0x256e2908dca8267 0x28424b4c20719e1) (w 0x4746fb497587ae 0x14024c3c66312ff 0x264e3f286e9081a 0x279644388b51315)) (q (w 0x28461ee8c6709c1 0x182643b860910dd 0x1c2e38587b90abd 0x1f9469e87bb0abd) (w 0x1ffc4d3850109f6 0x138c27284730782 0x2bee4008a15098a 0x2a92597c4bd0885))) (q (q (w 0x19f46254b7d8cea 0x114e229855e9897 0x224257ccaf9165d 0x31ee4c38c678382) (w 0x32be1118c8f11c5 0x1b32660c8cb0da6 0x1d942074cf18752 0x278a207c77b08ae)) (w 0x1ba420747658aee 0x21cc45a8d0c881f 0x202c38c89b501b6 0x1dee4cb8cc10ba2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1805979735667294212),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(17,126033025614159698469126149),(21,37887460549781589250162963966414004372),(36,128450951049373550557331463),(52,21763099804354644795244548),(66,3166850113202627131669033295454382120826470417),(77,15089819494550180372486),(87,10551960982613777358867),(88,9076870067982288863382),(91,130869245464505973024653331),(97,14027448510),(98,548888),(117,163423802254450952530827460612),(124,222108194734179),(129,8449599696438547423365),(130,139102516584605),(135,954862087519248519),(153,28317910084321058956377862563986749229162681122820),(167,11474424317879643684914),(172,963870386419851397),(189,10404369016175280226331),(191,139104731127967),(192,9224218816401206665373),(193,990912328638914717),(194,1126020867819806867),(196,213861857525859),(200,1031423832416919700),(202,1139539363015073951),(203,139102919237789),(205,19608161693956502602547372067463077910),(210,102265185853589),(225,1391662868097286164),(237,125359158239381),(238,186922681524277),(239,139102651064468),(240,139101979811997),(245,1315079681447600132),(246,1315106069726666756),(254,1062975419295572101),(262,7261830582517546880698291272990726),(263,1324114368627269638),(273,235),(276,11363937476332707291186),(284,1806001728584532012),(287,15237474523479968129046),(289,487303957653347351237809703419572113162244),(290,11363937476332707291156),(298,13134550210374361653293),(304,1035945575865442438),(317,139103590383803),(339,126033652947598134902956057),(352,100067639189659),(356,69292905601647017956311193218529533989),(373,11437260579666835849238),(377,11437841544018766643222),(378,2109625640725028670359478737354774),(382,104465886920854),(386,1107989974220185750),(401,139104060186781),(403,130870721258093759498174490),(410,8486322021958314688646),(411,16510312603),(429,1031430430090764457),(444,1135012671898681500),(446,1135011022027219100),(447,2039961),(456,32038895686789422668677150),(479,80273342496835),(483,1031441426146336915),(484,108311694327940),(485,109411205955716),(486,116008275722372),(487,124804368744580),(496,11953940561512800755716),(507,954875284611965060),(508,1026932878649892996),(509,1607851595344445496),(510,1026937276964839556),(519,31058303734153268455932658215818346623107611017220),(529,963883583378350214),(530,1035941177416278150),(531,1035945575462789254),(532,15436906723),(535,1040449724912705683),(537,25692699239114520993644564),(541,8707894637619850805385),(550,1071986467646464175),(552,972895730904801415),(553,12839492372788234780700),(554,2109620692288900960889202582781972),(555,15053020595190753755202),(557,112709740839044),(558,1139531116745236680),(559,267426484283635819374929559620),(560,113809252466820),(562,11437841561061196996633),(563,120406322233476),(564,125908377215112),(567,15385052987366054699085),(568,68916741666347340694462600),(573,130567973429475023482552332),(586,108203214755541699263078479),(599,127007083143303),(629,13208413748962578186278),(636,59488916139411384282406208302726979607),(638,1540282755446259734),(641,28412966809695372986990600),(642,13208413752811003355174),(644,118761685827734),(647,118211393167510),(651,16711868629),(657,16711868569),(662,954875284611965093),(674,126035018123768025208995866),(677,127008962543780),(686,126035128835749417312296977),(701,299617156656046268773577433113),(714,13208413748962577801223),(716,1135037413527748780),(724,93696104730988573517668377),(726,108205022599515166208704582),(739,127008761110697),(744,1693419987324821560),(754,13909313449923613081608),(755,881501563393400308432514744324),(756,1032472521277227706945060118553),(757,1819482839713095684),(761,1639370194458083372),(762,9335115471769868869828),(772,53803323994527478711566364),(774,201218077605934),(790,120960977617050),(797,63140865368410444705342629295335899156),(803,15790962431127678763058),(823,2040039),(825,1031424932129874068),(837,972895731307700377),(838,16711606425),(843,20941171595346003004682124532313446451956389463898698310270980),(849,9076816018191502762162),(870,1949886),(871,9298185943824139460677),(877,1751936540138848260),(878,1878051627853299732),(879,1769950938648330244),(880,1787965337157812228),(881,1873528232989589512),(882,124824173590529663033212935),(883,1823994134176776196),(884,1842008532686258180),(885,7748447747163028619411),(886,129659876868988179732037639),(887,26297272838393479106338836),(888,990910679572709523),(889,3547445),(890,129660319644891343849947155),(891,15237560108916392214578),(892,1751958533056086060),(893,14352044320389790793794),(894,16980582638),(898,3481873),(899,3547409),(900,14499618272979467206722),(901,307041169708493860410606764060),(902,1544801199621595192),(907,3514649),(908,3547417),(910,3350811),(911,309516142871316460355549650973),(912,262470492037476332793191841836),(913,3547421),(914,3383583),(915,1108016912255041711),(916,3514655),(917,3547423),(919,3252517),(921,114363102265519),(923,3285287),(925,3350823),(926,14942340130748496445506),(927,1783483730447679532),(928,122407650373614628820762655),(929,1819512527466643500),(930,1842030525603495980),(933,2531609),(934,3121461),(936,28317910111549796070677938874462989585784925896708),(937,3383607),(941,3547447),(942,31133566489239492302766102),(945,9150553435095270719608),(946,16980082845),(951,3547457),(952,3187055),(954,2150183033198643116711202311913476),(955,3285317),(956,2150187984958800258232302042628102),(957,448185073570311961972239245337),(960,3481929),(961,3514697),(963,15385134061506068627506),(964,1837536825943212090),(965,14610298737421724516418),(966,3219821),(967,1139529467276435661),(968,3318111),(969,13872496543862660456501),(970,80273342496875),(972,92368775725188),(974,128655679742124),(975,9298023808193663434908),(977,3514709),(979,1139539361270259893),(981,1107986125795221654),(983,12581242475300793319484),(985,1026900988382969956),(990,1765463286771990558),(993,900800198816596040),(994,954843394345042004),(996,864771401797632064),(997,1134987379439861884),(998,963850593599782998),(1000,126034501659974905484714052),(1001,3449189),(1002,3481957),(1005,13245230659421577183240),(1007,3481959),(1009,2941239),(1010,15089828501747556081668),(1011,819735405523927094),(1012,1108005919353659527),(1013,1035908187637710950),(1016,684627416702812184),(1018,810728206269186100),(1019,136349710483486),(1020,657604719426961424),(1021,13893181616),(1022,7084373967159050666048),(1025,3449209),(1026,15973605552),(1027,3088741),(1030,26296534901074886576562205),(1031,968374537145360519),(1032,139104999932109),(1033,1134992872366907445),(1035,3121473),(1036,419245489656327940694835022079388746301444),(1040,8449581680390435315848),(1052,1040432131183288470),(1053,1031442526463713481),(1063,93694961046367352297766943),(1068,1130509071734243476),(1069,8412530547011919970441),(1076,6937351642939749885092600892956679),(1080,4464598511229094789156),(1085,905316444975431813),(1086,1117012568181407864),(1095,1031441426750709908),(1100,93696104744499372198453273),(1101,711649014467035166),(1110,12617964804669589348377),(1111,10330568541177865740313),(1112,16913301711),(1113,8523422693281852891271),(1114,16980025501),(1115,15385071003414905503780),(1116,15503827137),(1117,139102986404013),(1118,36573474445607390108893204),(1119,16980222128),(1120,124825649627337670324174870),(1121,113944468601473584639393799),(1122,250091696365813772688004620293),(1123,1022569908321486752807813324855),(1128,118761216123077),(1135,16778715295),(1141,9150409303414520447096),(1148,15089756444154457636868),(1152,139103590326429),(1153,124825059254940277282226198),(1160,517490371887182695882136518664),(1164,1040455772025577641),(1171,972888033719558297),(1174,1031423831812808851),(1175,103669742742809814099181590),(1177,626466878999079603339101806748),(1179,76170776109298042581254292),(1180,15385147564608570695757),(1181,15973785805),(1182,9150490364358582894712),(1183,14942159953224739758086),(1185,886468435639809360009598787591),(1186,8634058124478226407589),(1187,299617156655933670535884644372),(1189,1116972980930379896),(1191,99516809379987),(1197,7933005268139210096788),(1204,792726452276879397),(1210,107598235323379625314820132),(1215,299617156656055269373816021012),(1219,36573843357953820108988436),(1223,815244452427931781),(1225,67963718160773255194799747774682382340),(1227,1376313),(1228,846776247090651269),(1229,12618104422856248696854),(1230,128655814025388),(1231,3416421),(1232,93090424327067394069930009),(1233,11363577188362450542617),(1234,118761685926086),(1235,3383639),(1236,18740416487081879581933576),(1237,292172589687836835002112458772),(1238,35666447904377508301316118),(1239,3416445),(1240,30225580658762184805892100),(1241,130857387319462),(1242,10330568525234946908180),(1243,1949907),(1244,792728653515522181),(1245,292182262238226994243993542676),(1246,2393557092255444932957290404954129),(1247,1540282755446104086),(1248,9335115471769868869780),(1249,93696104730989123407880214),(1250,93694961032856553415680031),(1251,16980476124),(1252,31133234447846165530722324),(1253,118761685926038),(1254,93091014604860055328292869),(1255,12617964806318856790047),(1256,7969952822025367494789),(1257,93089501971846011145134105),(1258,1067452076055625780),(1259,1067469668241670228),(1260,139104798736604),(1261,138546787123230),(1262,108203214782563847118823494),(1263,119307280253000),(1264,119305065267224),(1265,16980345020),(1266,1035927428419862556),(1267,2810197),(1268,136350113136704),(1269,136347495432222),(1270,1031448573777617060),(1271,16980418780),(1272,139102986240100),(1273,14765719753),(1274,119308287156308),(1275,139102986444981),(1276,1031445275377049801),(1277,292182262238227008540262301716),(1278,139102986346669),(1279,128658364006559),(1280,119307279958088),(1281,7969804170244597121076),(1282,105563384447006),(1283,10268180510),(1284,2941271),(1285,247610980104290664207699984388),(1286,5132068671073274980477715395936276),(1287,100616455315606),(1288,881516070503235683983752314957),(1289,100617260621974),(1290,3416405),(1291,139103590695108),(1292,11363739315200122454036),(1293,11400380605617169432624),(1294,7084351412871190749207),(1295,129756265054383),(1296,14020088505352483135548),(1297,2793757),(1298,227806659927749087301724176396),(1299,972894631594926281),(1300,977386682523910208),(1301,16980476092),(1302,933442456142904113722590421017),(1303,1053942930065424534),(1304,9224480048822248685746),(1305,9261116804849248575636),(1306,1053948428160475305),(1307,8117540287063462060180),(1308,977366891314610204),(1309,139103590645948),(1310,131407344517292),(1311,2040023),(1312,139101979844796),(1313,103366241001619),(1314,117110606307475),(1315,106115624304809),(1316,968384434159108228),(1317,846776247359185044),(1318,139103590285487),(1319,1139548159443738805),(1320,3088693),(1321,104465887019158),(1322,1139548159443640477),(1323,9335025395928627650708),(1324,9335174023513498091720),(1325,1053947328648847525),(1326,3416373),(1327,139101979771037),(1328,10367340416192292995092),(1329,2793781),(1330,2924885),(1331,257522057164249056065618214932),(1332,1139511323186667653),(1333,855784546259771542),(1334,1031423832416747653),(1335,249),(1336,98966314680372),(1337,117658012532800),(1338,15839396047),(1339,139102986403949),(1340,1697907642758479892),(1341,2454463747326331096847939967295517),(1342,3383655),(1343,2941285),(1344,9076770979994393690262),(1345,139102919516314),(1346,139102718132429),(1347,100617260679318),(1348,1531270607113969684),(1349,2040024),(1350,16980287676),(1351,819754096348635193),(1352,139104999612573),(1353,130855844028613),(1354,95119098544264),(1355,869294245496037512),(1356,139102180974761),(1357,36572293687334791498874900),(1358,968374537145335958),(1359,106114214838408),(1360,3121509),(1361,11363568181163262910484),(1362,16980558062),(1363,255925562459845447475708817036282975138932281755877380),(1364,1053948428361834670),(1365,1139539361270243502),(1366,11363464596172743024676),(1367,9297717489193711812632),(1368,100617461989524),(1369,12618036865012607426579),(1370,1139531116677685405),(1371,93696104730989123407880230),(1372,16980041887),(1373,1139539361270186141),(1374,13960339632),(1375,9924825742699498405954),(1376,3514711),(1377,2810167),(1378,1139511323186667667),(1379,8633932011042128601238),(1380,9335160511064878760114),(1381,8412616123095850721344),(1382,1071976571437711533),(1383,15973613741),(1384,9298230998519091167436),(1385,16845750444),(1386,215426352397754669868924583958),(1387,12544240884268099321929),(1388,810733700538114069),(1389,106115489980583),(1390,8412616103304641421340),(1391,113944653082425120482689044),(1392,15973843025),(1393,9298230998519090905260),(1394,9076816018191838306482),(1395,8412616116498780954676),(1396,8412616117598292582454),(1397,2039991),(1398,103366375415972),(1399,58035191665068833410031680),(1400,8634116660276118233255),(1401,11363577185613537116185),(1402,1053946228801650845),(1403,7084401004151520624668),(1404,84632223855962155586363412),(1405,62642384612335159861912600134994264068),(1406,7379400237759766667285),(1407,99517749108884),(1408,93090424309049696622772249),(1409,1481715065408372744),(1410,257515709381282300086771154952),(1411,1878051627853185044),(1412,1139536614974136484),(1413,2793753),(1414,990910129817165977),(1415,981901280825409620),(1416,1535758260936818708),(1417,27808430166954959089877012),(1418,27808430166937916458303496),(1419,136354877857879),(1420,1031423832416821381),(1421,1040437078246555702),(1422,1261089813038309398),(1423,93694961046367352297668639),(1424,139104731644094),(1425,6715326459403781218327),(1426,10330505474838150414341),(1427,12101951365465422479368),(1428,1031448573777313925),(1429,12618104419006816870422),(1430,10330428911995217575941),(1431,110514207752328),(1432,9224480046622218576019),(1433,135255903658143),(1434,954848893111279751),(1435,1531305793096949842),(1436,886400735498763035597200875593),(1437,12618253054838091432006),(1438,7084252354570109820981),(1439,11474406286437630132246),(1440,76169411045732989051043988),(1441,609136020532996765652872659078),(1442,2040009),(1443,26297272838393479106371609),(1444,972895731307806868),(1445,8486403092793753395252),(1446,15973589168),(1447,886400735498763035597402202185),(1448,6715317451105014849557),(1449,12544348967910376710164),(1450,12544348967910376710169),(1451,1040424433662099591),(1452,12544348966810663755796),(1453,886400735498763035596462563366),(1454,27808430103887521675116552),(1455,963857191877664901),(1456,2109620688359891957056469400207368),(1457,1108005919353659590),(1458,972895730301067411),(1459,186923151433795),(1460,137455463833783),(1461,137453383458999),(1462,35666780080896418227863572),(1463,841868142865338988141386137620),(1464,2393581855892524277896355246293014),(1465,272378244514514778272773226518),(1466,1026924081684324520),(1467,2941269),(1468,1107994922022486151),(1469,103366240927781),(1470,16980492519),(1471,1071983720276615343),(1472,108205022599515166275854434),(1473,12581210930860203229206),(1474,84629271876933285769805832),(1475,12581165904211053658180),(1476,85837127803408787481796628),(1477,881489779466072385641662685252),(1478,841868142126996347231526092820),(1479,1855533629716447300),(1480,1107986125592780823),(1481,1020100375140393981307286749220),(1482,138001327235220),(1483,102768029566521018336034884),(1484,1107989974220161199),(1485,36573843389496063554945046),(1486,106115154460838),(1487,135254360367254),(1488,13134969046789176180772),(1489,103366240837765),(1490,16980435134),(1491,139105000005820),(1492,6896633338210592205112012689809490),(1493,7969952822025031950489),(1494,1026940575633997924),(1495,124807187701924),(1496,124806717800596),(1497,968391031027835033),(1498,15973556400),(1499,137455463809135),(1500,76473819410093227761827990),(1501,108203214782563847118823462),(1502,1040435979809628310),(1503,1053942930266751126),(1504,1139534964633034930),(1505,13208332683068834390054),(1506,106115154485398),(1507,65289927286993155009855620),(1508,118760746303624),(1509,1139539361538744494),(1510,12544348966810663952413),(1511,1108016365720871110),(1512,103367511472574634396368969),(1513,16980287689),(1514,16510337196),(1515,11438089278831978799126),(1516,9297978755151536250903),(1517,1130533264211607716),(1518,9335115476717939490980),(1519,1108014162871943327),(1520,15839584432),(1521,9335160492370966266014),(1522,113648325013502753336262721),(1523,815249400431542405),(1524,824258248953766021),(1525,8412616104406569263134),(1526,8412616117600708796470),(1527,8412670170691841892436),(1528,564567156693471053444235296900),(1529,14765719759),(1530,8412616116501197168692),(1531,9298185943824139755625),(1532,139104731562084),(1533,1053969318680010888),(1534,15503614118),(1535,215420307399721715249061290004),(1536,26296534923593984560586772),(1537,6752319063033396625460),(1538,1071983720276615337),(1539,14765695177),(1540,127008962437289),(1541,103366241173637),(1542,262468981064678267941168398340),(1543,102762421323924269040902169),(1544,1265562078530797588),(1545,27808430103904564306673672),(1546,126033652947595385855451156),(1547,16980558014),(1548,9335079442970970595496),(1549,14647012062339038109700),(1550,16779231343),(1551,93696104730989123407626259),(1552,93696104730989123407650835),(1553,972894631594926228),(1554,16980304062),(1555,106115690315806),(1556,10330559518034081554451),(1557,227806659189825278409168855060),(1558,139102651064516),(1559,1531345379340755026),(1560,139102986404027),(1561,108207678930658481849253958),(1562,972895731106570441),(1563,824251651548455047),(1564,981897982156210240),(1565,1531345375045763092),(1566,32040039506528530462162974),(1567,767558489956262898957153460249),(1568,16980025517),(1569,1108005919353659542),(1570,37480722140567033904218156),(1571,103366375415956),(1572,12618036865013211799574),(1573,16980435127),(1574,1139542110049312935),(1575,12953510069),(1576,959376134184804486),(1577,108203214755541699262603271),(1578,120410953269398),(1579,6896281739058667973788143892611076),(1580,886400735277397600364078424137),(1581,1697887847522140168),(1582,36574359943349077239054344),(1583,15503851696),(1584,13134568226422474448964),(1585,106115490046128),(1586,9335043396581295685780),(1587,11275575326),(1588,1892542),(1589,1071983720075550921),(1590,127008761372873),(1591,93696104843579114092019731),(1592,108312969494662),(1593,9335165015761937146024),(1594,117659958976631),(1595,136353804632183),(1596,968378385771700374),(1597,415995308002888134592685088788),(1598,1603340298196131908),(1599,16980558031),(1600,9076653868811560337447),(1601,70730204196258027646017668),(1602,135255434215590),(1603,1108012517094252719),(1604,981902380337037398),(1605,869298094457880751),(1606,118211594469526),(1607,139103925887157),(1608,1531274456948449348),(1609,135255635271852),(1610,10367538587771379154952),(1611,1108016365921902769),(1612,99135754586070623149162501),(1613,110514073313433),(1614,1139529467410686085),(1615,41209272787183186882513151478739443732),(1616,8523368657784785150088),(1617,68916741670855888258367620),(1618,201218077605927),(1619,8449559153044570308740),(1620,1040437629077045417),(1621,9335178529859219923118),(1622,12101951378659562012680),(1623,100617462022268),(1624,70730573144651400432124101),(1625,1130538762374013094),(1626,135255904018630),(1627,135251675676831),(1628,9076852030493900923037),(1629,19647110851792851865640968),(1630,118209782390943),(1631,128655813984433),(1633,1139539361538760885),(1634,972894631259308180),(1635,1108003719926571031),(1636,15385071003414905503812),(1637,1040451924943102153),(1638,103367511418527590241263641),(1639,7969930301278451204229),(1640,972891882211819653),(1641,68916741666351189388239046),(1642,7969952822025031950483),(1643,108207678930658481849278502),(1644,972895730502393991),(1645,1031427681311695017),(1646,76473266007797407371567261),(1647,16980287693),(1648,137455463686303),(1649,8634035592734449189021),(1650,7895918079571503816727),(1651,12544348966810663755801),(1652,107599010100150317097787465),(1653,118760746287240),(1654,252563344724350999821138575364),(1655,1067478469435760772),(1656,15973408927),(1657,569507430690105025281710424198),(1658,767558491468895913001336619015),(1659,28317776302989068642133190450579977017154502541316),(1660,12101960385859286540356),(1661,215511728767022),(1662,164713947622700627054478782081040935804953),(1663,1026932878649892999),(1664,9076653868811560542377),(1666,12544240884268098854917),(1667,1076486768202145926),(1668,3434441359738657657808513243442473919823667206),(1669,1139541563313414316),(1670,138549740380225),(1671,963885232645791878),(1672,128658364178609),(1673,139105000005852),(1674,11275542592),(1675,99135754586077220420763656),(1676,125908041703600),(1677,1139548160047939757),(1678,16711876819),(1679,74356907723996135383269511),(1680,16980476117),(1681,9076770979996205768857),(1682,7785431306752970793092),(1683,103367622112502831582208031),(1684,1035937876733272169),(1685,1031432078955413652),(1686,10330568525233336295432),(1687,8412530547011919970436),(1688,125909249466541),(1689,129757876101284),(1690,113945243463828613737652292),(1691,13208620914545437368393),(1692,74357424264358147099312296),(1693,139102516682909),(1694,1531276106215890964),(1695,37480722203628425615786021),(1696,136899398647832),(1697,10810269458237556883522),(1698,103669742931986839857840166),(1699,990910679573217349),(1700,1040432130579267720),(1701,959366238378950809),(1702,257522661737839327822798422036),(1703,990898033041670268),(1704,128655142830252),(1705,1035925232349929606),(1706,1031445275242807497),(1707,2040021),(1708,1376376),(1709,69520245214845237038596230),(1710,16711483464),(1711,15200585535083281694728),(1712,139104060350652),(1713,15839338672),(1714,12953387036),(1715,614090199095035700491221934200),(1716,8486529194685113376822),(1717,1873563973359304760),(1718,3088695),(1719,990910679573217413),(1720,27808430103904564306690068),(1721,127005338443912),(1722,1950089426654904340),(1723,887312492832915590),(1724,10330428911995486150678),(1725,126035018231857714196570165),(1726,4464580488032210583574),(1727,12580949705037439189012),(1728,1556655),(1729,990909030104211609),(1730,972888033585340569),(1731,16510337203),(1732,135252212441238),(1733,972885831676248197),(1734,14765711561),(1735,2150158272886700134584118252052486),(1736,1108004270019068039),(1737,1072132547803592818863674662937),(1738,118761685434515),(1739,1139529467276443844),(1740,851275448671568008),(1741,138003206561927),(1742,8449455562006669369492),(1743,1139548159443443867),(1744,139103590695076),(1745,11363464596172743024660),(1746,125907571679401),(1747,1108012517094449353),(1748,127008761307337),(1749,1031427680908943508),(1750,2048231),(1751,1040435979809603750),(1752,72241804197143180798927044),(1753,69219342056134121580953732),(1754,1695934),(1755,28412966877249369410838548),(1756,130857387704518),(1757,36573400636111996414517279),(1758,130857387475110),(1759,15503769766),(1760,626473225859560463716573192213),(1761,93090424327065744601137181),(1762,139103590424749),(1763,887308094182588581),(1766,1139541011276013700),(1767,8449581680390569533588),(1768,10330505474838150430737),(1769,106114214838436),(1770,28412966877249369410871321),(1771,1040457421293019305),(1772,11363487116369903132692),(1773,262470492037476332790507159556),(1774,972891332455989384),(1775,981897982155882520),(1776,56826191981916165036359704),(1777,1728702),(1778,1053962173599522951),(1779,13872496543862660440089),(1780,9335178529861501706414),(1781,120411020517574),(1782,118210789040281),(1783,1139516820744765464),(1784,767581162075073007428059963416),(1785,118761685704851),(1786,1265578023664287800),(1787,36574359943349077239054356),(1788,31133566520765789206003734),(1789,6973648475517619568776),(1790,9076667379610442653865),(1791,1067469673342738564),(1792,959366238378991749),(1793,139103590547632),(1794,107598235323386772274618404),(1795,869295345141883030),(1796,815244452427899013),(1797,139103590490288),(1798,1693419987324559413),(1799,529893651406141811864989008023),(1800,16980222140),(1801,96768366002309),(1802,139104060407987),(1803,139103724937380),(1804,7822122094977765023765),(1805,954848886466486293),(1806,71939720383737310022566057),(1807,51177306242105847413077436796690907142),(1808,864795044384989340),(1809,1040455773166313607),(1810,1031423832416788613),(1811,93090424349583742737989661),(1812,17614096571487847391846150224063021060),(1813,66498890031625530464845957),(1814,11437373172956055117849),(1817,963883583378350217),(1818,66796951954847347794690068),(1819,84627943571747290721992712),(1820,1878051627853299780),(1821,11400340068270640144406),(1822,137454927274174),(1823,954875284611965077),(1825,8707894651362471149736),(1826,103367511432038389123571731),(1827,135802303979684),(1828,815249400095998013),(1829,119687567270473414545522717),(1832,118760745795655),(1833,1035941177416278183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x330643b8bc510f1 0x340e47f8ab9112d 0x37262b285751871 0x2bec3da84970df5) (w 0x13942398d3d0abe 0x200450a84c509c6 0x30661b48c1895f7 0x372e4718b531ac9)) (q (w 0x1314271854f1832 0x17444008a150b36 0x30663bd88cd132e 0x233460c80db1ac9) (w 0xe745d2477b8ef6 0x35960df88909833 0x2452717c1d11109 0x313c43b4e3193ee))) (q (q (w 0x642168a0a9c83 0x13ec08b812102ce 0x233c3bd86631736 0x1ffc4d3880b0e32) (w 0x131427184e508e6 0x265c2e88801142a 0x31ee4cb8c7a9c9b 0x125c00c842d0ee9)) (q (w 0x238a727c50102c6 0x31ec4398b591572 0x34f472781231196 0x198c4c388911c9a) (w 0x1c6446e88cf0ef6 0x11cc3ff89a71016 0x285426284e309ca 0x1dee4cb85d11002)))) (q (q (q (w 0x11cc4cd8d3d1c9d 0x31ee26284e309ca 0x34326b2c11d1ac9 0x157a726c8cb1572) (w 0x39344484e4f8da6 0x48c08e8d65119a 0x35963bd80db10e6 0x1ef624b86df0f79)) (q (w 0x1642168b2f11a5 0x1c641e88c671a5a 0x1dec06d88731016 0x269c6b2850107fe) (w 0x198c4cb85d10ffe 0x1ed47274e4d898a 0x125c46e88cf0df6 0x233433189a70a02))) (q (q (w 0xdcc4f14e4f8a76 0x393c2ab88e31cab 0x285472684e10a9e 0x1dec06d88731002) (w 0x1ffc4d38d651336 0x131433189970ba2 0x39360ff87989acb 0x36c43981d11ac9)) (q (w 0x284c449477b8ef6 0x393e35b82d29acb 0x23944498ab911f9 0xd6411c87609caf) (w 0x3400787f48473 0x79416943598012 0xd244a34761868a 0x2ae450988e30552))))) (q (q (q (q (w 0x232407088cd1cb3 0x48c46581110cc6 0x265c5cd811d1122 0x17dc1914e5b8ef6) (w 0x22440e48e5a9cbb 0x396e4cb8b9b023a 0x1f9633187e51bed 0x125c28081111cb1)) (q (w 0x26d446587e508ae 0x202c38c866307be 0x237446787ff134e 0x131427184e508e6) (w 0x200450a8e5b1a7a 0x23344c388910ba2 0x1dec46480e1132e 0x48c72c88ca8fcb))) (q (q (w 0x22443f28c7b0222 0x1c6433188cd130e 0x233c3ff89a71016 0x285446480e111ba) (w 0x1dec4cb85d11002 0xe6460b8dca8fcb 0x1c644da88cb0cf2 0x285446480e11016)) (q (w 0x1dec4cb85d11002 0x724448477b8fca 0x212c45a886c8fcb 0x2ae44264dcb90a6) (w 0x27f45df4e5990aa 0x396e111892b11fe 0x2eea72fc4bd087d 0x27bc479427584ea)))) (q (q (q (w 0x10046ed4e6191fa 0x29544424e6387b2 0x21b2732c69913de 0x2ee26f7c8531bde) (w 0x87c2e74bb98446 0xe4c1cb82469ccf 0x376a734c2230602 0x39ae07285530ab2)) (q (w 0x39b634c8a9110ed 0x2454737c2b5150d 0x1bda739c6d31ce3 0x2ba273ac5e30bc2) (w 0x165c6dc4e7793de 0x2ae44514e798c1e 0x10041f04e7b9216 0x1ed43dc86fb0eee))) (q (q (w 0x3e22afc4730abe 0x3e620084050e7a 0x1dd43b9840b0311 0x1abc37b80f907c2) (w 0x342a07cc4730abe 0x88c3ce41898446 0x155c2a8878a87c3 0x22240e589248e7b)) (q (w 0x15dc442477390ce 0x1e762bb887e8eef 0x1cfa3dac5f70b6d 0x23fa1c2c3850716) (w 0x114a3dcc8e71cde 0x11cc505444b8896 0x1e22229c4e309ca 0x22aa190c53d0642)))))) (q (q (q (q (q (w 0x31f47354d0b93de 0x213273ec3d715ae 0x100473e4e7f8392 0x27bc4904e7d898a) (w 0x330443a4e819256 0xcec1228bdc9983 0x398a122c5f71476 0x28f25eec3d3080e)) (q (w 0x192c5ea8aa50652 0x17dc3da85af04be 0x28f61118699174e 0x115c280812b0135) (w 0x35426283d317ba 0x21ba731c5830b02 0x312c4524e83838a 0x7444254c4b912a))) (q (q (w 0x19e41cc8c169d0b 0x3a2615786e89d0f 0x221a37ac1290de9 0x1b2c33a86c30aee) (w 0x73443c4e8b8d32 0x3212747c8571d1b 0x2da2748c6750b2e 0x4c42804b698cf2)) (q (w 0x115c38784970b06 0x314262809b0006 0x1f2a001c0d501d2 0x2efc09b81318282) (w 0x245415a8a6d15fe 0x88c47e886d1306 0x15cc63f83588e1f 0xd661118e610ac6)))) (q (q (q (w 0x3a4e1118c8f121d 0x239a74ac4a10c51 0x16ba74bc8e51d0e 0x34c7354e998ca2) (w 0x19d430e8aa49cd7 0x307a74ecaab1d37 0x3a744914c1f8252 0x3a7611189f713c6)) (q (w 0x267274fc5970b5d 0x88c123499d8446 0x2b8e1118ae2848f 0x2bd255dc2231575) (w 0x88c5544af58446 0x2b461118ad09553 0x296a4ffc22313fd 0x88c5e54a5b8446))) (q (q (w 0x2aae1118aaa9797 0x1e9a5efc22317bd 0x88c5df47a78446 0x28be1118a2e977f) (w 0x225fdc22317f5 0x88c00640098446 0x3e111800e801b 0x652647c223191d)) (q (w 0x88c64b41958446 0x32ae1118caa992f 0x32e2649c2231925 0x88c6584cb98446) (w 0x338e1118ce29963 0x330a65fc223197d 0x88c6884cc38446 0x320e1118c829a23))))) (q (q (q (q (w 0x37a26a8c2231aa1 0x88c51a4de98446 0x33761118cdc946b 0x25126f2c2231bc9) (w 0x88c70e49458446 0x2bc61118af09c3b 0x1bda111c223158d 0x306447a4ac78562)) (q (w 0x1f2a60cc89311ce 0x1a545634135826a 0x3a860ea8e7e958f 0xd5a751c0090fe9) (w 0x27fc432425584aa 0x306447e4357909a 0x3a5e74b88fc9833 0x1f9a752ce6b09c9))) (q (q (w 0x1b2a753c009001e 0x27f433c8ea987c2 0x21b442a8eab8d32 0x14c44f94ead90a6) (w 0x3ac62ac8c3c9d5f 0x1faa759c00f0f95 0x3ad6004800f001a 0x714452867517c5)) (q (w 0x214275bc9e306c2 0x264c22b477b8ef6 0x13845b380cf07ba 0x198c2628d0509c6) (w 0x243462789229d73 0x3af630b8aa89d77 0x174275fcea110ad 0x2b043ff850102ba)))) (q (q (q (w 0x126c4ee87e114fa 0x2d9c1ee8c3d092e 0x198c26284e309c2 0x168c2f786d682bb) (w 0x14041e18c3d07ba 0x1e4439b882909f2 0x198c26285850f82 0x126c4ee44f98b26)) (q (w 0x29f43ea84f9092e 0x5743cd87a1134e 0x309c634415d8cc6 0xad41d48dae89f3) (w 0x13e444b88ff1636 0x5760ae84f99d76 0x1cde0e481d110dd 0x19e465c8a4b1aa1))) (q (q (w 0x225c47f8879056a 0x1e4606480db0e6e 0x2e743e0c1c91129 0x1b3430585c1040e) (w 0x81c66b4b67984e 0x19e41d482ff0d9a 0xaa45b3889711fe 0x138c3cd8a7d0dee)) (q (w 0x164c33184c50f22 0x3afc0ae854109f2 0x704446415d8ef6 0xb9c13a44f99156) (w 0x1ae42f887510e86 0x1b9c158875f04aa 0x164c20687870db6 0x267c09182e10002))))))) (q (q (q (q (q (q (w 0x21a40b24255935e 0x198c27c8255081e 0x48c17080010586 0x29f440587190eb6) (w 0x1ffc4d388ad1a0a 0xf7427180cf01b6 0x17444008a1509c2 0x21e212ac4c50626)) (q (w 0x95213ac8970382 0xf7424b8c3d0a82 0x28544d384e1115a 0xc4c2e888010ffe) (w 0x57417080011d7e 0xd94576415d898a 0xad412acd5103de 0x34c20686e085cf))) (q (q (w 0x138c3c5850101ca 0x1ffc50a8939134e 0x103e33184c51002 0x182c206820b16e5) (w 0x12f43c586310dc2 0x1384069885d07ba 0x31426284e315ae 0x2de0ba80b68a83)) (q (w 0xf743c586e101a6 0x1f5428085a3081a 0x1e943cd87a1134e 0x1aac35388c50a82) (w 0x4b42c984c50c7e 0x1502353c663018a 0x150626284e301ca 0x2eec25e860b0c61)))) (q (q (q (w 0x1bdc62482e310ba 0x15043cd89a714fa 0x164c20785d10d4e 0x4b40628663098a) (w 0x2d3434f8dde85c7 0x19d430788b10d8e 0x212c41582e310ca 0x166c15181d103ae)) (q (w 0x1dec173885510da 0x12142cc42e390ae 0x12f43198443152e 0x75c41a440f8546) (w 0xffc207890500ce 0x1e6c02c89a70a02 0x390406d84e3162a 0x198c2628c4f03a2))) (q (q (w 0xb8c2cd840f823a 0x3ae467e45418ef6 0x1ffc50a89a715ae 0x36ec18985d11002) (w 0x2bdc16f46a7898a 0x2e023afc0c901b6 0x12f4318822f0c16 0x198c2c989c91236)) (q (w 0x1314271879b14fa 0x2d9e10c8dbe8f23 0x14041ff87911d76 0x1d7c271879b134e) (w 0x354411d81ef053a 0x23fc15a8663098a 0xb8c08e86a70a82 0x5742c085830ef6))))) (q (q (q (q (w 0xb8e3508a3482bb 0x38456c81bf1125 0x379c0e488928a83 0x15042718a151002) (w 0x57433184c51d42 0x38453c8de68a83 0x2f323afc8e710ae 0x2eec42587dd142a)) (q (w 0x2e74432820703a2 0x1b3432a860b1952 0x1e4642a839916d2 0x285449c8d8f09c5) (w 0xc3470688c31002 0x21b442987910556 0x198c3af877b018a 0x74456c4791898a))) (q (q (w 0x23d41038bba94f3 0x1954307860b173a 0x23941cc8b690d9a 0x285453e88011bce) (w 0x1a9c53c84e30f36 0x15042c185810f22 0x198c262815d0ebe 0x5740ad8ea082bb)) (q (w 0xaac18688c28a83 0x125c24984308f23 0x183c5a789229187 0x15045024b738c16) (w 0x1e4404d454182ba 0x32a675e83bc9703 0x5724f3c9e71891 0xf446c24cd783aa)))) (q (q (q (w 0x2b5c270891b1452 0x5c41ff8b3a99fb 0x2cee298807d1792 0x1b34363864f1681) (w 0x29f459d891b16e6 0x216467e879b134e 0x36164668663098a 0x12f467581db0b1d)) (q (w 0x23fc10b87b89b77 0x248c10d8dbe8f73 0x4b44e789c907fe 0x269c6dd891b0f72) (w 0x5b427187c90f36 0x3b407d816902de 0x13140e68d850192 0x361616188cd0b36))) (q (q (w 0x1ee647f81410f71 0x2cea720c0e71d19 0x246c514807d1b76 0x353416286469d73) (w 0x1a442e389230b26 0x3ae45b986c70ca2 0x17443c988ff0cf2 0x1e8c4d38a7d1002)) (q (w 0x3904271879b142a 0x335c4668d8511ce 0x13142cd815d0a82 0x7dc695415d8cc6) (w 0xd943278c92858b 0x15060fb8dab05b6 0x150444245c790c6 0x3240e885c701b6)))))) (q (q (q (q (q (w 0x2252323c15d0ef6 0x103a5b9c1c905ce 0x171c1898b730a82 0x171e30b8bb48a83) (w 0x1346f080811552 0x75c1178237004a 0x335e43181f70546 0x7dc11b80591629)) (q (w 0xa8c5b9811d081e 0x15042628cd70626 0x138c50a88010ba2 0x1dec0ae84c50c8e) (w 0x15060738e84881f 0x3a8a323c40f10a6 0x191a5b9c00f001a 0x16c2323c40f14f2))) (q (q (w 0x194412f8cd78bf6 0xe645b483bd1926 0x2154695c2a30cf2 0x198c43188530f26) (w 0x7cc66b4d858ef6 0x23cc69588e499af 0x17446c28de70626 0x191c2718a151002)) (q (w 0x198c262877b081e 0x16da207c1d502ba 0x34ae0f986478bf6 0x3616405875b1389) (w 0x2f5c16e833b0d71 0x16dc32586590bda 0x13841e881f70b66 0x20043ad8a15135e)))) (q (q (q (w 0x48c18985d11016 0x24ac064867311fe 0x198c3af88cd10ae 0x5742078921098a) (w 0x27246b1891a935f 0x2874491829d0bf6 0x23fc15a8c091aa2 0x285440085d10626)) (q (w 0x215c3af89af09c6 0x24844668663098a 0x36224d7c40f02ba 0x1b1a5ebc679027a) (w 0x2bd432786550c2e 0x7dc6d5893705b6 0x37861f08bd49b13 0x39c7474ea38cf2))) (q (q (w 0x24844668d8911ce 0x5744d780c902b6 0x188c2d84eb9881e 0xca436586cd0c96) (w 0xa741238ad319b6 0x1b411982370426 0x7dc6c480fb0f92 0x244448d4ebb925a)) (q (w 0x8dc6b1863300b2 0x34ac14e85fb07a2 0x1e4c47f8ea303e6 0x28544008ebb11ce) (w 0x24844d78eb909c6 0x13140ae840f119a 0x1e4c42a415d8cc6 0x29e2488cde7081f))))) (q (q (q (q (w 0x36c34c8b691cda 0x1cde06d8736935f 0x1cdc2c185810d4d 0x1a9e3528def135e) (w 0x150635380e10a81 0x11041e881db1715 0xffc02c8067120a 0x225408e8501162a)) (q (w 0x75c0e4858b106a 0x3a5c71883690b12 0x1a943318def0626 0x269c34c8b690b36) (w 0x17443d087d50f36 0x13142718a151002 0x138c50a88011222 0x131434c8b690a82))) (q (q (w 0x37ba2a0c15d0cc6 0x1a9e3528e8501ce 0x29e41b48dab1c5d 0x1a9e06486a701b6) (w 0x103e331840f1bdd 0x7dc4ce8e47182d 0x3a5c48583691b8a 0x17442078de70626)) (q (w 0x1a9c2718a151002 0x198c262869916d2 0x15043bd815d0d4a 0xda46618a46881f) (w 0x2400787988a83 0x103e0ea840e8d4f 0x1e9c57681ef1aa1 0x174418988ff056a)))) (q (q (q (w 0x36c2718a151002 0x215c3af8a9110f2 0x1a644668663098a 0x2f7a39bc15d081e) (w 0xeac6c0475f99c2 0xb644d7caab1223 0x1a64620875f0c9e 0x33863d38c469987)) (q (w 0x391e32782b717c5 0x267c1058a111bb5 0xe043d482f5142a 0x187c1ff86cd0a02) (w 0x162c61c83fd0882 0x1f44f985630ae6 0x164c3ae891b1452 0x24845f186751246))) (q (q (w 0x7dc0fa83611556 0x391c16d82d903c6 0x225c2c18581025a 0x198c26284db038a) (w 0x233467088ff122e 0x7bc0bf8bde85eb 0xb6416f864f1c8e 0x34c17a4eb999c2)) (q (w 0x1a64548887901ca 0x390447340d38192 0x2b2c2d540d381a6 0xffc49081db0882) (w 0xb5c28081e303ee 0x162c44b8e47025a 0x198c26281c502de 0x28ac2f686990d86)))))))) (q (q (q (q (q (q (q (w 0x1f243dc82e100da 0xb0c75c80fb01da 0x160c04242f5919a 0x68c41b8897010e) (w 0x9b448b81d3038a 0x21e417a833b1556 0x1e9439186991522 0x1e843ea879b134e)) (q (w 0x103c39b80d309c6 0x30e2042c4c502ba 0x22ec2b1857318fe 0x19e434c86cb07c2) (w 0x2004331879311fe 0x131406984e3142a 0x1d0441486d685eb 0x74c0d18837010e))) (q (q (w 0xdd443c8723122e 0x1b2c1f082f50676 0x1e4c68188ff0cf2 0x2854400808511ce) (w 0x131406984e30f4a 0x1cdc34c86a50cc6 0x2152042c40f02ba 0x57647280d381c2)) (q (w 0xce417f81b71c1d 0x19e411182470576 0x2134070889285eb 0x11062628b80881f) (w 0x1402106cc530419 0x2a522d5c6e9007a 0x34b239bcd5103de 0xc6c067811d0b56)))) (q (q (q (w 0x14022d5c663098a 0x4b458f8c1f11f2 0x1e4e61e84570712 0x1ee6004800d1d65) (w 0x1e4c2c081c11155 0x36c456888d092e 0xc4433184c510da 0xb1459d86ce9053)) (q (w 0x23e61e88663098a 0x1944696875f1155 0x2cbc2d980590c96 0x260c4af81f71a56) (w 0x22b41ee83d307fe 0x7c47c886d1052 0x138c27080c907a2 0x1d6c38c8a15134e))) (q (q (w 0x174440588010ffe 0x1b4c47189150622 0x20a60008085098a 0x91a107c5bd041d) (w 0x223247cc3ab0746 0x384073886d039a 0x138c36988fd152b 0x20a45f28801142a)) (q (w 0x20a60428663098a 0x16ae61e85ab08ad 0x26625c0c6d30109 0x51c10887cb15ea) (w 0xea450982ff029a 0x16aa707c2b50cf2 0x383c45585830b02 0x341406d83dd111a))))) (q (q (q (q (w 0x28544d384e309c2 0x202c40087ff0e32 0x214262831b0ba2 0x20a45c0894d11c6) (w 0xb7c1328d509c83 0x4dc3e581f5006a 0xad433c8d1f02e2 0x1f46dd807d0a62)) (q (w 0x238c1e886cf0a62 0x10145b3898a9a3f 0x13ac4c54eb387fe 0x4447398839040e) (w 0xad417086630a02 0x3b0629889269d7b 0x3af41ff8eb312be 0x13843cd89a714fa))) (q (q (w 0x166c720886d1a3e 0x2e044718085098a 0x30dc3e54e419052 0xc6c436892d1c4a) (w 0x138c50a88010ba2 0x260c0fb86730192 0x21426282b51c82 0x20a65c088e31052)) (q (w 0x200450a8a9509c5 0x2e044148be511fa 0x20a60428663098a 0x186c6f485731bbd) (w 0x19d45528c170c3a 0x27741ab4a958d32 0xd5e24b849b0b06 0x1e4c2c08cc31099)))) (q (q (q (w 0x7c1ee8c4106ae 0x29f427184e10192 0x1ffc3ad8a15134e 0xc442e8880b1002) (w 0x21433184c510aa 0x1b2a1abc0011052 0x33b433a804705e6 0x1640b242f3910e)) (q (w 0x2a4443f84bd0886 0x39b4456812307fe 0x269c40587190d32 0x138c06d8ad70ffe) (w 0x200450a84e107a2 0x2e06262831b0ba2 0x39061b98b951521 0x20a40428b8106ad))) (q (q (w 0x13841e887b486af 0x7dc2e88801142a 0x131442a88630622 0xd5c3bd8829010a) (w 0x399451e87769703 0xf4427180db1052 0x17444008a1509c2 0x2e0426280850636)) (q (w 0xd5e4148c8f06ae 0x1e4a3bbc4070a01 0x22445c0c5830b02 0x1ffc3ad89a7038a) (w 0x265c46585d11016 0x3140428663098a 0x2ba275ec35702b6 0x3b161e88ec39936)))))) (q (q (q (q (q (w 0x2400781c51135 0x3adc2b18573001a 0x125c24d858313ba 0x29f41d78663091e) (w 0x3b1418885d10ffe 0x2cec44e4eb78b36 0x3adc3c985811986 0x202c3ff875b134e)) (q (w 0x32476283110ba2 0x20a40428663098a 0xf7c75e815b018a 0xd5c2cd83d707ba) (w 0x17441888ec29d6f 0x3adc2718a151002 0xf441ee83df1d7a 0x166c1ab8085098a))) (q (q (w 0x3af62c985a69d6f 0xb6c33a81e3121a 0x330c1b08e4717c6 0x14c46dd4ec39716) (w 0x30f40ba86e09b77 0x231404385430f16 0x241446181d3106a 0x1f9c01b806d1b76)) (q (w 0x3b407d81a10346 0xed47368ec30192 0x20042e889970622 0x285439187810faa) (w 0x3adc27087a50f42 0x2141d784c50b36 0xd5c0ad80c51052 0x193c0bf8e46806f)))) (q (q (q (w 0x7dc6d582db1556 0xed6109823282ff 0x1f9c0368ba71556 0x7dc496817f01f6) (w 0xebc465890b0d32 0x20d651e88d88a87 0x228c4bd812d1891 0x2cec661867512aa)) (q (w 0xf4441a817f17f2 0x269c27184e10192 0x174440087ff142a 0x131401b85430622) (w 0x20a404283af0cc6 0xde4148c8f06ae 0x2b6442580e710a5 0x23cc070886286af))) (q (q (w 0x103c1ee8b808a87 0x15dc4f781c10a86 0x20a4331815d06ae 0x269c405875b0002) (w 0x138c270801f0ffe 0x2a3c2e88801142a 0x103e2628085006e 0x239407381cd10ed)) (q (w 0x17444008a1509c6 0x13140428037151e 0x7342074835881e 0x23160e288929187) (w 0x131447983dd1702 0x39c4278e82947b 0x198c4618a3d0556 0x269c405875b0002))))) (q (q (q (q (w 0x138c270801f0ffe 0x2a3c2e88801142a 0x103c2628085006e 0x192c2d7440f906a) (w 0x166c352835913aa 0x28f630586cc9187 0x20a25fcc12f0eed 0x285427083d11186)) (q (w 0xdc54785d11002 0x230e20784c5010a 0x27ba741c1cd1d05 0xcec1144eb78aee) (w 0x230c1558ba70f6a 0x20a434c8835081e 0x13841e8880b0de6 0x2a3c2e88801142a))) (q (q (w 0x8a62628085006e 0x15dc207cabb0d89 0xc6c2ff8df706ae 0x395c42983e1023a) (w 0xe9c17086a50cc6 0xf8455d88ba906b 0x138c1ab85771187 0xc5c2e88801142a)) (q (w 0x131460b83a7106a 0x2ddc5a748358cf2 0x131457388ed09c2 0x23d46b1859b0cc6) (w 0xf8430785ff053a 0x19e435288c906b2 0x2cec43f4ec78c16 0x3a0c73181cd10e6)))) (q (q (q (w 0x56c0628663098a 0x138c27080e70192 0x20043ff8a15134e 0x305c76383170ba2) (w 0x20d433c84c5154a 0x21441480370452 0xc6c1888854806f 0x8a64d789e2810b)) (q (w 0x20a64558e0f1119 0x1c3241ac1c11129 0x1c3626288ad0626 0x1c34707c83510ed) (w 0x30f424b86d31d7e 0xdc2ab80010a76 0x1c644d385aa9cc7 0x261c40587ff01be))) (q (q (w 0xdc29d80850ba2 0x23fa2d5c5830002 0x21542d58ec783a2 0x37c43486e89d93) (w 0x198c4da81651852 0x1c644d38313025a 0x174440587ff0eb6 0x1b4c42b4c298626)) (q (w 0x3b2461481d11d97 0x155c000858308ae 0x212a764c0370a76 0x115c76488771852) (w 0x14ec2ab8e630b06 0x3922731c001006e 0xa344c183b703ee 0xaa432187511422))))))) (q (q (q (q (q (q (w 0x19c1c4884f19da 0x594495884910d2 0x198c26281d1039e 0x1d6c3b781230e1a) (w 0x267c50a880b0e32 0x17443ff89a71002 0x37c06784f90626 0x11cc50a84e50192)) (q (w 0x125c2e8870b1002 0x21b4446870d0626 0x14ec2628e63122a 0x13e63bd8001006e) (w 0x36c09183131bed 0x156c48a886d0ea3 0x13e601b866309f2 0x153c27c82291129))) (q (q (w 0x153c52a4ced806e 0xbca724c699006e 0x33c370899317f2 0x28544d384e501be) (w 0x11cc3e387bf0eb6 0x161440588010ffe 0xc4c24b85d10e16 0x13146e5870d0246)) (q (w 0x1a9401b853b0cc6 0x8a442642f38d32 0x156461e84970e1a 0x153c6768e4905e6) (w 0x13e400080370a76 0x23fc2ac85aa85e7 0x13e44fb88551cda 0x39922d5c0370a9e)))) (q (q (q (w 0x370442786431422 0x1d6c50a899f09ca 0x11cc2e8880b1002 0x13146e5870b0626) (w 0x27dc34c86a50a76 0x1efe2c180370a9e 0x218c5fcc3df09c9 0x269c5c089ef01ca)) (q (w 0x20043ff875b142a 0x215c04285d11016 0x1efc2ac84571852 0x27dc17985830b56) (w 0x153c33184c509f2 0xbce00080370a76 0x383c2ad82291229 0x13e601b854f112a))) (q (q (w 0x228a2d5ce8305e5 0x19d445289dd1a16 0xd843ff8be314fa 0x225c18889e30ba2) (w 0x198c0ea81c51156 0x33b66a788cc8f7f 0x30f424b849b0f7d 0x13e42d5855b0ab2)) (q (w 0x401b853b0a9e 0x1b4c47f44f985e6 0x1efe0e688728b57 0x734685c6d310f1) (w 0x152a6a7c55b03aa 0x353c01b454b83ee 0x3abc4824d4f85e6 0xb6c48581e30eba))))) (q (q (q (q (w 0x9e40614dc182fe 0x1204116800d0187 0x1f9c2c7862d0426 0x5b40b782d5034a) (w 0x299a6e5c0ed01f6 0x78c09585931cd6 0xb6c6e0890b1d8a 0x160c00084c502fe)) (q (w 0x24347238e6d1196 0x278c1b08be30cea 0x372c0d680370a9e 0xd845558be30c9a) (w 0x38c434c89e30d7e 0xdc2a788cb122a 0x353c27c81ad05e6 0x27bc1ef88d89b83))) (q (q (w 0x11c5c08e6b09ca 0x21cc58f85010ab2 0x29543ad8a15134e 0x1a6440588010ffe) (w 0x265c4718ced0ba2 0xdc2a78663098a 0x213a676c12d0b06 0x28544cf8a110c86)) (q (w 0x202c4008e650eb6 0x21e444683110ba2 0x372e2a784c50e16 0x28a648d8a2913e5) (w 0xb6c49081e30eba 0x8b20bfce9d02fe 0x84c2408c390186 0x6943e4858f0c5a)))) (q (q (q (w 0x3ec16a816d02de 0x2f8c326817f01da 0x391c35f83611556 0x754495869913c6) (w 0x21244f788428187 0x1c841a583b7051a 0x2f741ef87790412 0x11c15880e509ca)) (q (w 0x213c60f8b810a02 0x1d6c50a89a7163e 0x202c40087ff0ede 0x30c18883890ba2) (w 0x7340e98dcb0ab2 0x153c33184c503aa 0x160c0d680370a76 0x37040008ced025a))) (q (q (w 0x5b617984f91a9e 0x225a0bfc7bf0ef5 0x1b4c3e442f38da6 0x12061f08d008697) (w 0x19e415a836f15ee 0x7bc14e822c89f3 0xc0c17f804b07c2 0x311c07887c9042e)) (q (w 0x19e415a84f91332 0xdbc2408af48ef3 0x120633c82b5188e 0xdc2ad877902fd) (w 0x261a3bcc1d102da 0x1b4c3bc47bf8636 0x5b40bf82e71a16 0x292a0bfc0370ab6)))))) (q (q (q (q (q (w 0x1de61d383e115ea 0xf840f78dfb05bd 0xad454382ff02d6 0x85c54348438cf2) (w 0x292e75588e2930f 0x24ac3df80c90901 0x66472a882905ce 0x33b6755888c9053)) (q (w 0x22ac6fb81111425 0x198c49587bf0636 0x36c75582b505ce 0xb84756882919da) (w 0xbe436548299496 0x14c40b84d018cf2 0x7aa6a7c07d1a17 0x267c27285a701ca))) (q (q (w 0x1b3c5e187dd142a 0x2efc1248d4f12be 0x8644c585931a02 0x19cc2628843040e) (w 0x1c3c0ea81cd10b2 0x1f2a072c15b05c2 0x3b407d8169130e 0x15643a0873101ca)) (q (w 0x292c15a81cd19da 0x56c7558aaf018a 0xdc2a7817f1052 0x30f2072c16d05c2) (w 0x14ec2ab84571852 0x5b63868497006e 0x22643218a111cc1 0x7040e8889311ce)))) (q (q (q (w 0x26d406d83570e16 0x14ec2a78663098a 0x1c643ad870d092e 0x20044cf8a151016) (w 0x214c0b683130ba2 0x5fe072803711d2 0x21d2386c6d311cd 0xdc0bf855b039a)) (q (w 0x14c45e4482981ca 0x2d2c1ff8ec09087 0x1ffc4d38dad0a02 0x224c188812d0ba2) (w 0x198c26281c514e2 0x20a447e86991192 0x5920bfc0e502fe 0x202c374871900b6))) (q (q (w 0xc6c22b80df019e 0x160c08e87bf17ca 0x744449883311ce 0x23a433181c1039e) (w 0x155c352853b10a6 0x39401b855b10ea 0x20a40e5870c9053 0x39401b855b10ea)) (q (w 0x1b2c1d38de88397 0x23f4474c6991053 0x5fc47286790396 0x39601b854f01ca) (w 0x30f40bfc11d02c1 0x91a0e5c5570a76 0x8c4508c293053a 0x307c0bd86f49497))))) (q (q (q (q (w 0xb3c27280210dc2 0xc343c882ab0882 0x1d6c4048663098a 0x200450a880b0de6) (w 0x4746bc417b8e3a 0xb3419e86968e3b 0xf7c2c986e1055e 0x139219eca1509ca)) (q (w 0x161423987c70136 0x1eda04dc53b187a 0x26c22587bb02f6 0x285426287910a76) (w 0x704426409b9002 0x7040e8889682f7 0x161632a8b688897 0x112c43788791426))) (q (q (w 0x269c28081111c1e 0x125c33184c50ffe 0xdc29d8557187a 0x379c0bd884a8897) (w 0x1b4c07286630896 0xf0435a857a82f7 0xdc331817b018a 0x640b3417b81ca)) (q (w 0x200438c8a1509ca 0x379c18c8afb1016 0x39433184c501c2 0x1a5e72c886c8897) (w 0x200450a81dd0895 0x198c0bd86971bce 0x74442b417b81ca 0x2fe457d444b9096)))) (q (q (q (w 0x28544d38c7b0396 0x20043ff8d7d0e32 0x379c18c811d1016 0xdc33184c501c2) (w 0x112a0e5c58301ca 0x1ede0bd81cb0da6 0x21b460b83a71185 0x212c42a86790f6e)) (q (w 0xdc2a7817b0396 0x340c5b487c082f7 0x262a0e5c9db0d32 0x764307890d1572) (w 0x2841db83810d9a 0x94440c80890516 0x1c0c38d817d033e 0x190c01085bf0dc2))) (q (q (w 0xd1c71389a105a6 0x48408b81cb075e 0x30f424b849b0a02 0x269c53e81dd09ca) (w 0x1dbc3798723142a 0xc6440588010ffe 0x198c26286971bce 0x39407381990a76)) (q (w 0xdc0bd85590ab6 0x21b474388568243 0xc644bf417d90aa 0x10344ee419f8cc6) (w 0x36b44318865067a 0x1ffc4f786f314fa 0x182c2e8880b1002 0x19e434c8aa5062e))))))))) (q (q (q (q (q (q (q (q (w 0x2154436817d0f16 0x4842c1819f018a 0x5ec073855b0ab2 0x14ec2a78663098a) (w 0x3a32090c0e5006e 0xa64569417b83aa 0xcf60bd812084a3 0x19e436988e91119)) (q (w 0x1a5e2a781cd10ee 0x3a2238dc12b0eed 0xc27282cd07b2 0x115c33184c50e36) (w 0xcf2001c0c50b06 0xcf609080370d2e 0x20a234bc1d51451 0x23fc38dc6990cf2))) (q (q (w 0xcf42ad854f1256 0x1dde09081d5006e 0x22440018eaf11a5 0x202c379834702b6) (w 0x1ffc4d38801142a 0x312a3dbc3170ba2 0x30f424b849b0b7e 0x7140ad80c51156)) (q (w 0x1f46dd8b3a8f77 0xe2c1db828b107a 0x1dd42cd87610e42 0x1edc3dd85830006) (w 0xb4c32182ad0042 0x28544d38a7d1c4e 0x20043ff876f0de6 0xd1c53d85d11016)))) (q (q (q (w 0x7140e98777062e 0x14ec2a78663098a 0x39c090815b018a 0xcf42ac855b01ca) (w 0x2ae44484003806e 0x2332090c8e31196 0xcf647188cb1d0e 0x40b6817b0895)) (q (w 0x5b6369800305c2 0x1e2439a820f0ded 0x3a406a84410dbe 0xe3c1c6847309ca) (w 0x271438582f10a02 0x5b404d8583025a 0xc3401b853b0cc6 0x415584c50f22))) (q (q (w 0x2854405875b05c2 0x38343ff89a71002 0x7b204dc0e50006 0x1e2439686f70b3a) (w 0xd4437a86e90db6 0x13940108341033a 0x39c2ad8a19059a 0x20243798a150136)) (q (w 0x440588010ffe 0x383418687910556 0x1314072800305c2 0xe01b853b0cc6) (w 0x91a01bc1f715d9 0x353a04dc3a5073e 0xeda072c07d1b76 0x37bc42b416d8512))))) (q (q (q (q (w 0x83e5e28a1c833b 0xef4148829905e9 0xc4c5cd42f58732 0x4445e243418246) (w 0x232446588cd1736 0x3384473438b932e 0x1b1a1cfc92b11fe 0x110613083a58942)) (q (w 0x30e2111c3e10445 0x17fc4e3453b8ad6 0x188430b840e8deb 0x15c2e48260881f) (w 0x167419086f68eef 0x185c31743218dd2 0x11fc1b08aab1422 0x1a642fe86bf0d82))) (q (q (w 0x1ede1d183388f13 0xb3c16689cd0641 0x1de4182432189ca 0x223447e867901ee) (w 0x2bb23bcc8e3122a 0xaec64047bb83de 0x185c46d82471776 0xf840c48ba50c16)) (q (w 0x19e44f786f511b2 0x8dc12f86c48f8f 0x248240cc29d0bfe 0x74447348299c5e) (w 0x25fe5a888549187 0x268615a825510f1 0x6640e884f9188d 0x32476388c3139b)))) (q (q (q (w 0x36c12a88569453 0xd5c4bf82b51342 0xc45e877b1452 0x44415a820e84ab) (w 0x3b1c22588c3041f 0x4743e049a18332 0x28a642a87c191fe 0x4445e2820f10ad)) (q (w 0xe646c38d64841f 0x83c42988e7023a 0x9540888a290cf2 0x13e45bd8b9284ab) (w 0x20a40e88199073e 0x66406484df0ce6 0xb8c1de48299d8e 0xb8e1cc836705ea))) (q (q (w 0x1f245bc8071165d 0x26645b789cd01e2 0xf4417184f9006e 0x13dc15a882909ca) (w 0x3b1c33c8199098a 0x38c2171c8c30ef6 0x23fc43b88e50ab6 0x9441de44f98a9e)) (q (w 0x2e741088aa905ea 0x24aa128c2b50732 0x94443c855b1d56 0x2d4c74b42518a9e) (w 0x13e4128835710ea 0x1ea44d38a1505c6 0x1dec33184f71336 0x214c08e8e5684a3)))))) (q (q (q (q (q (w 0x28a4660820f0ab6 0x95412881111342 0x78c2d2420f8006 0x2aa42c982df04a3) (w 0x17b4307861710ca 0x217425e86330c62 0xf44162886315ae 0x2d6415184e10192)) (q (w 0x28544cf884b0ab6 0x3afc69387a903a2 0xd04429819d10ae 0xc262877b041e) (w 0x83e0ea88fe833b 0x75412accfd1241 0x1ea40648a150ce6 0x198c262899b117a))) (q (q (w 0xf82171c38b041e 0xad433c830515fe 0x3b407d87c889f3 0x2a1c5e2821709f2) (w 0x83c15a82e30222 0x2bbc72d42e38716 0x73443c855b073e 0xb8c2a7820f03aa)) (q (w 0xb1412a420f94e2 0x28540ea84e107a2 0x266c45e87a90192 0x281a12ac663098a) (w 0x2c8212ac255025a 0x30a171c6750c3a 0xb840e2817b0ab6 0x30e00182550a9e)))) (q (q (q (w 0x281212acaab0d85 0x34540ea80c3025a 0x29c4001819d041e 0x338443640c3833a) (w 0x22f418d80850192 0x330c44a419d9736 0x83e42a8915023a 0xe2e455811d10d9)) (q (w 0x83c15a8a1319c2 0x3104111420f8222 0x174418d808510da 0x3242718a151002) (w 0x1b4c0ce8111041e 0xc061877b098a 0x21dc08e8834833b 0x2a9c486420f90aa))) (q (q (w 0x59c55580191d36 0x154c06d86c309ca 0x245434c8e6d0ab2 0xf0c2a78855010a) (w 0x131433184fb008a 0x284c4fe838a873f 0xe2e1cf82b50446 0xc6c0428eab10d9)) (q (w 0x28544d3838a873f 0x20043ff81110e32 0xe7c2e88b9b1016 0xc0ce854f0da6) (w 0x395a0cec77b0186 0xc6c5cd811d0da6 0x30c001819d10a6 0xe2e3498544833b))))) (q (q (q (q (w 0x21b41148c2f1985 0x285442984c50da6 0x4b442685d11002 0xd0406183111736) (w 0x261a0cec003033a 0xb14762439f856a 0x338468f454587a2 0x2ba22a2c5450ce6)) (q (w 0x1b3a349c3d1058a 0x20a6349867319c2 0x32450a854509c1 0x22f44cb83110f52) (w 0x198c2628b9b1336 0x20d665788ca8a8b 0x1a642028dad1219 0x257a44ac915120a))) (q (q (w 0x13ec44a8ce11d66 0x20a4270879b134e 0x4446a78663098a 0xffc76088949187) (w 0x85c62087ca912b 0x19e415a8bbf0606 0x1e6c4d384fb112a 0x32407680fb09c6)) (q (w 0x198c26288351186 0x224241ac5450222 0x2b5c45148c3838a 0xb1436749a1913a) (w 0xb144d049cd87a2 0x353c4e68cc3098a 0x138406483d11186 0x17444008a1509c6)))) (q (q (q (w 0x44441a8311025a 0x67436984c50a8a 0x326a162c0030186 0x166c2708ae707a2) (w 0x266c3d48359142a 0x23f44648663098a 0x131456b83588a8b 0x2ff21acc8ed11fa)) (q (w 0x2d2c41ac8390432 0xd643cd89a709f6 0x232433c8663098a 0x269c72884fa86b3) (w 0x14c406484e30f36 0x4441ac807d1a9e 0x131447286790a8a 0x23121acc8c90cc6))) (q (q (w 0xc445cd8545825a 0x67436982c506b2 0xc12162c0030186 0x1a6408887ab1bd2) (w 0x232c4718b9b0cf2 0x2f9c3e54305932e 0x245415a81370282 0x2ed43498ec286b3)) (q (w 0x284430b8d131216 0x278c67083611556 0x267c18283590d32 0x1a4e331899b0f52) (w 0x1a4a098c1311229 0x66c4af469382d2 0x56c55787790e1e 0x344c761890a8ef3))))))) (q (q (q (q (q (q (w 0x20a43bc869919c2 0x1ea44cf83051a9e 0x153c34986631336 0x231610b87ca8ef3) (w 0x171a4d0c9151ce6 0xd845558e771422 0x26844fe89e30446 0x32407680fb09ca)) (q (w 0x1ea450a86930ef2 0x13145cd899b0766 0x153c18283af0cc6 0x1f8456084fa8d27) (w 0x262c5e184050ef3 0x39c44af82070432 0x56c33189150e1e 0x242c4cf8ec28e1f))) (q (q (w 0x225427d8d130f52 0x1a6433184c51052 0x353c387830519c2 0x153c18283af098a) (w 0x1b4c16286930222 0x1c3e0ce80030186 0x20a648a88c51ce1 0x2aac3f3806d0769)) (q (w 0x20a44f187a705aa 0x44438780ed01f6 0xb142a783050d26 0xc061819d0da6) (w 0x238c114889085ab 0x1a4e0e28bd8860b 0x228c1eb8e7d09c9 0x344c661886f113a)))) (q (q (q (w 0x353c34c8a91098a 0x1c3e2a7815b018a 0x21bc44e855317b9 0x56c0628c9b038a) (w 0x13941e886991522 0xc14349870f0192 0x28544cf89a709f6 0x4440968129025e)) (q (w 0x17445cd88010ffe 0x131416a82e10622 0x30c0ce86d30cc6 0xb56162854f0006) (w 0x37e4057803f01d5 0x210c476819b171a 0x1cc5fd88f50882 0x13dc60181410026))) (q (q (w 0x285433c815b018a 0x1ec439581b50f52 0x206201fc6631336 0x1bd411140af80fa) (w 0x395c7308d13007e 0x2e6c1888a8f0766 0xfe47e86991192 0x13142008bdd1d49)) (q (w 0x1de45e1419b8aa6 0x23d433188ed1696 0x2f841818207015e 0x17fc14e8e611c2a) (w 0x131447286790446 0xfc08888fd1192 0x1b4c162854f05aa 0x151400180c3033a))))) (q (q (q (q (w 0xb142a782d5007e 0xc061819d0da6 0x2be0108452807f 0xef205bc2af016d) (w 0xc8405740c386d6 0x2be27284e3059e 0x6761a281e50595 0x112c50a8bcd02f9)) (q (w 0x2e6c4cd83190f52 0x112a0bec663098a 0x294a0dac0e101ce 0x215c42a83990b0a) (w 0x3b1c43b41e58632 0x1abc2ce86f6858b 0x294a16ac947059e 0x4740888a1d184e))) (q (q (w 0xb5401080f8860b 0xf0c3318947059e 0xaa418282c481f3 0x2f342a8844b01f2) (w 0x138c3ff880b0de6 0x17444008a1509ca 0xc0be811103ca 0x3e601f81b5098a)) (q (w 0x72e225811d0395 0xc140cd82a9015d 0x1141e18663022e 0xbd2162c4c509c6) (w 0x215c436869906d6 0x13dc5148223058a 0x72c08881e5036a 0x1ffc3798a1501f2)))) (q (q (q (w 0x7942e8880b1002 0x1dec001817d0222 0xa6406140f9807e 0xe645e6822310da) (w 0x379c42b844b10aa 0x1ea44d38a150ffe 0x5f408880f909f6 0xfc0018663098a)) (q (w 0x4b475040c38ef6 0xd0418688571736 0x30e01f80030186 0x305a07cc5770de9) (w 0x19e407c817d87c2 0x3840ae835710da 0xfc06186d30586 0x8642e0886481f3))) (q (q (w 0x624183860b040e 0x190c154867907c2 0xcec4f1415d8dea 0x138c2a781b5859a) (w 0x2154436815d10da 0x202c37981110ef6 0x198c3ff86d314fa 0x138c2a780031736)) (q (w 0x200450a84c501f2 0xfc06183170ba2 0x66c57c890482bb 0x7744058719041e) (w 0x269c27d804507fe 0xf4427186630ffe 0x200450a84c509ca 0xc5c5cd81170ba2)))))) (q (q (q (q (q (w 0x2bc1548a128397 0x375c4c541e583ba 0x79421584050d9e 0x13941ff86631156) (w 0x170445241e5898a 0xc1c30582070432 0xaa433c83e10312 0xc5c05785ff0c86)) (q (w 0x39ea057c1dd14fa 0x10141eb88a51bae 0x79455c89c7015e 0x202c37981110ef6) (w 0x13ec369804507fe 0x139433187ff134e 0x285426284e30a9e 0x45c08e85d11002))) (q (q (w 0x5740e583171736 0xc01f80c301f2 0x389c0e0884a815f 0x174440586f30556) (w 0xc5c5cd812d109a 0x2bc1a0803f0186 0x2b4c5db40af8006 0x3e615e88388187)) (q (w 0x2bc01f80e702f5 0x1004760891a822f 0x2d40bc86e10f16 0x20dc44b80870106) (w 0x74c0e281a30342 0xffc0ad80c503aa 0x13ec2e88997008a 0x22f439189a71002)))) (q (q (q (w 0xd543d2879b142a 0x13140bd8bcd0ab6 0x2bc01f80030cc6 0x181404840b5822e) (w 0x7e435f80350c06 0xf4434b842b16de 0x1ea42a78a1509ca 0x1ff40b4899b117a)) (q (w 0x198c262811102d6 0xd634c81d303aa 0x43c7608bfb0881 0x13dc26d807d1a9e) (w 0x1a640ea88ff0cf2 0x2dbc2a78d1a8123 0x186c61c415d89c6 0x37a42e985630ae6))) (q (q (w 0x2c6c41c82fd0cb2 0x13ec1ff84051246 0x246c0ae879b134e 0xd4111823b0122) (w 0x23fc49586790d32 0x345433184c503aa 0x26c201ac17b0332 0x1394010824f0642)) (q (w 0x285450c82cd09c6 0x20043ff81290de6 0x38343c88b9b1016 0x2d401a830d0556) (w 0xc33184c5022e 0x56c062803f0586 0x15dc3e34035815e 0x198c46588e310e6))))) (q (q (q (q (w 0x10145b388868123 0x73443b8d4f10fe 0x29f4088809107fe 0x1b4c18b85d10ffe) (w 0x3a0a048c0e70192 0x13ec0738091025a 0x198c2e887ff134e 0xc18b8b9b098a)) (q (w 0x24601f80af006a 0x12643a1828b014d 0x1e2c3b0806b0922 0x1b9c37084530dfe) (w 0xab416980210dbe 0x389c1a385530336 0x4844398831024e 0x11cc0228317018a))) (q (q (w 0x1ae26284e509c6 0x22341228c9b15b9 0x138c2a7880b0de6 0x285426284e507a2) (w 0x73418b85d11002 0xa2c64d883c814f 0x1d843a18385076e 0x8437386e108a6)) (q (w 0xab41698d0917ba 0x389c1a38553055e 0x7340e9806b014e 0x1bcc3b7815b018a) (w 0x1b4c022880b0e0e 0x131427283d109c6 0xc5c2e88801142a 0x29e00686a680d7)))) (q (q (q (w 0x13ea05ac00d1d4d 0x198c3ff89a700d6 0x24405780031736 0xd418b85d1098a) (w 0xd144d8406b807e 0xb3419081178042 0x1ac15581291432 0x1b4c04884e309ca)) (q (w 0x28544d384fb008a 0x202c40087ff0de6 0xd418b85d11736 0xfc057815b018a) (w 0xe0018663098a 0x322c01ac393048d 0x196448c403f877a 0xad441c40459072))) (q (q (w 0x2461ec843480d7 0x36ba057c5ed0b49 0xc4c4da41218432 0xa8c6d88bb482bb) (w 0xda45ca8a4e8337 0x2aac04d8a6a8397 0xe5c01a409b86e2 0x7761ec8e28806b)) (q (w 0x79668985f71d31 0x83e7098205045d 0x81c10c85c11309 0x2642122c5e10bbe) (w 0xb9c49286d31d26 0xc47b88dd121e 0x25f406481908517 0x282a0c8cc7d09ca)))))))) (q (q (q (q (q (w 0x32400f82db04a2 0x22243a88866803f 0x1b4c49281d103aa 0x94614580030cc6) (w 0x2cbc43380591709 0x10341e88c9b003e 0x16fc0c8895907fe 0x261415482b31672)) (q (w 0x28544cf878714fa 0x20043ff8dad0e32 0x131418885d11016 0x113c2f185dd0cc6) (w 0x23744a085e10bbe 0x9444c886990516 0x249200fc00311ee 0x9444c8801f0a82))) (q (q (w 0x7e00188f711ba 0xaac7068e750ffd 0x219c0e688888323 0x2562128c0e101ce) (w 0x2ce443383d11936 0x29f44c287bf09ca 0x1ffc6d688a7142a 0x264434c8ab91002)) (q (w 0x177c18b86d30ba2 0x64448788dd0bc2 0xc2628663003e 0x2f346f387728517) (w 0x1f7453e8a150ffe 0x3a1c4c88b9d048a 0x19540c8890f124a 0x944145892516d2)))) (q (q (q (w 0x7c0c8890f11ba 0xe00184c50cc6 0x2f342ad83550f5d 0x31245048bc2803f) (w 0x222c06d886a8323 0x9465bc85ce848b 0xf82145c3d10885 0x19e417f822d04b6)) (q (w 0xb164758bbe8533 0x1c2a16acdfd1551 0x2bd43dd430588e6 0xf740438a248643) (w 0x7d416243418ab2 0x261c4a542c583de 0xd1607d80ed11d6 0x8d216ac2b505a9))) (q (q (w 0xad41a243859c66 0x24f405c82fc868b 0x3824117823304f2 0xe5e10881f70ce6) (w 0x2aaa1d9c2610885 0x26044ae8037072e 0x7cc5844397932a 0x100630985cc87b3)) (q (w 0x2b8a225c56510f9 0x166c227c6170526 0x91c569818088a7 0x139406f8b808303) (w 0x285449c8753134e 0x26f469687130e22 0x48c1eb84c500ce 0x2c2c4da4499861e))))) (q (q (q (w 0x161626284e50a8b 0x2b4a2dfc3d1165d 0x8ec22745c1959e 0x17766a288ac8ba3) (w 0x178614982130469 0x2d622f1c1c510d5 0xc3c2a246739622 0x1314122886b16b2)) (q (w 0x32a436645459116 0x25a40c846938546 0x13146b989890eba 0x343c31841918526) (w 0x1d744c486131c3a 0xae407682db03c6 0x644039806d1296 0x13dc55583610526))) (q (q (w 0x1864317469792ba 0x1a9e55586bd0526 0x1abe43582451625 0x1f45da8c4d0469) (w 0x1a5e55586970526 0x1bfe26289e715ad 0x9fc383c27d0d99 0x1c3e57a8293045e)) (q (w 0x8bc395c04d1295 0x266450880f1046e 0x7dc3878cdb05be 0x1c5c5608c7a8e1f) (w 0x1d463aa8759142a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(15,37783433354946641343717405),(17,126033025614159698469126149),(21,37887460549781589250162963966414004372),(26,106115691372716),(27,1031427681043259561),(31,869298094457880748),(34,1040440377856041110),(36,128450951049373550557331463),(52,21763099804354644795244548),(53,1040432131384615062),(66,819738703185846329),(72,99135754514013029111234565),(77,76471531784143406464491670),(83,119860593524904),(87,13135149190774271000612),(88,9076870067982288863382),(90,981897982156128310),(91,1072080858955935917306779172883),(97,1107989973616132207),(98,548888),(105,6715299436706505596949),(114,1026931227301716118),(117,163423802254450952530827460612),(124,1040432130579153043),(129,8449599696438547423365),(130,139102516584605),(135,954862087519248519),(139,2028411816040262799992341643018246),(144,1040435979809603753),(152,76167972019532010070442038),(153,28317910084321058956377862563986749229162681122820),(154,76168193389470842753155196),(167,11474424317879643684914),(172,963870386419851397),(174,10330721664664707735572),(182,11806713380046446755896),(189,10268180508),(190,139104731193516),(191,10330568525233336295444),(192,6936791018916401111197),(193,990912328638914717),(194,1126020867819806867),(196,139104194322604),(200,41209617709477872286341129032627200022),(202,139102650802335),(203,139102919237789),(205,569517707961677439213285941417),(206,93091014645394101443641389),(207,36573843357952170841546772),(210,102265185853589),(218,93096623153650451389759508),(225,1391662868097286164),(229,1139531664957284500),(237,125359158239381),(238,2150158272886700121074969509773318),(239,139102651064468),(240,139101979811997),(242,139103590645956),(245,1315079681447600132),(246,1315106069726666756),(254,1062975419295572101),(262,7261830582517546880698291272990743),(263,8412526042313049579686),(273,100616858050710),(276,139102986346655),(284,307041168638452088749129302044),(287,15237474523479968129046),(289,487303957653347351237809703419572113162244),(290,9150287705672744869909),(291,12483674284),(296,74357461319975881103687815),(298,1139548159443640494),(304,1035945575865442438),(314,105557411479580),(317,139103590383803),(325,936859236700323909),(332,57128497286855859746668680),(339,126033652947598134902956057),(352,100067639189659),(354,74960153139682438888497272),(356,69292905601647017956311193218529533989),(362,9076667382909313130665),(369,139103724617903),(371,106115154485417),(373,11437260579666835849238),(377,864777998263328798),(378,75565759801675965565051032),(382,104465886920854),(386,307041169708493860410137002012),(400,6752323578179372785821),(401,139104060186781),(403,130870721258093759498174490),(410,8486322021958314688646),(411,16510312603),(414,92367298756662),(416,250089580634926464646554746897),(418,74960153139682438083158136),(421,7084207323526202368121),(427,810733705034899477),(428,623976489928857851199191220278),(429,1031430430090764457),(444,1135012671898681500),(446,1135011022027219100),(447,2039961),(450,64685132308770367875653798),(453,126035128804232467466305562),(456,32038895686789422668677150),(459,614073574520278516832366526536),(463,824258248953741447),(466,137455463948487),(473,569517103277397695814928760966),(474,788222854529351815),(479,80273342496835),(483,1031441426146336915),(484,108311694327940),(485,109411205955716),(486,116008275722372),(487,124804368744580),(492,1139536614974136489),(496,12819292332),(507,954875284611965060),(508,1026932878649892996),(509,1607851595344445496),(510,1026937276964839556),(512,1108012517094187174),(519,1139542112129917085),(529,963883583378350214),(530,1035941177416278150),(531,1035945575462789254),(532,15436906723),(535,1040449724912705683),(537,25692699239114520993644564),(541,8707894637619850805385),(544,9224480048821309071494),(549,9150580469340975636600),(550,1071986467646464175),(551,1135032462168391849),(552,972895730904801415),(553,1135003324908904549),(554,2109620692288900960889202582781972),(555,15053020595190753755202),(557,112709740839044),(558,1139531116745236680),(559,267426484283635819374929559620),(560,113809252466820),(562,11437841561061196996633),(563,120406322233476),(564,125908377215112),(567,15385052987366054699085),(568,68916741666347340694462600),(573,130567973429475023482552332),(576,824258248953798804),(586,108203214755541699263078479),(588,93546884545834171944087945263629828855347626926874641),(599,127007083143303),(629,13208413748962578186278),(636,100617461874836),(638,1540282755446259734),(641,28412966809695372986990600),(642,13208413752811003355174),(644,118761685827734),(647,118211393167510),(651,16711868629),(657,16711868569),(662,954875284611965093),(669,76472712479359561232523328),(672,139101174407337),(673,8412526029114077519893),(674,5030423864941664675638812617482295),(677,1040457421158785193),(686,126035128835749417312296977),(687,168797668292200872429664898447055129903108),(701,299617156656046268773577433113),(706,26297272829386279851597844),(714,13208413748962577801223),(716,1135037413527748780),(724,93696104730988573517668377),(725,864791192402862134),(726,108205022599515166208704582),(735,110514207260741),(736,138004682899630),(739,13490323631),(744,138553767354537),(750,19608222563471558884526942178773352473),(752,96218609942663),(753,136350113136664),(754,13909313449923613081608),(755,881501563393400308432514744324),(756,1032472521277227706945060118553),(757,1819482839713095684),(761,1639370194458083372),(762,9335115471769868869828),(772,53803323994527478711566364),(774,201218077605934),(790,120960977617050),(797,63140865368410444705342629295335899156),(803,125907236135076),(823,2040039),(825,309510702520530125206839279636),(837,972895731307700377),(838,16711606425),(841,106115624247465),(843,2821381859128792340819378754093472985691889686),(849,9076816018191502762162),(851,76472712488368409553576105),(855,5030423864941480082096186242564118),(870,1949886),(871,9298185943824139460677),(877,1751936540138848260),(878,1878051627853299732),(879,1769950938648330244),(880,1787965337157812228),(881,1873528232989589512),(882,124824173590529663033212935),(883,1823994134176776196),(884,1842008532686258180),(885,7748447747163028619411),(886,129659876868988179732037639),(887,26297272838393479106338836),(888,990910679572709523),(889,3547445),(890,16980345005),(891,15237560108916392214578),(892,1751958533056086060),(893,14352044320389790793794),(894,16980582638),(895,31133566511758590756855830),(898,3481873),(899,15973343399),(900,14499618272979467206722),(901,307041169708493860410606764060),(902,864790092891234356),(903,9150616484391750443128),(907,3514649),(908,3547417),(909,16980345015),(910,84628017358723585962909721),(911,309516142871316460355549650973),(912,262470492037476332793191841836),(913,3547421),(914,3383583),(915,1108016912255041711),(916,3514655),(917,9150337241971252297848),(919,3252517),(921,114363102265519),(923,824258249557876872),(925,3350823),(926,119688268305299409180672066),(927,1783483730447679532),(928,122407650373614628820762655),(929,1819512527466643500),(930,1842030525603495980),(933,2531609),(934,3121461),(936,423330872712768308349770304171725834862612),(937,3383607),(941,3547447),(942,31133566489239492302766102),(943,137455463661727),(944,93091014645394101443600404),(945,9150553435095270719608),(946,16980082845),(951,3547457),(952,3187055),(954,2150183033198643116711202311913476),(955,1076477972511776935),(960,3481929),(961,3514697),(963,15385134061506068627506),(964,139101979713705),(965,14610298737421724516418),(966,3219821),(967,1139529467276435661),(969,2096685880224169763278582176458826406630685301663152398340),(970,80273342496875),(972,92368775725188),(974,1139532215181967388),(975,9298023808193663434908),(977,3514709),(981,1107986125795221654),(985,1026900988382969956),(986,139103590449316),(987,9224218816401005338778),(988,1135026966690889852),(990,235235810914898493923309699076),(991,36573843357958767911313428),(992,6715006691185854193687),(993,900800198816596040),(994,954843394345042004),(996,864771401797632064),(997,1134987379439861884),(998,963850593599782998),(1000,126034501659974905484714052),(1001,3449189),(1002,3481957),(1005,13245230659421577183240),(1007,3481959),(1009,2941239),(1010,12953387038),(1011,819735405523927094),(1012,1108005919353659527),(1013,1035908187637710950),(1016,684627416702812184),(1018,810728206269186100),(1019,136349710483486),(1020,657604719426961424),(1021,13893181616),(1022,7084373967159050666048),(1025,3449209),(1026,15973605552),(1027,3088741),(1030,26296534901074886576562205),(1031,968374537145360519),(1032,139104999932109),(1033,1134992872366907445),(1035,3121473),(1040,8449581680390435315848),(1050,127005875314838),(1052,1040432131183288470),(1053,1031442526463713481),(1057,110514207400072),(1063,93694961046367352297766943),(1068,1130509071734243476),(1069,8412530547011919970441),(1076,6937351642939749885092600892956679),(1080,4464598511229094789156),(1085,905316444975431813),(1086,1117012568181407864),(1095,1031441426750709908),(1100,93696104744499372198453273),(1101,711649014467035166),(1110,12617964804669589348377),(1111,10330568541177865740313),(1112,16913301711),(1113,8523422693281852891271),(1114,16980025501),(1115,15385071003414905503780),(1116,15503827137),(1117,139102986404013),(1119,16980222128),(1120,124825649627337670324174870),(1121,11275542558),(1123,1022569908321486752807813324855),(1128,118761216123077),(1135,16778715295),(1140,139104731496631),(1141,9150409303414520447096),(1148,12819202207),(1152,139103590326429),(1153,124825059254940277282226198),(1160,1433759),(1164,1040455772025577641),(1171,972888033719558297),(1174,1031423831812808851),(1175,103669742742809814099181590),(1177,626466878999079603339101806748),(1179,76170776109298042581254292),(1180,15385147564608570695757),(1181,15973785805),(1182,9150490364358582894712),(1183,14942159953224739758086),(1185,886468435639809360009598787591),(1186,981897982156251301),(1187,299617156655933670535884644372),(1189,1116972980930379896),(1191,99516809379987),(1197,7933005268139210096788),(1210,107598235323379625314820132),(1215,6715317487940734992405),(1223,815244452427931781),(1225,67963718160773255194799747774682382340),(1227,1376313),(1229,12618104422856248696854),(1230,12953575596),(1231,3416421),(1233,11363577188362450542617),(1234,118761685926086),(1235,3383639),(1236,18740416487081879581933576),(1237,292172589687836835002112458772),(1238,35666447904377508301316118),(1239,139100905971871),(1240,30225580658762184805892100),(1241,130857387319462),(1242,10330568525234946908180),(1243,1949907),(1244,792728653515522181),(1245,292182262238226994243993542676),(1247,1540282755446104086),(1248,9335115471769868869780),(1249,93696104730989123407880214),(1250,93694961032856553415680031),(1252,31133234447846165530722324),(1253,118761685926038),(1255,12617964806318856790047),(1256,7969952822025367494789),(1257,93089501971846011145134105),(1258,1067452076055625780),(1259,1067469668241670228),(1260,139104798736604),(1261,138546787123230),(1262,108203214782563847118823494),(1263,119307280253000),(1264,119305065267224),(1265,16980345020),(1266,1035927428419862556),(1268,136350113136704),(1269,136347495432222),(1270,1031448573777617060),(1271,16980418780),(1272,139102986240100),(1273,14765719753),(1274,119308287156308),(1275,139102986444981),(1276,1031445275377049801),(1277,292182262238227008540262301716),(1278,139102986346669),(1279,15503556767),(1280,119307279958088),(1281,7969804170244597121076),(1286,5132068671073274980477715395936276),(1287,100616455315606),(1288,12483698857),(1289,100617260621974),(1290,3416405),(1291,139103590695108),(1292,11363739315200122454036),(1293,11400380605617169432624),(1295,129756265054383),(1296,14020088505352483135548),(1297,2793757),(1299,972894631594926281),(1301,16980476092),(1302,933442456142904113722590421017),(1303,100617260728470),(1304,9224480048822248685746),(1305,9261116804849248575636),(1306,106115355779241),(1307,8117540287063462060180),(1308,977366891314610204),(1309,139103590645948),(1310,1556591),(1311,2040023),(1312,139101979844796),(1313,103366241001619),(1314,117110606307475),(1315,106115624304809),(1316,968384434159108228),(1317,837762450564874376),(1318,139103590285487),(1319,1139548159443738805),(1320,3088693),(1321,104465887019158),(1322,1139548159443640477),(1323,9335025395928627650708),(1324,9335174023513498091720),(1325,105015844151461),(1326,3416373),(1327,139101979771037),(1328,10367340416192292995092),(1329,2793781),(1330,2924885),(1331,257522057164249056065618214932),(1332,1139511323186667653),(1334,1031423832416747653),(1335,249),(1336,98966314680372),(1337,117658012532800),(1338,15839396047),(1339,139102986403949),(1340,869293689833463829),(1342,3383655),(1343,2941285),(1344,9076770979994393690262),(1345,139102919516314),(1346,139102718132429),(1348,1531270607113969684),(1349,2040024),(1350,16980287676),(1352,139104999612573),(1353,130855844028613),(1354,1139537713948721176),(1355,869294245496037512),(1356,139102180974761),(1357,36572293687334791498874900),(1358,968374537145335958),(1359,106114214838408),(1360,3121509),(1361,11363568181163262910484),(1362,16980558062),(1364,106115557138606),(1365,139100905971886),(1366,11363464596172743024676),(1368,100617461989524),(1369,12618036865012607426579),(1370,1139531116677685405),(1371,93696104730989123407880230),(1372,16980041887),(1373,139100905914525),(1374,13960339632),(1375,9924825742699498405954),(1376,3514711),(1377,2810167),(1378,1139511323186667667),(1379,124826203092707527279206455),(1380,9335160511064878760114),(1381,8412616123095850721344),(1382,1071976571437711533),(1383,15973613741),(1384,1135037963283595468),(1385,16845750444),(1386,215426352397754669868924583958),(1387,12544240884268099321929),(1388,810733700538114069),(1389,106115489980583),(1391,113944653082425120482689044),(1392,15973843025),(1394,9076816018191838306482),(1395,8412616116498780954676),(1397,2039991),(1398,103366375415972),(1400,1040433780048076967),(1401,11363577185613537116185),(1402,103915996954781),(1403,7084401004151520624668),(1406,7379400237759766667285),(1407,99517749108884),(1408,93090424309049696622772249),(1409,1481715065408372744),(1410,257515709381282300086771154952),(1411,1878051627853185044),(1412,1139536614974136484),(1413,2793753),(1414,990910129817165977),(1415,981901280825409620),(1417,27808430166954959089877012),(1418,27808430166937916458303496),(1419,136354877857879),(1420,1031423832416821381),(1422,1261089813038309398),(1423,93694961046367352297668639),(1424,139104731644094),(1425,6715326459403781218327),(1426,10330505474838150414341),(1427,12101951365465422479368),(1428,1031448573777313925),(1429,12618104419006816870422),(1430,10330428911995217575941),(1431,110514207752328),(1432,9224480046622218576019),(1433,135255903658143),(1434,954848893111279751),(1435,1531305793096949842),(1436,886400735498763035597200875593),(1438,7084252354570109820981),(1439,11474406286437630132246),(1440,76169411045732989051043988),(1441,609136020532996765652872659078),(1442,2040009),(1443,26297272838393479106371609),(1444,972895731307806868),(1445,8486403092793753395252),(1446,15973589168),(1447,886400735498763035597402202185),(1450,12544348967910376710169),(1451,1040424433662099591),(1453,886400735498763035596462563366),(1454,27808430103887521675116552),(1455,963857191877664901),(1456,2109620688359891957056469400207368),(1457,1108005919353659590),(1458,972895730301067411),(1460,16778797239),(1461,137453383458999),(1462,35666780080896418227863572),(1464,2393581855892524277896355246293014),(1465,981897982156111924),(1466,1026924081684324520),(1467,2941269),(1468,1107994922022486151),(1470,16980492519),(1471,1071983720276615343),(1473,12581210930860203229206),(1475,12581165904211053658180),(1476,85837127803408787481796628),(1477,881489779466072385641662685252),(1479,1855533629716447300),(1480,1107986125592780823),(1483,102768029566521018336034884),(1484,1107989974220161199),(1486,106115154460838),(1487,135254360367254),(1488,13134969046789176180772),(1489,103366240837765),(1490,16980435134),(1491,139105000005820),(1492,6896633338210592205112012689809490),(1493,7969952822025031950489),(1494,1026940575633997924),(1495,124807187701924),(1496,124806717800596),(1497,968391031027835033),(1498,15973556400),(1500,9335183005420965167254),(1502,1040435979809628310),(1504,1139534964633034930),(1505,13208332683068834390054),(1506,106115154485398),(1507,65289927286993155009855620),(1508,118760746303624),(1509,139101174472878),(1510,12544348966810663952413),(1511,1108016365720871110),(1512,103367511472574634396368969),(1513,16980287689),(1514,16510337196),(1515,12282224793),(1516,9297978755151536250903),(1517,1130533264211607716),(1519,135251608567967),(1520,15839584432),(1521,9335160492370966266014),(1522,113648325013502753336262721),(1524,824258248953766021),(1525,8412616104406569263134),(1526,8412616117600708796470),(1527,8412670170691841892436),(1528,564567156693471053444235296900),(1529,14765719759),(1530,8412616116501197168692),(1531,9298185943824139755625),(1533,127005875314824),(1535,215420307399721715249061290004),(1536,26296534923593984560586772),(1537,6752319063033396625460),(1538,1071983720276615337),(1539,14765695177),(1540,127008962437289),(1541,103366241173637),(1542,262468981064678267941168398340),(1543,102762421323924269040902169),(1544,1265562078530797588),(1545,27808430103904564306673672),(1546,126033652947595385855451156),(1547,16980558014),(1548,6641386368968620933150),(1549,14647012062339038109700),(1550,16779231343),(1552,93696104730989123407650835),(1553,972894631594926228),(1554,16980304062),(1555,106115690315806),(1557,227806659189825278409168855060),(1558,139102651064516),(1560,139102986404027),(1561,108207678930658481849253958),(1562,972895731106570441),(1563,824251651548455047),(1564,981897982156210240),(1565,1531345375045763092),(1567,767558489956262898957153460249),(1568,16980025517),(1569,1108005919353659542),(1570,37480722140567033904218156),(1571,103366375415956),(1572,12618036865013211799574),(1574,1139542110049312935),(1575,12953510069),(1576,959376134184804486),(1577,108203214755541699262603271),(1578,120410953269398),(1579,6896281739058667973788143892611076),(1580,886400735277397600364078424137),(1581,1697887847522140168),(1582,36574359943349077239054344),(1583,15503851696),(1584,13134568226422474448964),(1585,106115490046128),(1586,9335043396581295685780),(1587,11275575326),(1588,1892542),(1589,1071983720075550921),(1590,127008761372873),(1591,93696104843579114092019731),(1592,108312969494662),(1593,9335165015761937146024),(1594,117659958976631),(1595,136353804632183),(1596,968378385771700374),(1597,31243389005767659297109763251728752616788151418900),(1599,16980558031),(1601,8043748802220925706372),(1602,135255434215590),(1603,1108012517094252719),(1604,981902380337037398),(1606,118211594469526),(1607,16980041909),(1608,1531274456948449348),(1609,16510361772),(1610,10367538587771379154952),(1611,135255903707313),(1612,99135754586070623149162501),(1613,110514073313433),(1614,1139529467410686085),(1615,41209272787183186882513151478739443732),(1616,8523368657784785150088),(1617,68916741670855888258367620),(1618,201218077605927),(1619,8449559153044570308740),(1621,1139548157161939118),(1622,12101951378659562012680),(1624,8412697195593711812805),(1625,1130538762374013094),(1626,135255904018630),(1627,135251675676831),(1628,1107989424329973917),(1629,19647110851792851865640968),(1630,118209782390943),(1631,12953534641),(1634,972894631259308180),(1635,1108003719926571031),(1636,15385071003414905503812),(1637,1040451924943102153),(1638,103367511418527590241263641),(1639,7969930301278451204229),(1640,972891882211819653),(1641,68916741666351189388239046),(1642,7969952822025031950483),(1643,125909249401001),(1644,972895730502393991),(1645,1031427681311695017),(1646,9335115477817450897565),(1647,16980287693),(1649,959366238379032733),(1650,7895918079571503816727),(1651,12544348966810663755801),(1652,107599010100150317097787465),(1653,118760746287240),(1655,1067478469435760772),(1656,15973408927),(1657,569507430690105025281710424198),(1658,767558491468895913001336619015),(1659,28317776302989068642133190450579977017154502541316),(1660,12101960385859286540356),(1661,215511728767022),(1663,1026932878649892999),(1665,1139516263136411678),(1666,12544240884268098854917),(1667,1076486768202145926),(1669,905307647808536712),(1670,138549740380225),(1672,15503728817),(1673,139105000005852),(1675,99135754586077220420763656),(1676,125908041703600),(1678,16711876819),(1680,16980476117),(1681,9076770979996205768857),(1682,7785431306752970793092),(1684,1035937876733272169),(1685,125907236135081),(1686,10330568525233336295432),(1687,8412530547011919970436),(1688,125909249466541),(1689,129757876101284),(1690,113945243463828613737652292),(1691,13208620914545437368393),(1692,74357424264358147099312296),(1693,139102516682909),(1694,1531276106215890964),(1695,37480722203628425615786021),(1696,136899398647832),(1697,10810269458237556883522),(1699,990910679573217349),(1700,1040432130579267720),(1701,959366238378950809),(1702,257522661737839327822798422036),(1703,905316444102901908),(1704,12282380460),(1705,1035925232349929606),(1706,1031445275242807497),(1707,2040021),(1708,1376376),(1709,69520245214845237038596230),(1710,16711483464),(1711,15200585535083281694728),(1712,139104060350652),(1713,15839338672),(1715,614090199095035700491221934200),(1716,8486529194685113376822),(1717,1873563973359304760),(1718,3088695),(1719,990910679573217413),(1720,27808430103904564306690068),(1722,1950089426654904340),(1723,887312492832915590),(1724,10330428911995486150678),(1725,126035018231857714196570165),(1727,12580949705037439189012),(1728,1556655),(1729,990909030104211609),(1730,113944468511401592092008479),(1732,9298190443029546213524),(1733,972885831676248197),(1734,14765711561),(1735,2150158272886700134584118252052486),(1736,1108004270019068039),(1737,1072132547803592818863674662937),(1738,118761685434515),(1739,1139529467276443844),(1740,851275448671568008),(1741,138003206561927),(1742,8449455562006669369492),(1743,1139548159443443867),(1744,139103590695076),(1745,11363464596172743024660),(1746,125907571679401),(1747,1108012517094449353),(1748,127008761307337),(1749,1031427680908943508),(1750,2048231),(1751,1040435979809603750),(1752,72241804197143180798927044),(1753,69219342056134121580953732),(1754,1695934),(1755,28412966877249369410838548),(1756,130857387704518),(1757,1026931226227941512),(1758,130857387475110),(1759,15503769766),(1761,93090424327065744601137181),(1762,139103590424749),(1763,887308094182588581),(1764,995408780232728640),(1766,1139541011276013700),(1767,8449581680390569533588),(1768,10330505474838150430737),(1769,106114214838436),(1770,28412966877249369410871321),(1771,1040457421293019305),(1772,11363487116369903132692),(1773,262470492037476332790507159556),(1774,972891332455989384),(1775,981897982155882520),(1776,16510279852),(1777,1728702),(1778,119860794826887),(1779,13872496543862660440089),(1780,1139548159443722414),(1781,120411020517574),(1782,118210789040281),(1784,767581162075073007428059963416),(1785,118761685704851),(1786,1265578023664287800),(1787,36574359943349077239054356),(1788,31133566520765789206003734),(1791,1067469673342738564),(1792,959366238378991749),(1793,139103590547632),(1794,107598235323386772274618404),(1795,869295345141883030),(1797,139103590490288),(1798,1693419987324559413),(1800,16980222140),(1801,96768366002309),(1803,139103724937380),(1804,7822122094977765023765),(1805,954848886466486293),(1807,51177306242105847413077436796690907142),(1808,864795044384989340),(1809,1040455773166313607),(1810,1031423832416788613),(1811,93090424349583742737989661),(1813,66498890031625530464845957),(1814,11437373172956055117849),(1815,125357278396444),(1818,66796951954847347794690068),(1819,84627943571747290721992712),(1820,1878051627853299780),(1821,11400340068270640144406),(1822,137454927274174),(1823,954875284611965077),(1824,139100368904340),(1825,8707894651362471149736),(1826,103367511432038389123571731),(1827,9334917292493194551454),(1829,119687567270473414545522717),(1830,8449424029661579591814),(1831,762608847153466280123480440852),(1833,1035941177416278183),(1838,139103590424733),(1839,118760746303684),(1843,9076838540037124972679),(1844,9076667379610442629270),(1847,100617462005910),(1852,15504023750),(1855,106113072873496),(1856,990897479460094016),(1857,10267901980),(1858,106113072857112),(1859,16980123831),(1861,1139515171946676252),(1863,105557411463192),(1864,15504023718),(1866,129756332417223),(1869,16980435119),(1871,129757876101316),(1872,12952256536),(1873,1499308),(1876,137455463751852),(1877,139102986363061),(1880,2150170654705387390012889210535965),(1882,1035947774888738918),(1883,16980418717),(1884,9334917295791729352852),(1885,76170776109298042581229632),(1886,13134550211474074664996),(1888,110514207531161),(1893,864774699728445464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26242028ec112b9 0x8cc5ab850100ae 0x252c3cd806d134e 0x73449b80fb1752) (w 0x24b435281f7098a 0x1de630282468ee7 0xff23bdcb09048d 0x1dea3c8cc9b0f12)) (q (w 0x9dc5558cdb175e 0x1f43bdc233046e 0x24f41da47a783ee 0xae401883c9048e) (w 0x2ebc16b85b31612 0xed60fb8cdb05be 0x1ebe039806d0f95 0xb7a3ddcdff0b61))) (q (q (w 0x2e5a3e3c0f715ea 0x1dea40ccb8b14ca 0x182c570477b83ee 0x20a62028b4f0862) (w 0xc3c091871702c1 0x36c18785849113 0x36c720887e912b 0x390444248bd8192)) (q (w 0x37fa462c0c901b6 0x243e2d985b10062 0x2506325864f05b6 0xb7c15b81ef048d) (w 0x261e57a896985b2 0x1ba444487591841 0x15d40074999861e 0x2e1c27049a18aca)))) (q (q (q (w 0x21f430c8bb4937b 0x1a6c2fe8a11048e 0x2a6436186c50d3a 0x1d6417549c7897a) (w 0x2d1c4448999008e 0xf7c26f84570e16 0x22a21eec12307ba 0x211c24c84df8382)) (q (w 0x21ac2a2895d039e 0x32540b244998006 0x22261418de88e17 0x11f44ccc1f907ed) (w 0x1afc32885af0b62 0x279e65b8bde939b 0xb6a502c1cd1115 0xad40018345058a))) (q (q (w 0xd160ea8928858b 0xc48982c510d5 0xb141bf8d40858b 0xe9c19083e0858b) (w 0x85c33c832185fe 0x120407881011296 0xad4001855b1116 0x47450988a8940f)) (q (w 0x85c1904a098222 0x120407881011296 0xc860018679056a 0x91458a80590e6d) (w 0x13145038a090642 0xc8615a800302b6 0x91c088804b0321 0x1a745dc898112ba))))) (q (q (q (q (w 0x2a44480894b138e 0x27f45348ac506e6 0x164433e84008323 0xf5c6a68a671312) (w 0x8bc0f181f71302 0xd845558a110422 0x2ee2240c003098a 0x302c361810b0172)) (q (w 0x22a239bc2b5188e 0x26e088811d0136 0x57c2c988b70e25 0x78c02c85ed1312) (w 0x8bc11a8d630c26 0x12041cb895d176a 0x2aac50882110136 0x644122873706c2))) (q (q (w 0x26540ad84db13fa 0x164c057409b8006 0x1e844c486c10faa 0x2e4271806b1772) (w 0x26040f181ef0216 0xdc6238aed1816 0x1ae12282b509b6 0x1ac057c4b50d4d)) (q (w 0x15dc2b1857310fa 0xc844ca809b0a9e 0x56c00184c51226 0x29f44ee406b94de) (w 0x1a220c8c79b0137 0xb12190c1f71282 0x1ac4664406b80d6 0xe5e5c184e0858b)))) (q (q (q (w 0xffc454855b025a 0x3b040e2888b07a2 0x19ac26281cd1936 0x1f1c11d84528903) (w 0x261c0f7844e88a7 0xc4c080f708a6 0x20a42f689bc889f 0x1e6c53e83d70b26)) (q (w 0x131456b87a10f02 0x1a9e42c8dac88a7 0x18a46df84a719f1 0x18ec4a585ed0436) (w 0x1a9c06480fb01da 0x207422989890c1e 0x2b5c3d087a30f02 0x113c445855b069e))) (q (q (w 0xc262898107ae 0x113e1d786a50cd6 0xe8c229ca11046d 0xf3c454806d0d96) (w 0x243c09680fb0ca2 0x7343b989371282 0x136c22781f7125a 0x1ac35283af0cd6)) (q (w 0x2602227c00312ba 0x113c2a284990e1e 0x1ac17080010cd6 0xffc2df444f8006) (w 0x4043778585127a 0x17444c380c901e2 0x21ac2a2830f0e1e 0x1a94035844f0902)))))) (q (q (q (q (q (w 0x2a5c4ce444f8006 0x48c58a80590d26 0x13140ea886b048a 0x12060e8888b0ab6) (w 0x24a224cc1d510d5 0xc035844f0902 0x12061b88696889f 0xf3a2dfc12d0fed)) (q (w 0x1dec6d0807300da 0x26222e8c1f7125a 0x278c2a786ff1b5a 0x1a642e889810902) (w 0xc4ca85bf0d2f 0x206406485848d4f 0xf5c44a888b06e6 0x1c3e1878003098a))) (q (q (w 0xfdc32885731a25 0x1dec3da8da10052 0x21ac387898103ee 0x265426d895d0d4e) (w 0x76c40c46a78006 0x22a40968481138e 0x17440e283d11302 0x76e00184c51936)) (q (w 0x26541b98577138d 0x15641ef87928903 0x131435788950aa6 0x48c17080010cd6) (w 0x1d4c6ea8b47092e 0x9144da8711134e 0x1c3e435888b061e 0x17dc1b08a111ac5)))) (q (q (q (w 0x12043878981076a 0xc4ca86a703b6 0xed60ac8d8a83b7 0x326c2e881c50f22) (w 0x1a9e30d8b7c8903 0x26540ed85411251 0x1ae001806b089e 0x81c1ff8dbf1311)) (q (w 0x269c4d488ad1892 0x59445487110712 0x73c42380670382 0x151409184c512ba) (w 0x112a0edc00310d6 0xa4c5da444b8aea 0xf942db444f8c2e 0x2aac5d345458bf2))) (q (q (w 0x8d2387c699089e 0x2aac50886170e0e 0x2842383ceb906c2 0x2ebc48747378746) (w 0xb143d447739b56 0x1ae537806a858b 0x21d23bdc1c91149 0x1ea450a8b5503a2)) (q (w 0xc53788fa8f27 0xb14624406b80d6 0x20ca162c5930dfe 0x100240cc16500ce) (w 0x1a7440ec24715e2 0x105400648298ca2 0x158c2b98b72916f 0x1ea450a82c8930f))))) (q (q (q (q (w 0xf5c2628c490eba 0x28441c242c98b26 0x11415d89b30942 0x58a022c2191072) (w 0x4ec09a438580be 0x112424e8260826b 0xfb42db413b888a 0x1e8c63d444583f2)) (q (w 0x1d243a789a70e2e 0x271e09189a3137b 0x7e41f68d490275 0x4ee03e88eb0282) (w 0x16ca503c0e71409 0x2f0c4c44a0b8c96 0xf2a50ec2070432 0x298c7134a2596f2))) (q (q (w 0x29a613b82249453 0x29ae2ab85510e41 0x168a2cec59d09c9 0xf5c16486ff0d5a) (w 0x31243d4899f0b26 0x30c2e242c9898a 0x81c10882f9053a 0x26040fc8233046e)) (q (w 0x31243d687df0592 0x2fec58b8989080a 0x44433c8003098a 0x3b0445882608187) (w 0x30c4f0895d0276 0x504475807317f6 0x21ac4ca806b09ee 0x1c7c50240c38006)))) (q (q (q (w 0x4ee0018bfb1312 0xc1eb87db1439 0x18cc25d83f68593 0xb244c085fb1a56) (w 0x20e41818989080a 0x1cc036894b057a 0x136c14e813b00b2 0x2f5c45482230cf2)) (q (w 0x2654035842b0006 0x1fec130413b8006 0xa747608bfb0593 0x7346a7810f00fa) (w 0x30c111813b12ba 0x1ac16184f709b6 0x2f32061c00310d6 0x281415583091452))) (q (q (w 0x24a426280c31226 0xc435806b132a 0x312460489888187 0x1c442f489a71302) (w 0xd2426281610e26 0x2822087c31501c2 0x22a41d486cb0caa 0x244c33c810f023a)) (q (w 0xc540ad842b03b6 0x292087c00300d6 0x10401e808b095a 0x1c043cb8761108e) (w 0x1bec3ba81cf0dc2 0xabc2c185010e7a 0xb3401089bf0c72 0x30544d3870505a6))))))) (q (q (q (q (q (q (w 0x1c542ab855114ba 0x58458987130e22 0x19cc44581c11152 0x3841a48949098a) (w 0x17b46b14041862a 0x222c348829d003e 0xea40e086cb17aa 0x47448988a90cf2)) (q (w 0x43c4ae80410246 0x2654001806b098a 0x10600189290186 0x22e02080030931) (w 0x156c052c1d11115 0x156c0338b148187 0x7440eb888b108e 0x13140e488a9023a))) (q (q (w 0x43e03580e10006 0xc2c09dcb691225 0x156c00f8b130d22 0x22a408e81d11116) (w 0x13146b185ed0392 0x18ca0edc2a301c2 0x76c4ae44ad8972 0x1040018995021e)) (q (w 0x2c4a020c06b0116 0x22e08e80e1098a 0x2c4a087c9e11515 0xffc22141db8246) (w 0x153c36e46ad80b2 0x273c561884e8dff 0x1c1607089c68e03 0xc5407083d70b09)))) (q (q (q (w 0x1d861c489ac8e7b 0x18ca3bac3a114b5 0x384c10247978bf6 0x1065378040840b) (w 0xbc4138824f0721 0x10342058dda8723 0xffc1e889fa8f5b 0x1404010855e8fb7)) (q (w 0x389c16784e509c6 0x1d6452e8a151582 0xaac26282ef0eaa 0x157e497899a859f) (w 0x38416681171601 0x1cc5fd4117862a 0x31244c4804511d6 0xf5c272879b134e))) (q (q (w 0x1f7e26284f712ba 0x8cc17d82f917a9 0x326c4758a990066 0x1f7c03e80e5097a) (w 0x190c16840e58b36 0x281c03542d194ce 0x21f217dc00310d6 0x1023efc5630ae6)) (q (w 0xbec001886b01ca 0xd1c60087f681cb 0x39448981cd1116 0xc435806b05f6) (w 0x20e61a2886a81cb 0xb42497c003140d 0xf7c0f484e514c6 0x4ac09384570dd2))))) (q (q (q (q (w 0xd1c1a085810b06 0x71444588471152 0x252426281cd03a6 0x20e4072892f0006) (w 0x24be001886b00d6 0x25724e3c3b105dd 0x273e1e883d71936 0xc43580e50689)) (q (w 0x27ee503886a81cb 0x158c2b98c7f10f9 0x5e424784569413 0x158c2b981a110fa) (w 0xbf250ec9490a9e 0x154c0d04a299bd2 0x262427d87ad02f2 0x28745148219162e))) (q (q (w 0x269c16881e90dd2 0x1e943cd86f30e46 0x10403584c509ca 0xd044e780031292) (w 0x222c1a381d3108e 0x8ec0958127039a 0x131455c82231152 0xc497886b00d6)) (q (w 0x1a6417d80e50222 0x17fc12341278082 0x49c2df89128257 0xd14072800310d6) (w 0x2c82072c00310d6 0x49e33a861d0756 0xbe430282991455 0x19e460b83e105ee)))) (q (q (q (w 0x244c475807303f2 0x138c24b8eb08533 0x269c3d185011a7a 0x222c71387490e9e) (w 0x252426281ad1d6e 0xa6418482ab0cd6 0x16041c482ce85a3 0x22a2167c3090cd6)) (q (w 0x1a9414c82cf05a2 0x1eb214cc9811292 0x68c2808083010e 0x2dc4d38b171312) (w 0x1e943cd861b0e46 0x158c2b984e310fa 0x305c11d8de90a9e 0x1a6433c8223154a))) (q (q (w 0x211c45483470b02 0x7340e981c51116 0x252403584c51226 0x21e020800310d6) (w 0x2de2bb8abb13c5 0xa6404382cf0fed 0x2524352806b05f6 0xc02080e510d6)) (q (w 0x68451184e2810f 0x37a41a381af0a9e 0x305c11d888b1152 0x19e411181cd17ae) (w 0x244c50381110d32 0x21c2df8003098a 0xc020886b00d6 0x344c3288da0810f)))))) (q (q (q (q (q (w 0x39c44585770533 0x153c14c42d18006 0x352458b82d116da 0x244c475807303f2) (w 0x3012168c00310d6 0x2db443e8b170c36 0x39c2a785630ae6 0x734302888b0d7e)) (q (w 0x244c16886990446 0x111a168c00310d6 0x10144ae89e100fa 0x128458b898909f6) (w 0x269c552849f0c36 0x15cc271887d0f36 0x1afc073854f0ac6 0x88c0e686051116))) (q (q (w 0xb4408886990cf2 0xc43584c51226 0x157c1c487f685a3 0x16fc18482ab0cd6) (w 0x21ac035808705a2 0xc02080e51302 0x21e001886b068a 0xd8c55d8a11143d)) (q (w 0xb461518e0281cb 0xbde2c085830609 0x139417b89bf0369 0x1c4452e8a15134e) (w 0x4740b08b130e26 0x6642bb81c11152 0x252402086a5098a 0x1ac043831501c2)))) (q (q (q (w 0x71c42341b58006 0xa9c03386e285ef 0xd1c18a80e107ae 0xd0655c804085f7) (w 0x474357854f0e35 0x13140da83411152 0xc540ad80030082 0xc489806b010e)) (q (w 0x12d425d8944836b 0xa6449981e50d36 0x1d2c45743419a26 0xd8e15583151c4e) (w 0x48c335876109bd 0x6d424bc3631116 0x6d603580870006 0x1040da8e871251))) (q (q (w 0xd444d140418006 0xe341c78a5d0e86 0x15644d687130e82 0x22c0e8888b1af2) (w 0x48c4a481c91152 0x93c11c43518616 0xc2c1a88db68473 0x13dc020891318ee)) (q (w 0x24a4035808701c2 0xfa020c003036a 0xbd201fc2a30bfe 0x15cc05a40878d32) (w 0x29bc02042f58ac6 0xe3e2b18de8871b 0x1a6460b8a951d36 0x154e336837f10ca))))) (q (q (q (q (w 0x43a29dc57d0a75 0x364c3d8410f8d02 0x13145b684ff0a9e 0x278a27fc66b01c2) (w 0xfda2dfc08b0a9e 0x14d43474605800a 0x186e0ea88508a6b 0x2322371cdc51339)) (q (w 0x1fde3248ba718e6 0x772457c0b90605 0x199c59c41dd8782 0x26fe1fe8442925f) (w 0x13924e7c5ff1339 0x1bcc50a8af30b3e 0x48c4cd87b10f52 0x1bba2cfc0e1098a))) (q (q (w 0x1d44178899b8b76 0x38409182ab0616 0xfdc1b58a40940f 0x16bc2d880331b8e) (w 0x18aa50ec5970bee 0x34443078ba5139e 0x12665378498939f 0x288e1f681ff0b65)) (q (w 0x7fc514ca4107ed 0x29ee4e7886494cf 0xf944a284b30c65 0x16c42d7869b197e) (w 0x29ee0ea8a7a928b 0x8d2543c2bb1b5d 0x19444a24a8f946a 0x25162fb8ba704f6)))) (q (q (q (w 0x236a54aca7110a5 0xda45334a97939e 0x17dc50e85b10b5e 0x287669488d90b2e) (w 0x17dc0fc8a290b5d 0x218a514c5971b42 0x2362533c85d128a 0x228a553c8d3128a)) (q (w 0x299a557c89d128a 0x126400185d503aa 0x28d45264a6794f6 0xd7442888631796) (w 0xc2ea8a6703aa 0xa533ca7b0932 0x29ec53384990bb2 0x29bc4e789888933))) (q (q (w 0xdac4ce82e294cf 0x72445442e39796 0xd4409184fe94f7 0x150447d4351931a) (w 0x1a64043891306a2 0x12640ad84f711c2 0x13fe533866714de 0x126434c83510275)) (q (w 0x4ee537836911f6 0x4ea1a8ce871225 0x4ee27f8a670cce 0x13fe48289451215) (w 0x19d4371c6e3182d 0x384c0258080928b 0x2400687c294cf 0x175446d4ac1801e)))))))) (q (q (q (q (q (q (q (w 0x2a9e55389cf1587 0x2432562c9cf11e9 0x26ec6134add939e 0xc64070859f077a) (w 0xc33185d5158a 0xc4c6db459f8546 0x21c5d384ff0a86 0x56c27b859f0d32)) (q (w 0x167e0018aa70a82 0x232419e85d5140d 0x1a9446e88cf152e 0x126409d80030cc6) (w 0x16fc4e7877a867b 0x175424c8313158a 0x2b723bdc13b0006 0x13dc2ea877b010e))) (q (q (w 0x126409d800302b6 0x11cc2c2477b867a 0x160c2c0808b0e12 0x2e9c557897d11e6) (w 0x1b5c34c81c9104a 0x4189877b0d4a 0x4ec2cf8a7905c2 0xe44716408b8932)) (q (w 0x26f43a8870515e6 0x409183130cc6 0x25f21c8c2ab05c2 0x3062239c985128a) (w 0x21c27f43918722 0x56c27b877b0116 0x2a9a045c33d0932 0x4ec04580030a82)))) (q (q (q (w 0x83e108820e8117 0x1c14479433d9216 0x13fe170800112fa 0x2b122c2c74b05a5) (w 0x1c5c0ae459f8baa 0x2b74382c9a30e9e 0x2a5c51a820f0b3e 0x83e001859b0baa)) (q (w 0x1c14464844f11d9 0xda41b68ad91796 0x185c0c4459f8676 0xcf2467c8cb0ef7) (w 0x167c4678a35149a 0xdac19d8bcb041e 0xda41b68ad906ba 0x22e24c813b0116))) (q (q (w 0x28a431586131795 0x23d44ea82a3041f 0x83a19ec6a517ea 0xa8c485890d0bee) (w 0x9ee13d8cbe841f 0xe421aec1f70ee5 0x38418c84730b7e 0x176c50e85d9067a)) (q (w 0x10ac352813b0006 0xdb624c84db0116 0x13dc1b68087041d 0x28742ec849902b6) (w 0xc045842b0bb6 0x1c12043c4db0276 0x3a1c107436d81c2 0xcf4043833b06da))))) (q (q (q (q (w 0x176c50e85d90932 0x4ec001808b0856 0x176c50e854109b6 0x22c215813b0006) (w 0x84411a408789b6 0x120c66e89328117 0x16bc0fc83f708fa 0x248c2fb85971b42)) (q (w 0x10ac2ed85d91242 0x1a646d6413b919a 0x396072853a841f 0x366219ec30d1b45) (w 0x23fc3fe822304be 0x138c3d286f3067a 0xcec072887901ce 0x17dc5d3854f088a))) (q (q (w 0x248c2ea89211d02 0x131442b807d041e 0x246c46688e70d4a 0x24a4001813b0d32) (w 0x4ee04384db14de 0x1a642ea8dad1245 0x21c53789290006 0x1c6438e8d028723)) (q (w 0x138c1b688790f4a 0x2e9c2a7833b01ca 0xe444908e810bee 0x131409d831901c2) (w 0x1a6446688e70d4a 0x3960438a6f1252 0x292a09dc6751039 0x18ac3198c4d087a)))) (q (q (q (w 0xd842ec82931236 0x165c5d389231556 0x7dc3da85b10ca2 0xe4449085f7119a) (w 0x29bc04389290006 0x19f4058408781ca 0x2aec1ba877a8163 0xdd630c862881cb)) (q (w 0x16c20b6c16d0c5d 0x192c5d38e4304be 0x28221c8c5f70c92 0x16c221ec9ef0cf2) (w 0x1a22222ce4304b2 0x357447043918722 0x17b41ff845e88e7 0x321c1234499894e))) (q (q (w 0x167e07283568a77 0xbec2dfc1c71061 0x5fc44881c110e6 0x139404387a50e32) (w 0x13144cb83d701c2 0x230a17dc68d10a2 0x19bc46d84050e02 0x232c155873d10a2)) (q (w 0x265c464808705f6 0xbec1c888d885f7 0x1de217dc8e108e6 0x15f435f43918d3a) (w 0xe4436244738c06 0x2f421c8cabb0d86 0xca41bb457d8cce 0x1c161558e268c33)))))) (q (q (q (q (q (w 0x2dfa1c8c5770721 0x37a4365471d8c3a 0x1cf634c89e31c42 0x1a2a3b9c51b1995) (w 0xad4712468b8a32 0x1dee2898c9c8ef3 0x321a3fec66b18dd 0xf14606481d8cfa)) (q (w 0x230e1268c44878b 0x3aa467c4cb1999 0x199c5a740eb818a 0x24ce33f8a8091bb) (w 0x28b20c0caf50301 0x19ac4a149458cd6 0x26f615a8e469287 0x1eb2182c3c10609))) (q (q (w 0x46c3b047ad8786 0x21a633588688ec3 0x36ea0cfc0d9033d 0x19ac2af4a0780fa) (w 0x264e33389928abf 0x23721e1c3c30f79 0x174475d47bd8bae 0x28262e88d8891bb)) (q (w 0x2962514c3d709c9 0x2c4a516c6890c96 0xe8c6554a4b8a9e 0x296658387dc949b) (w 0x1b0c362869d0255 0x29e61fb85b68257 0xbd663f82f513dd 0x219c1c685d70aa5)))) (q (q (q (w 0x2a0603381668aa7 0x27364e682930c65 0x3a8a54bc66f11e9 0x125c48984bd1532) (w 0x23ec43582fb010e 0x29bc24b4aa794de 0x2dc39e4497810e 0x31244c089890e3a)) (q (w 0x28544d3854f1452 0x1c4c3888b130cf2 0x2ae4454811d02fe 0x21c18a83af098a) (w 0x125c4898aa712ba 0x2de53788fb10d6 0x1cdc3664497838a 0x326a38ec6150ff6))) (q (q (w 0x1cde2628ec10fb6 0xe2409683090abd 0x154111455f8556 0x3b045fd8a9904c2) (w 0x19e463f807d097a 0x384c3ba8d668e7b 0x8643078ba511d6 0x25742eb8989008a)) (q (w 0x244c21e89810e7a 0x30041a38a04887b 0x125c0da88a9087a 0x13dc47d82fb016e) (w 0x2de0438a6f131a 0x290431486131555 0x16bc0ff83f70976 0x10f62fb85971a66))))) (q (q (q (q (w 0x32aa24bc7e30b85 0x8a23bacaab0f6e 0x2e923dbc5e31496 0x49e34c8127149a) (w 0x252c2a385e10ee9 0x3b407d887d0c9e 0x1c1c38e82290ebe 0x48c454886b00fa)) (q (w 0x244c6208699025a 0x17864708789191e 0x25742f084c50f6d 0x29bc04383af016e) (w 0x26ec39b886a8ebf 0x323c63b875f1152 0x2dc470895d09ee 0x281c383473794de))) (q (q (w 0x2252383c70f00fa 0x1c1c43586af07ba 0x2a44387888b1302 0x22a42c085830712) (w 0x25742f087370ebe 0xebc4a484c50d4a 0x323c63b89130d32 0x21c47084f7016e)) (q (w 0x26021eeca6f131a 0x49c2e889890bae 0x4b409188a910d6 0x21aa093cc8f1226) (w 0x38d44f745e18d2e 0x36b44c485d71302 0x23840da83dd024e 0x2dc0438a6f131a)))) (q (q (q (w 0xed464d43dd8d32 0x178c4f086af8f22 0x244c187886b0ba2 0x257426d84f7191e) (w 0x21c6ac83dd016e 0xc3c2f045d194de 0x174464781271226 0x2dc1ee8d59036a)) (q (w 0x2de537898d010e 0x12f42fb8e9504c1 0x1e9c35741b59792 0x174606d887287bb) (w 0x19ac2ee864315a9 0x9f474845dd8246 0x178e46288628bc3 0x319434e82630055))) (q (q (w 0x2a441b981970d8a 0x7140ac402b8aee 0xb6c57f81710406 0x1a34343864f10b6) (w 0x2bf442e41978a66 0xdce2e888508407 0x32427b802b032e 0xdca015c2fb016e)) (q (w 0xac17d80b71202 0x65c29a8a2c832f 0x18c2015c4db0056 0x23b20cbcde904f2) (w 0x221217dc87f01ce 0x238229ac8f301ce 0x175c54b402b8056 0xac47b806b0a86))))))) (q (q (q (q (q (q (w 0x2dc0708b4511da 0x1a944ea89cc80d7 0xe442cd857709b6 0x3845a2806b06ae) (w 0x2172035c0b70056 0x1ac0158b450aa6 0xe442fb89cc8a87 0x1ac5a2854310c6)) (q (w 0xd5c01584db0aee 0x43a035c37f016e 0x1ac5a280b7117a 0x219406d8886821f) (w 0xe3409188668a87 0x150c2f185d70eba 0x2a4416d897f03c6 0x1a2457586490c9e))) (q (q (w 0xc8405b80c906fe 0x1ac3378b4509b6 0x22a035c10f0056 0x311c1b08aab1422) (w 0x43e55589688117 0x1ac05b80e113f5 0x39021c6c06b11f6 0x154e1c680b70192)) (q (w 0x278403e808b07b9 0x1a5a045c95d038a 0x136c27b808b024e 0x263401580410192) (w 0x222c06d8245071a 0xae05b806b0aa6 0x2362020cac311b1 0x18a2035c8d30bb6)))) (q (q (q (w 0x2e9c25e8aab0c2e 0x102045c5f70d32 0x2de0158003041e 0x165c2fb844517c1) (w 0x18540534127816e 0x27bc31485630ae6 0xe362fb8d29097a 0xe34093808b0879)) (q (w 0x2dc015800309b6 0x2844566813a8117 0x23cc2ea88f4816f 0x12f454c8de0824f) (w 0x176c2ea8957071b 0x19e4045802b0006 0x17641c6895487bb 0x22c33c83dd12f6))) (q (q (w 0x221a1c6c02b0006 0x7140e0886506c6 0xc04385d5121a 0x271a1b1cab90056) (w 0x38409184ff0ea2 0x218a1eec2ab12fa 0xd8c48583dd038a 0xc5c3318ab90002)) (q (w 0x21c001820f024e 0x83c1c643638056 0x29747138886871b 0x27144328755039a) (w 0x22941c482ab0ec2 0xc33185d5121a 0xf760158087062e 0x218c16781cd0a69))))) (q (q (q (q (w 0x242c09687610abe 0x41ee897d1146 0x83c0938363071a 0x21c00186630d4a) (w 0x298c27042cf8056 0x16bc0f183d10596 0x3ad21b1c5f71b42 0x19e42b1857318fe)) (q (w 0x474589438d93de 0x3c1e78da087bb 0x31fc0f18009001a 0x19e450685630ae6) (w 0x17dc262869913de 0xac0438317059e 0x1e7439e859e887b 0x10f407389ef1456))) (q (q (w 0xc27b838d0bb2 0x22c16785f70056 0x192c63f438d841e 0x15cc19d83631d6a) (w 0x28ac155854f0ac6 0xd8e2fb890d13de 0x1bcc325833d05e9 0x138c0f187a51b42)) (q (w 0x27bc2a78699141a 0xbd62fb8a2b0676 0x3b0403e88b70369 0x39c1ab82fb1472) (w 0x158c2b9857705ea 0xe341b185d913de 0x22c00184c509ee 0x21c18b820f059e)))) (q (q (q (w 0x18544c341b58056 0x18a414983910682 0x176447684bd1c16 0x17dc10781b511ea) (w 0x21c1d78003059e 0x21920dac08b0056 0x2212167c8630baa 0x323c0da42f58baa)) (q (w 0x2aac618824685f7 0x176c2ea89568683 0x25542ec897a86c7 0x3c44d438d86c6) (w 0xbd617a89e48723 0x2cbc114807b03b1 0x2c4c1e883ff0a9e 0x2a4417a88950dde))) (q (q (w 0xebc26286a50d32 0x21c04281b50116 0xbec6b48123071a 0xac001820f059e) (w 0x1a9445a82f4810b 0x83c167808501b6 0x2160da802b0006 0xe32043c5310901)) (q (w 0xbec0428087041e 0xac00184db09ee 0xf3a015c1b50116 0x2bc006800f0012) (w 0x158c2b98651174e 0xac0fb82991b42 0x4ea015c08b036a 0xf846d786590576)))))) (q (q (q (q (q (w 0xac46a40858432 0x3cc2698a568117 0x4ee17189e2815f 0xfd4594802f09e9) (w 0x158c2b98b0e805f 0xa662cb89ec836b 0xb8e2b3857910f9 0x2e9217ac279048d)) (q (w 0x7e459442fb9bd2 0x15dc440443d8b2e 0xf2c48c44458ade 0xab41664481879e) (w 0x12fe25f844889ff 0xfbc006800f0791 0xf34279453587ea 0x24658800f0aa7))) (q (q (w 0xc544944567801a 0x11b421a45798632 0x167e0c2800e88db 0x297a2e8c2ab1131) (w 0x48c59145e381ca 0x1a362668e448d0f 0x365a07cc13701f1 0x153443e469787f2)) (q (w 0x1b34326861505c6 0xb8e66f8699182e 0x1abe1868d851c19 0x37a4123832b05c5) (w 0x1b7a171c6990dea 0x7bc16b470787b6 0x211c033895c8e1f 0x1cf667784f28e6f)))) (q (q (q (w 0x1d7609681231099 0x1d7e11d823d0759 0x341e6810909e5 0x180c29a800f0012) (w 0x1a641d58de88c07 0x81c0888df88757 0x2e9a3bac2ff0602 0x16140b347918ca2)) (q (w 0x1e7658184368b0b 0x344c0f2869b0a69 0x1ede34d8d128f4f 0x2b541788641092d) (w 0x13d224bc5dd0c8a 0x26746c04485890a 0x15bc4f185ff1796 0x179434245dd9a42))) (q (q (w 0xcac0d383768bcb 0x15bc3f1c62d0fb7 0x1b3242dc5ff09a2 0x12d42b78615032e) (w 0x17f442d80a7032f 0x278c2ee8d210d76 0x3d439e46bb8ade 0x18b4603818f000e)) (q (w 0x8a40cb80a709a2 0x41434c8cdf1a42 0x15bc4f183610ade 0x166c4f841978d76) (w 0x4aa0cbc1970ade 0x2e445e1412b9796 0x10144d38a7d09fa 0x284450f82468d77))))) (q (q (q (q (w 0x17dc328869d07b2 0x1cf61cd86cc87b3 0x159a42dc0d90679 0x225622e89c10bfa) (w 0x1a141c6869905f5 0x32419e8a5d1002 0x2a3419d8e21112a 0xc342b78529039a)) (q (w 0x213c488884c85f7 0x202c195875b048e 0x377c34284d10c5a 0x337c4f186f50bb6) (w 0xbec42b886310ba 0xaac18686630ade 0x18b217dc56f180e 0x2dcc1bb84d10656))) (q (q (w 0x73466f89e30dea 0xbee17d856f10a6 0x337c37a82230169 0x14a422e889502d2) (w 0x19e40be42238ade 0x15bc38d885482fb 0x1c6c60382228e37 0x1192111c56f05f6)) (q (w 0x185c40586cd0eb6 0xcac1c682470d0a 0x198c268862d1b5a 0x176c4a342fb8626) (w 0x159c5d68ac10192 0xcec33182ab05f6 0x119626887e285f7 0x278c37a82fb16e6)))) (q (q (q (w 0xbee2b7869919be 0x33406e88690dcd 0x15bc60382fa81bb 0x1bd423289e285f7) (w 0x39408444658ade 0x2d40048567001e 0xc6418d88e68e37 0x278c232871a8fc7)) (q (w 0x88c0ad856f19be 0x15bc11182fb180e 0x1c07a8bf08447 0xbee268862d031e) (w 0x32444d87bf0fe1 0x3400780ff0bb6 0x2eb456080090ace 0x337c11482fb1872))) (q (q (w 0x27f41a08241020a 0xd0414985c70ade 0x88e111856f13fa 0x6a42138cff09e5) (w 0x37a41408619094a 0x1bd432686750d9a 0x1a644f18c7f0c2a 0x90625a84590ade)) (q (w 0xe1c1c180dd0e85 0x38b40ce8df702ca 0x1c643ad82ab0246 0x1ffc4d3880b0de6) (w 0x2a0206ec6630d0a 0x13dc120419d81b2 0xd0414987328483 0x9044fe84b50707))))))))) (q (q (q (q (q (q (q (q (w 0xe1e2b78c070ade 0x11962b78d6f0d2d 0xe0a2b3ca81106d 0xe1c111438393fa) (w 0x1f6c08282fa8447 0x18b4171832b1222 0x278c37a887d09a2 0x65c111856f19be)) (q (w 0x4162b78c070bba 0x15bc1c185dd0482 0x301c08284b5032e 0xf643d341058ade) (w 0x15bc08282239a26 0x48c24b4105832e 0x90630f873c832f 0x251446083811479))) (q (q (w 0x422171c1230ffe 0x12dc2c742fb8172 0x180c2fa43838a4a 0xf321c3c56f0a6a) (w 0x40c3298473001a 0x14d41c38d97015e 0x355c08240af8ade 0x2592045c08b020b)) (q (w 0x6d44744387939e 0x10c21ecc67918fe 0x316424a868d0e0e 0x2f0c4a182730c1a) (w 0xe1c20285930f7a 0x20244d38a7d0f06 0x208c70687710ffe 0x150436b88ef104a)))) (q (q (q (w 0x41449886a5075e 0xe1e2ed86630056 0x91c25a85ff0c5d 0xeac1d181b51422) (w 0x31221d1c9110d9a 0x11ce096884f0c8a 0x1ef430583a3113e 0x25921d1c1050056)) (q (w 0x269c53e83a31b5a 0x1a1440587ff0eb6 0x1a641c3891d0622 0x176c33181050056) (w 0xe8e0e4889e870f 0xac1c383d9120d 0x25444b5808b020a 0xe1e015810512c6))) (q (q (w 0x305a24bc9fd0681 0x31fc0da86fd1112 0xac08286990cda 0x17d61bf885e8a83) (w 0x29d21c3c541070d 0x275c4f781b5096a 0x166c082802b0d4a 0x18540da4387870e)) (q (w 0x275c4f784bd0c52 0x4aa2a0c59b0d4a 0x2ed43fd8617036a 0x28042c746038546) (w 0x217a30cc4bd0856 0x259c498861901ba 0x227a30cc30d12c6 0x186448e461f901a))))) (q (q (q (q (w 0xac1c3808b0c06 0xa2430f4619820a 0x6d422287fb0e3a 0x22c301891d0c32) (w 0x1116082802b070e 0xac222817d120d 0xe1c25e8a99020a 0xf442f3417d8116)) (q (w 0x59439680590886 0x267c1ff840d0db6 0xb8c06b80cb0e32 0x1a146fb880b1002) (w 0x21c188885f0246 0x2a441ec8881120e 0x164c2ea817d11de 0x180c48e820f12ca))) (q (q (w 0xe1c49884f7097a 0x198c01589630116 0x25aa043c699020a 0x4140158087168a) (w 0xac1c38541070e 0xa5c1234087820a 0x177c3de89848117 0x1c241398cfa81af)) (q (w 0x35e06b87bd1786 0x1eb2082c40505c5 0x16ec27e406180c2 0x24820bec9a71206) (w 0xf3214bc9230baa 0x176447643878012 0xe4c54343d991ea 0x1f944664445951e)))) (q (q (q (w 0xeae1d58de28a83 0x10fa0c1c4d10305 0xb8a027c449009e 0x3646fb46039696) (w 0x19464c46198632 0x101455982428c3f 0x88e2b782228487 0x29f446082e90b89)) (q (w 0x1b7c49f8b2485d3 0x108a2e2c7350e72 0x19b62e585cd00ae 0x90e4d38a7d0485) (w 0x38c04180630045 0x141a011c1e907b6 0x2b3412340638a36 0x1a7c350881d0b96))) (q (q (w 0x183c6888e3d0ca2 0x1dc4dc40838732 0xf6e0838a6c81c7 0x1a3626785130a0d) (w 0x2f3a34bcc5b0d09 0x2a8c27146d78c22 0x22623c80888dbf 0x13ea23ac4750be5)) (q (w 0x11e624a84930c82 0x17342e580570441 0xb343a686b88443 0x13ee1aa80e70ab6) (w 0x17ce0738d7f1799 0x2fc19581a7031d 0x12f422e46fd836e 0x1c6e2b189f28e0f)))))) (q (q (q (q (q (w 0x117a38ec70712d5 0xf5c2eb85930bda 0xffc4c086bf1312 0x310c2848d130cf6) (w 0x2a0c38d81b712ba 0x1a6c38e802b12ee 0x1a3c2b1858f094e 0x197c1ff85e488bf)) (q (w 0x2a0c0db8c430a12 0x25840338bef0636 0x344c42f891d107e 0x129c34d845d12a2) (w 0x7140e3845f010e 0x12f42b1858f0392 0x1b2a22ec5630b1e 0x176c34b45e58cbe))) (q (q (w 0x25bc18d80db00ce 0x1c76441886112a6 0x19ec7298287048d 0xa1e2318c430a12) (w 0x247c2f2871d1081 0x344c3138621050e 0x6dc0dd81b90e36 0x71422f80870316)) (q (w 0x71c22e81c10392 0x1afc36182670b1e 0x15320dbc69b0ac6 0x158c34d81b70756) (w 0x6e608d8df6836f 0x6ee18c830d10a9 0x63c284800b0849 0xa1e361832b0dfa)))) (q (q (q (w 0x6dc1d5ca831b5a 0x158c34d8463039a 0x1984342445d8e36 0x30546d6880112e2) (w 0x117e18b80e7068e 0x2424630831107f5 0x36b4755897118ee 0x17b4689896f0d02)) (q (w 0xf5c22f88f10d7e 0x254c441896f0bb6 0x734689845d123e 0xac2b1869b03aa) (w 0x367c54143fb8e36 0x1a5a22ec5630d36 0xc6c2078aa50cbe 0x176c4208067123e))) (q (q (w 0x23c4070895312de 0x295422e802b10c2 0xfec38d81b703b2 0x163c260869b1a26) (w 0xfc428440f8ac6 0x2fc37e81550d8a 0xa1c33d8c431b22 0x118c43084d51506)) (q (w 0x1a6c38d802b036e 0xfec2b1840f03a2 0xe4c31383bc807f 0x1bf40aa818f0d8a) (w 0x19ec6218d91017e 0x118c26a8a83050e 0x7440db858f0d36 0xf5c58243938ac6))))) (q (q (q (q (w 0xc644a980670bb6 0xe4c420896f11e2 0x293c0e88357007e 0x1a6c68984c1081e) (w 0xac2b1858f094e 0x76201fc71b07f6 0x158c2c784c10726 0x25da1c9c45d036e)) (q (w 0xfc01583930d1e 0xfee2b1858f097a 0x1b0a207c37f12ed 0xa1c33d8c430dfa) (w 0x1c6c1d5840e850f 0xac01f83fb039a 0x6dc2b1869b08c6 0xe4c0e68286807f))) (q (q (w 0x158c34d84631506 0x21c4b041b7836e 0x158c2c78707050f 0x163c25e81b7007e) (w 0x331c21b403f8ac6 0x202438c878302ca 0xe9c74541b79016 0x379c7068661120e)) (q (w 0x44c08c86e88727 0x12ac0b28b2d08ae 0x254403381b70952 0x217c49889670a6e) (w 0x241a1d5c80b0e32 0x146c4b080dd1d52 0x1a0412383930756 0x217c18c893112ce)))) (q (q (q (w 0x69c48e86c50bfe 0xfc29c896303a2 0x158c52a88ef0332 0x61c2a4883f0d36) (w 0x37634d85631a26 0x37606e8a83050d 0x73c06e8677050d 0x2ad414340dd913e)) (q (w 0x344c5f740dd81ba 0x37404389610a36 0x37634d8563007e 0x134436181a70a99) (w 0x3762b1869b01ba 0x69e2798d1319dd 0x1afc0c780070176 0xddc0e486c30656))) (q (q (w 0x1afc2a6832b04ce 0x258429284d10d86 0x37401f85630d36 0x19342a640bb810e) (w 0x158c4d786c286ef 0x3d40d343938d36 0x15341c9818f000e 0x21c4b0852509a2)) (q (w 0x2ec36186bf06c2 0x37401f85630d36 0x3764448aa48177 0x1a6c05d8677184a) (w 0x147c14340bb8ac6 0x2ee01f80bb0a52 0x69e18d831311fd 0x1b121b0c36b1175))))))) (q (q (q (q (q (q (w 0xc644bb436b86d6 0x19c4a8439390c2 0x104428343ab907e 0x103e1eb8c6087f7) (w 0x1a5a22ec4a10c5d 0x146c1fd43938726 0xeee1dd86c487f7 0x33646f98cd10799)) (q (w 0x146c258841107f6 0x320c72f445f8cfe 0x3400780090792 0xeec45f44ab8a36) (w 0x2c3a1ddc5730bfa 0x2ada279cc890056 0x19dc55245499ada 0x127400684248bcb))) (q (q (w 0x158c2b980a68bff 0x197e1e48c2c8c4f 0x552031c67700c5 0x146c72f46fd8392) (w 0x1c6e00281548e0f 0xf220c1c5690305 0x216a2b4c1530296 0x540b0471d86aa)) (q (w 0x10340cb401582ca 0x1692399c66b0416 0xa411841e783ce 0x3a42118c1f90b66) (w 0x13b239ace7900ae 0x2b0439cc5350ada 0x1d3632d8c228e7b 0x1dc60ff8bb11651)))) (q (q (q (w 0x59401d803d0b85 0x196c283403d8b2a 0xf3428345c38c9e 0x307446047a78796) (w 0x312429f80d68f7f 0x267c4d38a7d19d2 0x1e7438987110926 0x164c2dc850302ca)) (q (w 0x55a249c4050bae 0x1cc24045038172 0x3e410c8233186e 0x14fe554896881f3) (w 0x18a3edc08711e1 0x100c2184823936e 0x3a4099484d892a 0x138a06ac2ab01aa))) (q (q (w 0x109428841338992 0x1b34329861510b7 0x1092434c6770d96 0xc344e14889893a) (w 0x1bf637e850a912b 0x1bf425083990d99 0x168a37ec677084a 0x19042a788b594ee)) (q (w 0x22de514833b09d2 0x4fe28f813f0a11 0x1b9a45ec2b51781 0x13c2462c0cf01be) (w 0x15c427648e98a26 0x1a8405b8db891ef 0x36b430786510d3e 0x18d431e8500816f))))) (q (q (q (q (w 0x240604389948c6b 0x2e72481c0fd09e1 0x246615a8bc500a6 0x23c2498c6d312f1) (w 0xc44484831717d2 0x250e4cb831b10c2 0x1f321cfc141073d 0xb624a2c1370282)) (q (w 0x43c498496781fe 0x1f344a280ed0f56 0x23c433c839f1286 0xc4418b88611212) (w 0x2a22087c31b132e 0x285452e8e2701ce 0x17ce1aa85f28f57 0x28544cf897509c1))) (q (q (w 0x17c33382429263 0x107436b424380ca 0x250e1f48ca68daf 0x373a4a2c5f90b5d) (w 0xaec12349439286 0x46c71d49699cd2 0x25d606c83191432 0x141a4bdc4a10a11)) (q (w 0x33524bec67b083a 0x190445a498589a6 0x267c15384e50676 0x266474f48b5942a) (w 0x105c72f49999c2e 0x240e1f58902935f 0x26e626980f509dd 0x7e31f8645003d)))) (q (q (q (w 0x7c2f9863d09f5 0xc244e244fb8632 0x1804256463d8712 0x320c2088008895b) (w 0x26ee1f78cc48823 0x27a4e0c56116e5 0x4e43fa409f850a 0x13340a742858286)) (q (w 0x91a266c2b30ffa 0x104428649c38506 0x271e04388fc8a1b 0x271e4e38a3f11e1) (w 0x328a4e6c0050211 0x12ec5b949d585f6 0x52c3fa49e1896a 0x1e4c45649e382a6))) (q (q (w 0x239429388ef098a 0x2d145758b4b0d1e 0x23c41bf8853138e 0x99c4e14793947e) (w 0x270e19486330c62 0x1e4a4e3c4090869 0x32fa3c9c8fb0cde 0x44450149e5872a)) (q (w 0x27ce25c8d1893e3 0x9ee14a8bcb04f5 0x26bc3b983e316e5 0x270214ac4cf12fa) (w 0x49c4fc883b144e 0xa5628984cf052a 0x13ba39cc73916e5 0x1ce42b08c430172)))))) (q (q (q (q (q (w 0x2324711843d0fea 0x2fd433d859712fa 0x133c289829507b2 0x10f633d86d6852b) (w 0x109236bc5f91d3d 0x1fa66f587398fd2 0x5460a8867f0a21 0x1b8204fc4a3013d)) (q (w 0x141a251c06500be 0x348a41dc4cf0a32 0x108a4e0c5210cfe 0x2fd44fcce790e6a) (w 0x1b4c47e49fb87b2 0x28064db89a493fb 0x33d224fc49f093a 0x19dc3714a0398a6))) (q (q (w 0xa2e14584e08dc7 0x163a03ac0751a49 0x1f6c25e851b130e 0x281e3ed867718fe) (w 0x1382506c6150bc9 0x324a50fc0df078a 0x52c1814a2d8cee 0x23ea51cc67f057a)) (q (w 0x1b4c5384a3d86fe 0x1dec47e4a3d947a 0x14644e58285147a 0x15b45b94285899e) (w 0x273600589cc947b 0x19c3ce80b7132d 0xffc42988ed1112 0x75c25e8833094e)))) (q (q (q (w 0x1a346c881110b1e 0xa1426785131396 0xa163c982950cee 0x1b2a0c2c69f0309) (w 0x28f206ec69901ba 0xcc417a47938ac2 0x19dc0da80dc8f3b 0x25b40438961141a)) (q (w 0x121c1fb4a3d8da6 0x1a84508402d805a 0x11e2243c6310d8e 0x96c17a44798922) (w 0x364441425b8652 0x23b217ac8f110c2 0x35a248c0d91032 0x46437040d78b72))) (q (q (w 0x106c73341138226 0x136435146e18cfa 0x20661948c468d47 0x2f440c80c11779) (w 0x311c05c8bbc817b 0x2f432e832d0666 0x2f615a85970cfa 0x87440ccd31048d)) (q (w 0x22ba520c0bd0b2e 0x22be33e8a41056a 0x7ec2d8826705b9 0x292c39382469497) (w 0x2f452085cd115e 0x2f615a85970cfa 0x7fc511890f14d9 0x243c37083c8915f))))) (q (q (q (q (w 0x7ec52585b30062 0xc605e82b50b2e 0x165c33e821f04a1 0x12043cc4251856a) (w 0x22bc05e82510903 0x32128c2b50b2e 0x19742688535128a 0x108c02a83070666)) (q (w 0x34c412382b50b92 0x19f41288597103a 0x2ca41e443078c22 0x375c3cc43338b66) (w 0x173c10f833303fe 0x9442cb80bd060e 0x7fc19943078cfa 0x17342e5821f0796))) (q (q (w 0x19f412880bd0b2e 0x1b845118480843f 0x2f42cb821f060e 0xccc0fb8e4c843f) (w 0x399a128c597017a 0x22183c67d0842 0xcce1e483f30c22 0x2b941998e4d0b65)) (q (w 0x172c10e8031048e 0xad433e85cf1bae 0x87c1838251017a 0x2b9429d421d8b2e) (w 0x7fc2d983f30012 0xad433e80310796 0x165c1838251017a 0xc610f821d083a)))) (q (q (q (w 0x218205ec4d51591 0x24aa0ffc85f0056 0x8761658813167a 0x23c210fc4c50be5) (w 0x94647788fb0006 0xb2e4b5802b12ed 0xc1e2b0856d014d 0xdaa199c2bb14b5)) (q (w 0x85457a436b8c0e 0x25046d589370b9a 0x10762cb81f7121e 0x2772210c0b71199) (w 0x120633084eb194a 0x317c6d6827915a5 0x17262dd82ea8a77 0x28a22e7c677173d))) (q (q (w 0x1cc436d88c50992 0x181e02f80650e5a 0x13a2370c3191c6d 0x15b443e4799943e) (w 0x2cfc175481d8ac2 0x6d2457c4c50246 0x95c04441b58ade 0x95e1b2870e8113)) (q (w 0x1dc21c1c56d0705 0x1494513470f820e 0x287e34f8b688ee3 0x26ba47bc52711ed) (w 0x133c47449af8a36 0x289e2ed8d1691d3 0x20a2041c6790105 0x96c4e148298c92)))))))) (q (q (q (q (q (q (w 0x11e633384789387 0x24c24ccc5f71331 0x19ac266493187ae 0x65e3338196899b) (w 0x280a174c66905d1 0xf0408b4a038cd2 0xf0637e8426822f 0xf206ac0c501a9)) (q (w 0x38445a403d8baa 0x257c2ec898a8dfb 0x29063418002916b 0x292e4c585d51305) (w 0x2432526c4bd18bd 0x23f252ac9050bb2 0x140252bc86d01c2 0x131433186e10d5a))) (q (q (w 0x2bd2356c7a90e26 0x374a370c88d089e 0x34c40fb835b15e2 0xa7c3cb4a5b8b2e) (w 0x1b5e1f286d68f2f 0x3400483cb1cf1 0x165c6d48a5f801e 0x29c615585f294c7)) (q (w 0x36b2531c6d714c5 0x7c2f94a758d3e 0x298e53a8a62803f 0x21d41b686b51625) (w 0x17ec123835b06ae 0x21cc22782a30c66 0x56c25e8a41098a 0x36c5894a778246)))) (q (q (q (w 0x131453b8a838ab6 0x19ca53bc1231482 0x29da2a1c8870a86 0x2a0c43c467383a2) (w 0x1b2a53bc123098a 0xe040fb83d11416 0x285417588e709ca 0x1ad438985bb06da)) (q (w 0x1d44589815d0dde 0x48c2cd84c50cc6 0x1b4c00188cd124a 0x196415b881882bb) (w 0x7dc57b881985ba 0x57406480e111ce 0x23342278a770332 0x290436986731246))) (q (q (w 0x29de34f800114c6 0x233446e8a7111cd 0x214a46ec8571d1e 0x17ec00f824706b6) (w 0x113c15186330bda 0x7540e8884b10a2 0x1b4c46e401f897a 0x29042628a77003e)) (q (w 0x2f642a7839694e3 0x7142c783ff07a2 0xac2988ec11936 0xf0a1cbc4bd098a) (w 0x1a4c4958b1f002a 0x1ff41c082ab11fa 0x16ec20682eb05e2 0x1c644d3817d115a))))) (q (q (q (q (w 0x198c3d2879b0eb6 0x206200ac12311c6 0x36c52b86e103ee 0x282a0bec86d0192) (w 0xaac36588fd03ee 0x266c17582f10702 0x5f43a884e507a2 0xe5c4368123002a)) (q (w 0x26444c588e3089e 0x1314015866314e2 0x298c2cd8a410006 0x5634f80010a72) (w 0x63450a8c3b0c59 0x58c3f3871309b2 0x91c02c807700e2 0x113c25e8d2b0886))) (q (q (w 0x2904262843282c7 0x7445aa8876831b 0x1b4c3d488ff142a 0x245426286630a02) (w 0xf440b143c38056 0x23fc0e8897f031a 0x13141e183ff0da6 0x232c01589151482)) (q (w 0x1f020b1c15b002a 0x5448a81630da6 0x7c2d541638056 0xac00a891502c6) (w 0x233200aca41098a 0x17ec6b1829d1a1a 0x287c34f86cb07c2 0x5601580150cf2)))) (q (q (q (w 0x1ee41f28d2b1bc1 0x12f433c84870c2a 0x7e01588e3002a 0x1b341c085c90ddd) (w 0x38b20b1c1230c2a 0x23f4495836d0762 0x15144f981f70546 0x48c3a881630f72)) (q (w 0x113c1cb886d02fa 0x262c471801f122a 0xac3318991129a 0x298c2cd8a410006) (w 0x2bcc473401f802a 0x22b43d886d30de6 0xffc2d58ecb098a 0xf94151822b0886))) (q (q (w 0x58e2a281f703c6 0x1b720bec7fb1bbd 0xdb407086ad0d6a 0x48c1e4835b16e6) (w 0x240068c39048e 0x113c3fd80b5001e 0x17ec4f98015098a 0x7c36984bd0c66)) (q (w 0x2d600a89f302fa 0x26b40648d9d11cd 0xe044e1832f02ba 0x48c5698a110d9a) (w 0x30e447f89230c2a 0x298c33186d310ae 0xa4c1518001002a 0x12f400f8163053a)))))) (q (q (q (q (q (w 0x233205ac0b51482 0x214400f86d30ce6 0x29a05ac0b51196 0x185414e82590a8a) (w 0x12f42fd8acf1ac6 0x2d400a815d9d46 0x23740ae88fe816b 0x1314369815b03aa)) (q (w 0x2d400f80151482 0x23d45548a46802b 0x26740e8888709f6 0xac52586010c2e) (w 0x17b45da81d5059e 0x5402082a30c66 0x150a00fc4bd0006 0x318c0e4868703a2))) (q (q (w 0x131400f859904ce 0xb3c0158a4b1482 0xa8c25e863303aa 0x7e00a80030082) (w 0x36c0e483dd1145 0x292c52084c50ab6 0x540ea82cf0056 0x38bc001801f0baa)) (q (w 0x54001801f0baa 0x7c3698296803f 0x5401580031496 0x317c68888cc803f) (w 0x2b4205ac8e30da6 0x326c307815d9526 0x317a0b1c4bd016a 0x1b4c42b817d9a22)))) (q (q (q (w 0x12f4015816310da 0x2d200ac01f002a 0x7c25e802b016e 0x2b4c13b85cc803f) (w 0x2eb205ac6750ca2 0x12ec5608a5f0bb6 0x183c53a8acf096a 0xfdc0148236831b)) (q (w 0x34ac0f986330976 0x34a41c6829d0bf6 0x7c751818d831a 0x2b4a12cc4db0006) (w 0x36b4366806b0bc2 0x129213bc60f016e 0x89c6d9432f896a 0x89e31486310bf2))) (q (q (w 0x12ec006858b0c59 0x1b1c325832f044e 0x1402b80510662 0x9f4112824715a6) (w 0x14636689b709b6 0x271427180e710dd 0x1d243a787530f46 0xac2a78565043a)) (q (w 0x89e1558a41098a 0x3840e68ecb10d9 0x2f6409682f2865f 0xcc40c7832f1536) (w 0x7dc1ec82270c5a 0x1a7c3638a0b03c6 0x12d425d800d07ee 0x29541c68d290056))))) (q (q (q (q (w 0xe044db825904ee 0x63436688f9133a 0x2c26d8003003e 0x89c316418f800a) (w 0x70e0e18a1886db 0x136c2a7857f065e 0x27141798bd8865f 0x1d243a982f385de)) (q (w 0x14dc0e6821d843a 0xdb4006832f17e6 0x78c0fb83d90556 0x1e7432583f70b66) (w 0x18a431884870bf2 0x198c27b8005031e 0x290426286810056 0x9dc52a838d1a52))) (q (q (w 0x26741c089b704b2 0x7c0c686cd11f2 0x2b020c7c4db0006 0x272197ceb50bb2) (w 0x12943188281054a 0x198c10e409d896a 0x167a10ec2ab0056 0xf64233821d044e)) (q (w 0x29040f181f703f2 0xcbc52a838d1a52 0xbca10ec003003e 0xaac27087a50eb6) (w 0xb7431683d90a9e 0xfdc118825b0f3a 0x193c2d9890f07a2 0x1a7c363864b043a)))) (q (w 0x109c49d809d065e 0x267447c8051031e 0x13dc36689b70702 0x2904262802b0cc6) (w 0x9dc52a838d1a52 0x7c12c84db031a 0x518006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,905290051394117656),(15,110509039476821),(17,126034243265919892595023877),(21,16979255381),(22,116561655931021),(23,8449626720235536687237),(24,127008962437301),(26,106115691372716),(27,1031427681043259561),(30,59488632185681164399388925890507513863),(31,16980336856),(32,1035953269896061033),(34,8523359642337515217046),(36,128450951049373550557331463),(39,972891882211803271),(40,130850004590677),(48,17614360255194815450199046304487841801),(49,118211594494150),(52,21763099804354644795244548),(53,1026930677478531177),(58,950370032562618505),(65,15503728823),(66,127005875339433),(67,2072663),(68,1207024624592855044),(69,102266461061265),(72,99135754514013029111234565),(77,124825944802264998271033414),(79,131402243891334),(82,136352394838044),(83,119860593524904),(87,626466878925328667387899576472),(88,1071983717189468310),(90,1130534363857297580),(91,1892521),(93,139102918746196),(94,9335160511064878801074),(97,9150454324015550668885),(98,548888),(105,6715299436706505596949),(106,3456776133340358382918438933019479520919592966),(107,7261357684284088551168453196193858),(110,16980558044),(113,905320293735932037),(114,139100905988253),(117,15717068780756244143063044),(124,1040432130579267737),(129,8449599696438547423365),(130,933438225492907840120163852313),(135,963836846482661433),(137,14647012049144898576388),(139,51177306289150289321057413483997577222),(144,1040435979809603753),(147,8486529193585601749044),(149,139102986444974),(152,76167972019532010070442038),(153,1531274456545263635),(154,9297875169613139968124),(157,139103724863681),(159,118210788843673),(167,11474424317879643684914),(168,968389381894627487),(172,963870386419851397),(174,1135037963283595461),(177,9298199470021352300665),(182,792353564936710433623025090616),(189,10268180508),(190,15503851713),(191,10330568525233336295444),(192,815247201609703581),(193,120410818732189),(194,120960977182867),(196,139104194322604),(198,954873083776147561),(200,103065280049201673126322246),(202,139102650802335),(203,257522661221262925469661315097),(205,569517707961677439213285941417),(206,84627500849889521961213969),(207,36573843357952170841579545),(210,102265185853589),(211,864791192133902361),(218,139103053660244),(219,62644859306504348157042580415532179464),(220,299617156655915657235611721748),(221,819738703185780789),(225,299609297937228980936801288212),(229,1139531664957284500),(237,227807264501402407256073642004),(238,262470492295739760873408970758),(239,139102651064468),(240,139101979811997),(242,139103590645956),(243,107598382910851810972770309),(245,1315079681447600132),(246,1315106069726666756),(254,1062975419295572101),(255,1139528367697231896),(257,7379400274594278998037),(258,68915413338628502156787877),(262,7261830582517546880698291272990743),(263,2072807),(270,22838527949419758670012965316813433945068852125758),(271,37782141979262745380798493),(272,74357719596934550942761128),(273,139103590588585),(275,300846003869108083300394955904113518747684),(276,139102986346655),(284,307041168638452088749129244700),(287,15237474523479968129046),(288,13893116079),(289,68623504908040331697814292930874253321),(290,9150287705672744869909),(291,12483674284),(296,9150548947440507879476),(298,1139548159443640494),(299,869294245831614633),(300,100613434826837),(301,12819341489),(304,1035945575865442438),(314,105557411479580),(315,1040441476629078121),(317,139103590424753),(322,8117535783463029211188),(323,139102583947348),(325,841862098273161452778913701970),(330,7933059317379904643124),(331,8486529200182671515712),(332,1040457422299799716),(339,126033652947598134902956057),(352,100067639189659),(354,20771297059784266967696001725559767062),(356,8486466154740925726854),(357,1139547059529613432),(359,8486529178192438960152),(360,1139536613766340777),(362,9076667382909313130665),(369,933438225492907838470896410649),(371,106115154485417),(372,1022571721747150195295640870967),(373,11437260579666835849238),(378,7896017197252722999317),(379,136350113136656),(381,6641530511650326749316),(382,104465886920854),(386,37480611536681379444596764),(387,121510330745000),(400,9187509989583680348329),(401,139104060186781),(403,130870721258093759498174490),(407,69521278336111001757229161),(409,860288146155643045),(410,8486322021958314688646),(411,16510312603),(414,11363739317949035880468),(416,1139531664151920812),(418,136349710483520),(421,7084207323526202368121),(424,1139547058119573558),(427,810733705034899477),(428,623976489928857851199191220278),(429,1031430430090764457),(430,8449563658843757912233),(432,139102986444973),(433,1035937873579024485),(437,1139531665762689197),(441,756690509506453525),(442,129756332417199),(443,1126035711294398618),(444,1135012671898681500),(446,1135011022027219100),(447,2039961),(449,14295867593),(450,84627500849874128328622087),(451,8043730788922128744582),(453,126035128804232467466305562),(454,1035953272043544681),(455,1139548159376613550),(456,65894058146376852752597022),(457,337595667917684079166977742615283278970888),(463,824258248953766023),(465,116561185243166),(466,137455463948487),(469,7822320286348798533641),(473,569517103277397695814928760966),(474,65289890352962715876794501),(477,16980222145),(479,80273342496835),(480,4665489062412840605506578630721670),(482,32039670540121858879045636),(483,1031441426146336915),(484,108311694327940),(485,109411205955716),(486,116008275722372),(487,124804368744580),(492,8486403092796035375156),(493,1031441424804364421),(496,12819292332),(507,954875284611965060),(508,1026932878649892996),(509,1108003719927685321),(510,1026937276964839556),(512,1108012517094187174),(519,107598382910852910686052425),(520,981902929958609095),(526,5111756549402836434249238172836009),(528,15503720512),(529,963883583378350214),(530,1035941177416278150),(532,15436906723),(535,1040449724912705683),(541,8707894637619850805385),(542,127008962699471),(544,9224480048821309071494),(546,8523265057398552051848),(549,1117014217448464504),(550,1071986467646464175),(551,13490315433),(552,972895730904801415),(553,102265924124808),(554,2109620692288900960889202582781972),(555,15053020595190753755202),(557,112709740839044),(558,1062963875161890992),(559,118211393167543),(560,113809252466820),(562,76472970778817538450620616),(563,120406322233476),(564,125908377215112),(566,99135754496000829826842632),(567,15385052987366054699085),(568,68916741666347340694462600),(569,6937351638406278138104434791997471),(570,1639370194458026028),(572,108211478896886720404004943),(573,130567973429475023482552332),(576,906280312082334367367880622150),(578,8744747601617900642452),(579,135255903830185),(584,5679569919445156667984254951669781),(585,20771276772418671401920988722940264456),(586,108203214755541699263078479),(587,139102986346670),(588,586846752337617685906125824068),(591,118761685917903),(593,14647043593583743614985),(597,981902930092851401),(598,112713432170669),(599,127007083143303),(607,972888033585143944),(614,36875853451928594498764819),(623,136349978918942),(629,13208413748962578186278),(633,9335034403677772824780),(636,100617461874836),(637,37783396461458491978260505),(638,1540282755446259734),(639,11363464597822077575188),(641,7895918115861831000198),(642,13208413752811003355174),(644,118761685827734),(646,609132393755537921765214331030),(647,118211393167510),(651,16711868629),(657,16711868569),(662,954875284611965093),(666,1031444175731146949),(669,127007553216684),(671,869294245563146388),(672,11274813470),(674,125907840344228),(676,113945612209534162084208678),(677,1040457421158785193),(681,66498779274566905501892740),(686,126035128835749417312296977),(687,28412966877254317213392927),(691,693304455752145547333174763540),(692,968382234062151812),(700,1116998264529788953),(701,299617156656046268773577433113),(702,12618036868861838114889),(706,18135953568266266228195336),(714,13208413748962577801223),(716,1135037413527748780),(718,102762421355449467036540948),(724,93696104730988573517668377),(726,108205022599515166208704582),(735,11275591696),(736,138004682899630),(737,118761685827763),(738,5984004101564574018420618467360774),(739,13490323631),(743,14430150806),(744,93696104744499372399779865),(750,16980287681),(753,139101979730077),(754,16980492503),(755,881501563393400308432514744324),(756,1032472521277227706945060118553),(757,1819482839713095684),(761,37782068178775651660480541),(762,136903425425432),(767,8486484173537817460935),(769,513184028678581629814463445252003772923929),(770,954875284611965063),(771,841887784256970507512711421961),(772,53803323994527478711566364),(774,201218077605934),(780,36574359943347428240072726),(781,12953387032),(783,99135754586070623149301765),(787,139103053660328),(790,120960977617050),(794,1540298698364862486),(797,63140865368410444705342629295335899156),(798,11437373174605322559519),(803,125907236135076),(815,9335020892324705124484),(822,74357719596934553090506952),(823,2040039),(835,819741999438700567),(837,118211795673241),(838,135254360367302),(843,36574359943349077239037960),(849,9076816018189959184531),(851,16980435151),(855,36573843357957120254713887),(861,8377244288122392044371283758735433),(870,1949886),(871,9298185943824139460677),(875,127008962617545),(877,1751936540138848260),(879,841892317396752661897848201236),(881,139103590604993),(882,124824173590529663033212935),(883,1823994134176776196),(884,1842008532686258180),(885,7748447747163028619411),(886,129659876868988179732037639),(887,26297272838393479106338836),(888,990910679572709523),(889,3547445),(890,16980345005),(891,15237560108916392214578),(892,1751958533056086060),(893,14352044320389790793794),(894,69291141274643516831230649231259115545),(895,1878122546353291284),(896,215427259092159913787543404575),(898,93090424349583742872231965),(899,118210990489796),(900,14499618272979467206722),(901,257515709381282300086771171336),(902,864790092891234356),(903,125908377051269),(907,3514649),(908,3547417),(909,6715326495144419672197),(910,93091900341310668878880793),(911,309516142871316460355549650973),(912,262470492037476332793191841836),(913,3547421),(914,3383583),(915,1108016912255041711),(916,3514655),(917,9150337241971252297848),(919,3252517),(921,31435871731103500307996679),(922,15504023687),(923,9150485859658302169097),(924,609136020643681736443536408775),(925,3350823),(926,567042432419825985219523575880),(927,1783483730447679532),(928,122407650373614628820762655),(929,1819512527466643500),(930,1842030525603495980),(933,2531609),(934,972894631259168916),(936,423330872712768308349770304171725834862612),(937,3383607),(941,3547447),(942,711652309847171095),(943,864796144030818462),(944,35666447917888307183476761),(945,9150553435095270719608),(946,16980082845),(951,3547457),(952,117112082899145),(953,127008291610825),(954,4989943235028163120981304092057673),(955,1076477972511776935),(956,1031424932129742981),(957,139102651064453),(960,3481929),(961,3514697),(963,15385134061506068627506),(964,139101979713705),(965,14610298737421724516418),(966,3219821),(967,1139529467276435661),(968,139103590703292),(969,995412629463138356),(970,80273342496875),(971,125908041605293),(972,6896281736338326593711902633959430),(975,9298023808193663434908),(977,3514709),(979,9076770979991910400132),(981,126033652947598134634520605),(982,262474421489161483201370275844),(983,9297920205609078169724),(985,1026900988382969956),(986,139103590449316),(987,139103590645979),(988,1135026966690889852),(989,69219342056131922356371588),(990,13208364209366677250121),(991,1022614039389716536647129546774),(993,900800198816596040),(994,954843394345042004),(995,815247201072816281),(996,864771401797632064),(997,1134987379439861884),(998,963850593599782998),(1000,126034501659974905484714052),(1001,3449189),(1002,3481957),(1005,139102583685172),(1007,1139547059999326328),(1009,864790092622274585),(1010,12953387038),(1011,819735405523927094),(1012,74357424394980680718205128),(1013,1035908187637710950),(1016,684627416702812184),(1018,810728206269186100),(1019,1139546508028608564),(1020,657604719426961424),(1021,13893181616),(1025,3449209),(1026,15973605552),(1027,3088741),(1030,26296534901074886576562205),(1031,968374537145360519),(1032,139104999932109),(1033,1134992872366907445),(1035,3121473),(1038,1117014217918627960),(1040,8449581680390435315848),(1041,130856313757894),(1044,1139548709937578153),(1050,127005875314838),(1052,136347495432216),(1053,1108003720128938137),(1057,110514207400072),(1062,7261914762440218286556985017573444),(1063,93694961046367352297766943),(1068,1130509071734243476),(1069,609136020496080757307890385030),(1076,8486470657790193090694),(1080,4464598511229094789156),(1085,905316444975431813),(1086,1117012568181407864),(1092,1035942826683719814),(1095,1031441426750709908),(1098,93696215663658443332821014),(1100,93696104744499372198453273),(1101,711649014467035166),(1110,12617964804669589348377),(1111,2393539760489989256428764312944665),(1112,16913301711),(1113,8523422693281852891271),(1114,9298194951023394496617),(1115,59157542458123093588501104699806031892),(1116,15503827137),(1117,139102986404013),(1118,1139534964633034933),(1119,16980222128),(1120,124825649627337670324174870),(1121,4575283464424686755886),(1122,14942245541958624911366),(1123,1022569908321486752807813324855),(1127,12618104421206980812825),(1128,118761216123077),(1135,16778715295),(1140,118211795779732),(1141,9150409303414520447096),(1147,1121513419298078877),(1148,12819202207),(1152,136347764326487),(1153,7969952822025367265413),(1159,8449626715836416032917),(1160,1433759),(1164,106115154485383),(1171,972888033719558297),(1174,1031423831812808851),(1175,108202919607636519910301769),(1176,126034354072506568654004260),(1177,972895729294295190),(1179,76170776109298042581254292),(1180,15385147564608570695757),(1181,15973785805),(1182,9150490364358582894712),(1183,14942159953224739758086),(1184,9113723013288842141860),(1185,567041827846181653771925487748),(1186,125909249663172),(1187,299617156655933670535884644372),(1189,1116972980930379896),(1191,99516809379987),(1197,7933005268139210096788),(1203,959370086871089305),(1204,9076667379610174193814),(1210,36572035423901214126088217),(1213,1076479072627450006),(1214,1040450275608510671),(1218,972894630655205523),(1219,1139532215585505332),(1223,815244452427931781),(1225,8296352310013454361379438493581316),(1227,1376313),(1228,76473081517828225705246889),(1230,12953575596),(1231,3416421),(1232,121509860581523),(1233,11363577188362450542617),(1234,118761685926086),(1235,3383639),(1236,18740416487081879581933576),(1237,292172589687836835002112458772),(1239,127008023060676),(1240,30225580658762184805892100),(1241,130857387319462),(1242,10330568525234946908180),(1243,1949907),(1244,990910679572979859),(1245,1031443076219510932),(1246,1139516270989172894),(1247,564564738657337360201624387716),(1248,968389382095954073),(1249,13960208573),(1250,93694961032856553415680031),(1251,99135754595077822269685767),(1252,31133234447846165530722324),(1253,118761685926038),(1254,810733705035423879),(1255,16980435137),(1256,7969952822025367494789),(1257,93089501971846011145134105),(1258,37887379407770423859180202151822680196),(1259,1067469668241670228),(1260,139104798736604),(1261,138546787123230),(1262,108203214782563847118823494),(1263,119307280253000),(1264,119860794654772),(1265,7932924209393097015348),(1266,12953575601),(1267,16510189727),(1268,136350113136704),(1269,136347495432222),(1270,1031448573777617060),(1271,16980418780),(1272,7969804135060090552343),(1274,119308287156308),(1275,139102986444981),(1276,1040457422366949576),(1277,64685132308759918823678004),(1278,1135006070264569908),(1279,15503556767),(1280,130856380981446),(1281,7261870192367526728186649626689543),(1282,136349710483484),(1283,139101711269940),(1284,8449473576404574740628),(1285,135805055565988),(1286,16980304079),(1287,100616455315606),(1289,100617260621974),(1290,3416405),(1291,139103590695108),(1292,11363739315200122454036),(1293,11400380605617169432624),(1294,626461740326408911024217202788),(1295,14698422455),(1296,14020088505352483135548),(1297,1031448572972146821),(1298,9076694401208206639236),(1299,99136381775375726545518600),(1300,12544240880419607224340),(1301,16980476092),(1302,14429986988),(1303,100617260728470),(1304,9224480048822248685746),(1305,9261116804849248575636),(1306,106115355779241),(1307,8117540287063462060180),(1308,118209782268051),(1309,139103590645948),(1310,116556353404993),(1311,2040023),(1312,66526292647993),(1313,103366241001619),(1314,117110606307475),(1315,106115624304809),(1316,968384434159108228),(1317,9298194966416557285481),(1318,15503794352),(1319,1139548159443738805),(1320,3088693),(1321,104465887019158),(1322,8486403093895547002934),(1323,9297969744653746610197),(1324,1616842849465696276),(1325,1040457420957458601),(1326,3416373),(1328,10367340416192292995092),(1330,2924885),(1331,495229214685962331668327039113),(1332,1035927981732978822),(1333,2535563671855448907461402672087084),(1334,1031423832416747653),(1335,249),(1337,117658012532800),(1338,1892571),(1340,71335072920924164893999236),(1341,136352394838046),(1342,3383655),(1343,2941285),(1344,10330505474838150414353),(1346,139102718132429),(1349,2040024),(1350,16980287676),(1354,98960341893144),(1358,968374537145335958),(1359,106114214838408),(1360,3121509),(1364,106115557138606),(1365,139100905971886),(1366,11363464596172743024676),(1368,100617461989524),(1369,12618036865012607426579),(1371,93696104730989123407880230),(1374,13960339632),(1375,9924825742699498405954),(1376,981897982156275784),(1379,124826203092707527279206455),(1381,8412616123095850721344),(1382,1071976571437711533),(1383,15973613741),(1384,1135037963283595468),(1385,16845750444),(1387,12544240884268099321929),(1388,810733700538114069),(1389,106115489980583),(1391,113944653082425120482689044),(1394,9076816018191838306482),(1395,8412616116498780954676),(1397,2039991),(1398,103366375415972),(1402,103915996954781),(1403,7084401004151520624668),(1407,99517749108884),(1408,93090424309049696622772249),(1413,2793753),(1414,990910129817165977),(1415,981901280825409620),(1417,27808430166954959089877012),(1418,27808430166937916458303496),(1419,136354877857879),(1420,1031423832416821381),(1422,1261089813038309398),(1423,93694961046367352297668639),(1427,12101951365465422479368),(1429,12618104419006816870422),(1432,9224480046622218576019),(1433,135255903658143),(1434,954848893111279751),(1435,1531305793096949842),(1440,76169411045732989051043988),(1441,609136020532996765652872659078),(1442,2040009),(1444,972895731307806868),(1445,8486403092793753395252),(1446,15973589168),(1450,12544348967910376710169),(1453,886400735498763035596462563366),(1454,27808430103887521675116552),(1455,963857191877664901),(1456,2109620688359891957056469400207368),(1457,1108005919353659590),(1458,972895730301067411),(1460,16778797239),(1461,137453383458999),(1464,2393581855892524277896355246293014),(1465,981897982156111924),(1466,1026924081684324520),(1467,2941269),(1476,85837127803408787481796628),(1479,1855533629716447300),(1484,1107989974220161199),(1486,106115154460838),(1488,13134969046789176180772),(1489,103366240837765),(1491,139105000005820),(1493,7969952822025031950489),(1494,1026940575633997924),(1495,124807187701924),(1496,124806717800596),(1497,968391031027835033),(1498,15973556400),(1500,9335183005420965167254),(1505,13208332683068834390054),(1506,106115154485398),(1507,65289927286993155009855620),(1508,118760746303624),(1509,139101174472878),(1513,16980287689),(1514,16510337196),(1515,12282224793),(1517,1130533264211607716),(1519,135251608567967),(1520,15839584432),(1521,9335160492370966266014),(1522,113648325013502753336262721),(1525,8412616104406569263134),(1526,8412616117600708796470),(1527,8412670170691841892436),(1529,14765719759),(1530,8412616116501197168692),(1531,9298185943824139755625),(1533,127005875314824),(1535,215420307399721715249061290004),(1536,26296534923593984560586772),(1537,6752319063033396625460),(1539,14765695177),(1541,103366241173637),(1543,102762421323924269040902169),(1544,1265562078530797588),(1545,27808430103904564306673672),(1546,126033652947595385855451156),(1547,16980558014),(1549,14647012062339038109700),(1552,93696104730989123407650835),(1553,972894631594926228),(1554,16980304062),(1555,106115690315806),(1557,227806659189825278409168855060),(1558,139102651064516),(1561,108207678930658481849253958),(1562,972895731106570441),(1564,981897982156210240),(1567,767558489956262898957153460249),(1568,16980025517),(1569,1108005919353659542),(1572,12618036865013211799574),(1575,12953510069),(1576,959376134184804486),(1578,120410953269398),(1579,6896281739058667973788143892611076),(1580,886400735277397600364078424137),(1582,36574359943349077239054344),(1583,15503851696),(1584,13134568226422474448964),(1585,106115490046128),(1587,11275575326),(1588,1892542),(1589,1071983720075550921),(1590,127008761372873),(1592,108312969494662),(1594,117659958976631),(1595,136353804632183),(1596,968378385771700374),(1599,16980558031),(1602,135255434215590),(1604,981902380337037398),(1606,118211594469526),(1607,16980041909),(1608,1531274456948449348),(1609,16510361772),(1611,135255903707313),(1615,41209272787183186882513151478739443732),(1616,8523368657784785150088),(1617,68916741670855888258367620),(1619,8449559153044570308740),(1622,12101951378659562012680),(1624,8412697195593711812805),(1625,1130538762374013094),(1626,135255904018630),(1628,1107989424329973917),(1629,19647110851792851865640968),(1630,118209782390943),(1631,12953534641),(1639,7969930301278451204229),(1640,972891882211819653),(1641,68916741666351189388239046),(1643,125909249401001),(1645,1031427681311695017),(1647,16980287693),(1649,959366238379032733),(1650,7895918079571503816727),(1651,12544348966810663755801),(1652,107599010100150317097787465),(1653,118760746287240),(1655,1067478469435760772),(1656,15973408927),(1657,569507430690105025281710424198),(1659,28317776302989068642133190450579977017154502541316),(1666,12544240884268098854917),(1667,1076486768202145926),(1669,905307647808536712),(1672,15503728817),(1673,139105000005852),(1676,125908041703600),(1678,16711876819),(1680,16980476117),(1684,1035937876733272169),(1686,10330568525233336295432),(1687,8412530547011919970436),(1688,125909249466541),(1689,129757876101284),(1690,113945243463828613737652292),(1691,13208620914545437368393),(1692,74357424264358147099312296),(1693,139102516682909),(1695,37480722203628425615786021),(1697,10810269458237556883522),(1699,990910679573217349),(1700,1040432130579267720),(1701,959366238378950809),(1704,12282380460),(1705,1035925232349929606),(1706,1031445275242807497),(1707,2040021),(1709,69520245214845237038596230),(1711,15200585535083281694728),(1712,139104060350652),(1713,15839338672),(1717,1873563973359304760),(1718,3088695),(1719,990910679573217413),(1720,27808430103904564306690068),(1722,1950089426654904340),(1723,887312492832915590),(1725,126035018231857714196570165),(1728,1556655),(1729,990909030104211609),(1734,14765711561),(1735,2150158272886700134584118252052486),(1736,1108004270019068039),(1738,118761685434515),(1741,138003206561927),(1744,139103590695076),(1746,125907571679401),(1747,1108012517094449353),(1748,127008761307337),(1750,2048231),(1751,1040435979809603750),(1752,72241804197143180798927044),(1754,1695934),(1755,28412966877249369410838548),(1758,130857387475110),(1759,15503769766),(1761,93090424327065744601137181),(1764,995408780232728640),(1766,1139541011276013700),(1767,8449581680390569533588),(1768,10330505474838150430737),(1771,1040457421293019305),(1772,11363487116369903132692),(1774,972891332455989384),(1775,981897982155882520),(1778,119860794826887),(1779,13872496543862660440089),(1780,1139548159443722414),(1782,118210789040281),(1784,767581162075073007428059963416),(1785,118761685704851),(1786,1265578023664287800),(1787,36574359943349077239054356),(1792,959366238378991749),(1794,107598235323386772274618404),(1795,869295345141883030),(1798,1693419987324559413),(1800,16980222140),(1803,139103724937380),(1804,7822122094977765023765),(1805,954848886466486293),(1807,51177306242105847413077436796690907142),(1808,864795044384989340),(1811,93090424349583742737989661),(1813,66498890031625530464845957),(1814,11437373172956055117849),(1820,1878051627853299780),(1823,954875284611965077),(1829,119687567270473414545522717),(1831,762608847153466280123480440852),(1833,1035941177416278183),(1838,139103590424733),(1839,118760746303684),(1847,100617462005910),(1852,15504023750),(1855,106113072873496),(1857,10267901980),(1858,106113072857112),(1859,16980123831),(1864,15504023718),(1872,12952256536),(1873,1499308),(1882,1035947774888738918),(1886,13134550211474074664996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27643f85d9110d 0x204c3698c011155 0x24aa0c7c0e70056 0xc04e818f0be6) (w 0x63e15584c50056 0x243c2d9802d0355 0xcc42b2862d0cae 0x336c1ec42318652)) (q (w 0x34a45208231031e 0xcbc12c8a55071a 0x23e44ce82770c2a 0x14430b82470652) (w 0xc00f84db031a 0x6ac0e6810c8463 0x63c11381cf011e 0x7e410e83d90016))) (q (q (w 0xca411881e303ee 0xe044ce88f90662 0x29541c68d291482 0x185c569824704b2) (w 0x9dc0288615065e 0xc00f84db031a 0x63c0ea8536811f 0x151c0c581870b1e)) (q (w 0x290426d84f70d02 0x39c04e4187803e 0x18b42a785650386 0xfdc2d78621030e) (w 0x78c0fb81f907b2 0x29541c68d29098a 0xcbc30b824704b2 0x192c13b80510c2a)))) (q (q (q (w 0x6340478bd50c9a 0x61e001801f09b6 0xa4311800519e5 0x61c50585b107ee) (w 0x9640478bd50c96 0x63413b838d1a52 0x185c00f800309b6 0x63c1ec405180a2)) (q (w 0x5bc50481cd038a 0x13dc340858f0a6e 0xa8c12c8a551482 0x1441c684bb1a32) (w 0x136c0c682771a52 0x70a047c01f0006 0x78c0fb83d901ce 0x15d4241809d0b6e))) (q (q (w 0x1442fc808f0a9e 0x9dc694838d14aa 0x131426d818d04b2 0x1eea00fc01f0006) (w 0x1462cb854b03ee 0x16c40148623046d 0x152c0fb8051083a 0x1aa028ca5b0b2e)) (q (w 0xf94255408f8546 0x61e4d7843d0ee6 0x258a0c7c23b0f3d 0x16920d5c96f0056) (w 0xc2c16641c38496 0x52c42d421d8556 0x247a113c67f0016 0x8c6494891d003e))))) (q (q (q (q (w 0x16ca12cc35513a5 0xc74177427787da 0x19dc6c84281863e 0x15842b68ac085e7) (w 0x3ce07986f0863b 0x366c28384b70849 0x194c32484590b1e 0xaec66b8246863f)) (q (w 0x21c446432f8cb2 0x25b400f89788663 0x30aa1b6c5290a3e 0x128c4e343978702) (w 0x1324426878b078a 0x28a21d8c637098e 0x19c42443c3898a 0xfb625d87b887bb))) (q (q (w 0x107621f848319a5 0x2cc61083250f0d 0x1cb437c86db0562 0x318400e82530bce) (w 0x2ce4cf85931d7a 0xc9626885611aa9 0x169413783d51185 0x257c4c183b70b4e)) (q (w 0x2f2449b833b03c6 0xac44b689671a96 0xbac00182a90c86 0xc441c4897905de) (w 0x4c40a180550cca 0x1d6c3b783af0f96 0x444400899f1016 0x78c5d0413186da)))) (q (q (q (w 0x190c4b68d4b130a 0x25e4188884f0006 0x24b409c89151306 0x22ac09881370572) (w 0x1d6c0e281cd02d2 0x23f4400899f1016 0xa2411b400386da 0xbac3a98767076e)) (q (w 0x263c16f82070676 0xe2418880fb03ea 0x514471892b122a 0x22ac088801f12f2) (w 0x2652098c1d5038a 0x1f2a137ca6f003e 0xbae1cf80fb01da 0x2b6a0fcc1f9046d))) (q (q (w 0x4bc5b8439f86fa 0x1b2a097c66b081a 0x58c52543d58d3e 0xc342416397ee) (w 0x24dc188816b02c6 0x265433182c31256 0xd64170815914de 0xadc229400389ee)) (q (w 0x4d403981f51c02 0x9bc4b681d50006 0xcac0c782468007 0xae43758a4515fe) (w 0xdb40b8413589a6 0x29bc4ca81350f5e 0x754137896d0006 0x1f2a09ac8e30007)))))) (q (q (q (q (q (w 0x360a0acc1430272 0x34ba0b1c4d10ac2 0x25e41f881cd0006 0x1d344dd8b0d09ea) (w 0xd6629480ff0ada 0x25e407f81cd0269 0xe944d24135961a 0x7540c78a330cee)) (q (w 0x11446bb800312f2 0xc4bc8bb3099e 0x1ee409a857111c6 0x3fc294816306b2) (w 0x3ec0768a248007 0x14445a4135856a 0x31aa028c00317ee 0xcd466882370c4a))) (q (q (w 0x63c20b8334831f 0x50c0ac81f51762 0x25e4290895b028a 0x1f4001896d04de) (w 0x1f2c20c8926831f 0x25e407d852101da 0x63c001896d04de 0x5c44a787ae831f)) (q (w 0x5640b58130866b 0x25b41378979066a 0x9bc4bc851f0006 0x272a098c00312da) (w 0x5643e584d70a3e 0x9bc4bc813103ea 0x5c2098c00312da 0x4c40a1806d0a3e)))) (q (q (q (w 0xc4b6826f12f2 0x4c429189948263 0xc4b6826f12f2 0x9bc29189788263) (w 0x20020a1c00312da 0x12ec342858f0dfe 0x107c3dc86650622 0x142462189150986)) (q (w 0x32433b82eb05e6 0x1f2c137897902b2 0x4c40b780fb01da 0x63c0a1899500a2) (w 0x754495800312da 0x131c26481dc8007 0x2a72028c4e909c6 0x4e46ca4131856a))) (q (q (w 0xc47141438a3e 0x28a423b83c48007 0x11120acc3d709d2 0x122c2cc416b8432) (w 0x11b421b416f84d2 0x1fb43f787090946 0x1f6c4fe418f8c1a 0x2784567853a83bb)) (q (w 0x9a63078a750d9a 0x1d4c4d38b2b05dd 0xfc427a42eb8cd6 0xcd63938d388623) (w 0x2b42045c2a10115 0x23143a142a18942 0xdb603b8cce86b3 0x195c653802713d9))))) (q (q (q (q (w 0x10360f8887a87e3 0x7f207cc1f301f1 0x97421d80810052 0x3e41178d490536) (w 0x375c02a808503e6 0xa7411740558432 0x1f8c62e40f98432 0xaf44788b9d0cc6)) (q (w 0x16402587f50296 0x214c0888a6f11f6 0x3e40f88bfb1806 0x20d402a8bf50432) (w 0x1b4207cca6f11f6 0x195415d82470c3a 0x19f407c83e10242 0xaf45ce870c81f3))) (q (q (w 0x23f4042840d0fea 0x15407c8a071166 0x86453788fb106a 0x181c32085e680ab) (w 0x2160b38a2900ca 0x37202ac0551191 0x283433c80f9930e 0x23ec36988fd0fb6)) (q (w 0xb4135412194de 0x2d2c34688f083fb 0xcbc180429b87fe 0x1dc0fc43019c0e) (w 0x30444788ee83f3 0x14c4788157003e 0xc0417f89e305f6 0xcbc0fc81c903aa)))) (q (q (q (w 0x369401a83bd06fa 0x3a1c0e882a307b2 0x2324093812111ce 0x19e453788fb00aa) (w 0xc060888df68183 0x18545b984890c65 0xe6475186cd053e 0x4844738a1f13c2)) (q (w 0x2b9c52c8504865f 0x335c28d820711e6 0x1954569858f173a 0x1b345b5860b0ca2) (w 0x23bc12883570ab6 0x3041cc805511ea 0x7541978a1f13c2 0xa8c631837d10ea))) (q (q (w 0x74453788fb11fa 0x94609088e71d0e 0x2dcc3be8cad0919 0x182c30a80671182) (w 0x23b414d826704ca 0x23d46038ea30d9a 0x3041cc867900aa 0x75c4198a1f13c2)) (q (w 0x23c408e82a318c6 0x214c1978251050a 0x239c0e4889303aa 0x1f6a02ac8c90242) (w 0x3e447e40c18bca 0x23ea07cc6770c2a 0x892090ca6f0e1a 0x48407c4251809a))))))) (q (q (q (q (q (q (w 0x29bc0ee88fa81f3 0x27f207cc8e701f2 0x23ec47380f90182 0xf6430140c194de) (w 0x239453788fb0626 0x6da07cc8f500aa 0x1242090c4d500ce 0x37dc43a83fb0e32)) (q (w 0x7440eb87931016 0xa14267868513e2 0x13dc33b82950a26 0x29bc47d83130cca) (w 0x6de26d805511ca 0x77630a8c970c61 0xa16060858b0f26 0x77606084b503b9))) (q (q (w 0xa14603826901f1 0x1a1406081b711e2 0x15447286650626 0x23ea134ca6f11f6) (w 0x9a46038a6f13f6 0x3040db828503ba 0xf646aa812683bb 0x3e2134ca6f11f6)) (q (w 0x19941348685180e 0x239453788fb0626 0x2b3c4ce40f980aa 0x1e4c30a82698d9a) (w 0x193433a80f90b16 0x3040db88f103ba 0x6346d2812681f3 0x23c405b80c1145a)))) (q (q (q (w 0x29bc47d88ef003e 0x37dc08d8892824f 0x49c0e88ad90392 0x199407c88ef1192) (w 0x29bc47d83130182 0xe1202ac05511ca 0x15454a40f9823e 0x317202ac0c1075e)) (q (w 0x2dd465f40c180ce 0x49e151836904f6 0x32220dbc9cf12e1 0x15cc31481dd8c2a) (w 0x344c2fb84bd0ac6 0x17542ec896f12a6 0x96c31742858d32 0x322430a84b50d9a))) (q (q (w 0x17dc5d385630ae6 0xcf214ac6991a26 0x1b3214dc0e706aa 0xcbe30a87fb13ca) (w 0x19d430785970441 0xdf655480548443 0x1eda1c2c5491c19 0xa140db43d98ac6)) (q (w 0x74444180db1bee 0x228408d831318ea 0x24240ea88610392 0x17744b041b79d0e) (w 0x95c46b41b7836e 0x1c7461f80550552 0x1c4c3888a5d0ea6 0xfee08d831302c2))))) (q (q (q (q (w 0x26720bec4bd02f9 0xe644848c7507f6 0x220c0e488a10702 0xebc539886103a2) (w 0x235a1fdc1b712f2 0xfec06482f50a7e 0x7441d78a730736 0x1b342b081dc87f7)) (q (w 0x3020eecc070706 0x774206c9530bb2 0x74444180db12c2 0x19841fd81d71082) (w 0x724450811b0626 0x7761d78a7310c2 0x46c18986610819 0x91c1ad8054881b))) (q (q (w 0x29746d2844f0e3a 0x175438988d712de 0x7444418df702c2 0x77408d83130cc2) (w 0x22840eb8841081a 0xebc53988610392 0x66a0eec1b712f2 0x99c751419b897a)) (q (w 0xa8c1adcd6318c6 0x109e0ee890911ae 0xb5402a82f50725 0x19c46b82a318c6) (w 0x19e421389530bb2 0x1a0433081dd1212 0xebc539886103a2 0x25c20eec1d71082)))) (q (q (q (w 0x7761fd81dd18d2 0x25e434c85731021 0xbd60ee891f0da6 0x1a642b18377182d) (w 0x305c31189d886ef 0x36d464485630d9a 0x9e434c838e8727 0xd1c50d82cc871f)) (q (w 0x78c43843fb8556 0x25bc087805505ae 0x193c1078971052a 0x322463f8a2b0bda) (w 0xbd41c9825b071e 0x77448f86d312f2 0xfee07383fa884f 0x1d944848883084e))) (q (q (w 0xe3c6448c7f0cf2 0xe0412d8a8d12c2 0x43c14482f50726 0x77448f86d312f2) (w 0x158c2b98c8885eb 0x23e41148db5071f 0x200c34242299882 0x2a3419d83b70ed6)) (q (w 0x25c41428661021e 0x247c3698979041e 0x267c207439383ba 0x2ed41db89530ed2) (w 0x1afc30b833b0bda 0x25bc34c84970d86 0x34d43424427852a 0x18bc4a985ed07ae)))))) (q (q (q (q (q (w 0x162c6448615176a 0x109c219c54f0ac6 0x235c3c4839312c2 0x198414a896f021e) (w 0xbd41078971050a 0x25e411488a10712 0xe4e0ee891f0da6 0xa544b7810f0865)) (q (w 0x83c4b882850cc2 0x77448f86d312f2 0x201c207442785ea 0x17b45da89530d0a) (w 0x109c24b86bf0c2e 0xa544b78699021e 0x83c4b882850cc2 0x1b4c4bc878905ea))) (q (q (w 0x1b9a213c1dd123e 0xac41778a03024a 0x7ac39687310df2 0x16942d1824b0042) (w 0x1ffc3ad899f14fa 0x1a142c9880b1002 0x348424b85ed04da 0x25cc21389610ade)) (q (w 0xa544b7810f126a 0x83c4b882850cc2 0x25e411488a10712 0xe4c0ee891f0da6) (w 0x2422092c8d700aa 0x15462081251d46 0x77448f86d312f2 0x31fc1c780dc824b)))) (q (q (q (w 0x247c36989790cf2 0x29746b5422983ba 0xa14330810f1c4e 0x1b4c4bc820f12e2) (w 0x49415581dd123e 0x21843b088a0821f 0x43c44181cd0382 0x25e410789710cc2)) (q (w 0x4940ee891f0da6 0xcac1bb8c88821f 0x1bd46f482471b6a 0x25842b78a8d19be) (w 0x1a641148909021e 0x77448f86d312f2 0x228420688408453 0x7040e78bb510c2))) (q (q (w 0x25845468e21039a 0x185c0c48909021e 0x49416182290476 0x25e4107897105ea) (w 0x43e0ee891f0da6 0x37d2092c36900a9 0x165c69841898cca 0x8a61968246841f)) (q (w 0x152136c56d0621 0x9bc4b6428590b2 0x11d4274429592f2 0xc460e8887e85eb) (w 0xbbc14082710471 0x15b451b423985e2 0xa0629880ff04e3 0x1662178c415087d))))) (q (q (q (q (w 0x358c0fc836d01c6 0xda625e8e870546 0x31e417e839f12d1 0x166201ac0350cfe) (w 0x105c668436d8912 0x1b3432a833486ef 0xda433f839916d6 0xcd625e851b06ee)) (q (w 0xe3e02a8ad91c31 0xe4e331866112e1 0x23521cfc29f0959 0x105646b840d803e) (w 0x1403b816b0765 0x21821d9c3e708b2 0x105200ac85f002a 0xece19a84bd0766))) (q (q (w 0x15b471588b904c1 0x12f422c83b30a4a 0x33aa1d9c335000a 0x242b084f5004a) (w 0x397a20bc3eb0a4a 0xee46ad44138826 0x7540e48b5f0c62 0xda400284bd0942)) (q (w 0x14941f584170826 0xda625e852519a2 0x16621f5c0e115bd 0xa8c6b180e303f2) (w 0xecc1b484151d0e 0x7c44040e3866a 0x7c58741f99106 0xe6450f8db51912)))) (q (q (q (w 0xf240cd80a6866b 0x36d4006800f02fa 0x66e2928399143e 0xda6026804b05f9) (w 0x66e071819b0669 0x52c2b483cb087d 0xf2421f433582a6 0x1044006800f0767)) (q (w 0x146c22f83351886 0x310c20843358cfe 0x19fc28d814b16ca 0x66c25e83348827) (w 0xe7c75140e381c6 0x9c629282708337 0xcd64b8801f12c9 0x38a20acc4f00a9))) (q (q (w 0xb9c02a40e38336 0xa8c68c838d033e 0x74442e887f11a6 0x22744a984bb03aa) (w 0x5ac10c8a668337 0x75c46982a3008a 0x38c0e4819b03aa 0x287c6da8ac0808b)) (q (w 0x11607180450732 0xc746f98d6f0f85 0x133c289867f1b22 0x66e1e0868c82d7) (w 0x36440b5897d1be6 0x75426785130cfe 0x141a022c0e3008a 0x31a43298d9b0782)))))))) (q (q (q (q (q (q (q (w 0x19fc1cc8b6b1be6 0x19fc16a8c6282d7 0x294a173c01f12a6 0x19540c686610602) (w 0xe645b58ea312ae 0xc6427d85ed17c2 0x234c15182e700aa 0x21740e8887f0406)) (q (w 0x7c4a98e8712be 0x754071804512a2 0x291c6888d52808b 0x6da071cb9d077a) (w 0x21c4b741b7810e 0xb9e351800e8407 0x33616680cd1c3d 0x21da166c3f30011))) (q (q (w 0xac441430183a2 0x1594004431d9102 0x99c2cc43c18aea 0xae407a82dc87e7) (w 0x854148822e882f 0x160c2038d8e884f 0x157c3808c010b02 0xc2415582e10002)) (q (w 0xbb402180d48867 0x38e206ac2ab05de 0x10cc3aa855707a6 0x2352176c4c50c7a) (w 0x3392219c8d307ae 0x37941c3443b8246 0x592221c4b70962 0x341c344458236)))) (q (q (q (w 0x30aa227c2e7070f 0xc2c4d544518712 0xeae1d5816488a7 0x109a15fc2bf05cd) (w 0x8ec10a8291040a 0x5843a5821c840b 0x22041aa82158616 0x15fa148c2c3071e)) (q (w 0x118c22c858f039a 0x135c0a4850a85cf 0x109e3388b62871f 0x58222cc11d18cd) (w 0x14043d88719132e 0x1014262866708b2 0x354222cc66f11b6 0x38402a82b515fe))) (q (q (w 0x116642884590192 0x35a1b3c36700a9 0x1104715445f99d2 0xf7c0f484548883) (w 0x20e0418d2887bf 0x13c222acc0b00a9 0x19940dc446d8ca6 0x198c08e80c08373)) (q (w 0xebc4cb854108eb 0x29bc470851311ae 0x136c4fa88511062 0x122e13e8c6888ef) (w 0x1ac0418e910442 0x75c23b406b9a52 0x234c53788e100d6 0x199408d80c08107))))) (q (q (q (q (w 0x29d44658d290443 0x20c43f28997143e 0x234c0ea885103ae 0x11d223bca6f11c2) (w 0x1f944cb88d700d6 0x75442881d71062 0x1ae53788e111a6 0x304694860f1599)) (q (w 0x444465829f0cca 0x133c283816b145a 0x11dc03586770b9e 0x75c41881d510a2) (w 0x29bc47089970106 0x198434b406b91a6 0x31a402a88db01c2 0x8844658399189e))) (q (q (w 0x634469899700ce 0x235400f88d7145a 0x1ae0358a6f11c2 0x20e104820b06b1) (w 0x150403581d71061 0x102035c61b075e 0x235c0dc8a2d0f2e 0x5f44cb801f06e6)) (q (w 0x10ac02288cb097a 0xebc2a081d510a2 0x29bc470806b03a2 0xcbc1838c068083) (w 0x106035804111aa 0x190c320859d1601 0x200450a880b0de6 0x1034470406b81c2)))) (q (q (q (w 0x21ca060c52f0a4a 0x37446738831039e 0x1ec43d48719142a 0x10144cb8123115a) (w 0x2354262866f11b6 0x2a042df416b91ae 0x1e9408e87191122 0xdcc2ad8b551392)) (q (w 0x5ac465845910e6 0x14cc46988d510a2 0x238c54580c10a4e 0x236c4cb88d7010e) (w 0x2a12060ca3f0cde 0x2834053816b8976 0x238436988e3007e 0x10446640a78182))) (q (q (w 0x1bf2053c0a7060f 0x95446c80550866 0x189c34c88d513de 0x34a433086851002) (w 0xa0c506860f11b6 0x1042f28c25119a 0x147c428851b132e 0x30447080a70a26)) (q (w 0x29e36983068083 0x238c043804111ad 0x10606088e1014e 0x29e30b844d0d91) (w 0x152060cd430bcd 0x118c3f440f781ee 0xa0e15c805484ab 0x15c41e089a10219)))))) (q (q (q (q (q (w 0x14a407e826c821b 0xae61d483d484db 0x152183c36f00a9 0xb5c02a41ef83de) (w 0xb6e16d805485af 0x15216cc2d900a9 0x3fc02a432f86ca 0xb7616e805481ff)) (q (w 0x42216fc2df00a9 0x40402a41098586 0x3c607880548203 0x152076c0ed00a9) (w 0x3ec02a40f581ea 0x41e083805481f7 0x1520fac1f500a9 0xadc02a42b5856a))) (q (q (w 0xd661af8054856f 0x1520fbc1f700a9 0xb0c10041fb83f6 0xd7e16183788403) (w 0x1521b2c37100a9 0x2bdc02a436f95da 0xdce57a805486e3 0x152160c2c30581)) (q (w 0x2e8c02a4379978a 0x10365d580548783 0x152219caff00a9 0x2aac02a444d9682) (w 0x11d6536805488b3 0x15223bcbaf00a9 0xb0c5f244919762 0x12966478054892f)))) (q (q (q (w 0x1520cac19500a9 0x27dc02a44ab93a2 0x136665c8054896f 0x152280cce300a9) (w 0x293c02a452f997a 0x14de58c80548a67 0x329a29ccd4b00a9 0x2ac402a453b8586)) (q (w 0x150662880548a7f 0x1522a1c77900a9 0x39bc02a45499772 0x157e4de80548a97) (w 0xd5a16ac2d500a9 0x60402a43578586 0xde01b80548303 0x1520e5c1cb00a9))) (q (q (w 0x250402a45698f8e 0x167652180548b17 0x152190c32100a9 0x288c02a435d86ba) (w 0xd061a080548b3f 0x2ba12bc25700a9 0x1c3c02a40af8586 0xbee16182fa8b4b)) (q (w 0x1522d3c96700a9 0x261402a45ab9372 0x16fe52280548b63 0x1522e4c2c313a9) (w 0x22f402a45cd9232 0x17861618a568bbb 0x1522f9ca5b00a9 0xb0c4e646039a62))))) (q (q (q (q (w 0xf6e1ed80548c1b 0x152018c03100a9 0x4c402a416382c6 0xe00180548263) (w 0x1521f8c2c307e1 0x13e402a4135826a 0x105e20b805489f3 0x250a093c12700a9)) (q (w 0xa0402a461b8586 0x15610780548503 0x432102c2c30409 0x1914580410d8586) (w 0x6600c801709ca 0x952107c10f12ed 0xaac6e142c38a3e 0x9de2cb827689cb))) (q (q (w 0x17e4319847d0b6d 0x103c5328c0e88fb 0x1b0436185ed0a9e 0x3400483908c3b) (w 0x1a8415b865c8723 0x189628d8ca08c47 0xd6615b835905b9 0x189e39681750db5)) (q (w 0x2ffa0c9c5470325 0x5fa2a3c0e706aa 0x2a8431d417f8af2 0x145461a463b98c2) (w 0x197c3e54515899e 0x554621850c8cbb 0x3a286c51b1b22 0x301c2b685610a2a)))) (q (q (q (w 0x241e583b28cbf 0x197c25e8515001a 0x146c60385610ada 0xffc61989b68767) (w 0x145628d85091396 0x1b1a0e1c24d0385 0x1432126c6770d3e 0x1436327865b0506)) (q (w 0x35843bd8dcd1859 0xac137464f8766 0x15b42b08c3884df 0x13e60a284f88cbf) (w 0x222a258c4b105cd 0x29840b041f983f2 0x297450a86de8ccf 0x207c51084e28ce7))) (q (q (w 0x1a4e3a786f30f46 0x204a1f2c3e51289 0x14ac41046a38ae2 0x134422183c700ea) (w 0x1bc1e54075878e 0x240c25e8449087e 0xfa41e3852b00ea 0x1d61f48e5e80df)) (q (w 0x3c11584a10c61 0x9c13181090402 0x193450585af1b9e 0x12f403783e90c96) (w 0x806234856d064a 0x369c013800f0795 0x121a013c5970532 0x2a4318422b897a))))))) (q (q (q (q (q (q (w 0x36c4037822b00fe 0x80401383e9097a 0x1d423483250ada 0x941f88dce804f) (w 0x11a401383e900ee 0x1c423440278766 0x9c002860d0c36 0xbc084402780de)) (q (w 0x13b427a865709a6 0x9e03783e9004e 0xf940388ddd0019 0x195c268853b079a) (w 0xfa4276810301e6 0x12cc178402f804e 0x15c4017406f801a 0xf2c72f4027804e))) (q (q (w 0xbe1f480270b62 0x13e03784b9009d 0x1be2cf86570955 0x1bc1f4804f005d) (w 0x10ec4844027804e 0xc94013402f8d0e 0x134c2688386804f 0x1be0918214809f)) (q (w 0x16da013c525004d 0xb6a03ac5fb03f6 0xdd422c407f81ea 0x3ce04389768153) (w 0x2a02081c1fb05b9 0x393c1f5420181c2 0x8ae40586f301c2 0x109a06ac0e101a9)))) (q (q (q (w 0xa66338851d0e72 0x17fa178c0e70ce5 0x194c283858f063e 0x1a61468068863f) (w 0xa6633784630531 0x350a192c1fb1d45 0x840f684c707a6 0x3841f584e309d2)) (q (w 0x2252010c801142a 0x2802021cab70086 0xb720f6c4110c2a 0x23142f543758192) (w 0x3744540859501be 0xf1e35b84e8870f 0x156c26280db03b5 0x15cc22741db84de))) (q (q (w 0x374214862315ca 0x6542af860f17c6 0x19dc63f85e5094a 0x21606d808487a7) (w 0xf967068a511431 0x1e9a0dcc3130371 0x2a14007800d0012 0xfc25e8677141a)) (q (w 0x11041e643e98a36 0x1dc4306864d09a6 0x90443e878f04e2 0x12dc09d8bcb007e) (w 0x15bc54685251a76 0x56c5a286990596 0x9c601581dc8277 0x4ee1f481b70275))))) (q (q (q (q (w 0xebc0438a7310c1 0x28345428dde87e3 0x75428d803f097a 0x1c6a09dc13b07e2) (w 0x6dc0794007800e 0x109e2b78bf287e3 0x109c293851301e5 0x6de2138513036e)) (q (w 0x7540db8a0d03fd 0xd5c45b84e4884f 0x10ee0e883d71096 0x114a21fca3f1301) (w 0x30944c483810cd2 0x38453d811b0d4e 0x109c0db82cb12d6 0x6dc1d1444194de))) (q (q (w 0x6e40e88e1a8887 0x110421385db0886 0x275c1914443836e 0x113e0db84430d4a) (w 0x17640f18e1712c9 0x386c44081b912ea 0x258c2208427089e 0x6dc1d181b70886)) (q (w 0xb4625a82d08887 0x20bc0338697143a 0x4ec2cd81d70392 0x1104332830b036e) (w 0x113e213844301c2 0x267c2d180f902b1 0x1ac0f48719142a 0x1a141f2880b1002)))) (q (q (q (w 0x229c4518beb07ae 0x72407086650616 0x4ec2478427089e 0x201207cc4410886) (w 0x5661c6808f0c22 0x4ec2ed8a1d05a2 0x3e40dc8441036e 0x1104213844301c2)) (q (w 0xc1429e8d7a81f3 0x7a462b85a309ba 0x47c2f6895500d6 0x21fc11c83231cba) (w 0xf941558947091e 0x267c50a880b0eb6 0x256418586851002 0x254407084410cca))) (q (q (w 0x1a941d78427036e 0x315a0f4c13b01f2 0x45460d89b11c96 0x1a5c30c80390032) (w 0x93c3798a1503d2 0x251c1f2880b1002 0xaac17080010d0a 0x2564332830b091e)) (q (w 0x3e44a880e10882 0xe621381b70276 0x9c401c86e302b1 0x6dc22080f912a2) (w 0x6344ce40398276 0xac4a984db184a 0x254c51f895d0276 0x22fa07cc13b0056)))))) (q (q (q (q (q (w 0x1cf4560808f811e 0x254c2678513007e 0x355c4ae4159810e 0x3e44a8415982b2) (w 0x3e601c813b02b2 0x158c095c2050255 0xa8c45f85db175a 0x266401c80f90082)) (q (w 0x10415188bf0276 0xe341ec8eb482b3 0x4ec15188bf02b2 0x3e402085d90072) (w 0x6de111820282b3 0xfc057808f1961 0x6dc0ea8c2d0a26 0x4ec2ed804102b2))) (q (q (w 0x102047c0f90072 0x175c35f89891052 0x21f44c08cef06d6 0x144c28b803f015e) (w 0x7542b78c2d0ef6 0x21f43378eb482b3 0xa640958988836f 0x23c2eb81b70ac6)) (q (w 0x22fc09d803901f2 0x23c21f80410546 0x22fc16683f68257 0x1afc13d81e50d36) (w 0x4ac51f85f70fbe 0xe407c808f02b2 0x29bc07940f98276 0x23e04780f90257)))) (q (q (q (w 0x1f7c1b0899d1849 0x4ac51f812b0072 0x386c1ab885e81f3 0x784362833b067a) (w 0x202c37985730bfa 0x23c332830d0d0a 0x2ec587412b81f2 0xf5c03585a28177)) (q (w 0x20044cf889d1146 0x1b1451d85ed0372 0x268c19d80e10276 0xc34342880b0de6) (w 0x56607c808f0cca 0x5642b181b90721 0x38407c808f0072 0x10ec43141598392))) (q (q (w 0x377c2b1869b1a26 0xe409d815910ba 0x267c50a880b0de6 0x199418686851002) (w 0x4ac05d80f9011e 0x23e0ea80f90072 0xfc05783bb08c9 0x7540ee84cf0a26)) (q (w 0x4ec07c808f010e 0xd745f740398072 0x75c1d5408f8082 0x217c189818910be) (w 0x28fc4b5808f03aa 0x4ec01c8125050e 0x23c08d83a2811f 0xfc2047c1d510be))))) (q (q (q (q (w 0xf22057c08f1aae 0x1dec28985ab1b22 0x192432980af185a 0xe4047856f0a66) (w 0x19244be831e811f 0x3c3d340af8ca6 0x2bc2fe8d910012 0x14cc36286490ca6)) (q (w 0xfc01c81250276 0x3c0aa8bc6815f 0xb6205dc00d0012 0x142a07cc283024a) (w 0x18c2095c1250fee 0x2e44bd812b0546 0x12d401c84d701f2 0xfc05785730176))) (q (q (w 0x2e6170813b03aa 0x118420f85c305b1 0xe409280b90216 0x2ec2bb808f09b6) (w 0x75401f80af0ae6 0xb7a05cc2e10276 0x49c31840f983ea 0x12d405c800712f6)) (q (w 0x75409d82e10176 0x2bc2b9803f0072 0x2b6c11a40af8392 0x115451a83410102) (w 0x2cd432a869d04ae 0x75c2c481cb0a66 0xe426d812503a2 0x2bc09d81d5011e)))) (q (q (q (w 0xc8402040af8082 0xe413882cb0276 0x2e6057808f09b6 0x78c420806716c1) (w 0x187432a82d703ae 0x2e40d583d70bae 0x7240e8802f063a 0x254c165866f12e2)) (q (w 0xac05781ff04e2 0x4940ea808f09b6 0xe6170813b0072 0x28a403285590761) (w 0x1e0c3d18167181e 0x1f3c3eb871914fa 0xf5c2c985d70fb2 0x11c513408f81b6))) (q (q (w 0x7cc020403b8076 0x1764013885c808f 0x102057c5b9059e 0x8640204037806e) (w 0x2de05b80408173 0x1b6a05dc5d7081d 0x2422085c115023e 0x10208ac907003e)) (q (w 0x19cc400407980f2 0x496537820e823f 0x102093c1f50081 0x3e4020412b846e) (w 0x1042f987b281f3 0x4ee2ec85db0fd6 0x1020acc1ef0081 0x86c020406d80da))))))))) (q (q (q (q (q (q (q (q (w 0x6ae52380408313 0xb6a0e5c1f70081 0xce20eec0ed0506 0x8b402041e1856e) (w 0x7a632a82d883cb 0x1f0a0f7c1591339 0xb54020413b8276 0x7d61da83f883e7)) (q (w 0x34620fbc5fb0c5d 0x1020ffc0410546 0x2a7c02042038466 0x344424e8630840b) (w 0x86673c860f13f2 0x25c210dc29f04d5 0xb843348c770cde 0x24ac18d81608447))) (q (q (w 0x211c00f883e845b 0x203c02042339082 0x85c0204237856a 0x8e60ac836e842f) (w 0x93e5f6821914a9 0x95e74380390fcd 0x1f32138c0870f95 0x18a138c2710cba)) (q (w 0x2b04031c3cd0796 0x116c233827109e6 0x1eca13dc7cb08c2 0xf241e785db142e) (w 0x1fc40708df6850f 0x4443f5851f0cc2 0x19dc6468dad0f4e 0x13cc1e683cb0d32)))) (q (q (q (w 0x1f14230845b08ce 0xc5c13d828704e2 0x95e3e582570f92 0x13cc12b8a3f10f9) (w 0x116c3e5846704e2 0x19ac111425788c2 0x9ee5aa826e8447 0x2252143c6790571)) (q (w 0x19dc12a42998cca 0xa7e184870484ab 0xb0a113c4d7044d 0xc3c22242b98cee) (w 0xb3633b89e68587 0x76a021c6650085 0x1c7c13741db861e 0xb4633588ae859f))) (q (q (w 0xe12097c20b025d 0x3a41ef42d58cca 0xb662a3826e81d3 0xfea182c5d50901) (w 0x1af4054431d8612 0xbb6176826e8153 0xf200cc0df0031 0x8a40f4403d8b26)) (q (w 0xb120f4c6550866 0xf5c13785d7098a 0xa7614e80408453 0x1020f8c1f10081) (w 0xa9402042a38546 0xa4e1498040854b 0x10203dc07b0081 0x1cc020407d80fa))))) (q (q (q (q (w 0x1c6038804080e7 0x102108c2110081 0x1dc02042138426 0x8be117804080ef) (w 0x63a020c2350081 0x19a4059418f8bbe 0x95c01c83d28167 0x116c230846709e6)) (q (w 0x1f9a11ac2710f96 0xf341e782350bba 0xf3c50b87cb04ae 0x13b211ac7cb0792) (w 0x23a42898109021a 0x95e0e585b2821b 0xd2400881bf0f91 0xaac070894706aa))) (q (q (w 0x4343f387c50cca 0x95c09f81510fe2 0xf2c11a83c9079e 0x43644d8461079a) (w 0x1f0c2ec8e790fd5 0x4341e583c90e0e 0x4fe51f894a821b 0x147c0aa410d821a)) (q (w 0x19dc7518c8d0a0e 0x544023864682a3 0x6b41e683cb0792 0x1143f3410d821a) (w 0x54618d83130f92 0xf241e587070f85 0x2be057885e82ab 0x6fe47f82170f91)))) (q (q (q (w 0x3812138c6d30469 0xb162c98bc314fe 0x1f2218fc6d31295 0xc8611a86d303aa) (w 0xc86190837f1295 0xc8e3d985db02a9 0x1f9c3f580b91909 0x19dc3428e0d0cc2)) (q (w 0xc843f88319079e 0x1f0a19cc10d0646 0x198451487eb18da 0x172a1a0c3cf0c6e) (w 0xd761e7860f0796 0xf5c05d83c70bd1 0xd864cf8a1501c2 0x8ac2d083c70af5))) (q (q (w 0x200450a831901c2 0x168c1eb81548457 0x28544cf83410456 0xc8c19c880100d6) (w 0x1fc407082350632 0x4fc08687b30642 0x1ac28b87c480d7 0x434138894a821b)) (q (w 0x74417d846c821b 0xc841e489cb1b5a 0x1ac3e28513099e 0x66a09fc10d0f92) (w 0x144c1d984cf0cee 0x1f1408687c9027e 0x13c2035c32100d6 0x1bc3f3410d9a3a)))))) (q (q (q (q (q (w 0x11b406c835516d2 0x8d40e881090022 0x1f3419087f10792 0x4344a5413f80d6) (w 0xf2411a81090da6 0x42609f87c90642 0xf240848d1d11ed 0x8d409f87c9063e)) (q (w 0x4360e487c88213 0x424293894b04e2 0x1fac10c87b2827f 0x1f0c6f385d90bb6) (w 0x1f3433183210fe2 0x35d4405419b80d6 0x4fc44d811d0336 0x1ac3e682710f92))) (q (q (w 0x149c4a583190a4a 0x4fe19087f10212 0x4fc06483c90aa5 0xd72084c1090b12) (w 0x7c3e6413f8cea 0x1ae08487c500d6 0x1ac084ca6f1295 0x1f24031813a80d7)) (q (w 0xc843f88c5d0da6 0x424332823500d6 0x66e28d89ca80c7 0x1b2c307865310d2) (w 0x18c08886770d9a 0x9c408440638702 0x26a408d889b021a 0x18e03183210fe2)))) (q (q (q (w 0x173c05983d70f89 0x202c40081110eb6 0x1a1434b8c5d0f66 0x82410585d904ae) (w 0xf3c1e48795077e 0x199403583210fe2 0x174a059c0630212 0x2cc3f5860f0796)) (q (w 0x18c10383cf0cee 0x10543e4406382aa 0x42403582350da6 0x1fe2031c0630fce) (w 0x1f240aa806703ae 0x1fc411a80630da6 0x1e9a031c1090642 0xc4c3f3867f0a26))) (q (q (w 0x2ce19087f10212 0x4441ff83cd0a21 0x1c643c0815f086a 0x156c27487a50f42) (w 0x1fe4008806701b6 0x19fc11a81d703a2 0x10ac09d83130fce 0x1f141eb831b0f92)) (q (w 0x95c3d981510166 0xc843f8810900c6 0x461e483cf00d6 0x443e6801f0211) (w 0x175409f87ea80c7 0x316406b40b38212 0x48c45684fd0996 0x164c53e8405134e))))) (q (q (q (q (w 0x132c4c987f2821b 0x101453e80d7060a 0x125409dc9a71566 0x187c0868243086e) (w 0x267c1df840519d2 0x20243c18a7d1002 0x1ffc09f87eb0b26 0xc843f880b30d0a)) (q (w 0x443e68663046a 0x1141a5410d8212 0xffc2928e5e82a3 0x1f0c03187c50792) (w 0x4fc3f582e3021a 0xc843f880b30d0a 0x42400887cd0cc6 0x18c0a887e680c7))) (q (q (w 0x1ecc0848235021a 0xde40e4815680c7 0xc4c18d87e70f92 0x1ac19087f100c6) (w 0x1ac12b80110212 0x792031c3c9079e 0x11c0f240b38172 0x12f4312410d853a)) (q (w 0x223421687aa82a3 0x56c2f081cf0d2e 0x1c6410088491002 0x8320aacde71016) (w 0x190c157805f0b8a 0x24ac1168e270d2e 0x1c640ad85e1129a 0x1ffc53e880b0de6)))) (q (q (q (w 0x86618c86610d0a 0x19c115c1cf1091 0x19840ad85e10d2e 0x86610c888d0632) (w 0x202c37980190121 0x20243c18801142a 0xf442da86ce8033 0x8b618382dc8123)) (q (w 0x8d644582451711 0x91a138c29d0255 0x376218fc29d0526 0x1f422343238692) (w 0x156c1eb863a8673 0x17e41f785b68683 0x211c15286328697 0x7fe25d81fe86bb))) (q (q (w 0xbf21b5c08710d9 0x17420a9c21702a6 0x36f21bcc7490ea6 0xbea0c4c41b0312) (w 0xfd45a442fb9ade 0x3e607d80f8870b 0xe460958a690405 0xbf418183330081)) (q (w 0xbf410882468667 0x84651783e10576 0x283c15e82170211 0x72c29f41099426) (w 0x10605c80408577 0x79217ec34309fd 0x80a1d1c3030096 0x85c03883338666))))))) (q (q (q (q (q (q (w 0xec624e845c8757 0xe6415a85cd01c5 0x6ae1cc81aa81c7 0x1afc22c847f014d) (w 0xeee34c85fd1c22 0x6e21dfc6170499 0x23fc42b889701b6 0x272c6f981390292)) (q (w 0x7c40f2414989ae 0x3af44268d3e878f 0x31521e4c5930176 0x13544e08145084a) (w 0x379c2bc811e8797 0x17ec4df43cd8d02 0x3462a8a2d0096 0x188400580051492))) (q (q (w 0x54e1cc81528017 0x81603882170409 0x4aa0c4c60f0311 0x84c026824702b2) (w 0x185424f86308427 0x26740ac822e879f 0xdf40d583bd044a 0x9c45a41ab8546)) (q (w 0x7bc16f43d39496 0x122c20041ef877a 0x34007801087b3 0x462b985630012) (w 0x43c33b8a0d01ba 0x22fc29640dd810e 0x194418f85af1b42 0x17dc51d8d13065a)))) (q (q (q (w 0x4d609a84f887bf 0x164431584990c61 0x184c1ec82931b7a 0x22ec75143ef8916) (w 0xfde25d8c3887e3 0x36821fcc31f0c5d 0x2a60e580a90f22 0xae42c78bf307d9)) (q (w 0xa7c10c43ed8a3e 0x21240e7888d02aa 0x1c6437985e11502 0x198418b84971016) (w 0x55636980dd10da 0x8662fd829d0c65 0x22640dc82a906e9 0x2f5448a88ab1386))) (q (q (w 0x19dc10c8ea3059a 0xfee0e580dd0da6 0x13043dc81211091 0xfea090c4a70976) (w 0xc6c342880b0eb6 0x8ac44643fb8cc2 0x1b4c4a68085070e 0x2854405871901ba)) (q (w 0x2ec12987ff14fa 0x20044cf85931c0a 0x1b3c330831b0d0a 0x1b4c4af83fb1306) (w 0x12d4090408581ba 0xc6c34280850243 0x19841f6886d02aa 0x28f44c5895f116a))))) (q (q (q (q (w 0x21606e86770da6 0xae42c78bf307ed 0x46c44b41558a3e 0x86475182cd11fe) (w 0x13042b3422b82c2 0x1c641b089210456 0x3846f3880b1002 0x198406e892b0632)) (q (w 0x86475143878bb2 0x8b21fbc1a707db 0x23fc75182b5064a 0x9d40e788370442) (w 0x8ac06480db10f2 0xfdc342880b0e32 0x8ec1b8836e8443 0x6c55f80888457))) (q (q (w 0x36c0d081a302f2 0x33a475e8c610d66 0x29f43c087d5109a 0x1e943cd87a10e46) (w 0x156c0ec8c0f0142 0x56411585930332 0x69c2978ea3112e 0x3744958925122e)) (q (w 0x28642b85d90cc2 0x318442686b10f31 0x24e453e8783007a 0x202438c8a15133e) (w 0x1a1440588010ffe 0x2b2c49085930142 0x37449589250442 0x215c1c385d90cc2)))) (q (q (q (w 0x38fc16d403d9236 0x7ec30180750cb2 0x102420187988143 0x29f463089dd0d62) (w 0x1df450a899f1272 0x2b2c49084390efe 0x185c19b82470142 0x934033862d0c16)) (q (w 0x130461c883709aa 0xf425384b50976 0x17640aa8857070e 0x246c49589230cc2) (w 0x19dc042891d124a 0x204c178403d81ba 0x125c40081cd111a 0x22d42a78003062e))) (q (q (w 0x374369898b0cc2 0x1a5c02f8116810b 0x13a409982c707ae 0x1bcc2f083cd07d6) (w 0x1a144008a151016 0x1b4c06e886d0636 0x10e430381ea8143 0x324412983c908de)) (q (w 0x1b3c49887d11a0a 0x28544af894d1306 0x4841fd4117933e 0x29f43c180a1022e) (w 0x1a1440087ff1012 0x1984042886d0636 0x28f44c5895f116a 0x153c06e86770da6)))))) (q (q (q (q (q (w 0x394c4994085807a 0xc3447f8ded028a 0x47c34240a18a3e 0x5ec1aa80e70142) (w 0x176433080dd1256 0xb9a050c91b1246 0x72c2db4117896a 0x6c0bc80c0823f)) (q (w 0x318435981a30342 0x1e043ea884d1d7a 0x1e6c3d0872314fa 0x6e2c984e90f4a) (w 0x29c1d682b70899 0x32414284f90d96 0x47c56589210036 0x246c49289170cee))) (q (q (w 0x29e0e288971256 0x30633b82f31685 0x12ec2418489014d 0x372461c80a108d6) (w 0x147c15c811702f6 0x247406e803d0a9e 0x246c49185d90cc2 0x123c01040a1810a)) (q (w 0xd4c1b088791b92 0x379c1e6880106aa 0x245c2a7831901c2 0x862ec8661124a) (w 0x1e8400d87d519d1 0x24842c980db181e 0x246c49289171596 0x12ec71f80748037)))) (q (q (q (w 0x8ac00d83f70a7e 0x14bc751889702b2 0x247406e892b034e 0x6e48d85d90cc2) (w 0xaa43228b3705b9 0x225c1c089c3187e 0x3a8c1668bd511fe 0x29e33b81cb0432)) (q (w 0x37449580210a9e 0x200450a880b0eb6 0x198442b85d90d0a 0xec20484ea823f) (w 0x164c49c884d0f32 0x19844928acb1242 0xee50a891b0bb2 0x12ec12a8dc90afd))) (q (q (w 0xec08f8587096a 0x1ffc4048a7d0f06 0x8400d86851002 0x19842ec80a110ae) (w 0x247448d892b1246 0x37401e854f010a 0x15fc1e583908037 0x29246758c7107ce)) (q (w 0x146c19c807d0832 0x12c40e68143097a 0x6c6c680218a36 0x1044284403b81ba) (w 0x204c08885750aca 0x153c28d83cd1bee 0xf618d80dd1b1a 0xb3448a87611155))))) (q (q (q (q (w 0x86452540859d46 0x12f42f0803d010a 0x1b4c4c5866110da 0xdd40dc403d81ba) (w 0x143448a88ab1386 0x151475182cd17aa 0x12f433b81cb0432 0x208a042c0dd10da)) (q (w 0x15943dc84110c2a 0x1452050cd8d0aea 0x260c0888a7d0b26 0x1a140428df70ffe) (w 0x28444680db0cc2 0x22aa042c0dd10da 0xb345ea8915072e 0x21452582191d46))) (q (q (w 0xf4050888d01b6 0x28f44c5886d0636 0x153c25e86770da6 0xec06e801b1b1a) (w 0x21e42878dc8807b 0xf346fb83550222 0x21607083190a9e 0x2f5447f8397112d)) (q (w 0xa5c10c8ea3059a 0x19dc18c80e1010a 0x24ac6c6854f097a 0x216491866101ba) (w 0x20043ad8a15014d 0x12f41fb86851016 0x215c3308d8d0a9e 0x13a430581908143)))) (q (q (q (w 0x1dc67583d102ba 0x21e406d814900c6 0x10746e483ff0832 0x153c25e851b1162) (w 0x247433080dd1b1a 0x247442b80a11242 0x270c1ba8c2a8143 0x23fc28688970702)) (q (w 0x151475182cd17aa 0x1a0c14b81cb0432 0x248c42b80850142 0x153c01d803d123a) (w 0x19dc00d84bd1b1a 0xa5436982308037 0x6e06e86810036 0x9e41fa836d0761))) (q (q (w 0xee3af83ad1692 0xf60ec808b0c61 0x1a2c0b4803b00c5 0x2fcc26782f30286) (w 0x144c2e78db5037a 0x1a3425086c70d42 0x15c4350803d0cee 0x36d45f986c7037a)) (q (w 0x1a34060849d0942 0x133c28983b30b9e 0xee00d80dd0cee 0x12ec218804f1a8d) (w 0xf65f9858f094e 0x245414481f71d45 0xe0445586af076e 0x12d46da8615038a)))))))) (q (q (q (q (q (q (w 0x15842b686a30f72 0x262c2028529007a 0x1e0c405876f062e 0xc08784971012) (w 0x37401d83930da6 0x18d419340858036 0x11cc10682ad02ee 0x22ac146873b0e8a)) (q (w 0xc140e283b70fe6 0x1a8c3dc8331091e 0xf42b0856d0ae2 0x74c36688490702) (w 0x10144c8801b0a52 0x202c3ad876f062e 0x164c4048783134e 0x1ef43058bc304e6))) (q (q (w 0x1ffc53e80851306 0xe4c00188b5092e 0x262c4af803b021e 0x23fa001c0dd0da6) (w 0x1bcc19e823d1d46 0x13bc3c280c9034a 0x1a7c027854d007a 0x2fcc2c784bb1872)) (q (w 0x12ec61c816306aa 0x2fcc2c7817b038a 0x374495891b0a52 0x1abc1f688fe807b) (w 0x72c4e182de810b 0xec087808501fe 0x225c1c089230bb2 0x117a042c01b038a)))) (q (q (q (w 0x29f435d87d30b02 0x17b435c88151036 0x1b1c1fc86550d22 0x1abc47f86790742) (w 0x17640ad80c506aa 0x24842c983811236 0xad4226408b9246 0x22c20680ff03ea)) (q (w 0x7144db8897010a 0x12d46da861510f2 0x197c2b68571091e 0x6c294803d0a9e) (w 0x43c20280dd1256 0x246c49185d90076 0xf7421b40038006 0x3a8c10c84a70982))) (q (q (w 0x20240828783122a 0x43c20283931bce 0x374369898b0076 0x414342403d8636) (w 0xec0878393010b 0xc6c06e86d31316 0xc6c08e8c5c8117 0x2f6c6da85348143)) (q (w 0x29e14383a911be 0x19c10c84c11091 0x17ec05388ab0142 0xe4c00d8ea303f6) (w 0x374369803b021e 0x33c4455403d807a 0x90c3de8d2d0c16 0x202c3ff871914fa))))) (q (q (q (q (w 0xf44c186850b26 0x253401d8393021e 0x22c48a831b1316 0x22d41b586d301ba) (w 0xc06e86d312be 0x20da01ec03b021e 0x129c260843700ce 0x1e0c47f8ea30432)) (q (w 0xc646f38809020a 0x101400188570726 0x248c2ec803b021e 0x212045c03d1236) (w 0x2162ec88ff034e 0x1a7c03387bf1abd 0x12ec2608c39106e 0x47410c84a7096a))) (q (q (w 0x22c0fd80a7112e 0x19e42ec84050036 0x215c0428ea30bf6 0xe4c001891b1246) (w 0x22e01e803b021e 0x187c21b84790275 0x29f4121878319d2 0x1ffc404899f134e)) (q (w 0x164c2ec84051002 0x18c0df83a28143 0xa740ac810701ea 0x2846f382b50866) (w 0x6c751808b1242 0x19e417085d9122e 0x248c42b892b010a 0xe4c001803d1236)))) (q (q (q (w 0xe06e803b021e 0xe0c2b088b10f71 0xc01386d3180e 0x197a01dc01b01ba) (w 0xc0138c071162 0xe01d801b01ba 0x6e21e893b0f71 0xc7c2e58acd15a5)) (q (w 0x194433a860f07de 0x1b3c4c18bf70d42 0xa546d6860f0036 0x29d4369895f12da) (w 0x170201dc0dd0006 0x6c211849d04fa 0x29d439a8e791d22 0x6e30786cd1b5a))) (q (q (w 0x12ec2c785130cd9 0x183c53a87b90ada 0x36b4328803b0cea 0x22c406e80030da6) (w 0x37400186d30036 0x2b3c05a86c68037 0x183c00d84bd149a 0x2d200dc0030cea)) (q (w 0xee3078c5f159e 0xe00d84210005 0x276a00dc0250101 0x21b448a85e10372) (w 0xc1d780dd12da 0x87435a8050807b 0x35b42d4405181c2 0x1ac405d40859c1a)))))) (q (q (q (q (w 0x1984048857a8117 0x2464c5896d10da 0x150412081e90d8d 0x1a3406082f30942) (w 0x29e33b84cf0a26 0x1a3436684a10181 0xf205ac4cf0a26 0x37445a800303aa)) (q (w 0x3c006806a807b 0x21341e240db8012 0x1d6c53e87831406 0x20043ff88091af6) (w 0xf5c2c980e91016 0x218c33082ab1c1a 0x219c42f886510aa 0xd846b540e98376))) (q (q (w 0x241c486890b0cc2 0x221c1b08884823f 0x1bcc38e81d11102 0x47c706880b1002) (w 0x36c23581ff01d2 0x1a7c060851f0376 0x19dc36586530d22 0x3a66da803d0006)) (q (w 0x101434282e310bd 0xe4c19a8115003e 0x7540dd80e9021e 0x28b419a40e98006) (w 0xc07485d9031a 0x9ac046887e81d3 0x18040f1833b06aa 0x63406d83e5128e)))) (q (q (w 0x19dc3658a2d0d3e 0x7c07082ab021e 0x2544482885d0cc2 0x36d40ea80e912ae) (w 0x23601e80030546 0x202c379829b1d09 0xf442f88551c1a 0x754046899d031a)) (q (w 0xcec10d40e98006 0x20041e8802d182a 0x11c2fd86850b6e 0x34c486811f0cc2) (w 0x16c1bb120e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,1572985),(3,819742003801809029),(4,119860593524869),(5,4848082743838955653200953147400327),(6,119860593524871),(7,119860593524883),(8,139103053734094),(10,7896161337179810766872),(12,7646725937797218315653688108195845),(13,7379382258550462029958),(15,8120885333),(16,76170813133409273777823897),(17,126034243265919892595023877),(19,15369674953),(21,16979255381),(22,172125799939119010195103540711891718350461094674735129),(23,963870386418819095),(24,127008962437172),(26,76170259604968678054133910),(27,125906699345972),(28,16980123703),(29,16846217424),(30,69521056948148419750207541),(31,16980336856),(32,127005875372168),(33,93696215411453565665189895),(34,106115153993800),(35,15369347237),(36,128450951049373550557331463),(39,117112150016204),(40,462835196825877699008635253970092163276806),(42,127008962355252),(48,17614360255194815450199046304487841801),(49,9798992004),(52,1460496919194958493049315842375684),(53,80273342496821),(54,10268778631),(55,3210003715043230949396),(56,13490004103),(57,10268778629),(58,125907236134964),(59,13490004101),(60,10268844169),(61,13490069641),(62,13490135177),(63,959364588171845684),(65,17614360242809067532637432951517421589),(66,299617156655942678834852388889),(67,2072663),(68,1207024624592855044),(69,107599010095646717134938185),(70,69521056948152821689032757),(71,59318949502366034511406226080591487001),(72,23021282588992480133749109151187056350780333719605),(77,124825944802264998271033414),(78,8486403079601895841820),(79,131402243891334),(80,62642404902177240042946160542473437209),(82,136352394838044),(83,8486470664937690112052),(84,9335083947121696170036),(87,5608355191693888880664),(88,1071983717189468310),(89,1040432131049029768),(90,9076834030391190421694),(91,231),(92,15503646887),(93,13134568225872584286281),(94,9335160511064878801074),(96,8486475169637500305608),(97,9150454324015550668885),(98,548888),(102,51177306242105847413077436796690964486),(106,51509978373950099690533264473370902549),(107,7261357684284088551168453196193858),(109,119860593524789),(110,2072697),(113,106115490046004),(114,139100905988253),(116,69521056948148419548323864),(117,15717068780756244143063044),(118,84122639949876),(120,86321663205428),(121,139104865665144),(122,117107988783156),(123,86321931657268),(124,103364361756724),(125,84122639835188),(127,117108257234996),(128,86321663090740),(129,8449455560357066211380),(130,933438225492907840120163852313),(131,117107988668468),(132,824246153050620024),(133,14351864157159685283844),(134,125905692573832),(135,14362288214),(137,14647012049144898576388),(138,963886880704634934),(139,1135025867581939865),(146,1753174),(147,11074052148),(149,11812503688),(151,31435871780660140451487751),(152,968374536339898420),(154,9076766467598673190964),(159,127003392000132),(167,11474424317879643684914),(168,127008023060616),(169,118210453495943),(172,11611185204),(174,1135037963283595461),(177,120410818682932),(181,16980312269),(182,792353564936710433623025090616),(183,138554371768461),(190,15503794369),(191,693321382484570627563529117716),(192,783720903834050612),(193,120410818732189),(194,120960977182867),(195,127008962699465),(196,15503794311),(198,954873083776147561),(199,446468910548306231335276140221728647487506),(201,995397782834741403),(202,139102650622004),(203,257522661221262925469661315097),(205,118211594494102),(206,84627500849889521961213969),(207,36573843357952170841579545),(213,1035934028845334580),(218,139103053660244),(219,981897982155620454),(221,819738703185780789),(225,13134550210374361554989),(229,15369281588),(237,3210116310531607601177),(238,90170222338100),(239,139102651064468),(240,9224227824150619832372),(242,96768164659336),(243,107598382910851810972770309),(244,138000387440692),(245,1315079681447600132),(246,8043753311868269723849),(247,869298093987889204),(248,11611185285),(249,1107991623890296884),(251,1071982619355644077),(252,1117010369560412188),(254,584371778990724007074964283556),(255,15369609409),(256,84627943648310135533805585),(257,11141415048),(258,110513872101511),(263,16644751446),(264,12282331286),(265,837766298922442804),(266,2213857015963387609108),(267,12282290311),(268,15369633965),(271,37782141979262745380798493),(273,14362271799),(275,8486470661089399333011),(276,3800484190580992712726),(279,11812520100),(280,1117010369560707136),(281,1117010369560313872),(282,47192624274229454968167250124931039263),(283,118209782014004),(284,103366375350324),(287,15237474523479968129046),(289,68623504908040331697814292930874253321),(290,9150287705672744869909),(291,12483674284),(295,64684910916306936429092918),(296,1035927981531652233),(298,1035948325315731656),(299,125909249589300),(300,93091900048575593386844185),(301,12819341489),(304,1035945575865442438),(308,15973613761),(310,117111746928773),(311,8322211925),(312,11611177096),(315,1040457421494190213),(317,1531271707766267929),(320,959379434061897780),(321,12013690932),(322,1130509070056456244),(325,841862098273161452778913701970),(328,524933729376030558131255975958),(329,1450159),(330,138552828133500),(332,11437526295343385714710),(334,1450157),(335,11363577191111229612061),(336,9298185948227756982471),(337,1581233),(338,1450129),(339,126033652947598134902956057),(346,12282388532),(347,12550823988),(348,1035948325248499865),(349,125906363514932),(351,9076816011044274528403),(352,100067571884085),(353,10330469445491778330632),(354,257522661737848336671320621092),(356,8486466154740925726854),(357,1139547059529613432),(358,14429814943),(359,31133049971391630768594973),(360,215427259092146402988661194777),(362,36573843245363831035568166),(363,103366039732276),(364,215427258796971475661654056989),(365,97867541938228),(366,846774597487591476),(367,103365100077108),(372,1022571721747150195295640870967),(373,124824800923965350285336598),(374,2150150845246279905318837460312095),(377,118761685926023),(378,901323111316264702221071253524),(379,136350113136656),(381,4462664967283387007182228157538357),(382,11363757331797856657428),(384,106115086336028),(387,103915459944500),(392,109964115378204),(398,25692072022793869228113949),(399,1523889),(400,84122438516868),(401,11363757335096324431892),(407,106115557072948),(409,1107986124788383880),(412,972891882211819673),(416,20771378191899166632367094494142898196),(418,136349710483520),(421,125908377247908),(424,1139547058119573558),(427,702645110458195989),(428,842263300809064500),(429,110513872101552),(430,1117022463919587344),(431,1135012671898484789),(432,8458074320866134392080423404871705),(433,1035937873579024485),(434,139100905906228),(435,106115556941876),(436,104465886683271),(438,1135037413527888044),(439,103366375276596),(441,103915527053364),(443,8523368657784785150085),(444,93393873289595715106103321),(446,106115557081140),(447,2039961),(450,8449581681490282053765),(453,126035128804232467466305562),(454,1035953272043544681),(455,1108004270018650259),(456,1035927980860309638),(457,126458199482487),(463,112713432309933),(466,137455463948487),(469,1107996021533884551),(472,129756265242800),(473,14430150857),(474,65289890352962715876794501),(477,139104731373620),(479,14698602671),(480,103363288014900),(481,12544240881519320178708),(483,792728653314195589),(487,118761685901488),(489,9298194958170220077161),(490,16510574782),(492,135255434215599),(493,1031441424602669108),(495,1139536614571802824),(496,12819292332),(500,16980304073),(504,139102986404023),(505,1135037413527748797),(510,1026937276964839556),(521,968386083561070739),(522,12953509940),(523,959370085729984564),(526,68916926151808524284928198),(532,15436906723),(535,1040449724912705683),(542,127008962699471),(549,1117014217448464504),(550,76169411045731338307141684),(552,227806659300505742851426164756),(554,103366039478324),(555,15053020595190753755202),(556,139100905914420),(568,68916741666347340694462600),(570,1031422181135917108),(571,124807187562548),(573,130567973429475023482552332),(574,125907840139428),(578,8744747601617900642452),(584,124805576818740),(585,20771276772418671401920988722940264456),(586,108203214755541699263078479),(593,14647043593583743614985),(598,112713432170669),(599,127007083143303),(607,972888033585143944),(614,36875853451928594498764819),(620,1107989422853562420),(623,136349978918942),(637,37783396461458491978260505),(640,959364588843016244),(641,7895918115861831000198),(642,13208413752811003355174),(644,118761685827734),(647,118211393167510),(651,16711868629),(657,16711868569),(663,118209782210612),(666,1031444175731146949),(667,1031422181739896884),(668,959364588171894836),(673,1031424930250530868),(674,125907840344228),(676,9335183005420361007156),(677,100616455241780),(686,126035128835749417312296977),(687,1139516270854783028),(692,783716505653289012),(702,12618036868861838114889),(706,18135953568266266228195336),(709,9113723013288842002484),(716,1135037413527748780),(718,103364630306868),(722,125908376657972),(723,959370086669557812),(726,108205022599515166208704582),(735,117110606028852),(737,118761685827763),(739,13490323631),(740,37887379407770423859072113561675268149),(742,106115154108468),(743,14430150806),(744,93696104744499372399779865),(753,139101979730077),(755,881501563393400308432514744324),(756,1032472521277227706945060118553),(762,136903425425432),(769,125909249400884),(770,954875284611965063),(772,53803323994527478711566364),(774,702645114753835061),(780,36574359943347428240072726),(783,99135754586070623149301765),(787,88556251396616849887117316),(790,120960977617050),(798,11437373174605322559519),(803,125907236135076),(807,139102651064508),(819,18135953568273962809606164),(823,2040039),(825,126033911278573611454472212),(837,118211795673241),(838,135254360367302),(841,93394131737687874129592340),(855,36573843357957120254713887),(870,1949886),(875,127008962617545),(877,1751936540138848260),(882,124824173590529663033212935),(884,1842008532686258180),(886,129659876868988179732037639),(887,26297272838393479106338836),(889,3547445),(891,15237560108916392214578),(892,1751958533056086060),(893,14352044320389790793794),(901,257515709381282300086771171336),(907,3514649),(908,3547417),(910,93091900341310668878880793),(912,262470492037476332793191841836),(913,3547421),(914,3383583),(916,3514655),(917,9150337241971252297848),(919,3252517),(921,31435871731103500307996679),(923,9150485859658302169097),(927,1783483730447679532),(928,122407650373614628820762655),(929,1819512527466643500),(936,423330872712768308349770304171725834862612),(937,3383607),(941,3547447),(942,711652309847171095),(944,35666447917888307183476761),(945,9150553435095270719608),(954,4989943235028163120981304092057673),(955,1076477972511776935),(960,3481929),(966,3219821),(972,6896281736338326593711902633959430),(977,3514709),(982,262474421489161483201370275844),(986,139103590449316),(990,13208364209366677250121),(1002,3481957),(1007,1139547059999326328),(1021,13893181616),(1030,26296534901074886576562205),(1035,3121473),(1038,1117014217918627960),(1052,136347495432216),(1053,1108003720128938137),(1057,110514207400072),(1063,93694961046367352297766943),(1076,8486470657790193090694),(1086,1117012568181407864),(1092,1035942826683719814),(1100,93696104744499372198453273),(1112,16913301711),(1120,124825649627337670324174870),(1123,1022569908321486752807813324855),(1127,12618104421206980812825),(1128,118761216123077),(1135,16778715295),(1141,9150409303414520447096),(1152,136347764326487),(1159,8449626715836416032917),(1160,1433759),(1175,108202919607636519910301769),(1177,972895729294295190),(1180,15385147564608570695757),(1181,15973785805),(1182,9150490364358582894712),(1183,14942159953224739758086),(1189,1116972980930379896),(1230,12953575596),(1231,3416421),(1235,3383639),(1241,130857387319462),(1242,10330568525234946908180),(1243,1949907),(1249,13960208573),(1250,93694961032856553415680031),(1252,31133234447846165530722324),(1263,119307280253000),(1268,136350113136704),(1269,136347495432222),(1271,16980418780),(1279,15503556767),(1282,136349710483484),(1286,16980304079),(1290,3416405),(1295,14698422455),(1302,14429986988),(1304,9224480048822248685746),(1308,118209782268051),(1311,2040023),(1316,968384434159108228),(1321,104465887019158),(1322,8486403093895547002934),(1324,1616842849465696276),(1326,3416373),(1333,2535563671855448907461402672087084),(1335,249),(1338,1892571),(1340,71335072920924164893999236),(1342,3383655),(1366,11363464596172743024676),(1369,12618036865012607426579),(1374,13960339632),(1379,124826203092707527279206455),(1382,1071976571437711533),(1387,12544240884268099321929),(1394,9076816018191838306482),(1397,2039991),(1413,2793753),(1417,27808430166954959089877012),(1418,27808430166937916458303496),(1419,136354877857879),(1422,1261089813038309398),(1423,93694961046367352297668639),(1427,12101951365465422479368),(1432,9224480046622218576019),(1433,135255903658143),(1434,954848893111279751),(1442,2040009),(1446,15973589168),(1453,886400735498763035596462563366),(1454,27808430103887521675116552),(1460,16778797239),(1461,137453383458999),(1467,2941269),(1479,1855533629716447300),(1484,1107989974220161199),(1486,106115154460838),(1505,13208332683068834390054),(1507,65289927286993155009855620),(1513,16980287689),(1515,12282224793),(1519,135251608567967),(1529,14765719759),(1539,14765695177),(1543,102762421323924269040902169),(1544,1265562078530797588),(1545,27808430103904564306673672),(1546,126033652947595385855451156),(1552,93696104730989123407650835),(1553,972894631594926228),(1555,106115690315806),(1557,227806659189825278409168855060),(1567,767558489956262898957153460249),(1569,1108005919353659542),(1572,12618036865013211799574),(1582,36574359943349077239054344),(1583,15503851696),(1584,13134568226422474448964),(1592,108312969494662),(1599,16980558031),(1606,118211594469526),(1609,16510361772),(1615,41209272787183186882513151478739443732),(1617,68916741670855888258367620),(1625,1130538762374013094),(1626,135255904018630),(1629,19647110851792851865640968),(1653,118760746287240),(1659,28317776302989068642133190450579977017154502541316),(1667,1076486768202145926),(1669,905307647808536712),(1676,125908041703600),(1686,10330568525233336295432),(1689,129757876101284),(1691,13208620914545437368393),(1713,15839338672),(1719,990910679573217413),(1720,27808430103904564306690068),(1728,1556655),(1734,14765711561),(1741,138003206561927),(1748,127008761307337),(1750,2048231),(1751,1040435979809603750),(1752,72241804197143180798927044),(1754,1695934),(1755,28412966877249369410838548),(1759,15503769766),(1768,10330505474838150430737),(1782,118210789040281),(1784,767581162075073007428059963416),(1785,118761685704851),(1787,36574359943349077239054356),(1794,107598235323386772274618404),(1798,1693419987324559413),(1805,954848886466486293),(1807,51177306242105847413077436796690907142),(1811,93090424349583742737989661),(1814,11437373172956055117849),(1833,1035941177416278183),(1855,106113072873496),(1857,10267901980),(1872,12952256536),(1873,1499308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720930 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xbf4201801919ed 0x229406a80510412 0x30fc61088a7113e 0x1d6c3798a150086) (w 0xb54706880b1002 0x3a401686650556 0xf400081d50376 0x634124839d0702)) (q (w 0x13dc001808d133a 0x7c357889e8033 0x2172016c10f022a 0x227433081d5010a) (w 0xb400c8957120a 0xe044ce839d031a 0x221a00cc003011a 0xb64c588650e3a))) (q (q (w 0xf66c0837d0779 0x8940f283c10101 0x75c0e882df166a 0x26741cd8159065e) (w 0x6400182a303aa 0xc00c82a3007a 0x7dc2e480a68033 0x18540ea83b9000e)) (q (w 0x7444ce839d1112 0x1a3405a82f30182 0x19dc26785130b9e 0x1822003c0190006) (w 0x474321818304b2 0x24bc1038111005e 0xb043058b5b1182 0x13c2b0862d0d9a)))) (q (q (q (w 0x101448581ff01b6 0x2154482890d0142 0x1bcc6da8001122a 0x1a143ff8a7d1016) (w 0x640ea81bb021e 0x1c1c980dd0006 0xba44e28e7e8087 0xc42028c85d080a)) (q (w 0x144082895f0e3a 0x1d6c3ff800301ba 0x1b34305880b0de6 0x1440e8802c80a3) (w 0x202c379800301ba 0x43c1c986850086 0xc0ea81bb000e 0x10e06c8214805b))) (q (q (w 0xd5405780518246 0x2140288864810b 0x29540e8809d06aa 0x43c26d802d07a6) (w 0xc00c81d5000e 0x67c180402d81ba 0x1d6c6f88e2d184e 0x43c1c986851016)) (q (w 0xc1c081bb000e 0x1d0404a874280a3 0x1ad423d81b30362 0x227441e83430d66) (w 0x2bc2ec80cd12b2 0x21946e88844810b 0x28c042408d92ae 0x20f40b281b100b6))))) (q (q (q (q (w 0x23405785d9113a 0x1ca42b0862d02e6 0x13c1e88a5d0e2e 0x1d543ac875b01b6) (w 0x129c25a84c10b6e 0x11c10c85fb0532 0xd8c155875d03fe 0x14412783d3071a)) (q (w 0xe044ce839d0492 0x136c00081bb005a 0x374001801903aa 0xf2003c007021e) (w 0xb600180070546 0x18c01ec213045d 0x5640f78417020e 0xb44ce8395065e))) (q (q (w 0x6400182a3000e 0x340048062800f 0x3625a8009801e 0x29d41518c5f169a) (w 0xc003800f8c1e 0x660ea8002800f 0xd5c282855b14b1 0x217c43288631096)) (q (w 0x199c31c8df6805b 0xf4401683191c36 0x2442c48207091a 0x182c06082ff0222) (w 0x21a4300825f04ca 0x3a8c36686530caa 0x6425d8b6b02a6 0x7fc214838d0cf2)))) (q (q (q (w 0x287c1cc8db50012 0xcec06e8003000e 0x227c0cf885e805b 0xb408781f9003e) (w 0xef41c681d10392 0x36d4004868103fe 0xc0038a1f0732 0x6600182a30032)) (q (w 0x1ba2016c1f301c5 0x8c22b843500ba 0x1f742c085830efa 0x10145ad87751182) (w 0x212c4158ea110c6 0x8e062886710ca 0x186462e80671059 0x55c05680230632))) (q (q (w 0x444029820707a2 0x9945298b9d091a 0x324c32a860b0c02 0x11ac0228b690d9a) (w 0x36d400484bb0392 0x7441c9810f143e 0xc0eb86790732 0x242b681d503fe)) (q (w 0xc50f83991b6a 0x2d40ff83bd071a 0x36d400484150032 0x1c1cc8679143e) (w 0x3c00182a30006 0x13ec43b40078006 0x6648a8855120e 0x98c0058225045d)))))) (q (q (q (q (q (w 0x358c0be8a2d073e 0xa8c31886170ff6 0x7c148400b897a 0x43c14a8015005e) (w 0x358c2f680190016 0x10ac06e82a3008a 0x7540e481d1000e 0x158460340158006)) (q (w 0x18c46d883e30012 0x12f40be82a30ff6 0x5400cc3b30a4a 0x6aa00ac0070006) (w 0xdf40e881ef166a 0xa8c00786310c2e 0x540ea8007097a 0xf40d540238006))) (q (q (w 0xf8c2cc823d02b2 0x149400786171b62 0x358c25e8631004e 0x37401183b30546) (w 0xe0018007002a 0x1e036807300d5 0x5612e82630255 0x8e2011c2bd000d)) (q (w 0x341c283402f86ca 0x1b2c36686531b36 0x1d416640458cee 0x4ac039806280a3) (w 0x15a41ac8293007a 0xf60e581dd01ee 0x22029c16b0011 0x2af202dcdb507aa)))) (q (q (q (w 0x72c23e8009096a 0x1ae2fd8a7880bb 0x394004856b07e1 0x4203aca0d0bc6) (w 0x866c68021141a 0x37b2042c15904e1 0x22046c677026a 0x146c2ba856503da)) (q (w 0x96c0f240919b1a 0x15c1c8409585f2 0x171c1be40578406 0x147c0a28932813b) (w 0x1c18f80408143 0x2c46d781370742 0x10630780b91366 0x243c12382b705b5))) (q (q (w 0x165c02a81cb07b2 0x2b633a8cb48147 0x36a412382bf027d 0x72c36b827707b2) (w 0x62433a859700aa 0x2b32051c6750146 0x2ccc4ff80ad063e 0x2b653a860f0cea)) (q (w 0x2b92057c3070205 0x132437b40b1856e 0xfc02940b58566 0x16a029c67718fe) (w 0x24ec00440c58cee 0xf3a066c60f14ea 0x185436386a1063e 0x144c1d984cf0182))))) (q (q (q (q (w 0xc82069c0b70cee 0x3fc61140d581fa 0x1ed206dc4cf0a32 0xb4c4c083d103c6) (w 0x297407085e9182a 0x11c0fe85b681bb 0x1d82071c29d0bf6 0x6a432740e58cd2)) (q (w 0x34c4b540e983be 0x211a07eca3f01ef 0x4161008103839e 0x191a087c86b062a) (w 0xa9c4c081e307a2 0x26541a483610b0a 0x39448980751d46 0x80438980b71312))) (q (q (w 0x73c4ae88470e6e 0x21ac07083150122 0x28fc07e81c11152 0x2fcc0044075839a) (w 0x3da01fc16b007e 0x222c01f89950ab6 0x3f62a78a3f00ea 0x22a408988270da9)) (q (w 0x59c4238065038e 0x37438981610402 0x25ac4ae855b132a 0x252407e85130a36) (w 0x21ac06c8315068e 0x1d651f80751116 0x95207ec2fb09dd 0x12f425d800914ea)))) (q (q (q (w 0x147c089c58f17e6 0x84203ac54f00ea 0xe41a8411f8ec6 0x3f43068bc68243) (w 0x2fcc2678d6f09de 0x222c2ad896b0a26 0x24a409089950a9e 0x1d449481d100ea)) (q (w 0xecc061896a81fb 0x24a407e8121132a 0x754061ca3f00ea 0x30c29180751252) (w 0x30e68c898080eb 0x22a207ec077078d 0x310c004413388a2 0x1a4a09ac51b0a1e))) (q (q (w 0x9244b58c0f05ea 0x209464980d30f1a 0x1d3c3d186d90cee 0x1d406c835504b2) (w 0xaac4948121132a 0x24a4052886b0616 0x2c2c607413b92ba 0x7fc088898102be)) (q (w 0x34c062886912d6 0x1cdc05b81530732 0x74444580d903ae 0x1d44ae813b1226) (w 0x2a09dc92910d6 0x2e494813b0766 0x1dc0958c7119d5 0xe7c01a413f80c6))))))) (q (q (q (q (q (q (w 0x81409f84130296 0x4ec28d81d10016 0x2e49481210546 0xd6289856f007d) (w 0x1c4c25a820106b9 0x25ac1ef80dd0fbe 0x2c18a85f7006a 0x22a201fc95d10d6)) (q (w 0xb344c4891301ca 0x25ac07180b71d46 0x21ac01f835f01a6 0x2c4458347075e) (w 0x2242eb8c60807f 0x128c05987031312 0xa9448982af03c6 0xa7c71382d30346))) (q (q (w 0x16439b806500ce 0x304c37987230faa 0x303c1eb87a50f42 0x3644ae83151292) (w 0x260407b834710d6 0x2c03a888b007e 0x15dc07483de807f 0x144c2b881128113)) (q (w 0x37638981048167 0x2cc4b580e10ce6 0x1d404489950692 0x2574435800b062a) (w 0x30440874089807e 0x3a44b580e107ae 0x396005886b00ea 0x2cc4b585e901b9)))) (q (q (q (w 0x260407289950692 0x2c18a803f0112 0xfa401fc95d10d6 0xc8c33483788113) (w 0x3a8c16689131152 0x26540c389890432 0x25ac0708089097a 0xfc005886b0766)) (q (w 0x37614e813e8167 0x22a44888bdf071e 0x19a43a487530ba2 0x19dc4ca89130646) (w 0x107420c80b71312 0x12f428d80b30226 0xecc4b580e10112 0x2e01f800b10d6))) (q (q (w 0x2c7518df301b9 0x2cc089841d0832 0xfc1d9851b097a 0x14a01fc3450017) (w 0x30a029c00b0a3e 0xc74273828907ae 0x3041c084bb0986 0x44c08b80450afe)) (q (w 0x1d3c3d180530572 0x34c4b580e7053e 0xfc4ae888b00ea 0x2a01fc00b0a3e) (w 0x45c72940758d16 0x14c03a8ded0142 0x2c28f803f1226 0x84005403f816e))))) (q (q (q (q (w 0x252a010c03f0766 0x8421784af06ee 0x2c01f8521097a 0x840e6800a8043) (w 0x862b680088017 0x2a01fc07b097d 0x944095400b947e 0x1cdc0af4053845e)) (q (w 0x2c480897680eb 0x1c44322823e8113 0xc541d7817f0cce 0x2c4bb811d0692) (w 0x2941aa80428143 0x21ac4f488a9023a 0x25dc4948121132a 0x16b45ce40438016))) (q (q (w 0x2da436686550c16 0x29f462486410732 0x36403a8711134e 0x244c0e881d71116) (w 0x262458b84050086 0x25dc4f488a9023a 0x24a44ae886b0016 0xd6a052c929001e)) (q (w 0x244c05289290546 0x1ef44c040438086 0x1b3425d860b0432 0x19e41d4898900b6) (w 0x1c4453e80ad1d46 0x364037891312ba 0x21ac00589771116 0x29602180890692)))) (q (q (q (w 0xc54052819d05ed 0x10c435888b12ba 0x36b405c8cb2814b 0x2844c4860f0cea) (w 0x1bc48980a51152 0x25744bb888b01b2 0x2241a4886b0016 0x2960e080a18086)) (q (w 0x11c2db84a7164d 0x124c4c082190bf6 0x36fa056c949080a 0x2e43078a75159a) (w 0x3a8c14e80ad1312 0x1d4c3c0863d1226 0x257469687110e2a 0x10c4358315023a))) (q (q (w 0x226044800b12ee 0x22a404481cf0e6d 0x22643580a1014a 0xb2a050c69f10f9) (w 0x22400580a597a6 0x301c458881c815b 0x285413d896b004e 0x2c4bb81670e26)) (q (w 0x3640448043062a 0x546b140b390d6 0x16400acea3053a 0x1bc48980b30187) (w 0xd1c044800b12ee 0x2b443580d90086 0x2944ca40ad9116 0x21f40c2893c814b)))))) (q (q (q (q (q (w 0x22c425680770896 0x12f400a8219053a 0x25dc03789131d46 0x2941a486a510d6) (w 0x10c0058089015a 0x1be2b88c068087 0x25ac43580e10085 0x10e04480ad00de)) (q (w 0x2e418180230665 0x3bc06a40238cfa 0x16040bc838a80df 0x24a40ea80428113) (w 0x2b60e28042814b 0x101c04982070091 0x328c2cd8e1f045e 0x1cc03c84d3108e))) (q (q (w 0xaac4a48059000e 0x4b4021852912ba 0x34406487570512 0x2ab412581e30646) (w 0xc2431e875514ba 0x20341a38087132a 0x244c05280ad1152 0x4aa024c00b12ee)) (q (w 0x1d5452e8aad03c6 0xc2400589770c7a 0xa240248913014a 0xd1c05688a9101a) (w 0x244c052800b12ee 0x16da024c043140a 0x11c2fd82250c0a 0x87c7414047821a)))) (q (q (q (w 0xbb402182ab0612 0x2941378349131a 0x25dc024896b1226 0x1dda024c95d0016) (w 0x78c0ae81e50942 0x203455680870512 0x1d5452e8309068e 0xce40138a050c7a)) (q (w 0x14c403e84bd0892 0x2b445480430092 0x2c4bb8913014a 0x25ac16c8a048093) (w 0x2b445483890092 0x25dc48980a50612 0xcca024c0430016 0x5c403782170cf2))) (q (q (w 0x1be02180490a52 0xbe46da80a10d95 0x3a8c14e81f103ca 0x1bc475826d0cf2) (w 0x13ba037c0430092 0x734108823d0326 0x134c09b82bd018e 0x714037800701de)) (q (w 0x1e02180490a52 0x22a4037c2cf1409 0x124011898917ae 0x2574003896b0086) (w 0x262203cc00b12ee 0x4f4454804100de 0x25ac021804900f2 0x2c4bb895d000e))))) (q (q (q (q (w 0x10623e806a800f 0x8441d5829d0591 0x12400580230cf2 0x1c29884bd0672) (w 0x36d413040238086 0xcc10180b905f2 0xce401188eb0282 0x14c425e807d19d6)) (q (w 0x10c0058049000e 0x26540908928800f 0x1e53780068017 0x534084814700c5) (w 0x90c21a40238212 0x10e0e4875c8067 0x32003c003000d 0x1584010400d8976))) (q (q (w 0x860138c071162 0x54201dc03b1b59 0x12d401d404980fa 0x1c058403b819a) (w 0x95c29a824700d7 0x165c02a843d07b2 0x2652037c0070cf6 0xe1203cc0030a2e)) (q (w 0xd403c40a1820e 0x29bc001899501e6 0x1e61878912806b 0x1c01e860306f5) (w 0x296001886a807b 0x75429c82b70079 0x124416f80350d4a 0x29400380ff0396)))) (q (q (q (w 0x132c2aa8088806b 0x1fe141807e807b 0x105a044c0070141 0x1a344a588891386) (w 0x1bc062867705e6 0x133c01381cb0696 0xc4bb85130112 0x1c03f406f800e)) (q (w 0x4ac395822e80ff 0x72c03f82a30b4a 0x91a044c929000e 0x192c316818b0c06) (w 0x244440e804f10fa 0xe244548db500b6 0xb7202dc0070702 0x18b415b832b163a))) (q (q (w 0x174123881d009e 0x86431886170c2a 0x374442382a50982 0x257420282eb0e22) (w 0xd4013806f0246 0xc0e5834b00b6 0xec4c44027800e 0x22400180270077)) (q (w 0xc3c04440278006 0x9e01a80270626 0x8bc101825b06d1 0xf6c4a58035842e) (w 0xad40e5803700fe 0x1c00180271226 0x9c293868f004f 0x18c0398390804f)))))))) (q (q (q (q (q (q (q (w 0x180c32c80ae809f 0xf04031405b800e 0x1be00383670b3a 0x4ac0378071121d) (w 0xd9c15182df08ee 0x1be00381cb004e 0x25aa044c0270be9 0x9c04480a18006)) (q (w 0x4425a80a88113 0xb5a008c00713de 0x1c16d40ad800e 0x2c600382de815f) (w 0x3d2059c00701d9 0x1c07d40c7800e 0x3460038106819b 0xad2069c00703d5))) (q (q (w 0x1c15b40d5800e 0x376003836e81b3 0x1132070c00706e5 0x1c22c40e5800e) (w 0x3a6003847481cf 0x652076c0070509 0x1c26c40ef800e 0x3d6003850081e7)) (q (w 0x14ba07bc00708a9 0x1c29b40fb800e 0x3ae00380ea820b 0x1522083c0070a85) (w 0x1c2a54109800e 0x43e003855e821b 0x15a2090c0070301 0x1c2c54137800e)))) (q (q (q (w 0x4f600385a68277 0x173209fc0070b7d 0x1c2f34141800e 0xc600380308287) (w 0xa02098c0070261 0x1c02a4145800e 0x51e003816280ab 0x3fa078c00701e1)) (q (w 0x1c08040ff800e 0x52600383588203 0x7a20a6c0070395 0x1c0f04151800e) (w 0x49e003812682a7 0x7720aac00702b1 0x1c1dd4157800e 0x176003805c82b3))) (q (q (w 0xaea01bc007006d 0x1c07c415f800e 0x276003809c81f3 0x212017c007005d) (w 0x1c0284085800e 0x2a600380a880a3 0x8da016c0070059 0x1c0f94163800e)) (q (w 0x29e00380a682cf 0x23206dc00701b5 0x1c051408d800e 0x210c09d86ca800f) (w 0x3640568329065a 0x1b40958057063e 0x16e40138157009e 0x28fc052404f829a))))) (q (q (q (q (w 0x2d1409d406d809e 0x218400f886b0d12 0x9c0a6804f00da 0xdfc01d801f8112) (w 0x19bc052403b8006 0x7e00f803b10ca 0x27bc0da84b50151 0x265201dc02712da)) (q (w 0x4651f80110006 0x153404b81730361 0x17453584d50d3e 0x1ad41db8289051a) (w 0x1d4c3b688990562 0x1c4438b82090e4a 0x22a408d82c31976 0x73c39b88470382))) (q (q (w 0x2634334830f0a9e 0x28fc048802712d6 0xb3407980e2809f 0x172036c677004e) (w 0x52418f8247077e 0x30aa02dc14d00b6 0x16c1c480c9009e 0xc3c048806d1152)) (q (w 0x13e51f802712d6 0x3140de8381193d 0x9c4b58545026a 0x11a02dc677147e) (w 0xa74020847d0052 0x9c16680511222 0x156c02d8133029a 0x25ac027888b048a)))) (q (q (q (w 0x401385b90006 0x28fc00f830f02b6 0x6da014c011029a 0x34cc12385f900d6) (w 0x15421e867b07b2 0x1060a689890b2e 0xa651f80290006 0x22a2023c10100c5)) (q (w 0xea027c30f1976 0x9c14a81250056 0x9c09d86888057 0x29ac589403b829a) (w 0x482028c2090106 0x1a41db40559222 0x33c38b876702ca 0x20c3ac875301be))) (q (q (w 0x1aa434a82ef1856 0xe24187863f0d56 0xa34119405b8416 0x1db40e78721076e) (w 0x1c5c2ab86b5158e 0x26d458985bd0e22 0x48c111830f0dde 0x8240ed81f9098a)) (q (w 0xc7c2e3824680bb 0x2c7a034c4bd0432 0x1d442c0858300ba 0x1a40a480c91b6e) (w 0x7e402a88a90712 0x1c0ed82191312 0x25ac4c689770246 0x9c2cd84bd168a)))))) (q (q (q (q (q (w 0x5340158223061e 0x1c646e881028057 0x26240fc8c490f62 0x48c262800703b6) (w 0xec4b5897712ba 0xc18780270056 0x1e00f80010052 0x9a4029827f045d)) (q (w 0x9407440298546 0x2224040858d0b86 0xa402684bd0982 0xa8c2dc822f0256) (w 0x53400189290082 0x28fc003801f02b6 0xae5a2803a804b 0x2c5201dc0270462))) (q (q (w 0x91426280590ab6 0x25ac021812b03f2 0xac151806f12ee 0xe414a815b029a) (w 0x94001803b004e 0x244a003c01f000e 0x7e0038a3f0006 0x7c08a802b1225)) (q (w 0xb2a003c007004e 0x1bba00fc29514de 0x9bc04180510816 0x7a012c123098a) (w 0x4601380110006 0x534083815700c5 0xd4052801f800e 0x1c01b814d0d02)))) (q (q (q (w 0x21ac01a801e8073 0xac0038037029a 0x2bac4b5401f8072 0xe600380270006) (w 0x21403484c10035 0x58c751823d0432 0x7c0ad800702be 0x41407880628037)) (q (w 0xee003815f01aa 0x1a44e186a10d95 0x1c33c8037097a 0x6bc46f88a88083) (w 0x243c4e4857d0ca2 0x269c0d0804112ba 0x9ec3d2879b0e46 0xd401d81f90ab6))) (q (q (w 0x9c4bb8989098a 0xdc19d814d0062 0x44003815f0192 0x7c01c80030036) (w 0x34403140078056 0x49c0574011818e 0x2924238401b81a2 0x1f40b880b3019a)) (q (w 0x2c200fc0070a42 0x9e03180d1024e 0x9a015c12700c5 0x3c40234027827e) (w 0xd60e1828e8063 0x328a01bc2a10011 0xc4c040398cb6 0x15c09c802a8077))))) (q (q (q (q (w 0xce403e801f0832 0x12428f83b3097a 0x42405c8a30803f 0x18c26b814b1472) (w 0x19fc0b1802f01ee 0x1e62015c00701aa 0x304a017ca151272 0x25ac122855b07ae)) (q (w 0x2d72020c88b02b6 0x25ac122855b07ae 0xce2021c88b02b6 0xde0a38145006e) (w 0xda023c31b00f1 0xde0038525097a 0x12637c872d01a5 0xea013c167004d))) (q (q (w 0x3e401c403b800e 0x2f201cc007027a 0x28340ac8009021e 0x16e421483af0cee) (w 0x3bc0038977132a 0x21c0018977132a 0x22026c003132a 0x36c41d80ed074a)) (q (w 0x26a004c67701fe 0x139c284879b07fe 0x39430580c902d2 0x30432d84c3136e) (w 0xf5c2ad8117008a 0xae42eb80090142 0x147c445801f12ba 0x21ac4bb8669039a)))) (q (q (q (w 0x16e41d780031226 0x2601d804d0d4a 0x25da00fc3b312ed 0x2aa022c0030122) (w 0x574319809f02de 0x76403d803f054a 0x3f201fc007097a 0x2444524829d044a)) (q (w 0x106401f838f059a 0x19dc25e8113083a 0x7c02280070a36 0x13435285b9075e) (w 0xc4bb800902b6 0x30400388b0803f 0x1a942dc84cf0a26 0xc4bb801f009a))) (q (q (w 0x267c045802e807f 0x1c2c389820b0952 0x175c0338dd11976 0xec081811b07ae) (w 0x1344898047131a 0x28400f895d0012 0xc26f8003007e 0x50c085872c805f)) (q (w 0x23c2ad80651ae2 0xbc4458041048a 0x175c01f80a107ae 0x2634489801f12ba) (w 0x240ad80470006 0xec02685930002 0x7e0e6886a8013 0xfcc133836d0909))))))) (q (q (q (q (q (q (w 0x20742c7402f800e 0x18a401fc00d0c2a 0x13435280368083 0x2e3a01bc00310d6) (w 0xe241ff83d105d6 0x22a419c8449025a 0x222c2ad81c5097a 0x28426281cd0a62)) (q (w 0x24026807d006e 0x116001886b1226 0x5b200fc003003d 0xbac3b3800d007e) (w 0x22a4017812d0712 0x14a40a381c50072 0x21ac48986a501fe 0x7c445834f080a))) (q (q (w 0x24001804512ba 0x17c4024403f809a 0x381405d8209002e 0x1e043ea8bc3086a) (w 0x1e6c3d08a7d158e 0x13141eb855b09c2 0x7c445803f0142 0x1144ae85d7080a)) (q (w 0x2c5c01d804d0b26 0x244c4c685b90012 0x23441fe40178006 0x1f425e8ceb076a) (w 0x7e0e2886b000e 0x21ac0a3800d0081 0x7a006c039005e 0x13dc215803713be)))) (q (q (q (w 0x7e001886b0012 0x1a9407f85290019 0xc00f886b009a 0x742ad80ea801b) (w 0x1f7450a83c315ae 0x4a41728bc3058a 0x2842628229025e 0x7c4ae85d7001a)) (q (w 0x13401d8593002e 0x3600189130012 0x5e02686a50041 0x13c16884cd00c1) (w 0x761c481ad131a 0x267c2dd81e70f59 0x1d9c3b482eb016a 0x7e2c9828d076e))) (q (q (w 0x94158814f109d 0x1ac400e801f0043 0x1ad42a886a90aae 0xe2426281230b26) (w 0x762dc8b17131a 0x1641ff8a150515 0x2c7c02782d10eaa 0x7e1c481ad098a)) (q (w 0x9619f834d0049 0xa3435c8817076d 0x16c01280210be2 0x48c2c9801d003e) (w 0x12f41c484c50856 0x3402380170142 0x16e458b898d1226 0xc000803b009a))))) (q (q (q (q (w 0x76c44581030012 0x244c00480170142 0x222c26f8003001a 0x3400b80a103b6) (w 0x5e00480031226 0x24fc1db87470069 0x211c0e7888b069e 0x1c443e78dd102c2)) (q (w 0x41c482eb0ece 0x48c399804d0b26 0x11c20281970412 0x25742eb8009001a) (w 0xc489803b002e 0xbdc0338492803b 0x5c4ae801d1152 0x244c00680470246))) (q (q (w 0xec02680090006 0x3b459840098002 0xe9c5cc400d80c6 0x3200bc67901aa) (w 0x372006c6790022 0x12c1f08155012a 0x3410b830305fe 0x19e406a801b01ea)) (q (w 0x39c015400d802e 0x24046886a8023 0x49c08f401d8006 0x384058401f82aa) (w 0xec411340218062 0xd042f68c8d053a 0x135c0cd895d0bae 0x26043b180630422)))) (q (q (q (w 0xd3c00e815b048a 0x58c00f80211116 0x5c1078011132a 0x24001800d0142) (w 0x1c1d785b90852 0xae03b8014804b 0x1b92017c009004a 0x264201811900be)) (q (w 0x1cbc39f86fb0db6 0x50c0ba81770e5a 0x1c8c3ea82350342 0x1e943cd87a10bde) (w 0x175c1eb8c0f0682 0x81c124802f12ba 0x25244c681310422 0x3ec45489810b26))) (q (q (w 0xd3c00e815b048a 0x7c010888b0ab6 0x83c008899502c6 0xc00680a1002e) (w 0xebc2dc84290012 0xc600380250026 0x1f540d086270285 0x1e943d0805f0e46)) (q (w 0x175c1eb8c0f0086 0xc4088802f12ba 0xd3c2ad80250026 0x7c010888b048a) (w 0x444ca801d02b6 0x83c07d81631152 0x28400b85931292 0x16e42148009001a)))))) (q (q (q (q (q (w 0x1c0018981075e 0x4e03e8d0a8023 0x25745e18b7715ad 0x2cc445855b0026) (w 0x85c0aa8063026e 0x23ac0868211040e 0x131413780171302 0x16e4214800d0142)) (q (w 0x1cc00a4013800e 0xc008886b0026 0x34da00ac3af0012 0x4443cd810d14fa) (w 0x544ae822915ae 0x3e4070888b0ab6 0x5c4c0886b0026 0x28400884c504de))) (q (q (w 0x10a40048003001a 0x4e00383af0b72 0xc0c0aa82170041 0x5c33c80d50422) (w 0x55418f81e4802b 0x1c417f83a107c2 0x257433c80d5042e 0x2844c080110452)) (q (w 0x16e42148009001a 0x760038003075e 0x5541f08153048d 0x18c0108151017e) (w 0x38400a801d0a06 0x4740ad84f7002e 0xc00480231152 0x2c5200ac0110026)))) (q (q (q (w 0x222c122855b0186 0x474114895d002a 0x9bc4c080231152 0x284009815b098a) (w 0x10a40048003001a 0x1c00883af0b72 0x76004802b002b 0x175c20283d70065)) (q (w 0x1e843c0801d12ba 0x84445827b0f36 0x4c00a8005024e 0x5c00680a10022) (w 0xc4a489810b26 0x16e4214800905c2 0x2622002c007075e 0x160018005016e))) (q (q (w 0x2b4031804b0129 0x12004c0d500fe 0x64494400594de 0x126c06b4011800a) (w 0x175c53e88c1118e 0x24c3764013880a 0x115c3f086e90416 0x10dc06584a901ae)) (q (w 0x1c443be80750c3e 0x263401e855d0026 0x175c39b811b108e 0x1c4ae84051302) (w 0x1254104818e8027 0x233c5598bc30f7a 0x1dfc3d487dd086e 0x25dc20284930026))))) (q (q (q (w 0x257439b80a70bae 0x46c2c986690022 0x3c4f5888b1312 0x244c0eb800b03a2) (w 0xc4c088391252 0x1c00080a1000a 0xf840aa80088003 0x19e405c8daf0606)) (q (w 0x9a004c0d50036 0x24214800d0282 0x1c05080010cf2 0xef40aa899c8003) (w 0xa8c25e809d0052 0x140018929001e 0x257439b80428013 0x26044f5811b0012))) (q (w 0x20e40eb800b1226 0xc002892903a2 0x6003800109b6 0x24a400086790059) (w 0x53780050006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h20 h44 h58 h64 h80 h81 h92 h111 h112 h116 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z930 u81 81),Z1770,(R u120 Z2795 120)⟩,⟨⟨Z189,Z3950,Z189,Z189⟩,(R u85 Z1169 85),(R u101 Z1934 101),Z3052⟩,⟨⟨Z502,Z4051,Z502,Z502⟩,(R Z1390 u92 92),(R Z2194 u44 44),Z3372⟩,⟨⟨Z647,Z4145,Z647,Z647⟩,Z1553,Z2395,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z983 u81 81),Z1811,(R u120 Z2888 120)⟩,⟨⟨Z353,Z3971,Z353,Z353⟩,(R u120 Z1224 120),(R u101 Z1996 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z521,Z4071,Z521,Z521⟩,(R u21 Z1456 21),Z2258,Z3456⟩,⟨(R Z694 u16 16),(R u127 Z1592 127),Z2560,Z3712⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3908,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1066 85),Z1866,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z447 65),Z4003,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1282 u81 81),(R u120 (R u112 Z2057 112) 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,Z1506,(R u37 Z2290 37),Z3522⟩,⟨(R u112 (R u80 Z807 80) 112),(R u37 (R u1 Z1666 1) 37),Z2616,Z3754⟩⟩,⟨⟨⟨Z152,Z3930,Z152,Z152⟩,(R u85 Z1108 85),(R u101 Z1894 101),(R u57 Z3001 57)⟩,⟨⟨Z475,(R Z4031 u20 20),Z475,Z475⟩,Z1341,(R (R Z2138 u44 44) u58 58),Z3321⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4114,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1533,(R u112 Z2356 112),Z3602⟩,⟨(R u21 (R u1 Z849 1) 21),Z1735,(R u37 (R u21 Z2719 21) 37),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,Z1775,Z2804⟩,⟨⟨(R Z270 u5 5),Z3955,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,(R u101 Z1939 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,Z1395,(R Z2218 u111 111),Z3408⟩,⟨⟨Z656,Z4151,Z656,Z656⟩,Z1559,(R u112 (R u80 Z2474 80) 112),Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3891,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,Z1817,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u80 Z396 80),Z3978,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1235,Z2018,(R u64 Z3161 64)⟩,⟨⟨Z528,Z4076,Z528,Z528⟩,(R u85 Z1475 85),(R u112 Z2262 112),Z3465⟩,⟨(R u80 Z709 80),(R u127 Z1598 127),(R Z2566 u58 58),Z3718⟩⟩,⟨⟨⟨Z113,Z3916,Z113,Z113⟩,Z1076,(R Z1870 u116 116),(R u121 Z2935 121)⟩,⟨⟨Z459,(R Z4017 u20 20),Z459,Z459⟩,Z1296,(R u57 Z2074 57),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z551,Z4097,Z551,Z551⟩,Z1513,(R u101 Z2320 101),Z3563⟩,⟨(R u112 (R u80 Z813 80) 112),(R u101 (R u65 Z1692 65) 101),Z2639,Z3763⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3935,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z3014 57)⟩,⟨⟨Z479,Z4036,Z479,Z479⟩,Z1358,(R (R Z2143 u44 44) u58 58),Z3327⟩,⟨⟨(R u80 Z592 80),Z4119,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1539,Z2362,Z3615⟩,⟨Z903,Z1752,(R u101 (R u85 Z2745 85) 101),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3871,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z967,Z1796,(R u120 Z2838 120)⟩,⟨⟨(R Z297 u69 69),(R Z3963 u20 20),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1213,(R u37 Z1959 37),Z3105⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1401,(R Z2222 u111 111),Z3432⟩,⟨⟨(R Z666 u69 69),Z4158,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1577 u63 63),Z2488,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3900 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1038 u116 116),(R Z1839 u44 44),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1248 57),(R u112 Z2042 112),(R u64 Z3172 64)⟩,⟨⟨Z533,Z4081,Z533,Z533⟩,(R u85 Z1487 85),(R u112 Z2267 112),Z3495⟩,⟨(R Z745 u16 16),(R u64 Z1610 64),(R (R Z2589 u116 116) u122 122),Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3922 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1082 21),(R u37 Z1878 37),(R u121 Z2939 121)⟩,⟨⟨Z465,(R Z4021 u20 20),Z465,Z465⟩,(R Z1313 u58 58),(R u121 Z2096 121),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z557,Z4103,Z557,Z557⟩,Z1517,Z2335,Z3570⟩,⟨(R u112 (R u80 Z819 80) 112),Z1712,(R Z2645 u116 116),Z3776⟩⟩,⟨⟨⟨Z177,Z3941,Z177,Z177⟩,(R u21 Z1140 21),(R u37 Z1908 37),(R u121 Z3028 121)⟩,⟨⟨Z491,Z4040,Z491,Z491⟩,Z1365,(R Z2167 u122 122),Z3337⟩,⟨⟨(R Z615 u92 92),Z4126,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1544,(R u112 Z2368 112),Z3620⟩,⟨Z921,Z1756,Z2771,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,Z1800,(R u120 Z2842 120)⟩,⟨⟨Z320,Z3967,Z320,Z320⟩,Z1219,(R u37 Z1971 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z517,Z4066,Z517,Z517⟩,Z1410,Z2253,Z3439⟩,⟨Z671,(R u127 Z1586 127),(R Z2537 u81 81),Z3694⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3904,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1844 u44 44),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z434 65),Z3993,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u120 Z2049 120),(R Z3183 u58 58)⟩,⟨⟨Z542,Z4087,Z542,Z542⟩,Z1496,Z2276,Z3505⟩,⟨(R u80 Z752 80),(R u80 Z1640 80),Z2594,Z3746⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,(R u85 Z1103 85),(R u101 Z1889 101),(R u121 Z2943 121)⟩,⟨⟨Z471,(R Z4026 u20 20),Z471,Z471⟩,(R (R Z1337 u92 92) u122 122),(R u121 Z2109 121),(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z564,Z4108,Z564,Z564⟩,Z1524,Z2347,Z3578⟩,⟨(R u80 Z824 80),Z1727,Z2655,Z3783⟩⟩,⟨⟨⟨Z184,Z3946,Z184,Z184⟩,(R u85 Z1157 85),(R u37 Z1915 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z498,Z4045,Z498,Z498⟩,Z1384,Z2188,Z3345⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,Z1549,Z2372,Z3645⟩,⟨Z925,Z1761,(R u120 Z2791 120),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z932 u81 81),Z1771,Z2796⟩,⟨⟨Z258,Z3951,Z258,Z258⟩,(R u85 Z1170 85),(R u101 Z1936 101),(R u64 Z3070 64)⟩,⟨⟨Z503,Z4052,Z503,Z503⟩,(R Z1391 u92 92),(R Z2195 u44 44),Z3375⟩,⟨⟨Z648,Z4146,Z648,Z648⟩,Z1554,Z2400,Z3658⟩⟩,⟨⟨⟨Z61,Z3887,Z61,Z61⟩,(R Z985 u81 81),Z1813,(R u120 Z2889 120)⟩,⟨⟨Z354,Z3973,Z354,Z354⟩,(R u120 Z1226 120),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,(R u21 Z1461 21),Z2259,Z3458⟩,⟨(R Z697 u16 16),(R u127 Z1595 127),(R Z2562 u58 58),Z3713⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3910,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),(R Z1867 u116 116),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z449 65),Z4006,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,Z2064,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z547,Z4092,Z547,Z547⟩,Z1507,(R u37 Z2291 37),Z3524⟩,⟨(R u80 Z809 80),(R u37 (R u1 Z1672 1) 37),Z2618,Z3755⟩⟩,⟨⟨⟨Z154,Z3932,Z154,Z154⟩,(R u85 Z1109 85),(R u101 Z1895 101),(R u57 Z3002 57)⟩,⟨⟨Z476,(R Z4032 u20 20),Z476,Z476⟩,Z1343,(R (R Z2140 u44 44) u58 58),Z3322⟩,⟨⟨(R Z589 u44 44),Z4116,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1536,(R u112 Z2358 112),Z3610⟩,⟨Z883,Z1749,(R u37 (R u21 Z2720 21) 37),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,Z1782,Z2806⟩,⟨⟨(R Z272 u5 5),Z3958,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1190,(R u101 Z1941 101),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z507,Z4057,Z507,Z507⟩,Z1397,(R Z2219 u111 111),Z3410⟩,⟨⟨Z660,Z4152,Z660,Z660⟩,Z1561,(R u112 (R u80 Z2476 80) 112),Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1027,Z1818,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z402,Z3979,Z402,Z402⟩,(R u57 Z1239 57),Z2024,(R u64 Z3162 64)⟩,⟨⟨Z530,Z4077,Z530,Z530⟩,(R u85 Z1481 85),Z2264,Z3467⟩,⟨Z722,(R u127 Z1599 127),(R Z2567 u58 58),Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3918,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R u37 Z1873 37),(R u121 Z2936 121)⟩,⟨⟨Z460,(R Z4018 u20 20),Z460,Z460⟩,(R Z1310 u58 58),(R u57 Z2076 57),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨Z554,Z4098,Z554,Z554⟩,Z1514,(R u101 Z2322 101),Z3564⟩,⟨(R u80 Z815 80),(R u101 (R u65 Z1698 65) 101),(R Z2641 u116 116),Z3765⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3937,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1128,Z1905,(R u57 Z3015 57)⟩,⟨⟨Z480,Z4037,Z480,Z480⟩,Z1362,Z2161,Z3328⟩,⟨⟨(R u80 Z596 80),Z4121,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1541,Z2365,Z3616⟩,⟨(R Z904 u20 20),Z1753,(R u101 (R u85 Z2746 85) 101),Z3818⟩⟩⟩,⟨⟨⟨⟨Z35,Z3872,Z35,Z35⟩,Z968,Z1797,(R u120 Z2839 120)⟩,⟨⟨Z305,Z3964,Z305,Z305⟩,(R u120 Z1215 120),(R u37 Z1960 37),(R u57 Z3111 57)⟩,⟨⟨Z513,Z4062,Z513,Z513⟩,Z1404,(R u112 Z2250 112),Z3433⟩,⟨⟨(R Z668 u69 69),Z4159,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1580,(R u57 Z2490 57),Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1039 u92 92) u116 116),(R Z1840 u44 44),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u1 Z415 1),Z3987,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1251 57),(R u120 Z2043 120),(R u64 Z3173 64)⟩,⟨⟨Z534,Z4082,Z534,Z534⟩,(R u85 Z1488 85),(R u112 Z2268 112),Z3496⟩,⟨(R Z747 u16 16),(R u64 Z1613 64),(R (R Z2591 u116 116) u122 122),Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u37 Z1879 37),(R u121 Z2940 121)⟩,⟨⟨Z466,(R Z4022 u20 20),Z466,Z466⟩,(R Z1314 u58 58),(R u121 Z2100 121),(R u64 Z3277 64)⟩,⟨⟨Z558,Z4104,Z558,Z558⟩,Z1518,Z2336,Z3572⟩,⟨(R u112 (R u80 Z821 80) 112),Z1723,Z2646,Z3778⟩⟩,⟨⟨⟨Z181,(R Z3943 u20 20),Z181,Z181⟩,(R u21 Z1142 21),(R u37 Z1910 37),(R u121 Z3029 121)⟩,⟨⟨Z492,Z4042,Z492,Z492⟩,Z1366,(R Z2168 u122 122),Z3339⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,Z1545,(R u112 Z2369 112),Z3632⟩,⟨Z922,Z1757,(R Z2776 u56 56),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,Z972,Z1801,(R u127 Z2849 127)⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,Z1220,(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨⟨Z518,Z4067,Z518,Z518⟩,Z1413,(R u112 Z2254 112),Z3445⟩,⟨Z678,(R u127 Z1588 127),Z2541,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3905,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),Z1848,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z437 65),Z3995,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1274 121),(R u120 (R u112 Z2051 112) 120),Z3193⟩,⟨⟨Z543,Z4088,Z543,Z543⟩,Z1500,(R u37 Z2278 37),Z3506⟩,⟨(R u80 Z753 80),(R u80 Z1646 80),Z2604,Z3749⟩⟩,⟨⟨⟨Z146,Z3927,Z146,Z146⟩,(R u85 Z1104 85),(R u101 Z1890 101),(R u121 Z2944 121)⟩,⟨⟨Z472,(R Z4027 u20 20),Z472,Z472⟩,(R (R Z1338 u92 92) u122 122),Z2117,Z3317⟩,⟨⟨Z565,Z4109,Z565,Z565⟩,Z1527,Z2348,Z3579⟩,⟨(R u21 (R u1 Z836 1) 21),Z1728,Z2661,Z3784⟩⟩,⟨⟨⟨Z186,Z3947,Z186,Z186⟩,(R u85 Z1159 85),Z1931,(R u121 Z3039 121)⟩,⟨⟨Z499,Z4047,Z499,Z499⟩,Z1387,(R Z2191 u44 44),Z3347⟩,⟨⟨(R Z642 u5 5),Z4141,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1550,Z2374,Z3651⟩,⟨Z927,Z1762,(R u120 Z2792 120),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),Z1773,Z2797⟩,⟨⟨Z261,Z3953,Z261,Z261⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R (R Z3076 u44 44) u58 58)⟩,⟨⟨Z504,Z4053,Z504,Z504⟩,(R Z1392 u92 92),Z2216,Z3395⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,Z1556,(R (R Z2406 u48 48) u63 63),Z3660⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3888,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z988 u81 81),Z1814,(R u120 Z2895 120)⟩,⟨⟨(R Z375 u16 16),Z3974,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u120 Z1227 120),(R Z2009 u111 111),Z3158⟩,⟨⟨Z524,Z4073,Z524,Z524⟩,(R u21 Z1462 21),(R u112 Z2260 112),Z3460⟩,⟨(R u80 Z698 80),Z1596,(R Z2563 u58 58),Z3715⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3911,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),(R Z1868 u116 116),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z450 65),Z4011,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1290,(R u57 Z2067 57),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,Z1511,Z2299,Z3525⟩,⟨(R u112 (R u80 Z810 80) 112),(R u37 (R u1 Z1677 1) 37),Z2619,Z3756⟩⟩,⟨⟨⟨Z156,Z3933,Z156,Z156⟩,(R u85 Z1110 85),(R u101 Z1896 101),(R u57 Z3003 57)⟩,⟨⟨Z477,Z4034,Z477,Z477⟩,Z1349,(R (R Z2141 u44 44) u58 58),Z3323⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4117,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1537,(R u112 Z2359 112),Z3613⟩,⟨Z901,Z1750,(R u101 (R u85 Z2736 85) 101),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z957 u20 20),Z1785,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z293,Z3959,Z293,Z293⟩,Z1196,Z1957,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z509,Z4058,Z509,Z509⟩,Z1398,Z2220,Z3412⟩,⟨⟨Z663,Z4156,Z663,Z663⟩,Z1565,(R u112 (R u80 Z2479 80) 112),Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1036 u92 92),Z1822,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z406,(R Z3981 u20 20),Z406,Z406⟩,(R u57 Z1242 57),(R (R Z2032 u48 48) u56 56),Z3166⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,(R u85 Z1482 85),Z2265,Z3488⟩,⟨Z724,Z1600,Z2573,Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3919,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u37 Z1874 37),(R u121 Z2937 121)⟩,⟨⟨Z462,(R Z4019 u20 20),Z462,Z462⟩,(R Z1311 u58 58),(R u57 Z2080 57),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨Z555,Z4099,Z555,Z555⟩,Z1515,(R Z2325 u111 111),Z3566⟩,⟨(R u112 (R u80 Z816 80) 112),(R u101 (R u65 Z1703 65) 101),(R Z2642 u116 116),Z3773⟩⟩,⟨⟨⟨Z175,Z3938,Z175,Z175⟩,Z1129,(R u37 Z1906 37),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z488,Z4038,Z488,Z488⟩,Z1363,(R Z2164 u122 122),Z3330⟩,⟨⟨(R u80 Z602 80),Z4122,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1542,(R u112 Z2366 112),Z3618⟩,⟨(R Z906 u20 20),Z1754,Z2753,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,Z1798,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z308,Z3965,Z308,Z308⟩,(R u120 Z1217 120),(R u37 Z1961 37),(R u57 Z3112 57)⟩,⟨⟨Z515,Z4063,Z515,Z515⟩,Z1406,Z2251,Z3436⟩,⟨⟨(R Z669 u69 69),Z4165,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u127 Z1583 127),Z2511,Z3679⟩⟩,⟨⟨⟨Z87,Z3902,Z87,Z87⟩,(R (R Z1040 u92 92) u116 116),(R Z1842 u44 44),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z417 1),Z3989,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1265 121),(R u120 (R u112 Z2045 112) 120),(R u64 Z3174 64)⟩,⟨⟨Z539,Z4083,Z539,Z539⟩,(R u85 Z1490 85),Z2269,Z3500⟩,⟨(R Z749 u16 16),(R u64 Z1619 64),(R Z2592 u122 122),Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3924,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R u37 Z1882 37),(R u121 Z2941 121)⟩,⟨⟨Z469,(R Z4023 u20 20),Z469,Z469⟩,Z1331,(R u121 Z2102 121),(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z559,Z4106,Z559,Z559⟩,Z1519,Z2339,Z3574⟩,⟨(R u112 (R u80 Z822 80) 112),Z1724,Z2649,Z3780⟩⟩,⟨⟨⟨Z182,Z3944,Z182,Z182⟩,(R u21 Z1144 21),(R u37 Z1911 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z495,Z4043,Z495,Z495⟩,Z1367,(R Z2169 u122 122),Z3340⟩,⟨⟨Z619,Z4128,Z619,Z619⟩,Z1546,(R u112 Z2370 112),Z3635⟩,⟨Z923,Z1758,(R Z2777 u56 56),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,Z1808,(R u127 Z2850 127)⟩,⟨⟨(R Z347 u69 69),Z3969,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u120 Z1221 120),(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,(R u21 Z1449 21),(R u112 Z2255 112),Z3449⟩,⟨Z681,(R u127 Z1589 127),Z2551,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3906,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),Z1857,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z441 65),Z3997,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1277 121),(R u120 (R u112 Z2054 112) 120),Z3204⟩,⟨⟨Z544,Z4089,Z544,Z544⟩,Z1501,(R u37 Z2284 37),Z3517⟩,⟨(R u80 Z756 80),(R (R Z1654 u92 92) u128 128),Z2610,Z3752⟩⟩,⟨⟨⟨Z148,Z3928,Z148,Z148⟩,(R u85 Z1106 85),(R u101 Z1891 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z473,(R Z4028 u20 20),Z473,Z473⟩,(R Z1339 u122 122),Z2122,Z3318⟩,⟨⟨Z568,Z4111,Z568,Z568⟩,Z1530,Z2349,Z3596⟩,⟨(R u21 (R u1 Z842 1) 21),Z1729,(R u37 (R u21 Z2710 21) 37),Z3786⟩⟩,⟨⟨⟨Z187,Z3948,Z187,Z187⟩,(R u85 Z1166 85),(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨⟨Z500,Z4048,Z500,Z500⟩,(R Z1388 u92 92),(R Z2192 u44 44),Z3351⟩,⟨⟨(R Z644 u5 5),Z4142,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1551,Z2375,Z3652⟩,⟨Z928,Z1763,(R u120 Z2793 120),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,Z1774,Z2799⟩,⟨⟨Z262,Z3954,Z262,Z262⟩,Z1180,(R u101 Z1938 101),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z505,Z4054,Z505,Z505⟩,Z1393,(R Z2217 u111 111),Z3399⟩,⟨⟨Z654,Z4149,Z654,Z654⟩,Z1558,(R u112 Z2472 112),Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3889,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,Z1815,(R u120 Z2901 120)⟩,⟨⟨(R Z378 u16 16),Z3975,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1229,Z2011,(R u64 Z3160 64)⟩,⟨⟨Z525,Z4074,Z525,Z525⟩,Z1470,(R u112 Z2261 112),Z3463⟩,⟨(R u80 Z700 80),(R u127 Z1597 127),(R Z2565 u58 58),Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z1869 u116 116),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z455,Z4013,Z455,Z455⟩,Z1293,(R u57 Z2070 57),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨Z550,Z4094,Z550,Z550⟩,Z1512,(R u101 Z2311 101),Z3550⟩,⟨(R u112 (R u80 Z812 80) 112),(R u37 (R u1 Z1678 1) 37),Z2620,Z3757⟩⟩,⟨⟨⟨Z159,Z3934,Z159,Z159⟩,(R u85 Z1111 85),(R u101 Z1898 101),(R u57 Z3013 57)⟩,⟨⟨Z478,Z4035,Z478,Z478⟩,Z1352,(R Z2142 u58 58),Z3325⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4118,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1538,Z2361,Z3614⟩,⟨Z902,Z1751,(R u101 (R u85 Z2742 85) 101),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z959 u20 20),Z1788,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R Z296 u69 69),Z3961,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1205 u20 20) u56 56),Z1958,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z510,Z4059,Z510,Z510⟩,Z1400,(R Z2221 u111 111),Z3427⟩,⟨⟨(R Z665 u69 69),Z4157,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1570,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1037 u92 92) u116 116),Z1828,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u1 Z408 1),Z3983,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),(R (R Z2035 u48 48) u56 56),Z3168⟩,⟨⟨Z532,Z4080,Z532,Z532⟩,(R u85 Z1484 85),(R u112 Z2266 112),Z3491⟩,⟨Z737,Z1606,(R (R Z2588 u116 116) u122 122),Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3920,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u37 Z1876 37),(R u121 Z2938 121)⟩,⟨⟨Z463,(R Z4020 u20 20),Z463,Z463⟩,(R Z1312 u58 58),(R u121 Z2093 121),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z556,Z4100,Z556,Z556⟩,Z1516,Z2329,Z3569⟩,⟨(R u112 (R u80 Z818 80) 112),(R u101 (R u65 Z1704 65) 101),(R Z2644 u116 116),Z3775⟩⟩,⟨⟨⟨Z176,Z3940,Z176,Z176⟩,(R u21 Z1130 21),(R u37 Z1907 37),(R u121 Z3027 121)⟩,⟨⟨Z489,Z4039,Z489,Z489⟩,Z1364,(R Z2166 u122 122),Z3331⟩,⟨⟨(R u80 Z604 80),Z4125,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1543,(R u112 Z2367 112),Z3619⟩,⟨Z920,Z1755,Z2770,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,Z1799,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z309,Z3966,Z309,Z309⟩,(R u120 Z1218 120),(R u37 Z1969 37),(R Z3129 u63 63)⟩,⟨⟨Z516,Z4065,Z516,Z516⟩,Z1407,Z2252,Z3437⟩,⟨(R Z670 u69 69),Z1584,(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,(R (R Z1041 u92 92) u116 116),(R Z1843 u44 44),(R u57 Z2921 57)⟩,⟨⟨Z429,Z3990,Z429,Z429⟩,(R u121 Z1268 121),(R u112 Z2048 112),Z3178⟩,⟨⟨Z541,Z4084,Z541,Z541⟩,(R u85 Z1493 85),Z2273,Z3503⟩,⟨(R u80 Z751 80),(R Z1627 u16 16),(R (R Z2593 u116 116) u122 122),Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3925,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1086 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121)⟩,⟨⟨Z470,(R Z4024 u20 20),Z470,Z470⟩,(R (R Z1336 u92 92) u122 122),(R u121 Z2106 121),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z560,Z4107,Z560,Z560⟩,Z1521,Z2346,Z3577⟩,⟨(R u112 (R u80 Z823 80) 112),Z1726,Z2650,Z3782⟩⟩,⟨⟨⟨Z183,Z3945,Z183,Z183⟩,(R u85 Z1156 85),(R u37 Z1913 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z497,Z4044,Z497,Z497⟩,Z1379,Z2170,Z3341⟩,⟨⟨Z621,Z4130,Z621,Z621⟩,Z1547,(R u112 Z2371 112),Z3637⟩,⟨Z924,Z1760,(R u120 Z2790 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,Z1809,(R u127 Z2852 127)⟩,⟨⟨(R Z352 u69 69),Z3970,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1223 120),(R u101 Z1987 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z520,Z4069,Z520,Z520⟩,(R u21 Z1452 21),(R u112 Z2256 112),Z3454⟩,⟨(R Z692 u16 16),Z1591,Z2557,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3907,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1064 85),(R Z1865 u116 116),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z443 65),Z4001,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1280 121),(R u112 Z2055 112),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z545,Z4090,Z545,Z545⟩,Z1504,(R u37 Z2287 37),Z3521⟩,⟨(R u80 Z806 80),Z1659,Z2615,Z3753⟩⟩,⟨⟨⟨Z150,Z3929,Z150,Z150⟩,(R u85 Z1107 85),(R u101 Z1892 101),Z2999⟩,⟨⟨Z474,(R Z4029 u20 20),Z474,Z474⟩,(R (R Z1340 u92 92) u122 122),Z2135,Z3319⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4112,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1532,(R Z2353 u48 48),Z3598⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,(R u37 (R u21 Z2716 21) 37),Z3789⟩⟩,⟨⟨⟨Z188,Z3949,Z188,Z188⟩,(R u85 Z1168 85),(R u101 Z1933 101),(R u121 Z3041 121)⟩,⟨⟨Z501,Z4050,Z501,Z501⟩,(R Z1389 u92 92),(R Z2193 u44 44),Z3352⟩,⟨⟨Z645,Z4143,Z645,Z645⟩,Z1552,Z2380,Z3653⟩,⟨Z929,Z1765,(R u120 Z2794 120),Z3858⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
