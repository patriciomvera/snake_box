import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2717209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (lf 4058562945784431820814) (lf 7583965263) (lf 68726792429645)) (node (node (lf 26940249612297) (lf 125354795368476) (lf 26940249612297) (lf 26940249612297)) (lf 34088551759894) (lf 122610110881943) (lf 9445818464106941382832)) (node (lf 981886983818403986) (lf 69823350956091) (lf 139103322218701) (lf 2072701)) (node (lf 15369412773) (lf 118211393151111) (lf 57731139264549) (lf 3260675))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 123709085556881) (lf 1135039063399170220)) (node (node (lf 3025491222364862709779) (lf 123157516910646) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8254890043) (lf 136354476007638) (lf 2023635)) (node (lf 103914654638229) (lf 140200551866551) (lf 69825498701903) (lf 2089087)) (node (lf 15503515783) (lf 745549) (lf 9003074085041038983332) (lf 3211543))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (lf 16174686353) (lf 14295916691) (lf 140203907735759)) (node (node (lf 99516339626131) (lf 117661971955796) (lf 99516339626131) (lf 99516339626131)) (lf 33539064504349) (lf 9224371956933029675162) (lf 16443547861)) (node (lf 999903581619568790) (lf 12953559217) (lf 14967070935) (lf 9445881518900173848766)) (node (lf 483375) (lf 14027432133) (lf 9076843046387410583718) (lf 3227941))) (node (node (node (lf 95118293082253) (lf 1490998) (lf 95118293082253) (lf 95118293082253)) (lf 33538661720085) (lf 8117540287063797563540) (lf 62129722499121)) (node (node (lf 12282159239) (lf 139653010145376) (lf 12282159239) (lf 12282159239)) (lf 139101174472891) (lf 68725718556701) (lf 17249018073)) (node (lf 12953329809) (lf 125908377182341) (lf 123710025179345) (lf 141304224686273)) (node (lf 12684992677) (lf 5302181903) (lf 136904835916005) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 5436448785) (lf 13429788191944442740780)) (node (node (lf 7674638247921714299016) (lf 138548935098396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16577388711) (lf 9076798002144061571270) (lf 1007667)) (node (lf 51129505521691) (lf 69823216705591) (lf 121510330736797) (lf 68727664902236)) (node (lf 125906229436549) (lf 126457663250566) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (lf 12953460911) (lf 1008921229322190992) (lf 62129856897103)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 12819341499) (lf 6241869907) (lf 2056371)) (node (lf 8117414157133615939724) (lf 17114325175) (lf 12913288357932669026382) (lf 69826438225983)) (node (lf 1035927981531652230) (lf 1794253) (lf 61029808136231) (lf 3326231))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 1744981) (lf 140203773452463)) (node (node (lf 117108525670533) (lf 131955623329876) (lf 117108525670533) (lf 117108525670533)) (lf 35738221977629) (lf 53332555816989) (lf 16712130791)) (node (lf 1318945) (lf 5704884293) (lf 17114587351) (lf 141304359002337)) (node (lf 1532079) (lf 14832738501) (lf 62129454243941) (lf 3227943))) (node (node (node (lf 112711552966797) (lf 1835104) (lf 112711552966797) (lf 112711552966797)) (lf 32988905898004) (lf 9003002018649834291348) (lf 508966138500743216)) (node (node (lf 963870385950048390) (lf 139653278580836) (lf 963870385950048390) (lf 963870385950048390)) (lf 139101174472885) (lf 105181121531399715726917660) (lf 8389615707)) (node (lf 123705863938193) (lf 5839118407) (lf 9445746397716005191888) (lf 141303419248833)) (node (lf 15906349229) (lf 14027448519) (lf 16712016103) (lf 3309885)))) (node (node (node (node (lf 1089541) (lf 3162451) (lf 1089541) (lf 1089541)) (lf 16040583343) (lf 6510223377) (lf 139104396091597)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 2039991) (lf 9076798002144061472918) (lf 67076786634802)) (node (lf 18143888187405) (lf 12953575611) (lf 9298167940976811344028) (lf 141304224522429)) (node (lf 1324087980348203014) (lf 5436399625) (lf 486445941139210276) (lf 3293453))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (lf 132503030849681) (lf 6107603027) (lf 69826438291535)) (node (node (lf 46731190509587) (lf 117660629778496) (lf 46731190509587) (lf 46731190509587)) (lf 12819325083) (lf 6376087579) (lf 9224480056518695862450)) (node (lf 10805797007) (lf 35738356260897) (lf 15101321435) (lf 69826371108926)) (node (lf 1450149) (lf 5436448837) (lf 495453140528185382) (lf 3326235))) (node (node (node (lf 1188959098322862084) (lf 3342715) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12550840499) (lf 50583239802948) (lf 1144046262788145326)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 68723839311901) (lf 53332555767885) (lf 17114783959)) (node (lf 53330676293649) (lf 5704818693) (lf 53332690051153) (lf 141304358969537)) (node (lf 4094042157) (lf 15906480269) (lf 7584161895) (lf 3195179))) (node (node (node (lf 1216014783430647814) (lf 2031736) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1499191) (lf 47834326425623) (lf 132507192074449)) (node (node (lf 1270064576834273307) (lf 139653412798566) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 103915996946589) (lf 139103322218715) (lf 13946306041455445753914)) (node (lf 29140078338053) (lf 5839052807) (lf 9445746397715736690848) (lf 9482770506746634698944)) (node (lf 3288719399) (lf 14966972615) (lf 16712081641) (lf 3178821)))) (node (node (node (node (lf 2483200005) (lf 3244381) (lf 2483200005) (lf 2483200005)) (lf 35737416622097) (lf 132506252353743) (lf 139104127590573)) (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (lf 136352328237236) (lf 136904298930391) (lf 2007251)) (node (lf 51131384602653) (lf 12953575599) (lf 53332690034775) (lf 9445872513900345000124)) (node (lf 11745419399) (lf 57179302821896) (lf 9003074085041039229092) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (lf 132504104607917) (lf 6107586579) (lf 13503584176538181550126)) (node (node (lf 46732801187861) (lf 131954281152576) (lf 46732801187861) (lf 46732801187861)) (lf 1548349) (lf 14832853147) (lf 16712114357)) (node (lf 12819062935) (lf 35738289143840) (lf 140202833862863) (lf 9445881521099734106334)) (node (lf 1908873) (lf 7315497029) (lf 131407143297191) (lf 3277089))) (node (node (node (lf 9887652997286160605188) (lf 126453501706256) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 837769598330101906) (lf 119311307530437) (lf 62129856946225)) (node (node (lf 1252047976952643590) (lf 139652339056726) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 68723570745373) (lf 53332555702301) (lf 16577650871)) (node (lf 1297089473536073744) (lf 55531042021381) (lf 53332622934096) (lf 141304224751857)) (node (lf 7315234853) (lf 6376005711) (lf 8121032805) (lf 3326251))) (node (node (node (lf 13892722831) (lf 105563585773596) (lf 13892722831) (lf 13892722831)) (lf 34638307581975) (lf 47834259308566) (lf 9445818464107210014928)) (node (node (lf 14698127515) (lf 139654620758136) (lf 14698127515) (lf 14698127515)) (lf 7084401006900703232156) (lf 139103053766813) (lf 17114816731)) (node (lf 1315106069726666756) (lf 56630151012359) (lf 194620404039779) (lf 3187075)) (node (lf 3154436111) (lf 16040714383) (lf 62129722662957) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (lf 11879702695) (lf 62128917192783) (lf 68726792429613)) (node (node (lf 2951695242168969052172) (lf 126454307012636) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12282388647) (lf 119311441649815) (lf 9445818463007429755056)) (node (lf 1286173) (lf 35738356211759) (lf 123709890863261) (lf 68727732019293)) (node (lf 15369281669) (lf 127007486173319) (lf 59930162520133) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3244383) (lf 13221601413) (lf 13221601413)) (lf 62126769446929) (lf 132505178579089) (lf 1135037413527748780)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 4228341787) (lf 136354476007636) (lf 2023603)) (node (lf 6936696433977169445004) (lf 17114325179) (lf 69825364451415) (lf 69827243663455)) (node (lf 127005875364007) (lf 745551) (lf 1892455) (lf 3227927))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 132504104607889) (lf 14698602707) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (lf 68723570860085) (lf 1810525) (lf 16443547829)) (node (lf 999903581619568782) (lf 12953559201) (lf 17114587355) (lf 9408965512754617893054)) (node (lf 163831125229612) (lf 14832771277) (lf 9076870068535266164902) (lf 3309861))) (node (node (node (lf 112710479126669) (lf 1572928) (lf 112710479126669) (lf 112710479126669)) (lf 32988906012708) (lf 9003002018649834406036) (lf 508967238281003088)) (node (node (lf 14429642887) (lf 126459138850916) (lf 14429642887) (lf 14429642887)) (lf 103916399665309) (lf 68725718491165) (lf 9445854497302812360920)) (node (lf 15100813457) (lf 116561924366468) (lf 141302345490649) (lf 141304224555201)) (node (lf 11611185293) (lf 7449862223) (lf 15638257893) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 7674638256168252850316) (lf 139648446742556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9076653868811560468630) (lf 8191327264458147414166) (lf 811091)) (node (lf 33537051025429) (lf 69823216672815) (lf 139103053717661) (lf 68727664902204)) (node (lf 1368103) (lf 5436399685) (lf 486445941139456068) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3342687) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702673) (lf 1080978823360118928) (lf 62129856897071)) (node (node (lf 7748434236364146507923) (lf 138550679928886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107355) (lf 8255152219) (lf 1859795)) (node (lf 8117414155484147122316) (lf 17114325167) (lf 12913288357382577635406) (lf 69827176546398)) (node (lf 1368229) (lf 1794255) (lf 495453140528414790) (lf 3195163))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557187603) (lf 51132995624981) (lf 131407143362735)) (node (node (lf 117110136348821) (lf 136353669906516) (lf 117110136348821) (lf 117110136348821)) (lf 68723839311925) (lf 68725718605909) (lf 16712130775)) (node (lf 35736342732817) (lf 6778626117) (lf 17114587343) (lf 141304359002305)) (node (lf 12483674284) (lf 15906480325) (lf 66527500755045) (lf 3309863))) (node (node (node (lf 918828891648401540) (lf 1867876) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685058213) (lf 1761367) (lf 141303419363565)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 106115557073053) (lf 105181121517887267174711324) (lf 8389615675)) (node (lf 123708011454621) (lf 6912860231) (lf 8302034753247350751392) (lf 9482770506747171700960)) (node (lf 15906218125) (lf 14966989007) (lf 136905372803301) (lf 3326269)))) (node (node (node (node (lf 1409359877) (lf 3227987) (lf 1409359877) (lf 1409359877)) (lf 16040452239) (lf 7583965201) (lf 139104396091565)) (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 1581237) (lf 9076798001593970114710) (lf 2023669)) (node (lf 33537319477269) (lf 140200686117051) (lf 9298167940976811278492) (lf 139104127525053)) (node (lf 1324114368627269638) (lf 7047094341) (lf 130307766132933) (lf 3244303))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (lf 12953460909) (lf 5704933395) (lf 69826438291503)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 12550824091) (lf 4501428942933745877018) (lf 16980582645)) (node (lf 12819112091) (lf 35738356162593) (lf 123710025162959) (lf 141304358985967)) (node (lf 1351817) (lf 6241787981) (lf 128108608413863) (lf 3178785))) (node (node (node (lf 9731907719) (lf 1179664) (lf 9731907719) (lf 9731907719)) (lf 12148170899) (lf 50583239802900) (lf 1144045712428351662)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 33538661785629) (lf 68725987057749) (lf 17114783927)) (node (lf 1297071879269613584) (lf 6778560517) (lf 53332690051105) (lf 141304358904033)) (node (lf 7315267629) (lf 8707854109071898083468) (lf 8121032807) (lf 3244331))) (node (node (node (lf 9731956871) (lf 2064508) (lf 9731956871) (lf 9731956871)) (lf 34638307680295) (lf 52232641372183) (lf 141303419363537)) (node (node (lf 1270064576834265106) (lf 136355548954736) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 139100905971885) (lf 123709890977949) (lf 17114833147)) (node (lf 55528894341157) (lf 6912794631) (lf 9445746396616225063072) (lf 9482770504547611443392)) (node (lf 4228259887) (lf 16040714439) (lf 1941613) (lf 3227973)))) (node (node (node (node (lf 4630683653) (lf 3277149) (lf 4630683653) (lf 4630683653)) (lf 62126769446959) (lf 123709085573265) (lf 130307497500845)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 136904298930389) (lf 2007219)) (node (lf 51131384569877) (lf 140200686117039) (lf 69825498701915) (lf 9445872513899808129212)) (node (lf 15503581351) (lf 57179973926920) (lf 8707908163813707907236) (lf 3293461))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (lf 132503030833297) (lf 12470404365078758055954) (lf 140203907735783)) (node (node (lf 46732801122309) (lf 136352327729216) (lf 46732801122309) (lf 46732801122309)) (lf 35738222026805) (lf 16846151899) (lf 16980549861)) (node (lf 12819062927) (lf 35738289045536) (lf 15101321423) (lf 9445881521099734106302)) (node (lf 1044931881714614408) (lf 7315628109) (lf 9076870068535266394310) (lf 3293473))) (node (node (node (lf 86321394720901) (lf 136349106503696) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 117112149942421) (lf 62129856716849)) (node (node (lf 12282159251) (lf 125359358771296) (lf 12282159251) (lf 12282159251)) (lf 95509714830349899919622172) (lf 68725987057693) (lf 9372063017957162926262)) (node (lf 10805813393) (lf 11953940565911115702276) (lf 53332622934048) (lf 141304224751841)) (node (lf 7315365933) (lf 7449747535) (lf 8121098345) (lf 3178801))) (node (node (node (lf 13892968591) (lf 116558702215196) (lf 13892968591) (lf 13892968591)) (lf 34088551858214) (lf 51682885550102) (lf 9445818464107210014896)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401697964) (lf 123709890928845) (lf 17114816699)) (node (lf 12148121765) (lf 56630687883271) (lf 15504023779) (lf 3195139)) (node (lf 7449468967) (lf 8781650092566125265038) (lf 68727060930637) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (lf 12819243183) (lf 6510223437) (lf 13429734148748914294828)) (node (node (lf 6493974569610265067656) (lf 131951865233436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819292327) (lf 118211661586583) (lf 1007715)) (node (lf 18143888236565) (lf 69823350956087) (lf 139103322218653) (lf 68727731888189)) (node (lf 99517413499013) (lf 127008023044231) (lf 59930162520101) (lf 3318163))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (lf 11215908654132681342992) (lf 132506252353681) (lf 1957999)) (node (node (lf 12013707411) (lf 126456051843126) (lf 12013707411) (lf 12013707411)) (lf 8254906427) (lf 1794139) (lf 2056419)) (node (lf 8117288054694580748428) (lf 12819292335) (lf 69825364418639) (lf 69827243663423)) (node (lf 127005338427527) (lf 181425459019852) (lf 61029808365607) (lf 3277079))) (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 14430134419) (lf 132507191861423)) (node (node (lf 117110136283283) (lf 125358553464916) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860061) (lf 53332555817045) (lf 16443416757)) (node (lf 999903581619536014) (lf 9445602264933595480224) (lf 140202699579599) (lf 141304359002361)) (node (lf 1433773) (lf 15906513101) (lf 9076870067985174806694) (lf 3326245))) (node (node (node (lf 95118293049477) (lf 1736788) (lf 95118293049477) (lf 95118293049477)) (lf 32988906012692) (lf 9002984002601856041108) (lf 508967238281003056)) (node (node (lf 14429905047) (lf 136354743648356) (lf 14429905047) (lf 14429905047)) (lf 139100906021045) (lf 105180088500219139439820828) (lf 2056315)) (node (lf 15101075617) (lf 125358017388676) (lf 123709890961617) (lf 141303956250849)) (node (lf 15906218149) (lf 7449731087) (lf 136905372803303) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 53331750395921) (lf 132507057823949)) (node (node (lf 7674638256168252850312) (lf 100067638165556) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499317) (lf 9076798002144061571222) (lf 811059)) (node (lf 51129237069845) (lf 11732696719620923932718) (lf 139103053652125) (lf 68727664771132)) (node (lf 56628540203047) (lf 7047012421) (lf 486445941139456036) (lf 3211529))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (lf 16174686383) (lf 1728595) (lf 69826572574799)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 16845873339) (lf 6376087635) (lf 1859763)) (node (lf 8117414157133615890572) (lf 9371810785588751548590) (lf 123710025195735) (lf 69827176546366)) (node (lf 1450151) (lf 14631420108) (lf 495453140528414758) (lf 3277083))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 46734814781461) (lf 140203773255855)) (node (node (lf 117110136283269) (lf 139652204838996) (lf 117110136283269) (lf 117110136283269)) (lf 35738221912093) (lf 51133398294557) (lf 16712130743)) (node (lf 53328528777233) (lf 5167947781) (lf 9371954918371161194702) (lf 141304358969585)) (node (lf 1417261) (lf 13758931085) (lf 7047274597) (lf 3326247))) (node (node (node (lf 918828892453707908) (lf 1884262) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685058197) (lf 52232641470535) (lf 132507192107217)) (node (node (lf 1270046982634954770) (lf 136354877866086) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 139101174472877) (lf 105181121531399715324264476) (lf 8523833435)) (node (lf 1008911880453062800) (lf 5302181895) (lf 9445746397716005191840) (lf 9482770506747171700928)) (node (lf 8707709976289488437388) (lf 16040730831) (lf 16175145189) (lf 3277119)))) (node (node (node (node (lf 2483101701) (lf 3277139) (lf 2483101701) (lf 2483101701)) (lf 8781505959783715618958) (lf 62128917192721) (lf 132507057627309)) (node (node (lf 1812111379) (lf 131953475846196) (lf 1812111379) (lf 1812111379)) (lf 2039989) (lf 123709622509781) (lf 2056437)) (node (lf 51129505521685) (lf 12953575607) (lf 9298167940976408625308) (lf 9445872513900345131228)) (node (lf 1324114369164140550) (lf 57179973926980) (lf 130307497435301) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (lf 11879686289) (lf 6107619411) (lf 13503521126143398363182)) (node (node (lf 29139004465157) (lf 125357211287616) (lf 29139004465157) (lf 29139004465157)) (lf 16845856923) (lf 14967087323) (lf 16712114405)) (node (lf 12819112087) (lf 35738221944865) (lf 140202833862871) (lf 141304358953199)) (node (lf 1908901) (lf 7315529805) (lf 131407143526599) (lf 3211553))) (node (node (node (lf 9731907717) (lf 100065222246416) (lf 9731907717) (lf 9731907717)) (lf 12550856883) (lf 46734747664404) (lf 1974385)) (node (node (lf 47832446984199) (lf 131955757547606) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810925) (lf 53332555767837) (lf 16577781975)) (node (lf 1297089471455658000) (lf 55531042086981) (lf 53332689952801) (lf 141304358904001)) (node (lf 4094009381) (lf 1695823) (lf 66528037642341) (lf 3260715))) (node (node (node (lf 113809185431687) (lf 2080894) (lf 113809185431687) (lf 113809185431687)) (lf 34638307680279) (lf 51682885648454) (lf 132507057856721)) (node (node (lf 10537361555) (lf 138554572243056) (lf 10537361555) (lf 10537361555)) (lf 139100905971869) (lf 139103053766869) (lf 16980599003)) (node (lf 55528894275589) (lf 56630687948871) (lf 1859683) (lf 9482761497348356702400)) (node (lf 7449485359) (lf 13893165199) (lf 68727060930661) (lf 3293509)))) (node (node (node (node (lf 4630814725) (lf 3293533) (lf 4630814725) (lf 4630814725)) (lf 62125695688721) (lf 132505178595473) (lf 139104127393965)) (node (node (lf 3422740499) (lf 116560447045686) (lf 3422740499) (lf 3422740499)) (lf 4228358203) (lf 123159866687700) (lf 2056439)) (node (lf 2213753419977885646860) (lf 17114341567) (lf 53332690001999) (lf 9335178535360133824700)) (node (lf 12282290311) (lf 57179973910536) (lf 9003056068993060733092) (lf 3326229))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (lf 12953460881) (lf 14430150867) (lf 132507192058063)) (node (node (lf 10182836931262867980292) (lf 138551351017536) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35738222026781) (lf 14967070875) (lf 16980549845)) (node (lf 855771900466610318) (lf 35738154827808) (lf 17114603743) (lf 9445881521099733975230)) (node (lf 385069) (lf 6241755149) (lf 9076870068535266394278) (lf 3178789))) (node (node (node (lf 95117487743109) (lf 1277980) (lf 95117487743109) (lf 95117487743109)) (lf 33538661834789) (lf 121510599237829) (lf 62129722695761)) (node (node (lf 14429642899) (lf 131956428636256) (lf 14429642899) (lf 14429642899)) (lf 95509714816837451367415836) (lf 68725718556749) (lf 2039929)) (node (lf 12953329821) (lf 125908377247941) (lf 53332622835744) (lf 141304224751809)) (node (lf 12685025453) (lf 6375989319) (lf 13282196226605860044900) (lf 3211569))) (node (node (node (lf 927837190414786694) (lf 117658213859356) (lf 927837190414786694) (lf 927837190414786694)) (lf 34088551858198) (lf 122610110881991) (lf 8892402629997261095088)) (node (lf 14698111123) (lf 1564735) (lf 139103322218709) (lf 16846119099)) (node (lf 15369347237) (lf 12027736550504854511622) (lf 15436906723) (lf 3227907)) (node (lf 4228243471) (lf 1712209) (lf 68727060930605) (lf 3260743))))) (node (node (node (node (node (lf 141838207991812) (lf 3260747) (lf 141838207991812) (lf 141838207991812)) (lf 16040468655) (lf 7583965261) (lf 13429788193594314162220)) (node (node (lf 7674566190327676371080) (lf 136349911810076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819292311) (lf 122609976533143) (lf 1007699)) (node (lf 33537319477275) (lf 69823350956079) (lf 139103053717709) (lf 68726792364093)) (node (lf 125906229502117) (lf 117661570228358) (lf 55531981545509) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3293535) (lf 13221666949) (lf 13221666949)) (lf 11216124826914795126800) (lf 1080987069898670284) (lf 69826572574823)) (node (node (lf 12013723795) (lf 131953610063926) (lf 12013723795) (lf 12013723795)) (lf 4501284810151336230938) (lf 6376104027) (lf 2056403)) (node (lf 8117414157133615939732) (lf 140200551833775) (lf 12913153249393756520526) (lf 69827243532351)) (node (lf 127005875298439) (lf 1695949) (lf 56631493189671) (lf 3293463))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (lf 3691421747) (lf 981902380739747986) (lf 140203773452495)) (node (node (lf 99516339626117) (lf 126458065109076) (lf 99516339626117) (lf 99516339626117)) (lf 35738221977645) (lf 68725987057755) (lf 17114800375)) (node (lf 999903581216882830) (lf 1613893) (lf 14967038159) (lf 141304359002353)) (node (lf 1532077) (lf 14027432077) (lf 1908841) (lf 3211559))) (node (node (node (lf 112710479093893) (lf 1753174) (lf 112710479093893) (lf 112710479093893)) (lf 29140413874196) (lf 9003002017000365523092) (lf 508967238012370992)) (node (node (lf 118209782145159) (lf 138553766936676) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021021) (lf 105181121531399715726983196) (lf 8523849851)) (node (lf 106113677893777) (lf 1630279) (lf 141302345441489) (lf 141303956250817)) (node (lf 12684992653) (lf 4058707078566841466894) (lf 16175145191) (lf 3277117)))) (node (node (node (node (lf 9798992004) (lf 3211601) (lf 9798992004) (lf 9798992004)) (lf 12819226767) (lf 7584096337) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 105565196386356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1581239) (lf 9076770979996205891734) (lf 679987)) (node (lf 51131384569883) (lf 11732696719070832541742) (lf 9298167940976811344076) (lf 68726725247036)) (node (lf 56628540137479) (lf 7047094343) (lf 468429893160960036) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1543577607) (lf 1543577607)) (lf 132504104607919) (lf 5839167571) (lf 69826572574767)) (node (node (lf 29139004465171) (lf 116561118134336) (lf 29139004465171) (lf 29139004465171)) (lf 12819325107) (lf 8255168603) (lf 1728691)) (node (lf 10805797015) (lf 1581121) (lf 140202833862875) (lf 69827176415294)) (node (lf 1908903) (lf 1679437) (lf 468430992672604198) (lf 3293467))) (node (node (node (lf 1140924423) (lf 3309947) (lf 1140924423) (lf 1140924423)) (lf 3691405331) (lf 51132995510293) (lf 1080995317645164718)) (node (node (lf 810733704834072708) (lf 123159664394326) (lf 810733704834072708) (lf 810733704834072708)) (lf 68723839311917) (lf 68725718605853) (lf 17114783975)) (node (lf 53330676293661) (lf 6778691653) (lf 1843297) (lf 141304358969569)) (node (lf 3288703013) (lf 15906611405) (lf 66528037642343) (lf 3162411))) (node (node (node (lf 1216014781417381894) (lf 1966192) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 9002857884217955877012) (lf 52232641470487) (lf 132507192107185)) (node (node (lf 1270064574820999186) (lf 138553901154406) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 139101174472861) (lf 123709890978005) (lf 8523833403)) (node (lf 1351717) (lf 6912925767) (lf 9445746397716005126304) (lf 9482770506747171569856)) (node (lf 1433647) (lf 14027448463) (lf 16712016101) (lf 3350935)))) (node (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 101553901350691461298487312) (lf 139104127590605)) (node (node (lf 3422724115) (lf 138550545711156) (lf 3422724115) (lf 3422724115)) (lf 2040001) (lf 136903762043093) (lf 2007267)) (node (lf 33537319477261) (lf 140200686117047) (lf 1826911) (lf 9445872513900345131196)) (node (lf 12282355879) (lf 43985163288584) (lf 9003074085041039229124) (lf 3227925))) (node (node (node (lf 4764917767) (lf 3178861) (lf 4764917767) (lf 4764917767)) (lf 16174686381) (lf 5839151123) (lf 13503584177088541343790)) (node (node (lf 46731190509573) (lf 126456722931776) (lf 46731190509573) (lf 46731190509573)) (lf 9224227824150620029082) (lf 16846135515) (lf 16712114389)) (node (lf 10403111055) (lf 35738289143856) (lf 15101321431) (lf 140204578824383)) (node (lf 1908913) (lf 6241755205) (lf 127008828350631) (lf 3244321))) (node (node (node (lf 1155085) (lf 117657408552976) (lf 1155085) (lf 1155085)) (lf 12282388627) (lf 50583239688212) (lf 62129856946257)) (node (node (lf 1252030384766599174) (lf 136353804124246) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 68723570810909) (lf 68725987057741) (lf 16577781943)) (node (lf 1297089473536073756) (lf 46734412128261) (lf 53332555735073) (lf 141304358772929)) (node (lf 3020201997) (lf 5436465223) (lf 7584161893) (lf 3309867))) (node (node (node (lf 11745239183) (lf 100066027552796) (lf 11745239183) (lf 11745239183)) (lf 30239992635415) (lf 51682885648406) (lf 132507057660081)) (node (node (lf 12550643867) (lf 139654083887216) (lf 12550643867) (lf 12550643867)) (lf 139100905906333) (lf 121510733455517) (lf 16980598971)) (node (lf 1315079681447600132) (lf 47834057990151) (lf 6913040483) (lf 3162371)) (node (lf 4228243495) (lf 16040845519) (lf 62129722662989) (lf 3162439)))) (node (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (lf 35737416605713) (lf 132506252353741) (lf 1080994217999302828)) (node (node (lf 5570224147) (lf 117659958689846) (lf 5570224147) (lf 5570224147)) (lf 4094124083) (lf 136354006221012) (lf 2023651)) (node (lf 3394471143134332141580) (lf 12819325111) (lf 69825498701911) (lf 9445872510601273245884)) (node (lf 15503646887) (lf 647245) (lf 9003074083391570215076) (lf 3162391))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (lf 16174817457) (lf 14698586323) (lf 132507192058031)) (node (node (lf 10182981046450943836164) (lf 139650862661696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68723839311931) (lf 16846119067) (lf 16980549813)) (node (lf 999887088542466190) (lf 12953575613) (lf 140202699612375) (lf 9445881521099197104318)) (node (lf 483373) (lf 3984911095072614285324) (lf 8781695141208057757862) (lf 3195173))) (node (node (node (lf 112709673787525) (lf 1474612) (lf 112709673787525) (lf 112709673787525)) (lf 29140480991253) (lf 9003002018649834406084) (lf 62129722695729)) (node (node (lf 118209782145171) (lf 138553498501216) (lf 118209782145171) (lf 118209782145171)) (lf 106115557187741) (lf 51132995575837) (lf 16712130777)) (node (lf 15100813469) (lf 117111747289221) (lf 53332488618016) (lf 141304224686305)) (node (lf 15906250925) (lf 7449731143) (lf 132506789404901) (lf 3244337))) (node (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (lf 30239925518358) (lf 135804653084887) (lf 9445818464107209818288)) (node (lf 14698373275) (lf 35738356244535) (lf 123709890928797) (lf 1144052860663316666)) (node (lf 12148056197) (lf 127008023109831) (lf 1876069) (lf 3252619)) (node (lf 7449600047) (lf 6510223439) (lf 62129722466349) (lf 3293511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cba47ec36f08e9 0x10bc23b48ff8dce 0x7840f181229203 0x1c24343845083c7) (w 0xc4c18d81ca9207 0x2416343872e8627 0x1c6e38f86950e35 0x1c7e36885450911)) (q (w 0x166e2cd86970b41 0x1de42d0c7bd02f1 0x16f2483c0070eee 0x1cb2484c6a30d5a) (w 0x5ec30f490b8c4e 0x116c1e5826f0302 0x1a9c39c445b8d5e 0x9c1b2490d8d42))) (q (q (w 0x1c5422f84630c16 0x243e21f86bd0dea 0xeb2488c68904f9 0x11da489c53b0a62) (w 0x30c00749158d1e 0x117c2318027122f 0x11a434c84609233 0x11a6353846288c3)) (q (w 0x9f248dc6bd0e2a 0x1bcc38a491d848e 0x114a490c6bd123f 0x1b442464923885e) (w 0x6ce0d9826e924b 0x122e24586a10921 0x124612b82550201 0x249e10482850351)))) (q (q (q (w 0x247e3598745123d 0x72a494c69d0e29 0x16aa188c3110632 0x1d2c38c43198aee) (w 0x182c490492b8de6 0x22f445f88b9116a 0x2134401492d915e 0x24c63798718925f)) (q (w 0xba617486bf1255 0x1b8a499c42f08e9 0x1adc37149358d66 0x1bcc1798718926f) (w 0xcac0e549398e92 0x24f63a286e29277 0x11d249fc5cf0ccd 0x1a2c2c749418d16))) (q (q (w 0x251614788629287 0xa5c438494790c2 0x1caa4a5c8631293 0x1a1c395494d8dce) (w 0x218a4a8c475129f 0x10bc22a49538526 0x255e373872c92ab 0x1cba4acc6f30e2d)) (q (w 0x2576373895b860a 0x1eaa4afc7491261 0x1e8406c47ab909a 0x258e11981ca92c3) (w 0x9ea4b2c24704cd 0xcea0fcc1fd03f2 0x17cc38e496785fa 0x152424549698986))))) (q (q (q (q (w 0x25b6305871a92d7 0x232a3c2c7850f4d 0x20223d3c6b30d7a 0x70c1d287d71052) (w 0x25c6052800e92df 0x25424b9c6430395 0x1f621f0c3e107ca 0x118a1f2c1c30f12)) (q (w 0x241423a47d9887a 0x25d618e814492a3 0x163a4bbc19d0095 0x1afc38c49798d1a) (w 0x1bdc0e5497b85ea 0x1e8e42487a292fb 0x118a4bfc6270e61 0xeb24c0c50b0d7a))) (q (q (w 0x261627b89838a12 0x1c6a3d4c7890f51 0x262628689878c22 0x262e43785d510d5) (w 0x95c4c6c0f50155 0x1b5c2e1498f8186 0xc840e54991833e 0x265626988729327)) (q (w 0x1cba4cbc5f30e35 0x1bd426049998dda 0x267628085689337 0x70a4cfc68f08a9) (w 0x14144bd47d78fae 0x12d41e483ac9343 0x268e2b8857307e2 0x1a0a4d2c23f0d01)))) (q (q (q (w 0x14f44ba49a7846e 0x241423b497582ca 0x136c16b870c9353 0x26b64c289189357) (w 0x1c324d7c5f50e1d 0x16c04249b189b6 0x26d6373870c9367 0x21aa4dbc30504f5)) (q (w 0x1c3c2f985f50b32 0x1d34439886f09b6 0x91c4db88750e8a 0x2174430885f0592) (w 0x26b40cf82950356 0x1adc4a5843d0316 0xb2c4da49b98dba 0xfc425e854c9377))) (q (q (w 0x1ac209ec145027a 0x1d0c43a44bd8dfa 0xa44430454d8a3e 0x26fe3478264937b) (w 0x1d1443189b710e9 0x9c4b849c18eba 0x2704289845f08c6 0x1ac4122828310c2)) (q (w 0x40c35b818b0a9e 0x11d417e854c8507 0xa44430824704f6 0x62c1b38283085a) (w 0xa0e35b86e30092 0xb5c431875d10e5 0x103c2ae45138592 0x21bc0a7851f0a9b)))))) (q (q (q (q (q (w 0x1d143ac886310ea 0x25c635b86e30eba 0x1b944b889b110e5 0xe1c1d583f10506) (w 0x1b8c289804908d6 0xdfc4dc42838d6e 0x16e4024828310ce 0x1b2435b86e30b6e)) (q (w 0xe1a141c85f0b66 0x12414183a71372 0x16cc36486e30b6e 0xb2c38642838d6e) (w 0x1b9436e894b0a27 0x130c285885f10e6 0x1adc02486a71232 0x20fa48cc28310ba))) (q (q (w 0x18d44b8c3a5125e 0xe1c21e89ac9363 0xd1c1ca49ad8092 0x1d0c17e827a9373) (w 0x218412389b710ea 0x26b41f8894b033e 0x217c141885d1232 0x1adc2dc818b0dba)) (q (w 0x1a244ad42838d92 0xa0a48cc51f136e 0x24644de4283852a 0x9ea4d6c18b1233) (w 0x270e42f89c1848e 0xbf41428861052a 0x1b244d688750e82 0x1bcc39c49ad8316)))) (q (q (q (w 0x1b844d6894a938b 0x21243be49ad8dba 0x272600387d3138f 0x165c2ce81e50c41) (w 0xb9417981ca9397 0x1c4e38804939b 0x67c43049c7874a 0x27461238262939f)) (q (w 0x16324e9c8491009 0xfc44d649d58d0a 0xa0c24b8867070e 0x11d2141c5b90092) (w 0xd3c22849ad8a3e 0x21cc43584d313af 0x276621786b30d6a 0x11424edc42f1359))) (q (q (w 0x134c4e589dd868e 0x21aa4efc86510e6 0x1d344ef89e193ae 0x21cc26989db10ea) (w 0xd9c43289d9085e 0x218c48c887493b3 0xe9c4ec875d0e8a 0x1240c5846b070e)) (q (w 0x246614185b70b66 0x13024ecc1490119 0x16624edc0f909f2 0xc144e049df8c2e) (w 0xa54430885f13c7 0x9ea4f2c18b033e 0x279443149e78d1a 0x1d763a288750eba))))) (q (q (q (q (w 0x279617382f70395 0x51409f82b10659 0x1e1e3c48786865b 0x1dc412c86f90d61) (w 0x1e263108297038e 0x1d3443189bb10e9 0x2c3c447678ece 0xeb44e5844306c6)) (q (w 0x6ac2ce4789852a 0x153c3c483cb1397 0x1e240d585988f13 0x134c14a885f0ece) (w 0x217a3c4c86510e6 0x21bc3b389e9852a 0x134c3c4886b0bae 0x21ba3c4c86510e6))) (q (q (w 0x217c43587670bae 0x21aa3b3c6b90d6a 0x272e1a3834f1396 0x21cc26987670f11) (w 0x272c1ca476790ca 0x162a3c4c86506ce 0x27ae22889cb8d16 0x1ad4435834f0729)) (q (w 0x21941b387670f12 0x1e262f987088ecf 0x90443a867d0dce 0x104443788530e9a) (w 0x67c3b383fd081e 0x16dc2dc85b30d92 0x21cc269886706fe 0x1ac23b3c28310ca)))) (q (q (q (w 0x1d743b349ed84aa 0x1b94397475d9232 0x246637387088ecf 0x278a4f7c40f0ab1) (w 0x1bd435849f18316 0x135405c845293e7 0x1b744f8894a93eb 0x273e4e7887513d2)) (q (w 0x21724fbc6dd1295 0x152439c49f982ba 0x21824fec69513f7 0x1d0417e828504f6) (w 0x219c4fe86e308fa 0x27fe0c5868f085e 0x11f439c86e50e19 0x252c42f82cb093a))) (q (q (w 0x134c2a786dd052a 0x16e41418865139e 0x1d742d986c90dc6 0x11d44fe88669403) (w 0xa0c43289ff06ce 0x280434a87390a2e 0x16e43ae89cf0d92 0x24cc43349fd8b66)) (q (w 0x1b8c39c847d0a2e 0x27fe1b386b30de6 0x273c4ff89fd10e5 0x1b2414188650eba) (w 0x1b8a141c5b90b66 0x17d4453475d8d6a 0xb2c13249cf9146 0x103c2af49fd848e))))))) (q (q (q (q (q (q (w 0xfa430a83ac93ff 0x19e2500c6810cf6 0x1ce2501c68103be 0x1a543714a0588fa) (w 0x281e3a0873b08fa 0x282635b84970dc5 0x188a505c2cb0671 0xe1a506c6791406)) (q (w 0x72a507c74107e2 0xb2c19e4a118df6 0x28562fe870a9427 0x9fa50bc6590e15) (w 0xd3c22b4a19848e 0x28761fe855e9437 0x287e37384d30a25 0x1df63bf877d000d))) (q (q (w 0x114a3bfc6b50b2d 0xd12510c2670d1e 0x188a511c2090406 0x289633d8681078a) (w 0x240a513c5f50e11 0x16642ce85f3068e 0x28ae07b81409453 0x211a25ec4430979)) (q (w 0xd3c4514a2d87ca 0x28c61dc8708945f 0x72a519c0ad08ad 0xbf43964a358336) (w 0x27264e481c2946f 0x167251cc4110abd 0x99251dc16f068e 0x103c1ca4a3d8d12)))) (q (q (q (w 0x1f4e3e981c2947f 0x290622986870e11 0xe92521c6850b15 0xb8c0e54805900a) (w 0x1a1c3864a4585e2 0xe52524c451148f 0x1b8a525c34f0bae 0x281635986f3140a)) (q (w 0x150c526c0f90981 0x103c5254a4f8df2 0x294e30d859894a3 0x1bec0d583ad0396) (w 0x11f410487390df2 0x82635a86e3140e 0xada054c0a904b1 0x18642cc42b781ee))) (q (q (w 0x295e1a3845494ab 0x114252cc6890e5d 0x1ddc0034a5b89a2 0x13542ad47778ef2) (w 0x2976068847a8ef3 0x22c252fc6e7144d 0x3e41d64a61852e 0x2996379873a94c7)) (q (w 0xbe2533c4d510ed 0xc045164a6983d2 0x1cac39781ff0c6a 0x2b4261846294d7) (w 0x29be347827e94db 0x11e2538c3610b39 0xca43a14a738d1e 0x29de024838694eb))))) (q (q (q (q (w 0xce253cc0f5024d 0x8d40474a7b85fa 0x29fe030808a94fb 0x2a0613286890e19) (w 0x22a541c2d704c9 0x95c3584a858476 0x30c4c64a878882 0x263e220898e931b)) (q (w 0x226a544c3230e85 0x28241c34a8b833e 0x2a3e3ac8680951b 0x27d2548c0f9024d) (w 0x2e41324a93885e 0x10f42464a9585ae 0xad415986b0952f 0x17f416a870a856b))) (q (q (w 0xe9449788209533 0xbea295c52b125f 0x1bec54442fb8556 0x82e105807c9513) (w 0x283a54dc68708e9 0x270c4304a07940e 0xe1c1f8874105fa 0x1b2414a80490316)) (q (w 0xb2c38549c38b72 0x237c46d85f5141f 0x126446e88911166 0x284410486e31402) (w 0x1ce434a86e50df2 0x270c1bf8a050a92 0x6b414a819b052e 0x16e42db85b30d92)))) (q (q (q (w 0xa1450342098506 0x16cc02486c90412 0x298a104c8750b72 0x244c0a2814107ea) (w 0x16ce1a38460850b 0x12322dbc43d08c9 0xa0c43448df8a92 0x82610488750e9e)) (q (w 0x1c32489c1490671 0x138449149c389c2 0x19ea503c0b9140b 0x16aa531c681078a) (w 0x2a7e23c8a9d8d16 0x1caa550c0770119 0x13842294aa38c4e 0x17842bd85c0954b))) (q (q (w 0x1840964aa78d92 0x2aae29984889553 0x2ab6221852d0911 0x1b6406f8445091d) (w 0xb7c17581ca955f 0x2ac629e873c85bf 0x25ba559c3f30ca1 0x16ba55ac6310c66)) (q (w 0x15ec2de4ab78d16 0x2aee34285aa9573 0x15c255ec4190ae1 0x14cc2b84abf8a6e) (w 0x140c2b94ac18832 0x2b162fa870a9587 0x2b1e31283670b89 0x852564c5f50b21)))))) (q (q (q (q (q (w 0x2adc23c4acb80ee 0x2b3e1b7847a959b 0x49a54bc495152d 0x182c38b4ad181ee) (w 0x232431388c695a7 0x2b5e1b7847895ab 0x1cea56cc0410b81 0x104c1ce4adb8d4a)) (q (w 0x1e1e3c3800695bb 0x264a56fc0770289 0x13843874993864e 0x2b8e2bb85ac95c3) (w 0x19a2572c6270cc9 0x15dc2d74ae78826 0x1cea575c36f15d3 0x104c4294aed9422))) (q (q (w 0x2bc627e846295df 0x2bce17682e10395 0x16ea57ac0b91549 0xb4443b4af78af6) (w 0x190c5084af99156 0x1fca57dc7410e7a 0x2bea4e9c3a513a6 0x1b3c31d8a891276)) (q (w 0x2bfe352859e95fb 0xc8c39e4b018e2a 0x1d02581ca110396 0x239a39fc73f0d3a) (w 0x10c1054741869e 0x82e3658a088087 0x24e2054c2b30151 0x1aec4ef42b38d7e)))) (q (q (q (w 0x277e35d8a549273 0x2baa504c6c114e1 0x1aec5804a558b9a 0xa160af828494e3) (w 0x1a1f0c52507c1 0x1dec00347838f06 0x1e3c080068ef7 0x70a3c0c7cf0385)) (q (w 0x1f540e147cf8fa2 0x1f4640083a48387 0xe923eac8030749 0x20241d24801900e) (w 0xe9640583a49007 0x10ea403c8130875 0x204421d4809902a 0x202e41785788877))) (q (q (w 0x15e2408c8330af1 0x20c42bc4813905a 0x205642886f08af3 0x1e7a378c84f0de1) (w 0x212c3fb479f9096 0x1e0642587808fef 0x10ea3e8c84b0fa1 0x21343df443b9096)) (q (w 0x1dee426877a8f7f 0x1f523e7c84d0f9d 0x213440947d5909a 0x1e5e42487969027) (w 0x1f223e0c8490f81 0x21243f947c99092 0x1fee42487fa8fe7 0x202a403c849100d))))) (q (q (q (q (w 0x210c3fe480b9092 0x1e42180068ffb 0x20020e1c8430385 0x20a43c848019086) (w 0x1e6e414879a8f23 0x1eea3d7c8290f5d 0x20a43fa47bb9052 0x1ffe41487fe8feb)) (q (w 0x209a40ec8291039 0x20a43c148279052 0x200e41488028f07 0x1ec23e2c7ef0f89) (w 0x1fbc3e647b18fde 0x1e3e3f7878e8f9b 0x1faa3cec7ef0f39 0x1fbc3f147eb8fde))) (q (q (w 0x1fbe1d4890e8fc7 0x272222dc69908b5 0x1702414c24b0492 0x20be0cf882d8dae) (w 0x1a0c37b823705f1 0x1aec305871b0e2a 0x107c33c48318bda 0x7a438c48338c1a)) (q (w 0x1a9c424c61f1087 0x1af423184610796 0x992425c4fd1236 0xb2419e484d848e) (w 0x88c2fa8ae6909f 0x179c31d867a90a3 0x10dc1b8877c921f 0xcea575c47708f6)))) (q (q (q (w 0x17544534b018446 0x17644744b059146 0x2c1e2ec88a291d3 0x15a2424c8490e29) (w 0x176c5734b098832 0x2c2e1a3846695cf 0x1b942e286250e59 0x10c44e34b0d8d4a)) (q (w 0x103c1ce4b0f8866 0x7960f2861e9623 0x25f2589c99f04c9 0x25f638d871903be) (w 0x266258ac6f30e79 0x102c1d249998a36 0x1aa438e44038806 0x157c4b48668962f))) (q (q (w 0x2c6612882b692d3 0x1bd42a0844313b5 0x111406e80aa93b7 0x2ae06080f504a6) (w 0x2c6e401883b0c11 0x114258ec24f04f9 0x146c2ad4b1f898a 0x2c52591c4c51643)) (q (w 0x2c52592c6d10a92 0xf3c30f4b278da2 0x2cae29f83ac9653 0x1c62596c68f04f9) (w 0x70c3f34b2f8dee 0x2c9a16ec2dd0fcf 0x2cc63a58549063a 0x1b2590c4c91641)))))))) (q (q (q (q (q (q (q (w 0x145c3974b33879a 0x142c0658462966b 0xf3c38c4b378d7e 0x2cee06684629673) (w 0x2cf62a385410759 0x2cfe2bb86270b55 0x2c525a0c68904f5 0x17cc3314b438e96)) (q (w 0x2d1e18e8344968b 0x1cc5a4c0610109 0x2d36205855e9697 0x198a5a7c3e30cc5) (w 0x17d42c54b518c4e 0x2d563738ac496a7 0xc3618681c30fd9 0x8c1b24b57853a))) (q (q (w 0x4b42338b59879a 0x1a425adc6c50196 0x1bac3864b5d849a 0x1d0a5b0c2c516bf) (w 0x38c0074b638da2 0x7d43964b6581ba 0x7d43984b6783e6 0x1d2c4ac4b6983e6)) (q (w 0x2db60ae8b4696d7 0x2dbe3e888370c0d 0x2d045b34b7183a6 0x2d1a5a0c1f303e2) (w 0x1f444064b478eaa 0x2dce3a389c4901b 0x3a5bac3291629 0xa02073c0e701be)))) (q (q (q (w 0x1c3a5bbc1f303e2 0xd544f54b7983a2 0xafc5af4b7b8c02 0xec4521870896fb) (w 0x5745a34b7f8c02 0x2e062a488be968f 0x2b8a5c1c0370b5d 0x1632571c1f503e2)) (q (w 0xf8c2d54b858aee 0xd45c14b8787ba 0x1b442a4873c9707 0x1a025c4c6f30652) (w 0x15dc2c54b8b8c76 0xedc1dd8590971b 0x12a404c843a971f 0x1aa438c443b8896))) (q (q (w 0xeec5b844a984de 0xc04377872e96e3 0x1d1c3a588b89723 0x22fc3b088f69727) (w 0x1a342c54b939726 0x22f43aa88fa972b 0x162a5c9cb9311ea 0x1afc2544b978776)) (q (w 0x2e662bb8b828953 0xce25cdc43d08cd 0x17cc38a4b9d8572 0x2e861ed872a973f) (w 0x1c2a5d1c5210aba 0xce25d2c60303a2 0x16143484ba78602 0x1c2a5d5c7031753))))) (q (q (q (q (w 0x1c1c2c84bad9486 0x3be3d580ee975f 0x2e9630189d51749 0x1dd25bcc1d316f1) (w 0x2ec639e87430c76 0x2ece21e80cb08cd 0x122a5dac0e50515 0x5bc2c84bb78a2e)) (q (w 0xec41da89ea9773 0x2ede1b38bb69777 0x1cba420c8410c69 0x1bbc3964bbd8a42) (w 0x2f0632089c4977f 0x1afc179861312b1 0x1e420e808a9787 0x28de3128a36978b))) (q (q (w 0x1afc5e3c7471261 0xec41da89029793 0x2bec11c83449797 0x2f363aa831d02ba) (w 0x2f3e401883b0c09 0x211c31a4bd183b6 0x2e9e15f8ba697a7 0x16f25eac3070675)) (q (w 0x2f0a5ebc63f0346 0x1fb41874bd98e8e 0xafc17f8338861f 0x2f6e35287428fdb) (w 0x25ba5eec43d0925 0x42c2594bdf9722 0x2f8621884508217 0x2bea5f1c6f70e39)))) (q (q (q (w 0x2bb25f2c7550626 0x1d5411c822f0626 0x2f9e18e873e95db 0x2fa612181610689) (w 0x17042dd820d0395 0x1c6430986a50dee 0xf241b24beb8e36 0x2c062846308ca)) (q (w 0x2fbe37b871697db 0x2c9c4e282111605 0x18fc2e14bc39786 0x2734309871697e3) (w 0xd1c1cc4bf38396 0x1a942de4bf588ca 0x17943a6863b0e72 0x1ce435285ba97ef))) (q (q (w 0x2fdc31d828317f3 0x2bea5fbc74d0bca 0xb443864bfb8656 0x146c4014bfd89b6) (w 0x146c4024bff8a42 0x10c458f4c018a42 0x10f424b8462963f 0x30163a6820a9807)) (q (w 0x1d0a603c5f50cd1 0xfa42134c0987e6 0x1036206855e9817 0x72a606c4db0ab5) (w 0x157211cc239045e 0xd9c2494c0f8822 0x124c35585c09823 0x305626988aa9827)))))) (q (q (q (q (q (w 0x305e26985f513d5 0x1c3a60cc0c5001d 0x8443274c1b8572 0x307e59389c5183b) (w 0x3a610c6e71215 0x19045064c23888a 0x3096031812c941b 0x309e30885071241)) (q (w 0x1cea614c0770115 0x212615c6430656 0x1d343714c2d80e6 0xf742ae4c2f8d8e) (w 0xcea618c3ff072a 0x18042c54c3395c6 0x15243a14c358696 0x30e61e58364986f))) (q (q (w 0xe5261dc577170d 0x2e1c2ae4c3d87ba 0x31061b58394987f 0x310e30083551205) (w 0x9ea622c1a90375 0x9fa623c303031a 0xf5c2d54c49831e 0x30fe61f8c4b87b6)) (q (w 0x18da626c3670729 0x7c0454c4f907e 0x87c19e4c51811a 0x31562f9870e98a7) (w 0x5da62bc53f0911 0x8242de4c5983b2 0x82636387210b76 0xeb262dc3f30711)))) (q (q (q (w 0x317e27d8c5d89de 0xea42884c6188be 0x1e9406b45118a2a 0x3540c94515800e) (w 0x23400f806c98c7 0x53c3bc401f8116 0x4fc107807c80db 0x1f61d585310282)) (q (w 0x2992107c6b708c9 0x1d7c38a4c658da6 0x88c2f98ae698cf 0x31ae28b847498d3) (w 0x1c52636c4fd08c1 0x17d45d64c6f8c16 0x31ce1f4838698e3 0x2bb6367863b15d9))) (q (q (w 0x2b6263ac34f0731 0xb2c4d7403f807e 0x31de2f9858a95b3 0x19a263cc74b14c9) (w 0xfc41c44c7b882a 0x31fe2478c7d891a 0x3206314836b0b55 0x166255bcab711f9)) (q (w 0x16f2641c60f030e 0x1662141c5bb0506 0x15ec3bf4c858af6 0xb444da4c878bc2) (w 0x322e21e848e9913 0x3236177850b1255 0x1b242f0857b0505 0x3246316872a991f))))) (q (q (q (q (w 0xf9a649c1d916dd 0x18b41b483e187c2 0x5dc3e0880487cf 0x325e3638b14992b) (w 0x1cf264cc34f0b1d 0x12543ec47518ea2 0x326e27e871a8fb3 0x199a64ec34f08a9)) (q (w 0x272c22a4c9f8446 0x15dc2e4858c9397 0x328e26b89fe9943 0x32961678b790679) (w 0x329e25384ad08a5 0x32a631282fd12ad 0x118a655c57b0d61 0x1adc656c45f004e))) (q (q (w 0x285e50b872c995f 0x1b2658c2470d21 0x190c39f4cb38a3e 0x32de1098144996b) (w 0x10942b74cb98e7e 0x1ce265ec75f1977 0x2d7265fc6cf0c76 0x14e439f4cc18542)) (q (w 0x992662c6411987 0x332605c8cc78592 0x1b542474ccb848e 0x333e177871a999b) (w 0x119a668c2ef0e31 0x14f439f4cd38b2a 0x19042a5873e99ab 0x1af4285871c99af)))) (q (q (q (w 0x1bcc176871699b3 0x5e266dc6190d76 0x1bcc4d04cdd8f82 0x337e35e8af09343) (w 0x2ac2670c6f31855 0x1d6c36386f30656 0x12341f8848e99c7 0x1b2c24b848c99cb)) (q (w 0x2cd659a848c99cf 0x1b8a64bc745192d 0xc1419c4ce98d92 0x1acc24d8af099d7) (w 0x118c1e4846499db 0x33c6165826299df 0x16aa679c37f0e3d 0x1b9c5514cf58c4a))) (q (q (w 0x1b242f286e299ef 0x33ee2f08ce899f3 0x15c267ec16b0add 0x11c2464cff82c6) (w 0x10f424b8d018912 0xc144854d038d96 0x341e07184929a0b 0x1b2c24c87650dc5)) (q (w 0x342e30585989a13 0x822686c15f0ad9 0x1b9c6824d0f8d4a 0x1a842c986e29a0b) (w 0xd9248dc91b18da 0x1cf2688c60b0c22 0x1b1c60ec739183a 0x345628f895c9a27))))))) (q (q (q (q (q (q (w 0x124a68bc0ad04c9 0x12fc0804d198702 0x6d41374d1b8dee 0x31be35d8c6e9a3b) (w 0x347e34e86a71a01 0x2a0a690c2c91099 0x11042314a83848e 0x34960a5833c9a47)) (q (w 0x19fa5f7c60b17dd 0x7ac3104205840a 0x34a62bd859c9a4f 0x2b4a695c52d1335) (w 0xc1419b4ad38d76 0x323635e8c8c9a5b 0x34be29786f90981 0x34c61f583ed0e7d))) (q (q (w 0x117c699c6a70e29 0x34d635e83c1078a 0x285269bc2471529 0xc1413e4a15859e) (w 0x33fa69dc2471a73 0x104c3334cff8a7a 0x188269fc2231a7b 0x110c6804d4183d2)) (q (w 0x351628b87309a87 0x351e2118063011d 0x352634183ed0cf5 0x2f0a670c74719c1) (w 0x5bc2cd4bc38e8e 0x3536322867a9a97 0x1a026a7c14f0671 0xe242444d518c82)))) (q (q (q (w 0x355626984509aa7 0x19a26abc4430919 0x356e38e8d598be6 0xa2a6aec75f12d9) (w 0x1d1c38a4d5f8db2 0x358635d86f30c16 0x29d26b1c1fb0c6d 0x130c5cf4a758da6)) (q (w 0x1af422f4b9f8b16 0x1d244904d6589fa 0x85c19b4d6789fa 0x35ae261871c9ad3) (w 0xa2a5e0c5391781 0x28326b6c6d30652 0x28363a983a70832 0x2c626b7c91504fd))) (q (q (w 0x72c5088a450646 0x8c611d82311633 0x122c24683851845 0x24c4e44c238daa) (w 0x9ec623827f05fe 0x35ce10386509ae3 0x19ea6bac22912c5 0x1c6c4f2863f045a)) (q (w 0x35e621784789aef 0xe1a6bdc6cf0b75 0x35f62de85bf0daa 0x35fe1dd84a70749) (w 0x170a4f6c6d713d9 0x25ba6c0c63b0d9e 0x24da6c1c3090616 0x7ec0c849378936))))) (q (q (q (q (w 0x20ba6c2c5ab0b5e 0xedc1ca4d878af6 0x36262fd84070e12 0x1c6a640c5d11901) (w 0x2f8a6c5c2ef0ec2 0x1e1a5f1c1cb13ca 0x29226c6c0b30176 0x7ac0454d8f89a6)) (q (w 0x13c42218d2a9b23 0x40615881009a57 0x23aa6c9c7491561 0x3192475c5d30bb6) (w 0xaa40e54c659326 0x365638c871503d2 0x315a414c82904c9 0x26aa62bc6d10886))) (q (q (w 0xb543864d978dce 0xe2e1c585589b33 0x91c125801d0a29 0x366e227826504d2) (w 0x35d26c3c5e31b0d 0x1a940ae8345056e 0x33743e94d9d8d5a 0x367e0ec870e99bb)) (q (w 0x368610983f90c9d 0x367e16a8d9f04c5 0x35413f803908f1 0x36962178ad69b47) (w 0xce26d3c4c31369 0x145c23b4da985a2 0x68c55c4dab8e86 0x36b66b584509573)))) (q (q (q (w 0x2c924a7c94f08ed 0x1b3c5324b2585fa 0xae438e4daf8c76 0x19a419e84c30be6) (w 0x88c20a81510abe 0x1ac42da84929b63 0x36d61dc83949b67 0x36de31285170e7d)) (q (w 0x124a6dcc3cb06c5 0x12326ddc7430d4e 0x147c3954dbd8d4e 0x134c4914dbf8dce) (w 0x370e302870a9b83 0x35f25f8c19b17e1 0x28926bec5bf07d2 0x18da512c7550c76))) (q (q (w 0xfcc1c34dc592e2 0x18943314dc78b7a 0x372e6e3882e9b93 0x265a6e6c63b0411) (w 0x7ac30f4dcf8572 0x13445a64dd187a2 0x374e2828718969b 0x1c626eac6a708cd)) (q (w 0x190c5794dd78a16 0x2a861158aa09bb3 0x1a426edc3eb0ae5 0x1b5c55c4ddd8dda) (w 0x377e12a82b69573 0xd8a6e6c5e51b99 0x184c38d4de18052 0x184420f86829bc7)))))) (q (q (q (q (q (w 0x1af424a8af09bcb 0xbbc4c44af1887a 0x37a6372873c9bcf 0x4b423086c116b1) (w 0x130c6564b5988c6 0x349e1e88d269bd7 0x339a601c6b71805 0x1d2c66d4ce7887a)) (q (w 0x36be3a38dae99b7 0x2eca6f3c7611bcd 0x172c5744bb38d8a 0x2e662e58b9895d3) (w 0xa0a5fbc6cf17ed 0xf0c69a42838d92 0x1d4636387509a6b 0x2cea5f7c6bb17dd))) (q (q (w 0x179c5f84b3b8d8a 0x1fbe27a87ee97e3 0x214259fc5c9167d 0x172c5c248518bae) (w 0x2fb63628bec970b 0x24b2621c4dd1885 0x1b4460f492d9726 0x37b62ea8b52983f)) (q (w 0x2fca586c69d1619 0x73c5d24bf38d7e 0xf9e29283e6974b 0x2ec26d9c6d51b65) (w 0x179c6bb4bb18d9e 0x16fc34f85c29aef 0x170e2208bec8b7f 0x2eea5bdc4dd16f5)))) (q (q (q (w 0xecc5bf4bbb8766 0x2f2e26e8bca96ff 0xf9a5f6c51f11f9 0x1b445e143e78802) (w 0x131426883a49787 0x12a43538cd29bdf 0xbd428587190e36 0xa461c4cd38196)) (q (w 0x12a438d86a708ce 0x142c06582f512f6 0x37440964df18d7a 0x1a426f9c71b1ba3) (w 0x34c13a87871022 0x11dc47f837106de 0x10bc1a7835108ea 0x99a13ac42f08a2))) (q (q (w 0x1d244e24df582ea 0x32ee3a98cba9bef 0x8ee309823b0d05 0xe6a6fcc3cb0e35) (w 0xf246f04dfb87fa 0x37fe24f856c9bfb 0x9ea5bac6d316e9 0x16b2700c29d053e)) (q (w 0x279e0fa81f313ce 0x15dc701c36f0b55 0x381e2168b0a9c0b 0x1c6a704c475072a) (w 0x114a705c61305e6 0xc40c84e0d8d16 0x1f5441085289c1f 0xd2c2fb858a9043))))) (q (q (q (q (w 0x33460c4e118d16 0x1b4422184929833 0x34c127827e9c27 0x137451884509c2b) (w 0x38660fd86389c2f 0x386e3bb87950179 0xda449983d90735 0x387e0a6855e9c3b)) (q (w 0x1ac2710c6490b7d 0x3282399c7350e66 0x19243a147358bea 0x27564ea8ac49c47) (w 0x163c2c581d90c0d 0x376c2b646078d16 0x38963a289c49bb7 0x386a713c4d30ab1))) (q (q (w 0x2c3a714c0d301aa 0x17ec229845706a2 0x141438e4e2b8e0e 0x1b4429a84929c5b) (w 0x107c281856e9c5f 0x7c40fd86669c63 0x38d63438c909c67 0x2ac271bc4951ac9)) (q (w 0x74c58d4ab1863a 0x202258dc6630cce 0xb3c38644ad895a 0x9ec01a80d89013) (w 0x17e44b74e3984fa 0x38ee2c7858d0772 0x38f637685230e55 0x25ba71fc9110e59)))) (q (q (q (w 0xe52720c5230a4a 0x106c1d64e438bb2 0x1d245ba4e458842 0x212430c87149c8f) (w 0x1a5c35584669c93 0x15741d9855a9c97 0x1b2c3ac89349c9b 0x393e1ff896e926b)) (q (w 0x3946438849710cd 0x394e3c187cb0325 0x219272ac8011035 0x16f272bc6dd1ca2) (w 0x39662bd819f0bc6 0x19f272dcd8d0749 0x1e0c3e14e5d8ca6 0x1f4c3e481909cbf))) (q (q (w 0x38963638e249cc3 0x3262731c40f0ccd 0x1b244784e658aee 0x13e41d64e678d8e) (w 0xda41ca44f98a1a 0x3032735c3ff1cd3 0xcbc4a94c0d829e 0x59e0b383449cdb)) (q (w 0x39be0c6830b1381 0x111436c80df0919 0x37e61e48df89ce3 0x21aa6eccdd918f1) (w 0x1a6c2f985f50b3e 0x2bbc4374e738d5a 0x7ac0f4812c95df 0x39de51a85be9ceb))))))))) (q (q (q (q (q (q (q (q (w 0x39e63e8881709c9 0x98c1328019120d 0xe2431d842a920f 0x77c1a24e7b87d2) (w 0xf643314e7d83d2 0x164273fc62d0e56 0xd3c2ec845504c2 0x14941b484749d03)) (q (w 0xdc46c688109d07 0x72417c4e8586de 0x5cc1314e87838a 0x6841c285c09d13) (w 0x386a746c6d51d17 0x14644024e8f8126 0x7d431a4e918a3a 0x138405c8a809d27))) (q (q (w 0x3a5e4c987429d2b 0x2c474cc349138d 0x10bc5028451016e 0x3962502c37106d2) (w 0x1041c34e9b8dae 0x3a7e3c087f09d3b 0x16f2750c0ad12c9 0xe146834ea38bbe)) (q (w 0x3a960fd81929a0f 0x9d6373851f04e9 0x25ba753c42f13ad 0x1a347014ea98bfa) (w 0x3ab616187d69d57 0xe52757c4a712dd 0x1b3c39d4eb186de 0xa2c1b38a5c9d67)))) (q (q (q (w 0x3ad6069847694bb 0x157a75bc6cf18f1 0x1a3c68b4eb98986 0x3aee52c827a9a2f) (w 0x32b271bc43d1c6d 0x3af627e86bd087a 0x3afe3e381d50f9d 0x3984760c2c71d11)) (q (w 0x242c3428e029d87 0x6c41374ec58c4e 0x3b2605d8df49d8f 0x5da765c0d115ad) (w 0x76c2c64ecd8032 0xb2c19b4ecf83aa 0xaec16383e49da3 0x3b5648288fc9da7))) (q (q (w 0x2ada4b0c77b12c1 0x3545664ab786de 0x132c3844acd86f6 0x1241c44ed78dd2) (w 0x3b6e0b782629db3 0x1c2a76ec62b12dd 0xd3c4aa4edf8dce 0x3b8e18287309dc3)) (q (w 0x380a772c16f04d1 0x1562773c8fd0d16 0x25ba774c40f0a3e 0xe22775c5f90bee) (w 0xae41324eed808a 0x3bc626385589ddf 0x3bce2c78c590b15 0x1caa77ac24904c5))))) (q (q (q (q (w 0x1e0a77bc5210c62 0x132c5f04ef99732 0x11d277ec34f1df7 0x3bfe1b784350a46) (w 0x105a780c781106d 0x36c4c6480d901a 0x157a4c6c44104ae 0x3c0e202834b172e)) (q (w 0xf92782c301177d 0x129c3844f0783f6 0xb0c3854f098dd2 0x16241314f0b8dd6) (w 0x3c3e0e8896e9e1b 0x2d62788c0130ef9 0xd3c6f64b598192 0x3c4e09d80849bdb))) (q (q (w 0xcda6f6c5771bd9 0x3c5e1678f158442 0x199c78cc1d30cc5 0x1bbc12482a69e37) (w 0x3c7e1a583949e3b 0x3c2790c4d10abd 0x1f3c3e342a38546 0x3c961d986689e47)) (q (w 0x17ec38483b30cc5 0x30f61ec8c3c9e4f 0x64a794c0e5152d 0x1b647944f239e46) (w 0xc1c18087d69e53 0x3cb655d890a9e57 0x385a797cb991af1 0x14146674f31885e)))) (q (q (q (w 0x73c1314ccf8ec6 0x3cd634285ac9e67 0x103279bc51912dd 0xbfc4b7440d89ae) (w 0x864181833a9e73 0x3cf60ff86669e77 0x1f4a79fc0d50ef9 0x63c5664f4185fe)) (q (w 0x7dc0ff85ac959b 0x38e400387a49e87 0x3d1e0ed86689e8b 0x27d24a1c34f1285) (w 0x1df27a4ccc90d1e 0xf643334f4b8176 0xdc7474f4d87c6 0x391e29e8e469e9f))) (q (q (w 0x3d4619d8113066d 0x1e1a4e1c2d11385 0x1d2458a4f5381aa 0x2f862538be09eab) (w 0x374e3af82f51ba5 0x2e5e1aa8b9708a1 0x11d47abc3df1299 0xdec7974f598a4a)) (q (w 0x200440d84e89e5f 0x3d6e1d184e89037 0x1c327aec3291b5d 0x3d862658f5f8dd2) (w 0x37fa7b1c6030e15 0x3d960b587630a0a 0x1caa274c81709d1 0x370a7b3c71d0dca)))))) (q (q (q (q (q (w 0x1f444b788370dd6 0x1bac3854dc38996 0x1f446e184e89ed3 0x370e182872c89d3) (w 0x19a27b5c6f10d21 0xdc43c34f6d8446 0x1f9c16d4f6f874a 0x2f341758afa8fcf)) (q (w 0x1b9c79883a4979b 0x9a27b8c5230a4a 0x3d8a7b9c2c702e6 0x1d244d04f63859e) (w 0x21a443a885d10e6 0x391c43049a190be 0x3dde29783ac9eeb 0x132c4b782bf09d1))) (q (q (w 0x3da615f8f6889d3 0x3de61a88369138d 0x217a7bdc2a10d21 0x69c2e04e6d9cda) (w 0x12a42f98bb89efb 0x137c4e344a98e36 0xe724e3c0b7099a 0x1d1c4bd4bb987fa)) (q (w 0x3dfe379885d10de 0xf7c3314f8190ea 0xd241d24f8387ae 0xf7c37683a49f0b) (w 0x37727c3c7310e5e 0xd3c1a48f791d0a 0x1cc2742c0b3085e 0x1cc0254f898c5e)))) (q (q (q (w 0x1bbc14e872e8097 0x18ec2bd8d7a9f17 0xeb27c7c5df1f1b 0x3e4e20c8f91883e) (w 0xdbc7cac8030af1 0x3e663488f9786d2 0xda47cb88031ed5 0x3e6e369828a9ed7)) (q (w 0x20127cec3bb0c11 0x3bd27cfc4dd0996 0xe7c7ad4ef58586 0x12ac15088149eb7) (w 0x2bcc35d892a8543 0xbbc1a24fa190e6 0x3e967c284509f47 0x1c3a038c1fd00e1))) (q (q (w 0x1ba408541fd8772 0x42e270842f1ec2 0x92c7b58f7b04c9 0x11542178f971ef2) (w 0x13142688def1b1a 0x3d3a7b5c369085e 0x240422884750036 0x1d1c46e4f4f885e)) (q (w 0x3b9453848dd8e92 0x29c6305896d0572 0x3de2772c02f0735 0x37fa7bdc34906e2) (w 0x1d844594f9782be 0x3d9442e4fa78ebe 0x3ea63be88389ecb 0x3c927d5c3b90cd1))))) (q (q (q (q (w 0x3d34253881b0776 0x100c7d583a49e4b 0x3eb63b188e09f57 0x3ebe3a587491165) (w 0x3eb67d78fad117d 0x2827b2cf6510d1 0x34c23c4faf81a6 0x1a4415288149f63)) (q (w 0x91c4e085b11022 0x3ece35d859c854b 0x3a8a759c63b1d65 0x3a8e367857b0c76) (w 0xc5e36983170e79 0x1e941ee80d708f1 0x10bc6c68007074a 0x21a2003c0b30176))) (q (q (w 0x1a942cb47a59bfe 0x271e05889c69bff 0x3ed636786491bed 0x2c727dbc5df0b2d) (w 0x4c1ce4b1d81a6 0x46c08a83389f73 0x3ede2bd8fb69f77 0x2d727dec0930a29)) (q (w 0x24c05e4b5d8dd6 0x6c1d2879d15ae 0x3f060b288689f7f 0x1e927e1c3030fad) (w 0x3f1643a886f0ea6 0x21b27e3cd831041 0x2bf643a886f15fa 0x187a7e4c9c708a9)))) (q (q (q (w 0x2f2438e83d11cea 0x3dd443a4fcb825a 0x3f360e188249eeb 0xbd437986bf1f95) (w 0xd546d18e5a9f97 0x217c6aa8dc1048e 0xeb272dc42f10e6 0x91c6d14fcf89e6)) (q (w 0x20841ec8b4e9fa3 0x36325a7c5f51e12 0x190c16f4fd39fa2 0x1d5411f873f168e) (w 0x8743eb4b47863a 0x3eac3db82c302a6 0x36343be8783120e 0x251c1238fd11b3e))) (q (q (w 0x21745a3886f13fe 0x355405c80bb0166 0x1464217887310be 0x2c0a7d5c5170a3a) (w 0x6c4119859d0d26 0xd146ce8229036e 0xc746cf89070572 0x217c4a382471fa2)) (q (w 0xd1c434816b0eae 0x21cc43a886b08a2 0x2e4059885d085e 0x21d47d5851710be) (w 0x16620d8cea70526 0x17b4119c17d0c1e 0x6c60d889229b3b 0x241a7d5c04f0735))))))) (q (q (q (q (q (q (w 0x8740a94fd59b3e 0x5f4307859a843b 0x306c1374fd78bda 0x16742cd86ad0be6) (w 0x6c60d888629837 0x8763db821d0fa5 0x3f661cf83a10a51 0x112473680b91ec9)) (q (w 0x21b410b893e9ecb 0x18941a2886f0816 0x5745a38e910d9e 0x1df45a1873f05de) (w 0x2cc7e8831d10ba 0x39b443080b90176 0x1d2c3798317085e 0xc5e0d889230a2e))) (q (q (w 0x11ac18b8f6508a5 0x6c428b86dd085e 0x2c0a0d8c86310ea 0xcac65a43179856) (w 0x33025a3c9cd1687 0x19b46f94cc18b4a 0x1c6c34986bb1bee 0x3d962b786f30e32)) (q (w 0x3f4a797cf2f10d9 0x3545bb4fd3885e 0xc0c58e833b0efa 0x3f7665287d69fb7) (w 0x3f4405982471fa9 0x21cc72d885f0596 0x248c28c851d10c2 0x2df47ee4e5b885e)))) (q (q (q (w 0x17b43618c1a9fbb 0x2b44f088730302 0x10bc22883471246 0x1a2476d859a9837) (w 0x1c3c7efc70d0be6 0x21cc42f85ed0596 0x11441a38c1b13c2 0x153c36e8775085e)) (q (w 0x3f6c7ee4c1b865e 0x36165c18d849fb7 0x38541818fbf0325 0x1f2405e8005163a) (w 0x146428e8e910f2e 0x5e27dfc14f0036 0x7cc19c4fe18b12 0x1c3a7eecfdd067a))) (q (q (w 0x22344558fe38596 0x1c3c19889109fcb 0x306c0d849119e62 0x21847df8fda9837) (w 0x1474748880310e6 0x10bc228801b0a32 0x11441dc89109fcf 0x1a241314911885e)) (q (w 0x53c71489109fd3 0xec42af887310c2 0x114400d825b1fce 0x396c0d88923085e) (w 0x144c42f4e5b8362 0xa3472d451390e6 0x306c3698de89fcf 0x145c43a85130652))))) (q (q (q (q (w 0x306e7f38e5b0362 0x3f740a580511c39 0xb443bb87830f16 0x11e40498e2901aa) (w 0xc0c1404de987ba 0x386c3ca80390f02 0xf944084e1d817a 0x1a4418185830b4e)) (q (w 0x387404b8b1d1c2a 0x20241688e2908f2 0x20842578f091ec2 0x208c4138fda812f) (w 0xb4471485291222 0xe841cf801b0e1e 0x244621784510772 0x114400d8de90361))) (q (q (w 0x218404b8923085e 0x114400d825b1836 0x6c45be8923085e 0x114400d8de89c3b) (w 0x25e04b8923085e 0x10bc22883491c39 0x34a62f18d289bd3 0x22926f4cde910e5)) (q (w 0xf8c2cd85ab0bc6 0x162441088a307ba 0x1a24342826302de 0xb2c2f9870d1ec2) (w 0xd1c60d888d1fca 0x10bc0d88de908a2 0x98c2c489069c3b 0x91c7f182cb1b3e)))) (q (q (q (w 0x114422980b31fa2 0x306c70e8097085e 0x10bc22984510036 0x244204bc1b116fa) (w 0x25c1dc8fe51fc6 0x37a422884531836 0xcda04bc42f0362 0x24461318907039e)) (q (w 0x1f4c348818d0af1 0x244415d82c70de2 0x1d042bf82a504f2 0x20841ee83e308f2) (w 0x3f643c1877d085e 0x64a152c82b048e 0x9fc18186f18b4e 0x18da70ec47304fa))) (q (q (w 0xcf42d8815515ce 0x24440e781d904f2 0x18de1238263120e 0x396e15d82c70fad) (w 0x15fc2bc8c470c6e 0x1a4470e84790e82 0x1f2c15283a3095e 0x211c3be87830f6e)) (q (w 0x2cc7e98fd1048e 0x25c45588970172 0x114c228801b1836 0xa3421781b11bd2) (w 0x3f8c1658f0c812f 0x1144289885f0d12 0xa9621780970362 0x16ac2cd85e310d9)))))) (q (q (q (q (q (w 0x98c1ee83e302de 0x3f8c16588210be6 0x217c43586890d0a 0x11441a38c1b0a26) (w 0xa9404b842f0362 0xee47f1885e854b 0x6c42178451054a 0x12bc28942a5812e)) (q (w 0x25e04b81b1054a 0x21ca152cfe90e19 0x14041d64097812e 0x19243238d95095f) (w 0x1bcc3678df7162a 0xccc33446378e92 0x3efc12283b904fa 0x217471482f504de))) (q (q (w 0x96c4ff814f0aaa 0x21ac0c080970d7e 0x114c00d80ad1d4e 0x6c4217886108a2) (w 0x17b4305859a8e83 0x10bc7bd8450912f 0x18dc56b886c9837 0x145c2398c1b094a)) (q (w 0x21a42178875012e 0x37dc3268b029bd3 0x14043518619075a 0x1afc4af826f0e2e) (w 0xeb270ec7490de6 0x19342cf8fbf8c2e 0xcac58a873f0d3e 0x14a42528e1d139a)))) (q (q (q (w 0x11e406a877d1046 0x2b435f85171bd2 0x21d443487490036 0x21bc3a089a10162) (w 0x6042288347112e 0x25c3808ea710d6 0x10bc430845304b6 0x3547d486089047)) (q (w 0x3d3423c86630442 0xe7c1ee83d907c6 0x1d044d080b11046 0x6c1a3889710de) (w 0x21ac0c0845308a2 0x1c040d8842f10c2 0xa34753825b012e 0x3541b88478873f))) (q (q (w 0x208e2bb858e8e83 0xc8c39f8da10289 0x37a658181cb0d9e 0x3e1265cc32b1971) (w 0x147428c885f1fa6 0x10bc229886108a2 0x217405c885e9c3b 0x14143a48f969d4f)) (q (w 0x145c36e846b0892 0x21d470e88691d4e 0x25c217839f08a6 0x184031861e9c3b) (w 0x388a7c2c12d0e3a 0x3a711c6cf0656 0x3dc07a81cb00ca 0x2b5a7cbc12d024e))))) (q (q (q (q (w 0x189439f4fa981aa 0x37a665c8de89fb3 0x56c2af841510a5 0x1a41d64fdb8292) (w 0x49c07b80f90396 0x191c4f284f9025a 0x5127eec6f31c46 0x3f744368da11d96)) (q (w 0x1d1c3a1886f1fb6 0x145c7538b750652 0x248c05686d30de6 0x27946f14ecb885e) (w 0x21a443785051326 0x2c5419384531d4e 0x2376369842f11ba 0x5240b48b0110a5))) (q (q (w 0xbf419389e51eca 0x21a42828749162a 0x237449180ad1d4e 0x6c428b8ecb0da6) (w 0x21d470e839f012e 0x6c60098b10812f 0x18e419c8cc104f5 0xf94331824d05fe)) (q (w 0x1c7410d82210be6 0x21747bf82f512d2 0x1afc174886310c2 0x130c21788730de6) (w 0x154c2a884d509a6 0x147440188451bde 0xba604b84d1094e 0xc9e3a38b471791)))) (q (q (q (w 0x2082174c28d05d1 0x113c26e84a7187a 0x3204436439f812e 0x166c2cf85e30aea) (w 0x21ac2f986c30302 0x57c7e28b4f0cc6 0xe7c22a834710d2 0x20841ec83e310ba)) (q (w 0x1b74217846b0892 0x137425384c30a2e 0x21ca1cfc873012e 0xe7e04b839f09c2) (w 0x1c5246ec7011341 0xc9c3a4886f168a 0x20841ec83e310d2 0x130c28b88dd09be))) (q (q (w 0x1afc3798097094e 0x34a2174c2e9073e 0x3e7a1cfc6c30302 0x57c75348dd8f82) (w 0xba6174885e92d3 0x3d925a2c0770109 0x21a25a3c74913ca 0x72a5a7c09709a6)) (q (w 0x3eba5e4c22d046e 0x743be8b1d0546 0x91c7e9826708aa 0xa8e3d8842f1fa2) (w 0x1d0c4378625193d 0x1bcc3a3885310c6 0x2dd4194815b02ba 0x1b4c2a8851710e6)))))))) (q (q (q (q (q (q (q (w 0x14746f782a310c2 0x129c26a84d11d22 0x2c6a3d8c2e9012e 0x21bc3128fdd1e5e) (w 0xca437987470e86 0x2b46c6887316ea 0x218436985510a2e 0x3a4428e8def0546)) (q (w 0x25c25384d509a2 0x38ea3d8c7b105d2 0x160c10d82670492 0x2c6c33186670b12) (w 0x1d1c312886310de 0x2dd419487430e96 0x10bc22a88730de6 0x160e369851d0a2e))) (q (q (w 0x21842c187b11d4d 0x13447488def0546 0x129c28e84d50aa2 0x21a4174825b012e) (w 0x27947cb4583969e 0x18407b81ca8f63 0x2d3e4f2812d024e 0x115264fc2231e49)) (q (w 0xedc4158cc19b1a 0x14a625388210a52 0x3d6c40f82a31031 0x10bc7e884a70a52) (w 0x154722808e9033 0x72c00783ad00d2 0x3d407c807300ee 0x50410b885301ee)))) (q (q (q (w 0xca47a68223028a 0xf542a785171f8a 0x34442e886102be 0x20841ee89471af2) (w 0x130c36e846b0892 0x13742c1854f094e 0x3dd4439481f812e 0x207e2c1881f1bc7)) (q (w 0x207c2708de30b05 0xcc294481f812e 0x14a661e839d072a 0x25943bb82d50b41) (w 0x113c1a783511b36 0x129c41083d90a52 0xf7423c80d309ba 0x3f442a784a71042))) (q (q (w 0xba440f84dd085e 0x2eb2294c583012e 0x1bc43484d9b9756 0x25c29488188de3) (w 0xba440f85830a9e 0x1a442c381788a53 0x1e1c3bb88150f7a 0xb0408782d31f5e)) (q (w 0x25941328455003a 0x91c29480b909c2 0x10bc174881f1fa2 0x72a04bc097094e) (w 0x21d2087c325063e 0x39b44314097812e 0xc7e01b851485d3 0x217c28ac28d10c1))))) (q (q (q (q (w 0x160e05d8fbc8a53 0x10bc23a80371b82 0x160c49148159202 0x24042178475006e) (w 0x25541a78f6a9033 0xdc40c8583103f 0x2054480842f08ea 0x114240ac0970a52)) (q (w 0xada1c5c42f0716 0xd1438c8d750d36 0x21cc379874b05de 0x5741c584c309a6) (w 0xc744fa847510ba 0xade217886305d2 0x114c2ad814f1e9d 0x6c47474819885e))) (q (q (w 0x25520d8c4d5089e 0x21cc7c081b11ef6 0x130c26284d309aa 0x354069885f1032) (w 0x205415b84751202 0x37ba0d8c097085e 0x134c40f8fd306d2 0x35423a81b10716)) (q (w 0x25c21788151202 0xade1f987388363 0x1e1c2c382a10d21 0x150c2a583ac8717) (w 0x9946fa838a902b 0x1c721c5c45504ce 0xdc2c148199cea 0x5bc2c6481f88ea)))) (q (q (q (w 0x38ee7bc84549c3b 0xcf4765c22310a5 0x37a415c814902c6 0x1afc29e82b312be) (w 0x28126f4c86f0e92 0x11d42298f4f0216 0x2ee42b5410b885e 0x113c7478013093e)) (q (w 0x14f4270885d02be 0x132c71d84490986 0x1b74235810b09ba 0x21a448080d501a6) (w 0x10bc29484750362 0xdbc57e410b812e 0x1d2429e886f17b2 0x18dc1b7886c940b))) (q (q (w 0x281432a8de909e2 0x21cc42f86bf0a7a 0x10bc23a80d10216 0x25c43482e91202) (w 0x85c4b3410b8362 0x11d401b8fbc92cf 0xda47bd8fc8940b 0x21a257ec4cd085e)) (q (w 0x92c7bd4bd98362 0x3d84217826508aa 0x3dc6ba83449bd3 0x2bf42294e3b85be) (w 0x32e471d885d1d4e 0xc7423a853d0282 0x1d5c06880d31f82 0x251c7e888631202)))))) (q (q (q (q (q (w 0x96c0d88097085e 0x306a71dcbd90216 0x37a260dc2cb1ec2 0x160e01b82cb0b06) (w 0xae443586bb12bd 0x114c26182650716 0x378c5ec438b90e6 0x25c48084750b06)) (q (w 0x160e0858e3b085e 0x3f140bc85fd1f05 0x130c2278f9f1b36 0x11241658c1b04c6) (w 0x14f40d886dd08d6 0x91c664885d02be 0x1ddc3de877d17b2 0x10bc23a80370176))) (q (q (w 0x38ec480858301a6 0x2d1a0d8c0970216 0x21cc3a485051972 0x14f406880ad0362) (w 0x91c664885d02be 0x42c71d890117b2 0xe2a0d8c0970b06 0x34c0d882650596)) (q (w 0x11d401b8583048e 0x25c2178e3b1202 0x19ea04bcbd90216 0x42e2f3863b046e) (w 0x222a04bc09710e9 0x86c19d41b189aa 0x2b440e5438b8606 0x7dc0c9458393ca)))) (q (q (q (w 0x2d1e70a8b1d15a3 0x1bc25ecc1651141 0x9f413f87270616 0x271c3c38fa48de3) (w 0x306e51a85bc938f 0x271e05b80b1138d 0x114457e82211e49 0x211c7b883570c6a)) (q (w 0x1f343ea877b0f9e 0x93401c81930f8e 0x9f414085a903f6 0x366e21784791c7e) (w 0xd4422a80130731 0x38ee1a88e989bd3 0xe544e383b31035 0x101c7dc49c788a2))) (q (q (w 0x211c1ab863508aa 0x1f1c3e687d50ef6 0xf7c2d481fb0326 0x34c3988ebb0dda) (w 0x11d401b830512b6 0x25c1abc901085e 0x162c00c8c589d33 0x21ac43685770b1e)) (q (w 0x3c960e7833c98b3 0x366a797ce3b08a9 0x2c7429285230a3e 0x34b26cdc097060a) (w 0x2b242d187071d26 0x31664358c590b22 0xb3c38581d31a59 0x18cc2744f4f8dce))))) (q (q (q (q (w 0x291413744e99842 0x390412281ef1eb7 0x13a42bc8b5d0d22 0x31642bf86c30302) (w 0x2dc00c845110ba 0x255c28f842f0036 0x2c747b887870f8a 0x21146cd80d5060a)) (q (w 0x148c3738f311006 0xba428a8f4f0a4a 0x148c2178f2f012e 0x25c1828b1d0a4a) (w 0x14541748d9b01aa 0x31661d9839489d3 0x147c2178e3b138d 0xc1458e85250a46))) (q (q (w 0x13a404b80d508e6 0x3cbc28a82e91b36 0xc1458e8d9b01aa 0x148c174842f0a2a) (w 0x21aa274c0970a4a 0x38ea4e3c86d1b0e 0xc146cd8b1d01aa 0x13a405684550a2a)) (q (w 0x149429182e9085e 0x18bc39644e9812e 0x11e401783989b37 0x132c7cc4f4f86e2) (w 0x37727b2c42f0dce 0x15dc5cb4ddd9022 0x13a474c8514972f 0x3962274c85f05d2)))) (q (q (q (w 0x3dae36b8d871566 0x1d7c4318c9f10dd 0x21cc1ce80510ec6 0x13741d9878d0ada) (w 0x21a4003877b02be 0x2cc05c80bb1d4e 0x96c2178f4f08aa 0x148c28f851709d2)) (q (w 0x11ac24f84c3012e 0x1e9264fc4490dba 0x1124753886902be 0x6843d847a584b6) (w 0x327c22847b18336 0x7641314c9f885e 0x3dfe32c83369ef3 0x3a4e3968e93066d))) (q (q (w 0x1e96437875f0f49 0x1d7c7c0c4190add 0x43c51581ca9f2f 0xe6c33284169f33) (w 0xcdc017814b0e52 0x73c0eb8479023a 0x38ec7bd80f303b2 0x9a4125824902f2)) (q (w 0x13a421782c91992 0x1f54407844f0a3e 0xe943e288010f5a 0x25c2928523076e) (w 0xcda079c34f06a2 0x92c7b2411d96ce 0x3f820ebc34f1ef6 0x1c2c13481d9003a))))))) (q (q (q (q (q (q (w 0x18bc33244178596 0x13a420b89468f5b 0x25c3738f710f8a 0x144c4314417993e) (w 0x1b9c1478417089e 0x13a412d80970e02 0x3cc4a34417993e 0x148c28f83b71036)) (q (w 0x105c64f80970a4a 0x15ac0178dfa81e7 0x11247bd849f08f2 0x1c36e842f08d6) (w 0x57c0598c9f0a46 0x21cc12d8ea70a0a 0x3cc20b88691246 0x13a428b80970a3e))) (q (q (w 0x189c74d886c800f 0xee443586630c4a 0x1e9400383550762 0x11ac4918ea70a0a) (w 0x327c28b825b0dba 0x21cc04b851f10d2 0x1e20b84e901e6 0xc9408789e51031)) (q (w 0x1a9434b86ad0516 0x2acc1928cb681e7 0x218220bc82f0b7a 0x1df47cf4007800e) (w 0x115422880b30176 0x240440f84548a27 0x1e9600384e9085e 0x17b430586bb1bfd)))) (q (q (q (w 0x764334480f98de 0xdbc4e3481984d2 0xd3c217847506ce 0x1e43080070f4a) (w 0x3cc428984cb03ad 0x75e2178e830dce 0x1a444088e811d11 0x1c9c18487cf1afe)) (q (w 0x9f43e387cd03ee 0x11cc1b786f104fe 0x144e2928247085e 0x1e1c71d8c590749) (w 0x144c23c8de901a6 0x13a4003842f1fa2 0x144e04b85250a46 0x20442fc81730b21))) (q (q (w 0xc2434886350fa6 0x3e1c3768e3d0616 0x1bc642382471036 0x1c9e4e08ea50e61) (w 0x1f4c04181d11e65 0x1c9c185830900e2 0xecc1de839d00a2 0x1e2c3e381570de2)) (q (w 0x1ddc3bd87930f6e 0x115405d8fd30efa 0xdbc7418e99048e 0x24cc57e809703ae) (w 0x2404069842f1fa2 0x3772038c00709d2 0xd441a78e3b0f0e 0x25c741836f00e2))))) (q (q (q (q (w 0x24cc2178fd1048e 0x1c274890101a6 0x1314151880480e3 0x2bf40388def09a2) (w 0x25c2178fd11d06 0x13a448080d31266 0x38ea038c513000e 0x114404b85230a4a)) (q (w 0x1c422980b31fa2 0x20e2748007085e 0x114c0418e851265 0x3f44123807108a2) (w 0x1c2748097085e 0x1c611c8344800f 0x20e2f48dc70b81 0x48a04bcab30b79))) (q (q (w 0x1d14498415780ca 0xa8e008878283af 0x16f21d9c17d13bd 0x54451c43bd8c7e) (w 0x144e29d8f9689d3 0x212438a83c50add 0x1bc637987490a7a 0x1c4c11686450cfd)) (q (w 0x147c480478b939a 0x207e0568c9c8f4b 0x2d2a491c3b50729 0x1d7c637493180a6) (w 0x182c2f685989267 0x277e30c81ca938f 0x9d251cca43144d 0x1924104427589a6)))) (q (q (q (w 0xf2c3104afd8bd2 0x36e42cc4b4b8b32 0x1cb431285bc993f 0x371e5b387ac996f) (w 0x16742cc80271b71 0x36e60f781ca804f 0x16b26eec2351261 0x3aa26f4c62b031a)) (q (w 0x140c1d64dfb8bf6 0xc743a84dff89e6 0x2e7c22847518a2e 0x3a067198e52973f) (w 0x3a16003829510e1 0x3a660dc81b70119 0x1b8a752c64d0e85 0x2792754c6c70e9e))) (q (q (w 0x10bc2284f338422 0x3dc60c183629ecb 0x1a943bf85990782 0x3dee35a85ef0e2a) (w 0x2c0a742ce8510bd 0x10643c54bfb97f6 0x191c3678df68f17 0x3ebe2bd89c69f4b)) (q (w 0xef27dcc5750b15 0x12ba7e2c1cb146a 0x97c2c744af89e2 0xe927e4c69108aa) (w 0x330626584dd1982 0x354660852512b9 0x472660c34f085e 0x1c438411d860e)))))) (q (q (q (q (q (w 0xd3c5218ac49fb7 0x3f961658fe18bea 0x3f9e1658a3d141d 0x11d23d6c21b0f59) (w 0x20a4720896f06ee 0xdde13282490f5a 0x3fae74282cb16a9 0x1d947428fe510dd)) (q (w 0x3fbe31285be9fdb 0x21ac7ed8fed10e5 0x3fc632383869fdb 0x3fce0a28da10e85) (w 0x34ec06a80d31221 0x3fd612382cb060a 0x113c1d284011cd1 0x132c1328e851b1a))) (q (q (w 0x3a1412382cb09ba 0x3fde12d82989cd3 0x21827fcc01d1625 0x3fee742857f1fea) (w 0x91c18280d51221 0x3ff616580b310c2 0x3fb41488ffb10e9 0x3fb64398fdb0e9e)) (q (w 0x3fee349869f0b39 0x1c327ffc34f1b1d 0xa447ed4cc19982 0x3fb67f68868a003) (w 0x3a147ffc2cb1ffd 0x40167f6886b2007 0x401e6c68e6b1bdd 0x16ba802d00510e5)))) (q (q (q (w 0x3f52804c3990062 0x91c165857f0e82 0x134c4308a810166 0x10bc16590011fda) (w 0x3fb643990051d0a 0x40161fe82170ccd 0x402e26e84cb12dd 0x3fb4806c0071295)) (q (w 0x3c0678086049fdb 0x1b9c1658cc11fe9 0xc8c5154cc19a76 0x3fd6192828a9457) (w 0x15ca807c19f1ed6 0x33044315011883e 0x21d48008e8510c2 0x49c0f38124a027))) (q (q (w 0x3e422a8317015a 0xeb41a784f30df2 0x14f47188a0d10d6 0x21b41b38f8ca02b) (w 0x31127c6cad708f2 0xd8c08580090042 0x2f247eb817d0c1e 0x42e65c8a2b1606)) (q (w 0x405408580d11f19 0x38c436385f10892 0x3a141488af510ba 0x14f47f68fdb085e) (w 0x57c42e410ba026 0x42c742842f15ea 0x3fac7fe410b90e6 0x21bc43a88611a76))))) (q (q (q (q (w 0x3a1443089fd1d0a 0x3547348fd49973 0x2cc12382cb1b4a 0x186c7e74e699d0a) (w 0x191c0be85991cea 0x15ec57e82091606 0x14f40af8e6910da 0x3f9443585ef0d6a)) (q (w 0x3f6c3638fed015a 0x3a1457a885d10de 0x21841238265085e 0x252c74282cb1972) (w 0x21cc08580072002 0x186e29e8d0c8217 0x21a265cc0f90249 0x1b1c3714d0da006))) (q (q (w 0x127443a85ef0d6a 0x11ac2248e6990d6 0x343443488611a2a 0x40040858fed1fb6) (w 0x3a42085c873201a 0x1b240414d0d8f92 0x3f6c14b810a8107 0x3e360c789c88217)) (q (w 0x303a7e7c3671fdd 0x5445804fd582a2 0x3fb669d8e849fd7 0x38ec1d28c5908a1) (w 0x3fb406a84731b1a 0x2cc2918525085e 0xd2440d4fed9d0a 0x10bc7f6845508a6)))) (q (q (q (w 0x148c292810b0e02 0x1f1c18287269fdb 0x35405d87278ef6 0x23f4742890101a6) (w 0x401c2284fef885e 0x146428e842f1c76 0x3a1421787410166 0x3a443e48b469ffb)) (q (w 0x25541a48e3b15ae 0x34c79750018e82 0xb1c0bc4f2f81aa 0x1e32801c26504ce) (w 0x1b5c80750078f7e 0x31ee1118c7aa01f 0x29927e1c2ff1f85 0x404e36786490656))) (q (q (w 0x405628289e512bd 0x1aec49986a5138d 0x8a6114897ca02f 0x256a80cc61912b1) (w 0x353280dcc6f0dca 0xb9e17389e51792 0xb9c5f78bc91a91 0x72a173c5ed0c16)) (q (w 0xa2c3568255077a 0x3e4a6a4c6d7021e 0x407649988310dea 0x3fb280fc1d50fcd) (w 0x21a27f6ce850172 0x40867ed810b0eb6 0x147c3a282911159 0x408e7ed90210216)))))))))) (q (q (q (q (q (w 0x40027fed0211ffa 0x4084811851d0a32 0x3ff47978ffd085e 0x10bc81185190a3a) (w 0x10441cd4ffda042 0x408e4de8fdaa003 0x1c9a480cffd1201 0x354069842f17da)) (q (w 0x408c8108ffd1202 0x1154393ce850176 0x34a44354901885e 0x5bc4808347069e) (w 0x10bc5f6886d12ca 0x408c81086b31d0a 0x4034393810b1fb6 0x1c9c3a288748e4f))) (q (q (w 0x2faa393c10b1fb6 0x206a480cbf113ca 0x101c1ca4beb880e 0x147c7f6902297e3) (w 0x3f6c7f789bc9fdb 0x13e480d4fed9fda 0x17a43714fef85ce 0x148c7978d3a9ffb)) (q (w 0x3fb4742842f0a4a 0x3cbe7ed829110c2 0x3f6c148835710c1 0xbe438c43579e5e) (w 0xeb40e482850dea 0xe0c5598211008e 0x6ac55385bd0106 0x321c2ce86190c2e)))) (q (q (q (w 0x115422983470986 0x17a4364842f08d6 0x2e7a142c57b0d66 0xd3c2bb8fc90dca) (w 0x279438c4ab3885e 0x21a480a8ea6973f 0x3652797c86919c6 0x2c5431b8fb509e2)) (q (w 0x21a429e86378de6 0x1acc733887510da 0x2ace3598ab29f93 0x3cbe359825b1e5d) (w 0x18640be8a570b35 0x338c29e8b030bde 0x2acc797886910d6 0x10bc7e488750d8e))) (q (q (w 0x21b424e8ffc99c7 0x399c2a786b30892 0x3f6c393835719c6 0x399e2358e850216) (w 0x11ac2248ab31cd1 0x1c9c1ab8ce30a9e 0x42c7ed8e671d0a 0x184c2a58b028217)) (q (w 0x279438c871709f2 0x64a1abc6f31856 0x241b147279d7e 0xfdc1fc832c9567) (w 0x4f4553432d8c96 0x194410682110426 0x30ae34685aa827b 0x2c5266dccdb0625))))) (q (q (q (q (w 0x338e379873b07ee 0x2c0a09ec32d0279 0x2c5419589cd2032 0x3a1630983129ccf) (w 0x19ea75fc6f50e31 0x2bb431d8daf1d0a 0x3cbe6fc83629d0b 0x3ada685c6bb1a15)) (q (w 0x19242de4eb78c92 0x1b0c0c08fae9fb7 0x60c79785969f5f 0x1aec2bd89c70c16) (w 0x21bc2e3844910d6 0x3cbe2ed85d910da 0x18fc33d860b10d5 0x21bc7f6c23f15e6))) (q (q (w 0x176c2ec8f2f10da 0x3cbe4a5900d0b8e 0x1d847fec5db10dd 0x3cbe806894b1e5e) (w 0x3cbc4a585d3000d 0x25e04b85c09e5f 0x2bcc17683131d6d 0x1c618880709d6f)) (q (w 0x29c2114c2290689 0x18fc5794a718986 0x2fbc11c500d8cf6 0xf246bb883097df) (w 0x165c0c183630782 0x182c35d857b138e 0x174c45c88b5116e 0x20c62e385db0bb2)))) (q (q (q (w 0x1b3c0e58a351fb5 0x1c22488309fb7 0x20c64fb8f2f1176 0x1a80cc6110d05) (w 0x3cbc45d901b8bb2 0x174c45b502193ee 0x182c0c085990af6 0x1c2e39021116a)) (q (w 0x27dc79790239176 0x22e2418c8310d7e 0x1c41890258bb6 0x20c64fb8f2f1176) (w 0x2f8c31f822d0cf9 0x60c1b183c90782 0x15ec1d989c70b2e 0x174c54988b710f2))) (q (w 0x171c2248fa70c16 0x20c44fb88bb000e 0x408445a86bb111e 0x22ec00390251e5e) (w 0x418c9f71e5e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(15,515044718053547161499015979150),(19,73753035317191154599231637),(31,9076843046387410083975),(33,113260906021007),(37,7305658333200229924999),(54,436900846606229533),(56,77380144655277889844248736),(62,68010157747887788702957702),(65,9187519004480455884934),(75,628947897750361596845895303334),(84,100067639189659),(85,118209647976595),(115,118209782145156),(119,1769964133459124242),(121,42041825401551738299404655201300430996),(128,981889732597473426),(133,57180443811905),(135,12819292332),(142,572024227247915055),(158,2832533601332530335124912096204724584980938902),(171,56825896815999337094086789),(179,77378373754336014173970577),(216,9371648620262064889941),(217,9002857884217955745929),(225,220455974060076),(235,9408979025203170083004),(241,6383316631413488566420),(242,1080994217999302821),(252,30239925592079),(254,563000536124137532),(258,77380144857966262831538351),(260,9408961004756541432034),(261,1153058409375523029),(263,9187451443338951557268),(270,980482665629869768148489871388),(276,633901773675207332047558770848),(280,9408924944619749482641),(281,9003096603039176081581),(284,132504104681649),(285,77380587593332631719485585),(314,4686035998007800537143),(321,9187550532977523703905),(322,23386858736341792494106765285016208367230430912532),(336,15053110685878018875453),(337,222660030251014),(338,563000534983155748),(345,9408979012007419617453),(346,9076897086833086128283),(347,77380661420849020725223623),(366,37478951172067865758367772),(367,106115557081245),(371,9445872508951535935645),(372,524340),(381,9298023808193998979227),(390,4648867771589467684908),(391,14757962747159199006766),(392,12953575596),(393,140200686117036),(395,77380661420849022000414892),(396,495453140528439366),(399,319785261900906500),(403,9408979020803647176885),(406,628945781798023266483953729686),(427,77380661434359821084008605),(443,95043005525500093996008701391363893595367391283544068),(453,508942495712141344),(463,127008962543797),(466,224306412503116),(473,1139538264443338925),(478,74357830281905344559308966),(496,38387453479846891496267846),(498,224854020571180),(499,69826572378191),(513,1837530776884428881),(518,563003284902903825),(523,345767763420896643920314722378558913904790),(541,1751951388109856789),(557,72544293892951421138469045),(560,990910679573102740),(564,9261364524272049627284),(581,999917878962077846),(584,981885336094474395),(596,5192923322692562900758818080989252),(598,14757823148216879308818),(599,139103322218702),(606,74357940935341591244529842),(628,53332488495121),(636,139103053660317),(648,1135030266232471708),(649,9335137992517053178016),(650,1482806),(660,442420),(661,4649007398023202455628),(678,62128917299232),(700,222108194734179),(705,76472675441738631404036244),(717,1062977070777794724),(720,1747451633954234372),(729,990910679572709445),(731,9002984003701568995476),(735,1071984270166769830),(737,1026939476591943827),(771,901257829432703996034072281156),(781,9445881507354093748381),(795,633902378470275654319527960798),(888,631425893596726662734110490784),(909,1153060608667254972),(911,9408812373322977894598),(915,30829859164184106292781062),(921,77682892848727232232439986),(922,563012082741321764),(927,1153061708313116862),(928,47834259185671),(936,1148555360644636767),(942,9445854497302007029976),(947,137997232881726),(955,213856219611140),(956,436900846605959197),(957,216055242866692),(958,218254266122244),(959,9187541525778134745284),(960,213858904293420),(961,222652312633348),(962,3318039),(963,224851335888900),(964,130300517498972),(965,633901773564549400997741961397),(967,3350793),(968,3318029),(971,3252501),(973,3318037),(974,3350805),(975,3186967),(977,3252503),(978,572010484829167638),(979,139104663568468),(980,3350807),(981,3219739),(982,4685981960860726730799),(983,3318043),(984,76473081477271087094145172),(989,3318049),(991,3219749),(992,3252517),(994,3350821),(996,3252519),(998,3350823),(999,216057927548972),(1000,213861052039244),(1001,217707194990636),(1002,216060075294796),(1003,222105241501740),(1004,9003024538847128756372),(1009,3350833),(1011,37479061866046405432672284),(1013,3350845),(1014,562985691509088288),(1015,9445872508950864920789),(1017,3252549),(1018,3318085),(1019,3187015),(1021,3252551),(1022,3285319),(1023,3318087),(1024,220458121805900),(1025,222657145061452),(1026,217709342736460),(1027,14647120165776485146642),(1028,563017029805154349),(1029,218259904036963),(1030,33853465129440271045066768),(1031,9445872508951536042180),(1032,224307217989731),(1033,216060880781411),(1034,17114587340),(1036,279805883901555219397194653716),(1037,37480242601799905253621788),(1038,3318109),(1039,81920394960978),(1040,4649011904371877331020),(1041,468430992873914404),(1043,3318111),(1044,18135842856281024290144260),(1046,8560329705973257527462),(1047,1044962122311188663),(1048,1139509667610402880),(1049,77380144857964065217847501),(1056,14610325770565971460142),(1057,77380587633871627382128813),(1060,633901773896676373164203933900),(1061,633901773527669425848832401556),(1062,32989040254996),(1063,292763116058705949),(1064,563012082606809105),(1099,1139543212245418148),(1134,1319623416538112078),(1135,9408947481861890392214),(1140,1144039658134380649),(1141,131956831363177),(1150,56631157776466),(1151,69827377741886),(1152,42540427923887284501318277863484997789),(1153,563009333223923780),(1154,69825297276990),(1155,30225359338372845508116486),(1156,1071984270166614182),(1157,572024230469492798),(1158,1153061708313116883),(1159,9445881516151260635312),(1160,247607655189311302961954177030),(1161,88515048620092),(1162,51682885394454),(1163,959353042293014660),(1164,69827377856604),(1165,348491185613331859818718580726797480648852),(1166,34088551882774),(1167,1148557009912430812),(1168,9445881522748330311893),(1169,490949539155984452),(1170,9408839395470833500310),(1171,126456656355462),(1172,9445872512251077689564),(1173,9408979022452780179644),(1174,544751650374046837663964233792),(1175,192970331111500),(1176,6494033124652764766343),(1177,9335178533710396661980),(1178,9335174030110970544343),(1179,9445854497302006997205),(1180,9335097462319832735908),(1181,140200551858348),(1182,77078356174465470442569944),(1183,4464621033075656753200),(1184,54432134520902),(1185,468429892288667684),(1186,1499200),(1187,524342),(1188,1581176),(1189,983104),(1190,69827377872990),(1191,572017632124526614),(1192,572008835561603134),(1193,1482816),(1194,47834460618772),(1195,69827377872958),(1196,9445881522748867313852),(1197,572024229194113079),(1198,572025878461554743),(1199,9408979022453115945148),(1200,387322213545590788),(1201,106115355779246),(1202,30240126828564),(1203,105015239254048),(1204,1013408883010084885),(1205,1148536666665304214),(1206,9445872508951536042172),(1207,3320765255823988736044),(1208,201766424133708),(1209,1148550412171165868),(1210,1148541612990840974),(1211,7305734894393693896839),(1212,468429891147554852),(1213,9445872513898734067869),(1214,77380587606836832189685934),(1215,572019281996005438),(1216,9335025395928627650708),(1217,995415378712182941),(1218,121510330744989),(1219,9445872508950931939516),(1220,9445872508949925167261),(1221,131956697145449),(1222,117110270566547),(1223,959367336481177747),(1224,1071984270166769847),(1225,140200551833772),(1226,138544975421525),(1227,1153060607593250925),(1228,69825498669118),(1229,9335052421375286984858),(1230,77380587521269540660576461),(1231,46733808001044),(1232,567521729212481564),(1233,77379554463061318557016224),(1234,9445818464106941382849),(1235,9445818463007429755053),(1236,572008835561537558),(1237,563017030140600349),(1238,572010484829143110),(1239,563012082607030332),(1240,33854018585810625662386222),(1241,53198639728292136364343429),(1242,69827377725500),(1243,571992890495352870),(1244,108308875313222),(1245,572025878327337013),(1246,2039862),(1247,45633759518740),(1248,34088551882790),(1249,563017029335392285),(1250,9445881522749001547998),(1251,9335151512112632447140),(1252,2140029502323630850052),(1253,3984965149813551693844),(1254,139100905971886),(1255,8855464076159572877366),(1256,32989040255012),(1257,178676679950412),(1258,37783101313563761207377956),(1259,55531511914578),(1260,7674638247921714266145),(1261,139102919516317),(1262,108308070047826),(1263,1139541013222080686),(1264,125350500278354),(1265,571992890495377446),(1266,139100905914525),(1267,3837386668333064380454),(1268,2039860),(1269,3984965149814021595204),(1270,75566866777478066511241399),(1271,62128917299292),(1272,752170961121763381),(1273,76473634987712128990462130),(1274,436895898602479645),(1275,2039872),(1276,12953329692),(1277,9445881521099734106327),(1278,562985691240636436),(1279,62128917282848),(1280,633898146676441616215547707565),(1281,9445818464106941382829),(1282,28412966863737468869582852),(1283,562997787881807901),(1284,8560320698775009263749),(1285,562985691710398496),(1286,77078319244940828349309135),(1287,563017030878896181),(1288,140204578291884),(1289,562985691106377760),(1290,563017031214440493),(1291,38388007008284184792236081),(1292,30240126844950),(1293,55531511914516),(1294,114905475416096),(1295,4686035998007666155573),(1296,414377898519330836),(1297,9445602263833211363488),(1298,5172638443557316751253578446143660),(1299,563017031214735452),(1300,604184865318429912086008791125),(1301,9408839379524223475862),(1302,201764276387884),(1303,1026920776303419446),(1304,563017029805252677),(1305,81919790981188),(1306,127006076666023),(1307,131404458352762),(1308,37783101313563761207640132),(1309,9003056068993059692581),(1310,67623992074260),(1311,508963939007643716),(1312,563009333223923732),(1313,554002134774620228),(1314,103915996954781),(1315,68725651431484),(1316,563000536661000252),(1317,508962288934977606),(1318,9224371956933029675165),(1319,1148538865957093533),(1320,508962289740324934),(1321,73753035317191154129543332),(1322,56631627538470),(1323,108307600261140),(1324,69825297104947),(1325,436895898602676292),(1326,609126650398519927660924878935),(1327,572025879736918108),(1328,136903559659584),(1329,9445818464106941358256),(1330,9445881522749001547966),(1331,6715317457704702353462),(1332,8744621485983115149468),(1333,314473646348514927369418973228),(1334,9002984002601855197205),(1335,45633423851542),(1336,633901773564567401644704571412),(1337,47833453846550),(1338,1148555359906676919),(1339,117661570228391),(1340,8117414157133615890579),(1341,105007723020320),(1342,7674624745369370722440),(1343,62870636653085369849487502),(1344,563000534983155732),(1345,562980193548083220),(1346,72845455256526777146785932),(1347,75566940623001156706558099),(1348,1148553160883421371),(1349,1040437078246555702),(1350,633900564823228747904940826758),(1351,76473745654672370307825840),(1352,8117553784115428565140),(1354,562996686222671901),(1355,9076811516241478590614),(1356,563017031214342189),(1357,67626274054214),(1358,495453140528291910),(1359,4058752127208035762198),(1360,936844940499099784),(1361,572024230469492830),(1362,562996688168656916),(1363,1121523316177813670),(1364,66497856833787026402869393),(1365,74357239914028594649227462),(1366,9076811514592278274246),(1367,972895730301067411),(1368,9445881521099733999809),(1369,116561924366471),(1370,38387490413869084560539692),(1371,468430992404308006),(1372,8781695141208258961583),(1373,554003234286264390),(1374,77380144799411771631329440),(1375,9445746394417134698656),(1376,77380144799408473029337248),(1377,77379554463061318959366301),(1378,563017031214735420),(1379,9076838540034976899143),(1380,4612194982366663966756),(1381,8781505959783715618961),(1382,468430991934283783),(1383,56631157776406),(1384,1324114369768120326),(1385,9445872513900143747260),(1386,8855473099851636269140),(1387,56630687973398),(1388,4612194980716792520757),(1389,9445881518900173889726),(1390,508963937061052424),(1391,8191210148874247389329),(1392,563009332753956893),(1393,468430992873758767),(1394,4685981960860727042096),(1395,544997684566949905),(1396,544992186539229222),(1397,1787980734951243780),(1398,1148550411634352305),(1399,16107307089),(1400,1139534415213011092),(1401,139101174472878),(1402,562996688168853533),(1403,9076870068535266418886),(1404,9297978754048064987190),(1405,77380661402831873436532908),(1406,1148554809681133743),(1407,9261364533069014925476),(1408,508942496181780497),(1409,9445881518899099713708),(1410,8855464076159304409142),(1411,1026920778719633462),(1412,77380144799411771899838671),(1413,9003002017000365129797),(1414,9261305965378909757502),(1415,3136320334185749331972),(1416,508963939007627272),(1417,382843355748802580),(1418,9445881522749001416894),(1419,9335151509363249086643),(1420,1148517422460141725),(1421,2515298598550983041090666382344268),(1422,47832917008403),(1423,53332421550148),(1424,572010485097168925),(1425,572010485097603104),(1426,1153061709319692351),(1427,9445881522747390746814),(1428,1080994217999442092),(1429,1148540514956067020),(1430,45633893752854),(1431,9445872510600199241915),(1432,140204712845505),(1433,887303695062114436),(1434,609131789255712075314554159166),(1435,9335025395928627847325),(1436,77380587633871627382005948),(1437,8117540287063797440645),(1438,14967038156),(1439,572019281996062790),(1440,69822679752751),(1441,1153061708514443439),(1442,6494042131851214160008),(1443,10847144930335655092230),(1444,53199119357155448965939336),(1445,5111771407403501709985382514655396),(1446,508960089911697440),(1447,76472675441732034132869265),(1448,4685981960860727042128),(1449,4612194982366664212548),(1450,572025879736918076),(1451,4648867771589669011500),(1452,544758907139085345617897300101),(1453,564567156693471044646867304605),(1454,563003834994483255),(1455,68725651243067),(1456,68725651234845),(1457,9408965508355497582782),(1458,14429642884),(1459,69827176046639),(1460,69825296998447),(1461,9408979022453853921468),(1462,9445881489759759892637),(1463,37480832969667857997201452),(1464,37480832969669508069965873),(1465,9408979023553701462238),(1466,1153061709319749815),(1467,30239858483222),(1468,68725651152941),(1469,563007134804648013),(1470,68725651284027),(1471,563007134804615245),(1472,1004420927289540672),(1473,468430992672219143),(1474,544994935452770340),(1475,468430992672809039),(1476,1153061709319692471),(1477,77380661380308928101482672),(1478,486445941273698372),(1479,468429892825489444),(1480,69825297129531),(1481,1157494381789184064),(1482,486445941139210291),(1483,3837386693624248025165),(1484,544992186538844167),(1485,9003002018100078477460),(1486,103908211408928),(1487,77380587633871626240901277),(1488,572024229194244175),(1489,572024229395554336),(1490,563007134804353069),(1491,572025876515348512),(1492,4501496501875354517541),(1493,37782953708079925550268453),(1494,4612172464368527114300),(1495,37782769240639187515318308),(1496,5172638446277990141194655717916862),(1497,8117535783463230546077),(1498,9076766462650871070886),(1499,972895727079120967),(1500,114905944981512),(1501,468429892288651341),(1502,572024229395554366),(1503,69826370846779),(1504,77380661434359820882550991),(1505,9408979020803647135925),(1506,8892262985418631422092),(1507,9408979022454189686972),(1508,16174760113),(1509,68725181653069),(1510,633902378211998707192279056541),(1511,33853944789827131569438764),(1512,33853944789827131569438781),(1513,15053047628335000698926),(1514,571992890025566240),(1515,74357830281905344559374511),(1516,869294794445946934),(1517,9408947493957323702462),(1518,9076798001594171441302),(1519,314465183056012789434441646124),(1520,52232909922372),(1521,76473561164703735578198173),(1522,9408947495606255362220),(1523,1153061708313116865),(1524,9445818439365111021713),(1525,307043285439372167850207330332),(1526,572013784035156050),(1527,77380587593330981445533873),(1528,508963937665466436),(1529,77380587633869974691815598),(1530,604180029024783576819063898120),(1531,9408961006405741690977),(1532,633902378211985201893505482950),(1533,9445881518900375175340),(1534,563017030140698653),(1535,1824027674583752780),(1536,1783495277937418316),(1537,1121517267924459668),(1538,9408961006405808742613),(1539,4612194982366664065072),(1540,77078245480477032680317118),(1541,1080987069898653895),(1542,563003286044024861),(1543,53332622442513),(1544,9076798001593969721415),(1545,609136625549340423124380074134),(1546,9297978721614351212598),(1547,37783101295547713162223684),(1548,117110136283270),(1549,74357719601440902302089388),(1550,633902378359595187678180262094),(1551,633902378470248625024578281678),(1552,572025879736934462),(1553,8523395679932774531204),(1554,66498484090639526938181777),(1555,9445881522748665798861),(1556,7674638264415596716172),(1557,495453140528185395),(1558,6493974569610130817159),(1559,9408961008055680303320),(1560,468427692862636064),(1561,31435871794158843363450912),(1562,563007134804754509),(1563,9408965512754617835710),(1564,130307430326404),(1565,468430992874135631),(1566,57180980633668),(1567,3837386691975785865248),(1568,468430991464718404),(1569,68726255427661),(1570,574473698178451860763951825030),(1571,463906499438460975),(1572,463901001544548359),(1573,468430992672694351),(1574,109408386940996),(1575,14462814868921438027822),(1576,7674638256168252850309),(1577,292766964148076561),(1578,130300517253180),(1579,1148538315999994054),(1580,468425493705179204),(1581,131407076188294),(1582,1013431426489106636),(1583,123709890928846),(1584,73752777004220180550238404),(1585,88859811269309688327757847),(1586,9445881522748464226476),(1587,76473782561672966145056988),(1588,1067419639724122129),(1589,122601385640006),(1590,9335065929974743072916),(1591,9445872513900143747292),(1592,4612194982366663966780),(1593,117661771554950),(1594,468429892288561160),(1595,1067410293070250052),(1596,9408979023553499766974),(1597,4169450606599229415441),(1598,609136020532996765652402487430),(1599,74357424381469331744276614),(1600,62129319985231),(1601,73753367372096930460377261),(1602,9003074085041173471396),(1603,1121526065091354820),(1604,572025878327336989),(1605,9076770979996407218326),(1606,1148557007496159389),(1607,1121527164602982497),(1608,572024230469419087),(1609,37480832969667857997201445),(1610,27203708975706817056514052),(1611,1148557009912316094),(1612,468429893161099300),(1613,9445872506202488479932),(1614,55531042127892),(1615,604184865318429938479120285828),(1616,508966138433806372),(1617,563012082338471968),(1618,563000535318634528),(1619,52232909922324),(1620,131404458352765),(1621,75566940623003906559590578),(1622,9003002018649834406021),(1623,9187469459386929922181),(1624,549493036112338997),(1625,4685909891720541642781),(1626,9445881516150320775343),(1627,609136625549358410580089585726),(1628,8117553768722064375948),(1629,77077913344508114605703313),(1630,76473450434700800018350225),(1631,9445881521099398504670),(1632,38388006850642804872765493),(1633,9445881514501254799550),(1634,9445881516150522241214),(1635,292763116192899092),(1636,382841706011574301),(1637,382841706145816605),(1638,8523368657784919343254),(1639,1139540463197888669),(1640,77380587633871626241056925),(1641,77380587606841781669765277),(1642,1153061708313141438),(1643,1153061708514320574),(1644,9335178530960543547549),(1645,1148557008569901247),(1646,3689610048812018343940),(1647,9335065929974743187604),(1648,1148557009711145135),(1649,9445881522749001294014),(1650,9076770979996205965462),(1651,1121518367436087446),(1652,9445854496202495418584),(1653,571992890830938144),(1654,9335174021313602404500),(1655,9002984002601856114836),(1656,562985691106394148),(1657,9408879927867479834831),(1658,1076417492459208774),(1659,572025879736934494),(1660,9445854496203099398360),(1661,9445854496202428293336),(1662,77379554490089513994952861),(1663,9445881507353825247377),(1664,9076798002144061571207),(1665,1121518367436087431),(1666,4686036006804967137335),(1667,9076838537839242788999),(1668,9187577559523157352663),(1669,9335137996365948010660),(1670,1328615222764298316),(1671,9408970018003512787175),(1672,1139543212782297220),(1673,633902378359608698477062373582),(1674,4686035998007800373303),(1675,81919186796597),(1676,74357129229057803783684231),(1677,1139548704904274066),(1678,9003060550049679687828),(1679,1130525566757953671),(1680,292764215905853460),(1681,9003002018649833898131),(1682,292766964349378577),(1683,138554573168781),(1684,1099005318040944804),(1685,1139534415481462938),(1686,571992890830938160),(1687,9408852908469007302810),(1688,1153061706366836926),(1689,9445872510601273245907),(1690,9445872495206566863053),(1691,562996686356914205),(1692,571992890495352854),(1693,571992890495377430),(1694,508967238012108817),(1695,508967238012248081),(1696,1135039063399170237),(1697,9076798003793396162695),(1698,122604070223934),(1699,72845344589573134576918664),(1700,72846340961463739788607638),(1701,1062977070777794597),(1702,77380144848956864486310063),(1703,436884902144081949),(1704,77380661380308926557970608),(1705,609136020754362200886062203014),(1706,563003285440184388),(1707,9076798003793396162710),(1708,1067415241073754160),(1709,5132068673496107718019775329861680),(1710,9335137994716412084412),(1711,7932955736241568268438),(1712,1148557009375502556),(1713,13503584177088541343783),(1714,9335065929974743187652),(1715,1148557009039925461),(1716,97311141642300),(1717,9335178535360133562461),(1718,1148518522240155798),(1719,423386197419933718),(1720,2089249138005804045390101610545156),(1721,1144046262788145329),(1722,12953534641),(1723,77380587593334832286630045),(1724,47834460635158),(1725,9408911461862038323398),(1726,71939646596776409890603142),(1727,1837528577726980174),(1728,9408924972660920205478),(1729,38386715538020300621275180),(1730,88859885128367218314625047),(1731,127008962560183),(1732,4612235519711314026566),(1733,9335137998564367016093),(1734,1842018980395655174),(1735,563003285440069692),(1736,71636529450430094686429326),(1737,9408979025753060155582),(1738,77380587633871626241040558),(1739,572025878662783005),(1740,563017029805056045),(1741,572024230469156911),(1742,1099010815599329453),(1743,563000534513369133),(1744,131957436235919),(1745,391858251249369095),(1746,56630687997974),(1747,121504558719036),(1748,562985691710226461),(1749,631424986976139899957829845014),(1750,626473226745202394264494555204),(1751,1148557009375518910),(1752,626473226744648405331644784657),(1753,5071206587893929989214439466221718),(1754,490949539357368390),(1755,1153061705090981983),(1756,12483657775),(1757,631423777755100336306609701014),(1758,9261373532570816012438),(1759,572025879535558743),(1760,563003285574426644),(1761,572024230267854903),(1762,38085295888482371839295534),(1763,4686022496006420889647),(1764,1076422440597127248),(1765,609136625549358436972127109254),(1766,1148554810352263394),(1767,1153060607592603709),(1768,594282856124500891624589729940),(1769,76473782561672965406498973),(1770,9261364524271848161428),(1771,77380587633871625771253917),(1772,77078356160951919358492861),(1773,9445746396616225054880),(1774,779210707002597511),(1775,9224227824150620070045),(1776,116561924366501),(1777,123703514857526),(1778,77380587593332632860598448),(1779,1139543210634780829),(1780,4169432591651031146543),(1781,9002984002601855524957),(1782,4612231016111619743829),(1783,1837521980522930254),(1784,9445872501803636400285),(1785,5192923328738667914020240177209492),(1786,454892702778163205),(1787,9408979023553500029150),(1788,1153060606586691772),(1789,37783101318059662709833774),(1790,121510263562405),(1791,123709890871453),(1792,33539064520742),(1793,495453140528414807),(1794,495453140528439383),(1795,9003002016996203847749),(1796,4949452701289053749914950640992326),(1797,9445872508950931742893),(1798,54432000286740),(1799,1324087980348203017),(1800,508963939276185677),(1801,9408839397120100843670),(1802,47832447107091),(1803,563017029335531597),(1804,13503584176538181550119),(1805,1918587496001439842308),(1806,743153319124181090),(1807,436899746758762513),(1808,9408884439712303276198),(1809,1148555359436914863),(1810,1148557009912447198),(1811,563003286044188752),(1812,26296165952668867930267652),(1813,309519165997522238921022537734),(1814,76473782561670216627486877),(1815,9408852905719624155286),(1816,77380144799411770892746909),(1817,508963937866604583),(1818,572019281391935567),(1819,1139534415213011140),(1820,10256777048639016419346),(1821,3320796782121629925382),(1822,69826371084375),(1823,572017629976780822),(1824,38386900045993434027507756),(1825,544991085618315332),(1826,123709689569425),(1827,140204712927415),(1828,633901773896676373163666931885),(1829,1022438075987951764),(1830,53332622811168),(1831,29319771904421380357472300),(1832,119311306784854),(1833,3763342978061292322820),(1834,191870819483724),(1835,136903760986196),(1836,1108016365720871095),(1837,1819489987679658030),(1838,5152328797761643523430703074508974),(1839,161079661477892),(1840,2140065532221906542598),(1841,508967238012510256),(1842,468430992874053668),(1843,633902378470275654319393718453),(1844,77380439942808953041174628),(1845,468427693399597124),(1846,1581108),(1847,572013781216305199),(1848,999917878961954963),(1849,7231929911395786563693),(1850,8744747577974843482260),(1851,8781695141206178611372),(1852,29017651170518961356374044),(1853,77077839485464328715501702),(1854,9445800424966601416864),(1855,4686022496006420889679),(1856,279805884713302022934367354884),(1857,69824827506767),(1858,77380661434357071499550913),(1859,864795044384989340),(1860,454896551270432813),(1861,9076843046387410722951),(1862,1044962122311327879),(1863,1918587497101152796676),(1864,1783478785128718412),(1865,7423676388582859890083266424193084),(1866,562996686692458525),(1867,77078245480485829779841196),(1868,1049453073125220494),(1869,130857387729079),(1870,117661570228361),(1871,178674532204588),(1872,81917307691044),(1873,1148550411634647206),(1874,77078245480477032680243375),(1875,98966516178965),(1876,9408961008055076266200),(1877,495453140528324659),(1878,14905532195049400811564),(1879,28715419661567709145317420),(1880,468430991934488644),(1881,9445881521099398504638),(1882,423386199232012307),(1883,1148557008704118973),(1884,121502545084448),(1885,572008833883758630),(1886,9335065929974877429893),(1887,9445872510600199495868),(1888,454899300049502253),(1889,2048684319705342683744764059508742),(1890,4685981958661636546622),(1891,9002857884217955983508),(1892,454910295165779973),(1893,79172421034033),(1894,1315079681447600149),(1895,468429893160902701),(1896,562985691710398512),(1897,1842007985816510510),(1898,572013783833829438),(1899,68726725238869),(1900,126457663250599),(1901,90713736257586),(1902,279808000370424894123485380652),(1903,69827377856572),(1904,55531176370196),(1905,572017632124346423),(1906,468418346409451527),(1907,495453140528382039),(1908,572019281593335895),(1909,34156176249234388490338350),(1910,126457663250575),(1911,103907406004244),(1912,563003286044237904),(1913,88255422209552704338296836),(1914,68723436593188),(1915,572024229798355023),(1916,122408203811973330150506500),(1917,68725584339012),(1918,68726255476821),(1919,69825901322327),(1920,33853944789819433645621292),(1921,3837377684776531107872),(1922,69826370871355),(1923,1842033274382549031),(1924,68726725271643),(1925,68726724976693),(1926,4021845109568224796722),(1927,27203708975711765798461486),(1928,1787940598146211846),(1929,57732701861173651116753032),(1930,508942496182009901),(1931,563012080190865453),(1932,4169459613797343174701),(1933,508967238012370989),(1934,4685752250888431771674),(1935,468429891953074246),(1936,436895898468458528),(1937,3763397025106856566790),(1938,292766964148117536),(1939,4612235519711716900941),(1940,1013431976379195575),(1941,1819524072808636460),(1942,38387564232378275183771710),(1943,1139516814435983424),(1944,563017029469773901),(1945,1139542110183596189),(1946,554003234286264358),(1947,240189082819664412155060797484),(1948,222852783929048802568687697964),(1949,292764215503224849),(1950,4169432579004298559535),(1951,14647106637931078631428),(1952,14610114074992051601452),(1953,468430992672546863),(1954,25994192765705135744663556),(1955,4169432579004164341805),(1956,436895897461628957),(1957,14647097629632178044934),(1958,508963938873499696),(1959,468422195505823751),(1960,292768063861006357),(1961,15089828495700107870212),(1962,9408979023552627589310),(1963,572025878461669447),(1964,572025877991931983),(1965,73751153519583464705466516),(1966,1148557009375518903),(1967,68725651497020),(1968,68725584339004),(1969,563017030409134125),(1970,50583374045252),(1971,626471413061253009550160543838),(1972,68726725025851),(1973,9372026980363983577262),(1974,4169450606598088564753),(1975,27204041026120539034501124),(1976,1031440876592210085),(1977,454899300049461268),(1978,139103321440310),(1979,1148541615004565708),(1980,490925348289396781),(1981,633901773859746850171914977489),(1982,74357498236005667501957255),(1983,4169464120144743088188),(1984,77380144799411771899764896),(1985,508966138500735047),(1986,344407298648360227072717044857660658319505),(1987,15053115172981817532478),(1988,572019281391763503),(1989,69825297096763),(1990,255033179546521786635035754500),(1991,1148550411634647238),(1992,1085491219885859022),(1993,132506252427473),(1994,3763586205431351590988),(1995,76473450434700800018735264),(1996,67102135280663800793243798),(1997,9408695262138332397718),(1998,13429788191944442880044),(1999,1783494178157273166),(2000,9408870922865771659388),(2001,77380587377136757713928349),(2002,9408979015306290381007),(2003,1157564208629153856),(2004,463918595878346759),(2005,468418346409402375),(2006,1157564200911634496),(2007,1139543212379906229),(2008,391858252256043027),(2009,9335097462319832662180),(2010,9408979015306290380975),(2011,9003096605238333579460),(2012,1022376496021151812),(2013,418870503634346005),(2014,243207025671061508),(2015,1139541013222342862),(2016,12953329760),(2017,1819489987813892140),(2018,74357830281905344559399084),(2019,237713202851774116047855476780),(2020,9445872513342669373536),(2021,631425893006340754539971584148),(2022,192968183365676),(2023,1044962118283944007),(2024,391858251249393671),(2025,15089828512194930057237),(2026,53332622712849),(2027,132506520682669),(2028,1153061707239112815),(2029,9408884439714182414508),(2030,631425893412218686297471164564),(2031,574473396463276071850569334837),(2032,4612194982366664106044),(2033,563009333223759925),(2034,37783101295547712356753461),(2035,563009331411722260),(2036,67623992074276),(2037,508960088569397265),(2038,633901773564580931691752169572),(2039,5192923329040935978651728831062071),(2040,9408915964910768808070),(2041,5172633493308612027649046307143830),(2042,9076622340865188479126),(2043,136352328237109),(2044,3136216737647807332357),(2045,1112516666678870180),(2046,16107118697),(2047,4612140935321771057205),(2048,468427692258238472),(2049,88255274473445787856699396),(2050,941349636483694696),(2051,2400521),(2052,3837386691973973835783),(2053,37782363340203724858834988),(2054,5192923329041194570895914067009712),(2055,76775645023141753464963222),(2056,77380144799410672119685280),(2057,1153061709319823535),(2058,9408979022453115568285),(2059,9335137994716412084388),(2060,77380587593332631719747760),(2061,66527232188501),(2062,5192923329040936284947637360558236),(2063,37479061866046405432614940),(2065,5132063721736725357801552298549312),(2066,1080969471806218304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2717209,get4 s2717209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2717209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c435f89f72045 0x22ec00390251e5e 0x72a418c9f71e5e 0x2f5c38d888f8c26) (w 0x2a4e38c86a50dee 0x19ea797c3230395 0xe1a810c61303ba 0x144c2df8d4901c2)) (q (w 0x408e4f2815f0346 0x1a6434a80fb0981 0x377e6ef81caa04b 0x279417b864318c9) (w 0x40a63228678a04f 0x2ad2815c18b1f9d 0x40b6397872b0602 0x72a49dc3231275))) (q (q (w 0x2f5e35286f717ae 0x1414235863f2045 0x3782811c2f713ca 0x1a943bf85991bf2) (w 0x182c3ac86b315a6 0x43c0a2477f8bd6 0x40c62ef8c84a05f 0x3192819c1eb0245)) (q (w 0x193c53250358c92 0x40de3c18e5a94cb 0x377a4efc6f713bd 0x377e38e8619021e) (w 0x40e630b850d0e29 0x52409ec13d191d 0x150c1d6503b90da 0x40fe124896ea07b)))) (q (q (q (w 0x1c6a820c3c51091 0x277e4f2871913be 0xbe2532cce314c9 0x338c7bb50438552) (w 0x41068208714a08b 0x27940e5861d0e35 0x68e0d18ff4a08f 0x396a7fac4b101e1)) (q (w 0x14144ef50498436 0x2ae63248ab8a097 0xcf276ec6291db9 0x1b5c0d1504d82a2) (w 0x2cce0118b328347 0x3af2709c53f1c25 0x1c141504ebd892a 0x1c1635a8cfa8543))) (q (q (w 0x38425e0c7491781 0x1b0c6694cfb8bae 0x2ac63ab8ab099a7 0x374a6f2c75f1bc9) (w 0x1aec4e34dd38d7e 0x384635d9038938f 0x2b925e1c5491785 0x1b4c74b4ae58b9e)) (q (w 0x304e36a8c129d2f 0x409a742c7551d09 0x1aec4ef50278e8e 0x40e635d904a93bf) (w 0x279a196c6470659 0xc745e649e7831a 0x2d1e0028b46979b 0x18da825c309177d))))) (q (q (q (q (w 0x1d7c3c5504f8d9e 0xd5e3a383568f17 0x3ca6efc6bb1bbd 0x179c48040f38d3e) (w 0x41460048c389203 0x3812669ccd31be1 0x56c6ee4df18b9a 0x3a5616b8e949c0b)) (q (w 0x413a5e6c7551799 0x27946ef504f8e92 0x2c547da8d949bbf 0x41561918bf2a0a7) (w 0x16ea733c53d1ccd 0x397c0bb505787d2 0x1c6c37b888e9cbf 0x41664f2888f8e32))) (q (q (w 0x1a9437b83b30395 0xd8c2cd505b9bbe 0x21ac3ac8feea0bb 0x417e2eb810a9fdf) (w 0x14f418b8565134d 0x17444378d610c16 0x1b8c734854f1f92 0x21ac36386f30e8a)) (q (w 0x1acc235844910ea 0x3b84418810b062f 0x15942e3810a8acb 0x8b434145659062) (w 0x15840a24e699ef6 0xfc02382111542 0x1dc0418aa70b7a 0x58c2bd86c90336)))) (q (q (q (w 0x174481d854c9ef7 0x21740688fef10de 0x21a44fa851f0f4a 0x10bc235885f10d6) (w 0x9c43908831065e 0x42c2b28ee1137a 0x295c6434fc99062 0x21ac43682850c16)) (q (w 0x1c84418832f085e 0x3bbc3bf42858eb6 0x217c435886f048e 0x3b8414285d10892) (w 0x15944de8fc90216 0x105a142c2951062 0xa2a20bc19f0dae 0x21c22b2c69d0d52))) (q (q (w 0x1a9438e4285850a 0x3b860ed866494af 0x2b7e0878adf1f31 0x36ba777c53d064d) (w 0x1d1c379901320aa 0x2ce659c89589f93 0x50281dca2d0c71 0x7245f1414181f2)) (q (w 0x418e0a7885ca0c3 0x3a962a5832b1d49 0x15ec2f086470411 0x419620d856e8413) (w 0x33e2833c6ef054d 0x21bc43690698eb2 0x127408585d70b9a 0x1acc224846b10d6)))))) (q (q (q (q (q (w 0x1b1c49e506b9062 0x56c09e493d8d66 0x2fb47f5886d10a6 0x1e940688fef10de) (w 0x24f443a851f060a 0x17bc24e829110c2 0x1124235906b0afe 0x20c41978ea7085e)) (q (w 0xeb209ec28510d2 0x1a943558561149a 0xef4547815f0a26 0x1b2467c819b0c7e) (w 0x41646bb8611045a 0x175c2e6886f10da 0x1acc3ad8ea70a0a 0x4f4418810b0b8e))) (q (q (w 0x171c18b449d850a 0xc5e24e88310216 0x34b23d2c60b1cd1 0x214c3c182231cb6) (w 0x66c0418f7b005a 0x1744436857b0e0a 0x7bc18b87a510de 0x218424e886b2072)) (q (w 0x2cc05d85c70522 0x1d6c282885f0216 0x11242358831027a 0x20e14a82851d4e) (w 0x4f6110821b07c9 0x278a041c08310e1 0xa160f787411ca6 0x1cc218bc3311479)))) (q (q (q (w 0x147c4d68ebb2056 0x182c35d8dac893b 0x255451d82688f4b 0x1c2e380b90592) (w 0x13c4298856c9477 0x2fb6182849c947b 0x3f6a6d6c8e9000d 0x150c500cbc91402)) (q (w 0x18ec65f83231af6 0x39a637987471b5e 0x20c00385c71b5a 0x72c309890e9ef7) (w 0x36bc67083231792 0x1a7c0418dad0e8e 0xd9c6bc490f9ef6 0x67c6a4882f01a2))) (q (q (w 0x13026d6c0070b8e 0x406c0414f7b81fe 0x3fbc2e988e29fdf 0x243e0418007121e) (w 0x189414582fd0e61 0x3442e085bf0d5a 0x1b5c4d6847706ce 0x406c46d906b8a3e)) (q (w 0x1c2e3842f033e 0x22345f68890a0db 0x236c5f688a2911b 0x1c2e3842f2036) (w 0x20c418890f20da 0x243e7f7886a9123 0x98c40882a11961 0x22b41238fd308a2))))) (q (q (q (q (w 0x168c21789551b5a 0x26b418f84768543 0x2f8a18fc51f17da 0xc7c43f88a1050a) (w 0x2cc05d84510986 0xa844aa8a3b1b5a 0x168c2bf8831085e 0xd1c818816f0766)) (q (w 0x39a435d860b0b2e 0x20c00385c70af6 0x22646d6888c850b 0x20c42178e69050a) (w 0x171c487857b0766 0x35da142c083000e 0xa863af860b0a0a 0xa8480e850106c5))) (q (q (w 0x165c0c182850ebe 0x171c224857b2062 0x20c418832f000e 0xa16487860b0d76) (w 0xcf410b8a1d0d05 0xc7e2e988928543 0x2292446c5d310d9 0x223400348998ba6)) (q (w 0xa161428083143b 0x28ee43585cb10d9 0x224604180071122 0x1e944e68ce110e9) (w 0x1a9444b83470d3e 0xa142178181138e 0x32cc42e4ce19122 0x1e9417a8ce110d2)))) (q (q (q (w 0x271c44b86a5068e 0x20c421788910302 0x2cbc0e547a5850a 0x21aa418c6bf139a) (w 0x225e00388918bb2 0x1a94569878b0759 0x405c4e384f10a02 0x1e943af890f0302)) (q (w 0x1a5c38c4285850a 0x2ae482d478b8d4a 0x3a6c1f984f910ea 0x176c45347a59b0e) (w 0x271e7fe8006921f 0x2252142c083050a 0xaec48348958bb6 0x1fd47e141bf837e))) (q (q (w 0x2cbe0688d3a8feb 0x32ce7958f890fad 0x3dcc13481751051 0x36b6795833899c3) (w 0x2602734c75b126d 0x24aa7c4c0c30882 0x18fc3404eb79d6e 0x1bcc42189209fa7)) (q (w 0x91414548438d7a 0x375e6eb885c9243 0x3fbe27a85070759 0x406e3af874711c1) (w 0x412619c90490675 0x324096505b9e56 0x3914043506d80b6 0x167a09bc0f9026e))))))) (q (q (q (q (q (q (w 0x167e35e861706ba 0xc3a837c3471e9d 0x35cc0dd430f8386 0x67c36b8dca9ae7) (w 0x41c620386629b97 0x41ce02d80550109 0x1c74032810f0ac9 0x1960648dd1025a)) (q (w 0x4b438e80231ba9 0x13f40af80c91ba2 0x41de1108f2aa0eb 0x15ec83cc1831411) (w 0x16fc4848a5ca0f7 0x241439582fd0c4a 0x1b5c28f906b0d0e 0x13f4282887a94bb))) (q (q (w 0x5bc1f98d72a0d7 0x1ab44848267105e 0x36526b9c19f048a 0xee4720507d8d4a) (w 0x29646cd858f0b1a 0x41fe344868d04ba 0x1ab46b9803f1b95 0x28dc8104d738dae)) (q (w 0x28de36b8d490516 0x9a4133824920fd 0x40544219034a0ff 0x1c7280ac4fd0e92) (w 0x3c4c09450359872 0x6dc0dc89e500c2 0x1b5c14581a3021e 0x57c09b41b7833e)))) (q (q (q (w 0x396c670413780b6 0x86c31782008373 0x1e4c0ca806f0372 0x1be3c1877d0f96) (w 0xe4419a8b0d1ab5 0x92c23c826506ce 0xf9c2d1806f086e 0xc1c1988ce0832b)) (q (w 0xaf416687d68723 0xce483b833c8f27 0xd2c20383be9e27 0x1bb425950778bee) (w 0x148c840c4350967 0xe942fb9070a107 0xb4c3eb50719c7a 0xd4c4bc50858582))) (q (q (w 0x41c24bcc1751bea 0x5cc3c388290c5e 0x20a613282690496 0x2bac21a8cfb1009) (w 0x147c1f3908788ee 0x422e1e08364a113 0x1a241258d9b206d 0x40de13482670662)) (q (w 0x1b3c3a4853d20a5 0x3b484050538de6 0x20744018e4109da 0x19a472d84070f5e) (w 0xcd438e85f30f5a 0x1c0415c82c70576 0x6f472d44ed850a 0x390a0ded05b1e26))))) (q (q (q (q (w 0x16241f28e411f0e 0x104c573862f0bee 0x654573c5db1a7e 0x20a415c82bb066a) (w 0x3dcc4bc8391206e 0x68a0cac3e70bb6 0x3dac6e58d7301c2 0x5520d1c57b0bc6)) (q (w 0x200413287b90592 0x148c3478cfb0f73 0xdc4027847b08f2 0x3c20cac3e7032a) (w 0x1ed423b84b10f56 0x1bc0aa84370142 0xb2415d833515ce 0xe4481b882904ba))) (q (q (w 0x176c4bc8f7307ce 0x33ec20987b880df 0x11e41cd85230d1e 0x654037837108f6) (w 0x1c841f381a310d6 0x21840cf85a308d6 0x219427e854f0d7a 0x3dd443785db050a)) (q (w 0x32f40a5885280df 0x408c28b885d01e3 0x2a4c15c8265122a 0x524037875f0bce) (w 0x13f435e88610dae 0x11da037c28510ca 0x10dc12580a11fea 0x20a43c182c90576)))) (q (q (q (w 0x176c4bc87af07ce 0x148c67d88028143 0x2841b8847b08f2 0xf9c0de81a310d6) (w 0x286437872108d6 0x21820cac2c910b9 0x28642f806f0142 0x405c1b88ce110d5)) (q (w 0xc1c347816f08f2 0x13f419c826504d2 0x2a4c15c828510ca 0x1b5c050875f0bce) (w 0x219427e86bd10c2 0x378c42f806f050a 0x1f3a037c8630e02 0x1ed470282551b72))) (q (q (w 0x214c0aa800f036e 0x41fc573898f00ca 0xaec198833510ba 0x1af40cf82b90592) (w 0x176c0a4828510ca 0x1c840d1886b1ee6 0xdda050c86f08d6 0x11d41a585890a46)) (q (w 0x20a434780371e9e 0x25e41f3826504d2 0x43a01bcf730bb6 0x214c145800f1c0a) (w 0x2b9c6b9898f00ca 0xcd4050885d20fe 0xae416482bb0662 0x68c4358f73006e)))))) (q (q (q (q (q (w 0x1af40cf86d708d6 0x1c84068828510ca 0x153c43785db0292 0x286142886509fa) (w 0x148c40184071e3d 0x14c02541b788e6 0x19a43928ba88097 0x2bbc69f82231602)) (q (w 0x11d41b3804b10a6 0x10dc1258267036e 0x194007802d01ae 0xb2442e815f131e) (w 0x68c43580370572 0x13f435e819f08d6 0x1c84068828510ca 0x6f43c283e70bb6))) (q (q (w 0x217c43080a110de 0x9143448a368097 0x179c54982b904ca 0x67c36b804b0ebe) (w 0x13f442f86bd10c2 0x12e068828510ca 0x1964c982550515 0x257c80a884305f2)) (q (w 0x34402588750e92 0x67c36b84fd00de 0xa1443286bd10c2 0x37d4844404b90c6) (w 0x178c48a886f10d6 0x67c52e851f0bce 0xae419a8d5a80df 0x68e064800e8143)))) (q (q (q (w 0x36ac28b80e11fba 0x91434789151ada 0x142c7c480a104ca 0x1b5c0a4814f10ba) (w 0x1bcc14288650d7a 0x92413241b78652 0x1c744b782b904bb 0x88410d85f30776)) (q (w 0x29d43128e630cc6 0x145c28e85190986 0x12840db855d0abe 0x1af4235840f0bb6) (w 0x21a436e828510ca 0x21d47ae886f0de6 0x21a4430819f00de 0xcc43b380a080df))) (q (q (w 0x103c2a680370986 0x178c437886b1dd2 0x297428f85c70bce 0xa1443286bd033e) (w 0x30e42f187a4806f 0x56c8368cd908be 0xae4164885d0a16 0x35b412286af04ca)) (q (w 0x176c2508db110a6 0x219435e819f08d6 0x1bcc43486dd050a 0xdc43a8f5d10de) (w 0x12c434806f01a2 0xa3c42f886110c6 0x26f4438403790c2 0x40ac4a74037806e))))) (q (q (q (q (w 0x1be0618a788097 0x6de01b82710531 0xa661638f2504d1 0x1dcc48285e717d9) (w 0xdde39083050a3e 0x21ac1c8cdf51ca5 0x1cb430c803503f6 0xc444e0827d163a)) (q (w 0x1c6c372822905fa 0x21347e082b90e32 0xa1443286bd048e 0x13f475b887510be) (w 0x1af42d1854f0ec6 0x6dc01b828510ca 0x18941d98c1a8453 0x117c3958c390b26))) (q (q (w 0x1a9c37286f7195a 0x1c6438d878b0d3a 0x179c4d247258d7a 0xeb443783fd0c7a) (w 0x13d42838ee90ab2 0x11ac25087250986 0x21a428f828510ca 0x213415c81b70e4b)) (q (w 0x1d9e01b885f0452 0xc7475b8ce31fdd 0x1d9c43a86cf0f4b 0x6dc14288650d7a) (w 0x18bc71982008ecf 0x1e0418581f91682 0x153408c82db0fca 0x3e2c2ed840f1dd2)))) (q (q (q (w 0x241424e47b98a3e 0xe423d449d8a3e 0x21d23f2c0d504fe 0x1d843a5886f0f72) (w 0x259442681d50ece 0x6dc197822910d2 0x217c123870110e2 0x34d41d641b7806e)) (q (w 0x3f0451e8ddb0ae6 0x39a2114c4fd0a9e 0x1b2414288650bd2 0x3540fd83908ecf) (w 0x168c69d89e3163a 0x375a1c8c305048e 0x21aa3dcc2b90592 0x1cc43128c8f0722))) (q (q (w 0x21a443183050a3e 0xdc42f81b70ece 0x34ec63189e28723 0x6dc14b83908ecf) (w 0x191c7f78d948723 0x145c64b8e250656 0x1bcc14288650d7a 0x1af43dc48018e8a)) (q (w 0x1af42858b9e8f73 0x218c3dc82649053 0x1d14379885f048e 0xe4443a828510ca) (w 0x6dc14b81b7006e 0xfa4722842a806f 0x1bd458684670782 0x6de27e86bd0d4e)))))))) (q (q (q (q (q (q (q (w 0x1a7435286e5196d 0x6ec74e85be8723 0x15bc7cb86770cda 0x11c20b498f8bce) (w 0x178c2bd8d871b96 0x26962ed8662882f 0x17042de83f30759 0x1bd42338a3506ba)) (q (w 0x1af434e86a70dee 0x31ca51bc5e30af6 0x18fc6a4868101c2 0x240482c82f7045a) (w 0x1b5c35e85e71526 0x28da51ec50b033e 0x1bd41d64a7989fa 0x2b9e1ae83ac9527))) (q (q (w 0x2e7e2f3819f14b9 0xff42b385b30739 0xd9c725882e8b67 0x20be1ce839b068e) (w 0xe741cd834b1edd 0x306e70383989753 0x38b4639c3651ba9 0x41d46e8812d00d2)) (q (w 0x57c35e89e50b06 0x2bac1ef8840996f 0x29e2420c47b129e 0x5ac38c8df30c32) (w 0xa3c4504a79999e 0x356e3f8835a99c3 0x253c23b81ff1209 0x10fc52648419082)))) (q (q (q (w 0x2a4a4a7c50b0dea 0x29e2526c9890a26 0x29e628582ef0ec6 0xfa41b280091519) (w 0x18443058a8f1c96 0x212a546c22d077a 0x2a4e3ad849b0e0a 0x35dc480819b1519)) (q (w 0x416431f85e50d92 0x240635987590a16 0x1acc24d90691525 0x3e140318c72951b) (w 0x142c35e812d20da 0x31ce27e90529527 0x35ce37990131051 0x8526d5d0271311))) (q (q (w 0x66c11580770656 0x56c5a78dd78c92 0x37ce2a58e249bc7 0x3924703c2ab05f1) (w 0x1bd421f84c10e32 0x15bc210841b075a 0x11d2721c4fd0d7a 0x2bac01783711836)) (q (w 0xebc1d288050f0e 0x145c29d8531075a 0x8c01080869837 0x3a646e54f1386ca) (w 0x1e1c0168f131c96 0x105c4359077074a 0x1e4725c86f08d6 0x4441d38e998836))))) (q (q (q (q (w 0x45408290831836 0x217c1f380b5015e 0x13f4438886f0bb6 0xdc05686bd10ea) (w 0x52442e814b10a6 0x3c4e142886510d2 0x8c0108a7d0395 0x105c725836500ee)) (q (w 0x119c07f856708d6 0x1bd421f84c119be 0x13f460d8e4b875a 0x3c7e14288650d7a) (w 0xccc3948eeb0cc9 0x1f5a792c3070602 0x3d44110821b1e3a 0x3d3a78ec1050226))) (q (q (w 0x7641ad82630d1e 0x1ca47958f250cca 0x1e1c3f98f1d0666 0xebc1d28803100a) (w 0x4440898f131e3e 0x4148418c1b1c86 0xf9c05a80af022a 0x21c443785db10be)) (q (w 0x2b435e887509fa 0x21740a58853006e 0x21944348149065e 0x3a647254f13850a) (w 0x219435e84fd1836 0x3b041ad4e4b850a 0xbc23a83990d1e 0x3cac3f98aeb06e2)))) (q (q (q (w 0x200c40287871e3a 0x3c4c72583af074a 0xcbc0a588531c86 0x420c60d81110292) (w 0x2d40578115020a 0x176c42f83e710ba 0x21a427e887110de 0xa1443286bd10ea)) (q (w 0x2bae4a28037015a 0x278c06a821b1ca5 0x16ea721cd3b1a5a 0x1a7435285c5035e) (w 0xb842f18e769c97 0x392c38c88491c92 0x13f435e83ed07d2 0xb863b1828510ca))) (q (q (w 0xd1c3da83bf0fa9 0x1c5423381590be6 0x10ac37a843f00fe 0x15bc1fe82e1075a) (w 0x306c0a488630ec6 0x13f435e886f0bb6 0x1fe142886510d2 0xf041e28d3308cd)) (q (w 0x1d8c2b7807f02b3 0x2bac4308e4310c6 0x44408981490b46 0x45408290831836) (w 0xf9c42e80b5015e 0x21c443785db10be 0x1af443a886909fa 0xdc056828510ca)))))) (q (q (q (q (q (w 0x4462098faa80ff 0x1edc1b883bf82aa 0x2fc3ca87970eee 0x85415c8d6895d7) (w 0x187c03d864b1c5a 0x419a03dc1c5075a 0xebc4018e411cb6 0x7bc1928b0d00f6)) (q (w 0x21ac65b8f251d82 0xd9c4a787b1082e 0x11dc23c85170a46 0x10dc12580950126) (w 0x1af401b80ad08d6 0x176c142886509fa 0x21c443a886f07ce 0x11da03dc14910be))) (q (q (w 0x1e7c291843501ae 0x5543da87b30faa 0x4c1ce8add080e 0x1ec57580010036) (w 0x21a401b828504e2 0x21d443783e70bb6 0x1ee03f810310e2 0xe6427683671619)) (q (w 0x6c00c801304c6 0x278c069818b15d6 0x21841238d3b060a 0x13f435e803700f6) (w 0x176c142886510d2 0x21c443a886f07ce 0x1ee03f810310be 0x1fc03d8a7910c5)))) (q (q (q (w 0x21a435e8037015a 0x382203dc28510ca 0x21aa03fc7290cb6 0x38f48388c1b082e) (w 0x214c1f2816300fe 0x88410d83710602 0x213c3c183390446 0x11ac05a80af0592)) (q (w 0x6f41f385db015a 0x16203fc87510de 0x17dc76086690446 0x139c435840720ee) (w 0x145c29184171006 0x10dc125809308ee 0xf9c2ed846b017e 0x6f440e879b0f22))) (q (q (w 0x21740af887510de 0x13f4380807b00fe 0xa1443286bd10e2 0x166434803710be) (w 0x200c291843508ed 0x4c06b839d080e 0x16400180010036 0xf9c2ed803704e2)) (q (w 0x1ec43781bd0f0a 0x16642f887110ea 0x86c3e987c90ecd 0xce419d82bb058e) (w 0x168c02c8861060a 0x1ec437885f10ea 0x1ee35e8a7880b3 0xf1437a82e10759))))) (q (q (q (q (w 0x13f435e8c9b0e32 0x1fe3b1828510ca 0x3a401e8b330109 0x13040a2846701fa) (w 0xeb403b86f5087e 0xbb423582e10856 0x1fc1a0833f15e6 0x21bc2ed8c1b0ade)) (q (w 0x13f43b181650d7a 0x56201ec28510ca 0x306c2b7803d0d7a 0xa1443284fd0d7a) (w 0x1d8c0b2886f0bb6 0x1fe74487d2807b 0x1df41848579210a 0x1cbc348862f0f06))) (q (q (w 0x10d43768e3d1fa2 0xf9c2d1803d0a46 0x2174430824710de 0x1ec42e80af016a) (w 0x2b402c8863051e 0xa14432885f006e 0xf6434887110ea 0x20ba02cc14901e1)) (q (w 0x179c3c1807b809e 0x214c1fe821f0fae 0x1d7c27e8cbd0ade 0x1e0c204807a81af) (w 0x87c3eb896f0bce 0xc0406b816310a6 0x16419c833d060e 0x219427e86bd1836)))) (q (q (q (w 0x28144204059850a 0x2e8203dc523086a 0xda47418e090d0e 0x13f435e80590a4a) (w 0x21aa02cc28510ca 0x1ec02c85d9203a 0x217405a80af0592 0x168c2358271147a)) (q (w 0x219427e8037015a 0x195442f8871050a 0x64a02cc32f0ebe 0x1f1c05f8f511682) (w 0xc143bb877b0f2a 0x57c526407b93c6 0x98c42e82b90f72 0x34c03d8019016a))) (q (q (w 0x21841238d3b01aa 0x13f401b85a300b2 0x1d7c42f828510ca 0xa451a898e80b3) (w 0x119c07f82ed1872 0x130438c87151266 0x107c1d686f5087e 0x144c3af86bd0ade)) (q (w 0x19fa014c4fd02ca 0x1bdc57982390c7e 0xeb43088c671936 0x144c01485310ac2) (w 0x16443181650452 0x1af401b80ad08d6 0x1d7c142886509fa 0xa64348875007a))))))) (q (q (q (q (q (q (w 0x1ddc01ec795017d 0x16400c826280b3 0x24c009805881af 0x10b41a384771622) (w 0x3824231846106e2 0x128477484c3022a 0x11ac2ed840f0a9a 0x153c4388865015a)) (q (w 0x10dc75a40e98a3e 0xa4074886e81e3 0xdc43286bd10ea 0x56c5a740e9850a) (w 0xae46888cd882b3 0x6423086a704c6 0x16428589810022 0x87e43280ad10ba))) (q (q (w 0x3fb4185830900fd 0x179c392849d0572 0x218c3b082470a9e 0x87c05a807b0efa) (w 0xa142d1846b0942 0x147c3f280f10a9e 0x3a45cf8861048e 0x217c43a80370052)) (q (w 0x3ef421b84768053 0xa44014407b80b2 0x62c7e789ac80ff 0x147c4db89050e62) (w 0x17a414b8863060a 0x2194546886910ea 0x218412380ad050a 0xa442f803700fe)))) (q (q (q (w 0x219435e8c728053 0x378a03fc029050a 0x10b483740e98a16 0xe9423184610f0e) (w 0x147428c84c309b2 0x2bc0a7854d0abe 0x214c074885d016a 0x2b414788631b62)) (q (w 0x1bcc14288650d7a 0x11ac250840f0bb6 0x1fc4348029006e 0x3d74437885f10e2) (w 0x13644b7421f8052 0x147428c81f305fe 0xcf419c855f039e 0xb240a782630a9a))) (q (q (w 0x2172114c40f048e 0x36c4429822901d2 0xa1443286bd0bb6 0x2b443888690de6) (w 0x218403f8029006e 0x3a6437885f043e 0x219435e874b0f49 0x217210fc6cf050a)) (q (w 0x1ee417e82299a9e 0x3a43a38daf06ae 0x1fc434821f10c6 0xa1443286bd10be) (w 0x1fe01486cf0de6 0x1572074c7451ae5 0x2004074885d029e 0x2a34434886f081e))))) (q (q (q (q (w 0x1fc0148037015a 0x218a074c28510ca 0x3a601480e9043e 0x130c38c8e871b29) (w 0x2174431814f0ab6 0x17946d789011d0a 0x1d1437986bd01d2 0x2b454688691002)) (q (w 0x2194014807f006e 0x9545344037850a 0x159414587190e2a 0x21e039808680ff) (w 0x1c2074c3e517a5 0x1c6438d86f70c26 0x87e1b28d6480e3 0x127211cc6bb2061))) (q (q (w 0xb4c5ab42e1860a 0xeb427a892a864b 0x1af4321864115e6 0xd0440a873e8683) (w 0xbe21a0cc27063a 0x1304421871901fe 0x1cf41d686a109ea 0x2d0c41486bd19ae)) (q (w 0xd5e3798c27102a 0x19fc1a383fd1d61 0x2134056846503ba 0x243481082b90b8e) (w 0xeb4309864112b2 0x365419184f50396 0x22dc40a8b4306ae 0x1bcc12d86bd0682)))) (q (q (q (w 0x13d41d64409984e 0x226c1948356882f 0xd0612d84090682 0x1bcc65f8c271029) (w 0x57403843418682 0x335a1abc6bd0a16 0xc4c6ec44098646 0x1a3c47e447785da)) (q (w 0x184c0ee867e893b 0x19046f941dd87d6 0x1bcc1958d9487d7 0x32bc61c845e89cf) (w 0x2b4a276c6bd0e2a 0x142c66845618d4a 0x1b7c27645e58d7a 0x2b9a276c69d0d42))) (q (q (w 0x1b7e637880f0dea 0x15cc6ed87ef1f21 0x117a392c4fd0686 0x7744e247678d4e) (w 0x77632086d318ca 0x2d0a3bbc52f197d 0x3f0428947918a96 0x1ec6579888e8f4b)) (q (w 0x23f21abc2ef06ad 0x3fbc36f47b3886a 0x2f246a681ca8f73 0x182c35286f70766) (w 0x353457946f78bda 0xc6c6614801847e 0x179c0cd85be901f 0x9641c386b10db6)))))) (q (q (q (q (q (w 0x162c00580090aea 0x2b4233834706ca 0x1c642f982b904ca 0xea437a843f18ce) (w 0x9660e484fd0d7a 0xeb4308841f0cfd 0x21b212cc23f04b2 0x189431f86db9be2)) (q (w 0x1ec4235824704b2 0x9c439086bd09fa 0xa3c430885f10d6 0xaac5a181ca84b3) (w 0xeb421f852f1a5e 0x21d4613895f1086 0x3bba40ec4fd0d7a 0x1cfa417c87509fa))) (q (q (w 0x190429c84e789ce 0x13f435e884190ea 0x1af4656821e911f 0x184c17c421f89fa) (w 0x130463387190556 0x13f435e86f5087e 0x1bde37b86de8557 0x203a480cdb7153d)) (q (w 0xe0c2e2480f8c9a 0x31e2495c64b034a 0x119c3508df10c4a 0x260635e884d015a) (w 0x26044c7c28f10c1 0x39b475b831310da 0x257c15c884310d6 0x1bcc27e88490796)))) (q (q (q (w 0x25d2189cd670d7a 0x18946d08a9f01a2 0x21b42ed836f0e7e 0x3e84437904f0636) (w 0xc4c7df852f0e02 0xc6e27e86bd1ace 0x1c044078fa10625 0xbf47ec480f89fa)) (q (w 0x193c39f4981953e 0x33a502ce872086 0xb9c3dc4a3d8146 0x29a6353821e949b) (w 0x1c9464d87190c22 0x15ca392c4fd0d7a 0x1c648208a798686 0x34d453c8df8951b))) (q (q (w 0x2a34353821f08be 0x1c9627e86bd0e4a 0x29a253cc6a71ac9 0x13f435e90411a6a) (w 0x2b7634e8e68951b 0x13f435e891b19d9 0x164c53c491b8936 0x13f435e8c9b0e32)) (q (w 0x3efc6998d648b27 0x29e627e86bd15ce 0x1af438c859315b9 0x3e922c9c49b09fa) (w 0x382c4184add8a72 0x2d3e18487d695d7 0x1e447974b9f8f06 0x10241d64ba199ae))))) (q (q (q (q (w 0xc9c5a184f517e6 0x309c3798893102a 0x23f413c89048813 0x3b0a40acab7159e) (w 0x13642af48938d1e 0x41525f9c40517a7 0x1e463798cd70f22 0x306e42e814d10a5)) (q (w 0x324261cc0f100b1 0x1a1c47e4c678d12 0x1c62551caa318e7 0x15323b3c6bd0ece) (w 0x8847e14c79829e 0x2f4a648c33d0672 0x32c7e54bd38816 0x39542754cb78a16))) (q (q (w 0x32f60788f5289d7 0x1e1c65e89150fc9 0x13642ac4cbd81e2 0xdd418c440b8816) (w 0x10dc23c4cd18c52 0x1cac0ff863499db 0x34d634389051a67 0xdbc3458d8508f5)) (q (w 0x13242ad4d4d91fa 0x37147014d658a32 0x23f40c6868b086a 0x4544264ab7956e) (w 0x2d44bc4d698232 0x17e46c1872e9ae7 0x542c785910d0a 0xe9465e83531622)))) (q (q (q (w 0x102c1f38ee90992 0x163e00c80588817 0x2ada06bc0d71099 0x3bdc4024ab787fe) (w 0x353434384350f92 0xe2c3c94cbd91fa 0x421a6a6c8031922 0x2d44264d8586d2)) (q (w 0x8841f24db78592 0x37660698f3e9b8b 0x2bc5d480310ef9 0x9f40fb8325109a) (w 0x2fcc7488dd904fe 0x91c28c851d0a3e 0x381c26043259ae6 0x2c541d686a1129e))) (q (q (w 0xae419c82fd19ae 0x1d1c6138bc71086 0x96c19786bd0de6 0xc0c17f8f229753) (w 0x313a6b9c91d04fe 0x37c452a87d503f6 0x130c15c82a0989f 0x1bcc6b0874715a6)) (q (w 0x1d2c5f342a18c16 0xe5400b835a97cf 0x386413f435b8736 0x2c6c1ad847306de) (w 0x3a443ea87f3107e 0x103c28c851d0a3e 0x3c0c6868e0e9bc7 0x29542bb862b0736))))))))) (q (q (q (q (q (q (q (q (w 0x3436207836f1be2 0x3a42150c5ed0541 0xedc6f9c35b0fe6 0x33b2703c55f072a) (w 0xd2c748877d1bb2 0xdbc566839506a6 0x1d040188a6e99db 0x29be21b8fb08063)) (q (w 0x383e1b78acd00b2 0x1443c68a6f0ef5 0x2b341ca839b002e 0x1a942e24a6f86de) (w 0x200c72d8c909c33 0x390e5e98d4c9c5b 0x1c045c9834110dd 0x2fcc6f143418e42))) (q (q (w 0x15342078247064a 0xdbc5f388b6864b 0xedc33183950c4a 0x157c19284eb0776) (w 0x153428b851d0a32 0x96c01b82850e02 0x1b742508341081e 0x21b2192c54f08d6)) (q (w 0x21720a6c14d14de 0xc940a68863191a 0x11ac2508341081e 0x96c01b854f0dba) (w 0x2cdc22d8460829b 0xc9625080cb0a16 0x27220a6c14d05d1 0xc0c17f81cf159a)))) (q (q (q (w 0xce4131886d015e 0x213c6db82c9109a 0x2ada1a0c247029e 0x2cde726855d0a9a) (w 0x96c01b886d0e42 0xdbc6768e0697cf 0x103c5d4886e991b 0x142c4368285191a)) (q (w 0x96c01b834110ba 0xd065f38517029a 0x29bc202840f156d 0x35e12380d6956f) (w 0x21b40a88721156d 0x53412d80370682 0x2adc2aa8a6e956f 0xdc1a0815110da))) (q (q (w 0x21b21a0c14d04b6 0x153459b886f1f92 0x35947214ab78e42 0xd0455b885e966f) (w 0xc9c3c88416956f 0x3362193c747184e 0x217417a8325864a 0x1474193886f166e)) (q (w 0x11ac42f8ab70a2e 0x534379854f0dba 0x358419243278682 0x217465b850b05ea) (w 0xc9c0a4814f10be 0x11ac379814d0682 0x21b20a6c54f0dba 0x147c12d8029102a))))) (q (q (q (q (w 0xa6174814d10ea 0x21ac42e840b10dd 0x2fb42f18cd30bce 0x16a4436803706ee) (w 0x3aec482873108ea 0x1b7443a851f060a 0xa4197814d0a9e 0x2c520a6c9470053)) (q (w 0x77482183ad0a86 0x309c5e38843204e 0x77636986bd0e8e 0x21840ee854d10dd) (w 0x130c12d832f0052 0x21d2192c14d0ab6 0x21b47268325197a 0xc96014825b006e))) (q (q (w 0xc94193c28d10bd 0x381a192c02910c2 0x21b4207836f1a1a 0x1d1c4378285006e) (w 0xa4430851716ea 0xa34192851f10ea 0x345a192c02910c2 0xdbc47e8e090142)) (q (w 0x1ea050c6bd081e 0xd0613282630032 0x1bcc0ee80a110dd 0x142c197802910c2) (w 0x21b4192814f10ba 0x2860a6885f006e 0xdec1a0c3310681 0xdee48a847b1352)))) (q (q (q (w 0x1a2c4828b830681 0x21d447e837b0d1e 0xdc42f886d0142 0xc940a78029050a) (w 0x85c83940a1829a 0x36c070893f001e 0x21bc7f986251b42 0x1b4c19481dd14ea)) (q (w 0x147c2aa88750de6 0xdc050886d0a2e 0x2174429850b051a 0xc940a4814f02a2) (w 0xa4430814d065e 0x28681f82648053 0x21b20a6c5d30051 0x176c47b41dd806e))) (q (q (w 0xd062ec88b4864b 0x165a1bdc14d03b9 0x2542205c3c50782 0x147c182855d071e) (w 0xdea1c7c8a511e2 0x1d1c204479192a6 0x23a2204c25b1f92 0x3ebc01485c705c2)) (q (w 0xdec0148409071e 0xb864308791029a 0xb94128845b0d61 0xe3e37986cf1fb6) (w 0xb861708ffd0051 0x22020a6c14d10d9 0x1b741bb44098bb2 0x21d4430832f0a9e)))))) (q (q (q (q (q (w 0xdec42e8fc919a6 0xb843c8814f029a 0xdde2ed888485c3 0xa601482e11ff9) (w 0xb86575822d1fa5 0x23c21bdc28d006d 0xdec0a6445b8ba6 0x58c2b740298052)) (q (w 0xdee21f8a4e829b 0x21a23c8c0e10515 0x3ddc39f48158052 0x210443a8c27063a) (w 0x962420c4fd0d7a 0xa436e88410f4a 0x37c4312829309fa 0x21ac43180291f4e))) (q (q (w 0x1b6a12cc8151476 0xc4c43a87a58c4e 0x21ac43788630ec6 0x2b3a12cc81504b2) (w 0x1a42189cdf10e52 0x37c476a872308de 0x2cb456b47238aee 0x210413b87229083)) (q (w 0x29ba13bc30514aa 0x11cc71f465b8cb6 0x1e0c6ec8c489103 0x23c617f8fc30fa6) (w 0x23de59f847312fd 0x189c59f888112fd 0x1a1423985aa9103 0x38fc3968731122b)))) (q (q (q (w 0x20724a8c627060a 0x34ea40ec75f111e 0x91c40e83050e46 0x9dc417472390d6) (w 0x9de435872310be 0x21240af83a71409 0x257c42186f10a7a 0x13f435e86f30e92)) (q (w 0xc1447b8d3a8de3 0xcbc12d86f110ea 0x1b6a378c86f10d6 0x14f427386db8c4a) (w 0x1af418288750e92 0x397a391c86b09fa 0x2e3419b81cf003a 0x257c2f982b91942))) (q (q (w 0x20be27e86bd1ace 0x2c74417888110e9 0x9dc43786f10e46 0x96440a8acd10d6) (w 0x23f4449885e84ef 0xc4c394828d1732 0x18cc52a88610602 0x1d7c4a782aa8627)) (q (w 0x144c7c8856e8557 0x65419c46f18ebe 0xaac378814902be 0x65627e832f04b6) (w 0x652155c3131be1 0x217c1558ed50a2e 0x20744358861051a 0x65613b881504b2))))) (q (q (q (q (w 0x1d2442186db18c9 0x13f4435886110ea 0x21ba12cc277102a 0x65412c886b0f4a) (w 0x200449641959476 0x1c0427e8d5d0dbe 0x195430585ed0afe 0x1ee44008b6a84b3)) (q (w 0x1af412c88b311c2 0x96680d860b0bda 0x406c4708cd70f71 0x13f437b893284ef) (w 0x190481090428557 0x29343dc827712b2 0x96419782ab11c2 0xa142f6860b2036))) (q (q (w 0xc6a12cc25b0d7a 0x205443a8863101e 0x9de0148fad04b2 0x213413180191c1d) (w 0x8843324313848e 0x139c0578625120e 0x2134437853d0626 0x1d244af85f30572)) (q (w 0x15fc35e82851ace 0xc4e566824709fa 0x218436990450e79 0x1bcc6b387490c2e) (w 0xc6c4c988608637 0x21d46b386190626 0x65412c8277102a 0xa412c88eb0052)))) (q (q (q (w 0x9e42d84259832a 0x3e9c1554277953e 0x189c1b782768627 0x2054189825910de) (w 0xc6e4a38029032a 0xc4c18d8ec510dd 0x9640ca8029102a 0xaae3af82aa8053)) (q (w 0x34ec485891512fd 0x2b92189c627060a 0x1f1c11087d50bfe 0x16c401a81911cc2) (w 0x38f41b783e7153e 0x242c18383010c4e 0x189c1898e030d0a 0xa440a82ab10de))) (q (q (w 0x2bba014c259032a 0x189433183fd029a 0x21bc195853d0e7e 0x1d2415985f31062) (w 0x53627e88751ace 0x1454437895110be 0xaac42f829310c6 0x6542e98029102a)) (q (w 0x64612481be8053 0x16f2014c02910d9 0xce20cac5bb14ee 0x11ea0dfc301057a) (w 0xdc01442599b0a 0x26dc631827c8567 0x1c740f2826e8627 0x12a43538b0a83cb))))))) (q (q (q (q (q (q (w 0x69c3c8431b8e32 0x139e4a982b28953 0x6ea2ffc1c915d5 0x16fc74e826b84d6) (w 0xb845e4863f0832 0x179c35e871915d6 0x13f470585ff146a 0xef441842e18ebe)) (q (w 0x179c170869d0d4a 0x13f470585ff146a 0x2054014846b0ebe 0x53440a42e18566) (w 0xc6a0a6c2e10566 0xf44045431b8d7a 0x17fe42490410e2a 0x6dc2338b330115))) (q (q (w 0x214c03b85ff0d4e 0x28d410b82230292 0xb944e68d2d0672 0x1af418d82b905e6) (w 0x21ac4378cd309fa 0x5246a641b7860a 0x148c1d6813f075e 0x11c02283830a2e)) (q (w 0x1bd45868d1b12b6 0x68413687190dca 0x6dc06280cd001e 0x13f401486bd060a) (w 0xf9c669885d09ce 0xb84159881510de 0x6de1598515029a 0x119a18dc2b91225)))) (q (q (q (w 0x3c04584411666 0x14c02680550b66 0x159c5998c6c8707 0x1dc1c1808d010a) (w 0x85c111814910a6 0xbd44e68d2d0672 0x13f435e82b905e6 0xf4404742f3860a)) (q (w 0x79438e81b3078a 0xc4a0d9c3911212 0x387413741e5860a 0x19640f282450d1a) (w 0x1f3c1f287c720e2 0x58c549885d037e 0xcec58081d110a6 0x168c35e83390716))) (q (q (w 0xbcc1f3886b0052 0x6dc18282e110de 0x205415984e7029a 0x19945df8dc48627) (w 0x3b1a1c1c7ad20e2 0xe0c31281b31212 0x6ce1c8871d0be6 0xaf4203908312dd)) (q (w 0x19a408c8107059a 0x1f2a1c1c7ad1a5a 0x79400780d50546 0x168c122825304fa) (w 0x1eb48288305163a 0x1abc2338b170be6 0x205427e80290d7a 0xa8e273814d0566))))) (q (q (q (q (w 0x6cc38e8c6910a5 0x1af41518d1d0722 0xf9c43584fd0052 0xc14170886f05e6) (w 0xacc273814d036e 0x6ce1898149102a 0x26dc12281ab04dd 0x21bc17981b30316)) (q (w 0xb8415988150d7a 0x6ce273814d036e 0xd4c0f286591729 0xf943c187c720e2) (w 0x6fc0e887930f9e 0x2c7419c838b0676 0x366a0dfc3e7060a 0x420c38e8eeb0dca))) (q (q (w 0x46408382bd0be6 0x41e1828d2d0706 0x106c1d6843f043d 0x85c4ec85670842) (w 0x214c0298073020e 0xb413681bf0296 0x21bc007885d07ce 0x31406680cb10d6)) (q (w 0xa42d186bd0366 0xb84159881509fa 0x41e27381b7029a 0x41e08385150565) (w 0x53637986cf1b25 0x41e08382e11315 0x9ba0d9c09300b1 0xe3a0dbc71d0b2a)))) (q (q (q (w 0x1345dc41bf8d7a 0x81e10381ba84db 0x28d40e5803f1212 0x9ac136801e807f) (w 0xcdc429821700ee 0xc1419c81490296 0xae47fe887510ba 0x28d41cf834705ea)) (q (w 0x15ec2f183b305ca 0x3a00fc9cd10c2 0x1a8c1298251007e 0x28dc00f81b6807f) (w 0x139c2cf84fd051a 0xaac35e8599037e 0x6041cf803f102a 0x178c83d83b30566))) (q (q (w 0x7e01481070af6 0x214c01fc0530375 0xce419b814b042e 0x11cc5f88e40836f) (w 0x7940c98a590502 0xb3415e87cf0f8e 0x217418287ad036e 0x6047fe886f10ea)) (q (w 0xd1c2f185a3005a 0xa3443081a1073e 0x7c06280cb001e 0xecc83d82ab037e) (w 0x6042cc85f3073e 0xacc2f186bd0af6 0x139c0148107102a 0xa61828ed4803f)))))) (q (q (q (q (q (w 0x41e11387810fb5 0x25ba0dbc4ed0dc5 0xc2439741bf8602 0xaec13141e58dde) (w 0x394c3e381750f9e 0x9f406a8ec10326 0x9ae12389c1163a 0x8342dc83f30c9d)) (q (w 0x1cfc35385650926 0x305a136c6d30e7a 0x143a146c5d7069e 0x134c38642a38972) (w 0x10f424a84888567 0xb3631e8af6857b 0x1222170c76919f9 0x10f425142e58d32))) (q (q (w 0xc4e4df845285e7 0x1621c1c5f3141d 0x1df44028f9f099e 0x10861dc8604871f) (w 0x110662583d91281 0x10aa239c749183d 0x12e61d483ab0fde 0x15dc63b44e79196)) (q (w 0x23b4276c34f0b9a 0x1a4c36a88e50e2a 0x4bc2158d571266 0x139c14288d71a56) (w 0x15a437a83a90756 0x139e278856d02c6 0x143e1a785cd1719 0x19d449a88d311a2)))) (q (q (q (w 0xeac21590691266 0x1acc38a85f30752 0x230228ac6f509e2 0x145433a89350972) (w 0x1c541d483ab0856 0x145637a84f10d66 0x145404184b910c9 0x15b40b1856909ce)) (q (w 0x7c432408389e2 0x72a273c2850973 0x122c36a8ed9042a 0x19b443383ab1aae) (w 0x4cc098842b0cee 0xea41d580ff025e 0x15b40b1808309ce 0x1c5438c81e90ad2))) (q (q (w 0x219a28ac6f509e2 0x20c27385151a56 0x4bc24688668a2b 0x145434986990982) (w 0x15b437a808309ce 0x34041c4408389e2 0x139e35d861e825f 0x1456457801f1161)) (q (w 0x21922cfc4b910cd 0x167e041859f092a 0x1c6a2d9c0490515 0x2e32176c61305da) (w 0xb4c0bc45ff869e 0x3fec35584888c3f 0x37da327c6bb0b3a 0xfa41d6466d8da2))))) (q (q (q (q (w 0x1a8e34989288cef 0xb92041c52d0105 0x18b439842e58d26 0x13dc1bd46db8a42) (w 0x1bc62e88eb086f7 0x1c8e323837f1af5 0x1e462fe85f5120d 0x1e964a68fcf08e9)) (q (w 0x1eb636885351ea9 0x1c6c38e86f30ee5 0x3e3c0248ea28f73 0x1a9c3728b348093) (w 0x30e403d47db8d3a 0x1fbe26383a480f7 0x1f6636280cb0fb1 0x2272400cb770675))) (q (q (w 0x22c2407c89f050a 0x145628a8815800e 0x18222cfc5310b3d 0x2a8a304c3e5107a) (w 0x17842ce481d8a3e 0x20be76e86628bc3 0x5bc34483830b35 0xe0e165826904ca)) (q (w 0x33e2418c68b1939 0x182c11c48438eca 0x10d425384748473 0x22061db8c589093) (w 0x223e2fa866106b5 0x149a449c3bb1cf1 0x23de77e88e1925e 0x38fa336c5350cd9)))) (q (q (q (w 0x30f42954915860a 0x1184261870e9253 0x24be0a58226925b 0x24b61a385891259) (w 0x33aa4a0cc4b1881 0x1d1c569494f829e 0x18c447049518de6 0x2cc05d8f4492a7)) (q (w 0xf744b74959848e 0x26fe3ef82269353 0x1b441fa83f91b75 0x2cc7a543f9828a) (w 0x28161b9877c93b3 0x28de0c783730b61 0x2cc526c43308a5 0x29de1f48388949f))) (q (q (w 0x892549c3090f01 0x89255bc7cf0fba 0x240a569c39b0102 0x2a5a57bc3490bf6) (w 0xf0c2b64a978a6a 0x13be277856c9603 0x2a962708a471549 0x1c3a585c0e51ad9)) (q (w 0x13fc3ec4b0d889e 0xc1450b8d2c8fb3 0x265c2c54a178dce 0xae422b868b0986) (w 0x39456f4997993a 0x2c563a2820a95bf 0x238257bc4dd15ed 0x194258bc4070802)))))))) (q (q (q (q (q (q (w 0x8362e085bb041a 0x48a596c49508bd 0x13fc22f4b3380c2 0x5cc7f44b358d6e) (w 0x2eb259bca9905aa 0xd3c64e859104c2 0xb646e3896e967f 0xb1627184cf058a)) (q (w 0x2dae20785190ab1 0x35ea5bac52d1a01 0x1a9437c86fb1402 0x1d4c65f863b0bce) (w 0x11e634384789403 0xf946fd82d90e15 0x2ea634389d6972b 0x246473f82c51589))) (q (q (w 0x1c22162c5f50dce 0x2ec0bc4ba99752 0xaec124826304ca 0x332405c899e9773) (w 0x15dc7a18c32977f 0x186e3a7861a978f 0x212e24d891b1095 0x157a48dc94308a1)) (q (w 0xb324a1c40509ae 0xfbc04242cd86fe 0x18342cb43ef811e 0xb2c4e84be78bd6) (w 0x2fc63448ac497db 0x24ca60bcde91bf5 0xfc4573493389fa 0x10f4611848f096a)))) (q (q (q (w 0xfdc244448f8daa 0x122a60fc6d50b76 0x2aaa1fbc3f307ee 0x4042555c6d506fe) (w 0x74c19e4c3389f6 0xbf448e4c3983b6 0x20b62bd882c9883 0x1c3a625cd7d0d01)) (q (w 0x4b216cc2d90bfa 0x349217dc12505f6 0x1d8c3924c5985a2 0x8e47b88fb68e4b) (w 0x10045f54c638d76 0x114c1a38a7097d7 0x14b46ab4a7188aa 0x10643b2856898cb))) (q (q (w 0x1ad42bd85e098d3 0x31b62a08ae68bc3 0x9a2646c4f708c5 0x33aa65ec1d1039e) (w 0x1d4c5c54ced85a2 0x134c5e5855e99fb 0x18342f686829a1b 0x346e3128cd49a2f)) (q (w 0x406268ec41d0759 0x3ee41414d258846 0x357606e800e9aaf 0x33a611cb651845) (w 0x29dc2b84d658012 0x35ee29b856c9acf 0x33e667c86971b99 0x32826becda70add))))) (q (q (q (q (w 0x32862fc8ae5039e 0xa0a6c2c5c91719 0xd1256dc6c715b6 0x15245e64d9385be) (w 0x369e29c83ac979b 0x1bfa6dbc1ad0b79 0x12fe15a86b1097e 0x8be1178af317dd)) (q (w 0x29424684bb0d61 0x29c35840a58146 0x118c23284b7091e 0x1b54360843d014a) (w 0x1b5416640a58af6 0x2b9c3068fb6814f 0x29600580a4859b 0x119662b8d430711))) (q (q (w 0x123e07286d90925 0xe1a25bc60b18c5 0x32fa024cf8f0092 0x243438f44bb8eaa) (w 0x1c7e69883ac8dff 0x1bfe1f683e90dfd 0x3cb2486d0630abd 0x315e1828bef8c4e)) (q (w 0x1c3c2af86610679 0x318e0a784db05a2 0x1c625c1cb831891 0x8ba624c71d0cd6) (w 0x336c671422f8ec2 0xe47304cdb8da2 0x11ce29a84728073 0x1cba5b9c6d116e5)))) (q (q (q (w 0x90c0b34a439486 0x19042a28b7282cf 0x296e1a48a5a8487 0x1cba053c5df014d) (w 0xf7c1ca4b739a66 0x338e29083ff0e56 0xe541ce803306f9 0x2b7e0ad8ade9a63)) (q (w 0x34ce29083ff0ab1 0x350e2bd85e31d19 0x33325f2c6d117c9 0x28c0074ccd870a) (w 0x3332051cd0319ce 0x7542c84ccd81c6 0x35960068d6499cf 0xcea65cc4f71971))) (q (q (w 0xcea5b4cf2b16d2 0x1cc0454dbb83a2 0x371637c8c1c8117 0x371e18e8dc90e85) (w 0x372636083611735 0x309a6e6cc3912dd 0x8444e24c278e8e 0x3656379873d1b2a)) (q (w 0x125c65780a31805 0x1d1c6ca40a3887a 0x25cc74b4de38d7a 0x34660718d1892e7) (w 0xeca6f4c5d71a7d 0xd8a703c57b0bc6 0x272a011c023079a 0x11024e5c34f0bea)))))) (q (q (q (q (q (w 0x7fc516444187ae 0x38f447f8b731f16 0x3022516c6e70a46 0xf4a1c3c38707e2) (w 0x320a02fc35f00be 0x28240074c098d86 0x3df20c4c00f0312 0x27ca504c6d7070a)) (q (w 0x1b5c25449f38886 0x304063800e8953 0x382e14288669907 0x1cdc1454e0f90ca) (w 0x2b9c2cb4e1d8d62 0x5f403281ca9c7f 0x1b5c2f18d291572 0x1d0c2b1873a80cb))) (q (q (w 0x34a63608e3e8ac7 0x38fe465828511ad 0x39263608ae700c9 0x9542cc817d1fb5) (w 0x1b5c0328e1d0796 0x19674d85e30af6 0x111c032869b1ad9 0x69c1c280471c92)) (q (w 0x27aa032c00f075a 0x129c4d841a7869e 0x1cb40fa865907c6 0x283c1dd83370e5e) (w 0x111e16589b50dce 0x1c3c0f983b512dd 0x32945be833d0672 0x3edc6fe82388cb3)))) (q (q (q (w 0xeec4b84dfd8c16 0x1b9c4da870b1d26 0xf8c373870d094e 0xc6270ec95711fe) (w 0x32ea6b1cae91ac6 0x1b046554e4982d2 0x2a5e3688a969957 0x156c2ae84c71c9d)) (q (w 0x2b4413f4e4b9c9a 0x1d246ca4ad184fa 0x1d0a726c5050d76 0x33d6372868519ea) (w 0x1e0c48c834d1245 0x18cc55a87d71102 0xcdc0e9870a869b 0x169413d4923859e))) (q (q (w 0xd34237824d16ba 0x23fc58e88410a46 0xd32420cacd06de 0x1ca407888fd086a) (w 0xdbc56688410612 0x18141a98394869b 0x210640183e707b6 0x220448c83b51b69)) (q (w 0xf6c772877c96bb 0x10d421b896f1082 0x20f44a6847b08ea 0x1f5c1f287d31c82) (w 0x36d60ff894c9083 0x41a207bc0f70285 0x178c83d4e4f8d66 0x33e63a68cf89cab))))) (q (q (q (q (w 0x41f272fc5371e51 0x1d6c2c94e698d2e 0x2dd62218b748b27 0x2f9a59ac49b1669) (w 0x1d6c4254be78d6a 0x1bfe2a286fe9097 0x411a5dac6d91769 0x1d843d8450d8a1a)) (q (w 0xd5e3b083568f63 0xfe263ac5d918e9 0xdfc60f43f98a96 0x2f5e34e8bd6983f) (w 0x399a48dc34f1235 0xc0c4004e678d7e 0xb162ea82c49003 0x23ba32fc65f111d))) (q (q (w 0x3f7c7f1488f8ba6 0x39de1658347089e 0x39d66938e7505f5 0xbf406889210d21) (w 0x10bc37389571af2 0x24847988f949243 0x11d42928e3d0dce 0x1be43bb4921885e)) (q (w 0x13cc17047778ea6 0x1b4c4c98afa9d0b 0x3a3629e8a009d13 0x1a9450882030b79) (w 0x3e4c50142038d9e 0x1d4c2e3863b0eee 0x249c144873c9d27 0x1be429781bb0352)))) (q (q (q (w 0xd8c00483ad0042 0x5f43418419083e 0x28ec11b860f1fae 0x1d4c2e381c51d26) (w 0x1d4c29e8e888513 0x249e22480070512 0x14f43a9893b0e7d 0x3a4e00384490512)) (q (w 0x24ea74bc5d31105 0x3a6600384490512 0x13cc4b280b91d2d 0x60418f80ff1a5e) (w 0x249c44c8a3b02de 0x19041d686430396 0x2bec3508a011d26 0x14f422482891d32))) (q (q (w 0x311207fc753000e 0xd8c010866f0012 0x1a7c07f8ffb0b32 0x171c74c8afb0d26) (w 0x280451d89270ea6 0x1c22482890a7a 0x15a207fce930c86 0x107c23586dd093e)) (w 0x112429e80ff0ea6 0x93f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(15,139102516093015),(17,14228693133),(19,73753035317191154599231637),(20,4685936917166730780727),(24,391843405627465735),(27,139103724535895),(28,2619698896935045136423),(30,14315051718961883398148),(31,8560081975006121304199),(33,113260906021007),(36,9408924972111030304974),(37,574473998380395573308752715798),(44,3099179116718851145732),(47,71334740884036637108084869),(50,5172586446448372684998147017162884),(54,436900846606229533),(55,8117526762517664342163),(56,633901773675301922483341852832),(61,28412966872730374338822148),(62,68010157747887788702957702),(63,2854839792045954074922703708873050319756689558),(65,9445872500154771898583),(67,7674566190327542120583),(69,7674638256168252833927),(75,628947897750361596845895303334),(80,222852783929026279072388710420),(81,1121518367771648213),(82,69823915677937673894011027),(83,1085494519158989007),(84,100067639189659),(85,118209647976595),(107,25389656068923176257732614),(115,118209782145156),(116,33854018585804027250196524),(119,1769964133459124242),(120,51682885427219),(121,5132011720999380514724550693535892),(123,8191210155471317213326),(127,77077913344498212356677717),(128,981889732597473426),(131,4132331908230449299472),(133,57180443811905),(135,12819292332),(136,508963937195270151),(142,572024227247915055),(151,609136020754362200886062203079),(155,68007870329103000978653317),(158,1842034374364053553),(160,8191340761509778399382),(166,1148557008704381118),(171,56825896815999337094086789),(172,9335043388883103547537),(179,77380144655278989489971345),(196,70126147164364877029589126),(200,3689641581156839342086),(202,74357719601440902302318798),(209,959353042293112966),(211,486445941139406933),(216,9371648620262064889941),(217,3099179117818564100100),(219,5192923331459341358028704313966805),(220,122105234316143551899140102),(222,14905541230836763238432),(223,314463973687462303789534789676),(225,220455974060076),(235,9408979025203170083004),(238,139100301344855),(241,6383316631413488566420),(242,69825297080375),(252,30239925592079),(254,563000536124137532),(257,77078282337941882249027756),(258,77380144857966262831538351),(259,8818588598565124472968),(260,1148554809681158351),(261,1153058409375523029),(262,628947897750361596845895565510),(263,9187451443338951557268),(270,980482665629869768148489871388),(271,76472970819351584565772492),(276,702614872546328636),(279,1139543212245393585),(280,9408924944619749482641),(281,9003096603039176081581),(284,1139543212379906212),(285,77380587593332631719485585),(289,1148557009375387855),(300,4169419075903608242180),(302,32989308690452),(309,252570296601189082355875618862),(310,633902377990552206066352316566),(314,4686035998007800537143),(315,33249297426088228964261943),(321,9187550532977523703905),(322,16979255381),(324,77077913344502613893128297),(326,563012082607071317),(332,292763115857379348),(336,77078356138427317708398624),(337,9298167940976408625307),(338,563000534983155748),(341,1139543212245655765),(345,563017030140862524),(346,9076897086833086128283),(347,77380661420849020725223623),(350,9076811516241478590662),(354,4686036011203685031965),(358,604187585475324561788092661965),(364,563012082002665501),(366,37478951172067865758367772),(367,106115557081245),(368,72846082666534654589804701),(370,1103503968993730758),(371,9445872508951535935645),(372,524340),(374,9445872508950931841197),(377,1117015867454578899),(381,5111711971772587458231506138464396),(390,4648867771589467684908),(391,4648863265240792809516),(392,12953575596),(393,414377898989232148),(395,4538191810746502094868),(396,495453140528439366),(397,103914653884478),(399,1035926878462746676),(402,1144046255204147305),(403,1499188),(406,72241841050086835198623894),(416,1026926276277772352),(422,314474553005995162341541863468),(427,1139543211171651741),(429,97926828761958442332684358),(443,1080949680596918300),(445,140202431127709),(449,70126147029208501911461908),(451,77078245480472634096861318),(453,508942495712141344),(455,309513120224685469469543284740),(456,9261310487120478986302),(463,127008962543797),(466,224306412503116),(473,1139538264443338925),(478,74357830281905344559308966),(479,713087618620138302997017100295),(496,38387453479846891496267846),(498,224854020571180),(499,69826572378191),(501,1148557009912471759),(503,7637744768020833730696),(507,1076479072627450006),(508,9408807865323961450646),(513,1837530776884428881),(516,1026906485068472348),(517,9003056068993060839629),(518,563003284902903825),(523,1139532216055480524),(528,13429734148748914237484),(541,1751951388109856789),(544,468430991934496847),(547,4686036000755103023157),(557,1144040757646008425),(560,990910679573102740),(562,631423777459952433327488295118),(564,9261364524272049627284),(569,77078356133924276428005582),(571,9408979023553701093565),(572,67625804152854),(581,999917878962077846),(583,999917328870719671),(584,981885336094474395),(590,56631157776435),(591,77077913344507008449699925),(596,1040435979809603719),(598,14757823148216879308818),(599,139103322218702),(601,4685896383670841393178),(603,9335137995816192082124),(604,139096341798996),(605,9408965510005369061569),(606,74357940935341591244529842),(607,628949711360505988119847649435),(627,9335156015163040694444),(628,53332488495121),(629,37480131907821365579317276),(630,130299040931925),(631,77379554490088964776173728),(636,139103053660317),(646,9445872489157440684189),(647,59380540940373),(648,1135030266232471708),(649,9335137992517053178016),(650,9335016377178527694912),(660,442420),(661,4649007398023202455628),(678,62128917299232),(688,9445872508951536099516),(689,77078245480485829981446334),(690,1130507972356915350),(700,222108194734179),(705,76472675441738631404036244),(711,3099219652963989602310),(713,9335174023513430991036),(717,1062977070777794724),(719,9445872500154771120212),(720,1747451633954234372),(729,74356280566225577106915463),(731,9002984003701568995476),(735,1071984270166769830),(737,1026939476591943827),(752,1121523316177797284),(754,9445872513898264404125),(767,486445941273698389),(771,901257829432703996034072281156),(772,37480722248663321169739820),(781,9408960997608910422173),(783,88255274455431388474875908),(795,633902378470275654319527960798),(807,5132024103121295533908185363021988),(812,309512818435974972918651650080),(813,279808000407376934012453265424),(815,802222928558244474498673328177),(822,1148557009174143191),(827,119860794851527),(849,1153060609405583580),(877,572019281593229374),(879,77380587593330983257678030),(888,508963388580823108),(891,77380587638373577205186773),(895,9445881502405955821775),(898,1153058409308528856),(909,1153060608667254972),(911,9445881503505064755390),(913,9408884439714182652111),(914,9335079445721628975297),(915,30829859164184106292781062),(921,77682892848727232232439986),(922,563012082741321764),(927,1153061708313116862),(928,47834259185671),(936,1148555360644636767),(942,9445854497302007029976),(947,77380587498748243787415740),(955,1148550411634614491),(956,436900846605959197),(957,216055242866692),(958,218254266122244),(959,9335174030110769184956),(960,213858904293420),(961,222652312633348),(962,3318039),(963,224851335888900),(964,130300517498972),(965,1153060608063275196),(967,3350793),(968,309519165997409635185704714246),(969,1819489987679600669),(971,3252501),(973,3318037),(974,3350805),(975,3186967),(977,3252503),(978,574473999819390250738065793106),(979,139104663568468),(980,3350807),(981,3219739),(982,1148557008301646014),(983,3318043),(984,9335151512112028197038),(985,56631157809239),(988,5132063721736688662495436910100668),(989,3318049),(991,3219749),(992,3252517),(994,3350821),(996,3252519),(998,3350823),(999,216057927548972),(1000,213861052039244),(1001,217707194990636),(1002,216060075294796),(1003,222105241501740),(1004,1013428127954018461),(1005,9261238420729274294334),(1009,3350833),(1010,423386197420032007),(1011,37479061866046405432672284),(1013,3350845),(1014,562985691509088288),(1015,15053106167432971141196),(1017,3252549),(1018,1463705617251622956),(1019,3187015),(1021,3252551),(1022,3285319),(1023,3318087),(1024,292764215503224854),(1025,222657145061452),(1026,217709342736460),(1027,14647120165776485146642),(1028,563017029805154349),(1029,218259904036963),(1030,33853465129440271045066768),(1031,1139528367697477686),(1032,224307217989731),(1033,216060880781411),(1034,7896071221203576725568),(1036,279805883901555219397194653716),(1037,37480242601799905253621788),(1038,572019281996030039),(1039,81920394960978),(1040,4649011904371877331020),(1041,468430992873914404),(1043,3318111),(1044,9445872513898264248477),(1046,8560329707622524969126),(1047,2292179711696996144672912345350188),(1048,55531981676564),(1049,77380144857964065217847501),(1056,21104030004188359786749591658854465580),(1057,9187577559523090243800),(1060,51133398310982),(1061,9335174029560744943764),(1062,32989040254996),(1063,292763116058705949),(1064,563012082606809105),(1088,57180846399558),(1094,15436030057),(1095,1135033558257049705),(1096,15301812329),(1097,32946770778245046251143196),(1098,1080962874736451636),(1099,125352446451797),(1100,1035927977974374454),(1134,1319623416538112078),(1135,9408947481861890392214),(1136,3542202753600629358668),(1140,1144039658134380649),(1141,131956831363177),(1144,17115575176317557277088818839498670084),(1147,309515538740493089512981381196),(1150,56631157776466),(1151,69827377741886),(1152,5192928265382676990855906528378902),(1153,563009333223923780),(1154,69825297276990),(1155,30225359338372845508116486),(1156,1071984270166614182),(1157,572024230469492798),(1158,702614874358415425),(1159,1080963974248079414),(1160,247607655189311302961954177030),(1161,88515048620092),(1162,572017630178107414),(1163,959353042293014660),(1164,69827377856604),(1165,468429892758446116),(1166,34088551882774),(1167,1148557009912430812),(1168,334868258507801496757699671339953147256902),(1169,563017027993190445),(1170,9408839395470833500310),(1171,77077913344486667484586069),(1172,38085000668519598985412676),(1173,9076838540037728886919),(1174,534854477731978009061391564837),(1175,752701396206757848011262664733),(1176,6494033124652764766343),(1177,9335178533710396661973),(1178,9335174030110970544343),(1179,9445854497302006997205),(1180,9335097462319832735908),(1181,17114325164),(1182,1148557009912398040),(1183,4464621033075656753200),(1184,468430992672677956),(1185,68725986926624),(1186,1499200),(1187,524342),(1188,1581176),(1189,983104),(1190,69827377872990),(1191,4685909879624235933725),(1192,1148557009375502524),(1193,314470321470442572765213671500),(1194,47834460618772),(1195,69827377872958),(1196,25995041347460474903633926),(1197,572024229194113079),(1198,572025878461554743),(1199,9408979022453115945148),(1200,387322213545590788),(1201,106115355779246),(1202,30240126828564),(1203,105015239254048),(1204,1013408883010084885),(1205,1148536666665304214),(1206,9445872508951536042172),(1207,3320765255823988736044),(1208,201766424133708),(1209,77078245457959033134047404),(1210,1148541612990840974),(1211,7305734894393693896839),(1212,468429890140667909),(1213,9445872513898734067869),(1214,77380587606836832189685934),(1215,572019281996005438),(1216,5192928275054083547768540738609174),(1217,995415378712182941),(1218,121510330744989),(1219,9445872508950931939516),(1220,9445872508949925167261),(1221,131956697145449),(1222,117110270566547),(1223,1581110),(1224,1071984270166769847),(1225,140200551833772),(1226,138544975421525),(1227,633901768509583003671411007508),(1228,69825498669118),(1229,9335052421375286984858),(1230,77380587521269540660576461),(1231,46733808001044),(1232,567521729212481564),(1233,77379554463061318557016224),(1234,544997684701659216),(1235,9445818463007429755053),(1236,28715308972093318854197292),(1237,563017030140600349),(1238,572010484829143110),(1239,563012082607030332),(1240,33854018585810625662386222),(1241,53198639728292136364343429),(1242,69827377725500),(1243,571992890495352870),(1244,108308875313222),(1245,572025878327337013),(1246,2039862),(1247,14610325736477352624144),(1248,34088551882790),(1249,563017029335392285),(1250,9445881522749001547998),(1251,131949516218453),(1252,2140029502323630850052),(1253,4612194982366664106004),(1254,139100905971886),(1255,8855464076159572877366),(1256,32989040255012),(1257,178676679950412),(1258,37783101313563761207377956),(1259,55531511914578),(1260,1787975784867209222),(1261,139102919516317),(1262,108308070047826),(1263,9445872502353861918877),(1264,125350500278354),(1265,571992890495377446),(1266,139100905914525),(1267,468430989786751023),(1268,2039860),(1269,3984965149814021595204),(1270,75566866777478066511241399),(1271,62128917299292),(1272,752170961121763381),(1273,76473634987712128990503090),(1274,436895898602479645),(1275,2039872),(1276,12953329692),(1277,9445881521099734106327),(1278,562985691240636436),(1279,62128917282848),(1280,1148550411634614494),(1281,9445818464106941382829),(1282,1787985681679794180),(1283,562997787881807901),(1284,8560329705974398378119),(1285,562985691710398496),(1286,77078319244940828349309135),(1287,563017030878896181),(1288,140204578291884),(1289,562985691106377760),(1290,563017031214440493),(1291,4686036006802416959543),(1292,30240126844950),(1293,55531511914516),(1294,126451958079573),(1295,4686035998007666155573),(1296,414377898519330836),(1297,9445602263833211363488),(1298,5172638443557316751253578446143660),(1299,563017031214735452),(1300,604184865318429912086008791125),(1301,9408839379524223475862),(1302,2576175538527269983786079416197164),(1303,1026920776303419446),(1304,563017029805252677),(1305,81919790981188),(1306,127006076666023),(1307,495453140528062471),(1308,37783101313563761207640132),(1309,126459139006569),(1310,810733704968315012),(1311,508963939007643716),(1312,563009333223923732),(1313,38387379737914290452594750),(1314,103915996954781),(1315,68725651431484),(1316,563000536661000252),(1317,508962288934977606),(1318,50583239294995),(1319,50583239565331),(1320,508962289740324934),(1321,73753035317191154129543332),(1322,56631627538470),(1323,9335151509363719110844),(1324,69825297104947),(1325,53332018872397),(1326,70126220757660545743331415),(1327,572025879736918108),(1328,136903559659584),(1329,9445818464106941358256),(1330,633902378470275652120437309614),(1331,6715317457704702353462),(1332,76473819383094722090934476),(1333,314473646348514927369418973228),(1334,9002984002601855197205),(1335,3837386685927330865168),(1336,633901773564567340621071032340),(1337,47833453846550),(1338,1148555359906676919),(1339,126457864577158),(1340,633901773121827541580049457358),(1341,105007723020320),(1342,7674624745369370722440),(1343,62870636653085369849487502),(1344,563000534983155732),(1345,562980193548083220),(1346,72845455256526777146785932),(1347,75566940623001156706558099),(1348,1148553160883421371),(1349,1040437078246555702),(1350,633901773527669425848832401617),(1351,76473745654672370307825840),(1352,8117553784115428565140),(1353,14352138881137014849580),(1354,562996686222671901),(1355,1148541614467752086),(1356,563017031214342189),(1357,67626274054214),(1358,495453140528291910),(1359,4058752127208035762198),(1360,936844940499099784),(1361,572019281996005463),(1362,562996686692261908),(1363,1121523316177813670),(1364,66497856833787026402869393),(1365,8523409190731657134287),(1366,9076811514592278274246),(1367,972895730301067411),(1368,1148555360443572417),(1369,116561924366471),(1370,38387490413869084560539692),(1371,2361444477154332344336),(1372,9408884439714383716527),(1373,554003234286264390),(1374,77380144799411771631329440),(1375,9445746394417134698656),(1376,77380144799408473029337248),(1377,77379554463061318959366301),(1378,563017031214735420),(1379,9076838540034976899143),(1380,4612194982366663966756),(1381,8781505959783715618961),(1382,468430991934283783),(1383,56631157776406),(1384,10847144912743133528070),(1385,6166110035219378392697363514097697),(1386,8855473099851636269140),(1387,56630687973398),(1388,4612194980716792520757),(1389,633902378322665666335762530401),(1390,1148557008704381135),(1391,8191322743263783526545),(1392,563009332753956893),(1393,468430992873758767),(1394,4686017992406793510960),(1395,1031444175731146949),(1396,544992186539229222),(1397,9445872508950931742894),(1398,1148550411634352305),(1399,16107307089),(1400,1139534415213011092),(1401,139101174472878),(1402,562996688168853533),(1403,68727060734029),(1404,9297978754048064987190),(1405,77380661402831873436532908),(1406,1148554809681133743),(1407,9261364533069014925476),(1408,77379554490087315038904480),(1409,9445881518899099713708),(1410,8855464076159304409142),(1411,1026920778719633462),(1412,77380144799411771899838671),(1413,1148536114761842854),(1414,4612172453921019101205),(1415,3136320334185749331972),(1416,508963939007627272),(1417,382843355748802580),(1418,9408979025202364735701),(1419,4169396558455429054545),(1420,1148517422460141725),(1421,2515298598550983041090666382344268),(1422,47832917008403),(1423,53332421550148),(1424,572010485097168925),(1425,572010485097603104),(1426,1153061709319692351),(1427,9445881522747390746814),(1428,1080994217999442092),(1429,1148540514956067020),(1430,73752777022235678772707524),(1431,680113367083835445),(1432,140204712845505),(1433,56825896815999337094086801),(1434,9187491975735597891741),(1435,563012082606710829),(1436,77380661434362020106969276),(1437,8117540287063797440645),(1438,14967038156),(1439,37782916828106975261376565),(1440,69822679752751),(1441,1153061708514443439),(1442,6494042131851214160008),(1443,1324114371378864147),(1444,53199119357155448965939336),(1445,5111771407403501709985382514655396),(1446,508960089911697440),(1447,14905541203348301398060),(1448,4685981960860727042128),(1449,4612194982366664212548),(1450,572025879736918076),(1451,4648867771589669011500),(1452,544758907139085345617897300101),(1453,564567156693471044646867304605),(1454,572025879132741702),(1455,68725651243067),(1456,68725651234845),(1457,9408965508355497582782),(1458,14429642884),(1459,69827176046639),(1460,122106193677446371126640672),(1461,508960090381574231),(1462,9445881489759759892637),(1463,37480832969667857997201452),(1464,37480832969669508069965873),(1465,110621398517234025747955790),(1466,9076811514592278274183),(1467,30239858483222),(1468,68725651152941),(1469,563007134804648013),(1470,68725651284027),(1471,563007134804615245),(1472,1004420927289540672),(1473,3837386691972967055367),(1474,544994935452770340),(1475,468430992672809039),(1476,1153061709319692471),(1477,77380661380308928101482672),(1478,486445941273698372),(1479,468429892825489444),(1480,69825297129531),(1481,1157494381789184064),(1482,8295815049779761416236850053759005),(1483,3837386693624248025165),(1484,544992186538844167),(1485,9003002018100078477460),(1486,103908211408928),(1487,314455812589494558115252715524),(1488,1153061708514320556),(1489,572024229395554336),(1490,563007134804353069),(1491,572025876515348512),(1492,563009333827960917),(1493,37782953708079925550268453),(1494,4612172464368527114300),(1495,37782769240639187515318308),(1496,5172638446277990141194655717916862),(1497,8117535783463230546077),(1498,968378385771675814),(1499,972895727079120967),(1500,88255274563524378078126124),(1501,468429892288651341),(1502,572024229395554366),(1503,382843356084346909),(1504,9408979023553701355727),(1505,1148557009375387829),(1506,8892262985418631422092),(1507,3837386693622905561120),(1508,16174760113),(1509,68725181653069),(1510,9408947495605785600157),(1511,33853944789827131569438764),(1512,33853944789827131569438781),(1513,508960089374457885),(1514,571992890025566240),(1515,76473819441645366543835308),(1516,869294794445946934),(1517,9408947493957323702462),(1518,9076798001594171441302),(1519,314465183056012789434441646124),(1520,52232909922372),(1521,76473561164703735578198173),(1522,9408924967162288283820),(1523,9187564042126802657476),(1524,9445818439365111021713),(1525,37480869804610860333277212),(1526,562985691240636452),(1527,4685981958661636407358),(1528,563012082606768179),(1529,53331481591837),(1530,604180029024783576819063898120),(1531,9408961006405741690977),(1532,633902378211985201893505482950),(1533,9445881518900375175340),(1534,563017030140698653),(1535,1824027674583752780),(1536,1783495277937418316),(1537,1121517267924459668),(1538,9408961006405808742613),(1539,4612194982366664065072),(1540,8892375604550803300525),(1541,1080987069898653895),(1542,563003286044024861),(1543,53332622442513),(1544,9076798001593969721415),(1545,70126220933327874010955926),(1546,9297978721614351212598),(1547,20771479616326887588873453073735303223),(1548,117110136283270),(1549,85771571437601),(1550,633902378359595187678180262094),(1551,70126220951342823417462991),(1552,572025879736934462),(1553,1040453574210543748),(1554,66498484090639526938181777),(1555,1148557009375371469),(1556,7674638264415596716172),(1557,495453140528185395),(1558,6493974569610130817159),(1559,9408961008055680303320),(1560,468427692862636064),(1561,77380144799408472895103136),(1562,563007134804754509),(1563,9408965512754617835710),(1564,59927746158624),(1565,468430992874135631),(1566,57180980633668),(1567,3837386691975785865248),(1568,105007051874326),(1569,68726255427661),(1571,463906499438460975),(1572,76473782561672966346342588),(1573,5192893617573409778599405383106694),(1574,109408386940996),(1575,311994743623349231121865490508),(1576,7674638256168252850309),(1577,292766964148076561),(1578,130300517253180),(1579,38387564205356125449101367),(1580,562985690770677777),(1581,131407076188294),(1582,1013431426489106636),(1583,123709890928846),(1584,73752777004220180550238404),(1585,563012082338373661),(1586,9076811514592278274198),(1587,572019281391902771),(1588,75264524615086170844102863),(1589,122601385640006),(1590,8449613206687674122437),(1591,9445872513900143747292),(1592,4612194982366663966780),(1593,67626878091351),(1594,544991085953859592),(1595,1067410293070250052),(1596,508960090515578909),(1597,4169450606599229415441),(1598,609136020532996765652402487430),(1599,74357424381469331744276614),(1600,62129319985231),(1601,99516339626118),(1602,9003074085041173471396),(1603,1121526065091354820),(1604,572025878327336989),(1605,9076770979996407218326),(1606,73752555643291296035217556),(1607,1121527164602982497),(1608,14905478154053365456928),(1609,37480832969667857997201445),(1610,27203708975706817056514052),(1611,1148557009912316094),(1612,468429893161099300),(1613,9445872506202488479932),(1614,55531042127892),(1615,604184865318429938479120285828),(1616,4686017992406457950253),(1617,563012082338471968),(1618,563000535318634528),(1619,52232909922324),(1620,131404458352765),(1621,75566940564456010818404530),(1622,9003002018649834406021),(1623,9187469459386929922181),(1624,549493036112338997),(1625,122106193763030708173357100),(1626,9445881516150320775343),(1627,77078356079871732097482909),(1628,8080633258976881049740),(1629,77077913344508114605703313),(1630,29140346839060),(1631,9445881521099398504670),(1632,38388006850642804872765493),(1633,9445881514501254799550),(1634,9445881516150522241214),(1635,292763116192899092),(1636,382841706011574301),(1637,382841706145816605),(1638,1040450275608510599),(1639,1139540463197888669),(1640,4169432591651232735311),(1641,1153060607123431581),(1642,1153061708313141438),(1643,1153061708514320574),(1644,9335178530960543547549),(1645,77380661434350473288736961),(1646,3689610048812018343940),(1647,9335065929974743187604),(1648,123158255108150),(1649,4686022491057880162372),(1650,9076770979996205965462),(1651,3984965149812410785837),(1652,9445854496202495418584),(1653,571992890830938144),(1654,4686035980413466574877),(1655,9002984002601856114836),(1656,562985691106394148),(1657,9408879927867479834831),(1658,631423777164660360175984369734),(1659,572025879736934494),(1660,1148554810352263384),(1661,62129185644621),(1662,77077913376038260135559344),(1663,9445881507353825247377),(1664,9076798002144061571207),(1665,1121518367436087431),(1666,4686036006804967137335),(1667,9076838537839242788999),(1668,9187577559523157352663),(1669,9335137996365948010660),(1670,563003285440143392),(1671,9408970018003512787175),(1672,1139543212782297220),(1673,633902378359608698477062373582),(1674,4686035998007800373303),(1675,9445818459157528420528),(1676,9076798001593970188423),(1677,1153061707440439407),(1678,1085487370991141009),(1679,1130525566757953671),(1680,292764215905853460),(1681,9003002018649833898131),(1682,77380587593332631518183569),(1683,138554573168781),(1684,71335183677961896652873934),(1685,1139534415481462938),(1686,571992890830938160),(1688,98531291680774055686422596),(1689,69825498677327),(1690,110621398472192531379150926),(1691,562996686356914205),(1692,571992890495352854),(1693,571992890495377430),(1694,508967238012108817),(1695,508967238012248081),(1696,1135039063399170237),(1697,127008962699399),(1698,122604070223934),(1699,72845344589573134576918664),(1700,72846340961463739788607638),(1701,1062977070777794597),(1702,279801652587471656091822325789),(1703,436884902144081949),(1704,77380661380308926557970608),(1705,609136020754362200886062203014),(1706,563003285440184388),(1707,5050909320894186196430204638601284),(1708,1067415241073754160),(1709,14315123807345938309124),(1710,118207634522244),(1711,7932955736241568268438),(1712,1148557009375502556),(1713,7423673912400549873440004898406470),(1714,98966516703367),(1715,633894821650777292973083459718),(1716,418865005472260125),(1717,9335178535360133562461),(1718,1148518522240155798),(1719,423386197419933718),(1720,2089249138005804045390101610545156),(1721,252559415088166880182555295750),(1722,12953534641),(1723,77380587593334832286630045),(1724,47834460635158),(1725,9445746396616225120416),(1726,633893310382759229058416877628),(1727,1837528577726980174),(1728,9408924972660920205478),(1729,38386715538020300621275180),(1730,508966138433806404),(1731,127008962560183),(1732,4612235519711314026566),(1733,9335137998564367016093),(1734,1842018980395655174),(1735,563003285440069692),(1736,71636529450430094686429326),(1737,77378373754329416970010781),(1738,77380661434359821083853020),(1739,572025878662783005),(1740,563017029805056045),(1741,572024230469156911),(1742,1099010815599329453),(1743,563000534513369133),(1744,131957436235919),(1745,391858251249369095),(1746,56630687997974),(1747,1148541615004664012),(1748,562985691710226461),(1749,77380661434357069687218333),(1750,14905541204448148553760),(1751,1148557009375518910),(1752,626473226744648405331644784657),(1753,5071206587893929989214439466221718),(1754,572025878461538351),(1755,9076870068535266394289),(1756,12483657775),(1757,292768064733552672),(1758,9261373532570816012438),(1759,572025879535558743),(1760,563003285574426644),(1761,572024230267854903),(1762,633902378211994207992644591822),(1763,5172633493307947778169277663477840),(1764,8449599695888791535749),(1765,8560329705974331269254),(1766,269898132273188613892830773280),(1767,1153060607592603709),(1768,594282856124500891624589729940),(1769,9335178533710127866013),(1770,9261364524271848161428),(1771,140203236122769),(1772,1787976884513071108),(1773,9445746396616225054880),(1774,779210707002597511),(1775,76473782494107423305220253),(1776,116561924366501),(1777,77078356160951921304895701),(1778,9335137996365679403184),(1779,1139543210634780829),(1780,508967237810921489),(1781,9002984002601855524957),(1782,4612231016111619743829),(1783,1837521980522930254),(1784,60480052568151),(1785,2109618216107587199033608698953798),(1786,454892702778163205),(1787,9408979023553500029150),(1788,1153060606586691772),(1789,37783101318059662709833774),(1790,76473561187227784720392404),(1791,123709890871453),(1792,33539064520742),(1793,495453140528414807),(1794,95118293082247),(1795,139103724937389),(1796,4949452701289053749914950640992326),(1797,16980295765),(1798,54432000286740),(1799,16980295892),(1800,9445872513899338244253),(1801,1148538315932745878),(1802,47832447107091),(1803,563017029335531597),(1804,9261373541367915528358),(1805,1918587496001439842308),(1806,38388006963242141405921340),(1807,436899746758762513),(1808,9408884439712303276198),(1809,1148555359436914863),(1810,1148557009912447198),(1811,563003286044188752),(1812,26296165952668867930267652),(1813,309519165997522238921022537734),(1814,2292135137996567806704209902288928),(1815,9408852905719624155286),(1816,77380144799411770892746909),(1817,508963937866604583),(1818,572019281391935567),(1819,1139534415213011140),(1820,10256777048639016419346),(1821,3320796782121629925382),(1822,69826371084375),(1823,1139547059529613432),(1824,38386900045993434027507756),(1825,279803768650386846661162041373),(1826,123709689569425),(1827,140204712927415),(1828,77077913344508114605678737),(1829,37782510954677715259981856),(1830,77078356160945324436471965),(1831,1139547611097522392),(1832,119311306784854),(1833,3763342978061292322820),(1834,127008962683013),(1835,136903760986196),(1836,1108016365720871095),(1837,1819489987679658030),(1838,5152328797761643523430703074508974),(1839,123709488275639),(1840,2140065532221906542598),(1841,508967238012510256),(1842,468430992874053668),(1843,77380661434359820077244597),(1844,9445872501254350430382),(1845,468427693399597124),(1846,1581108),(1847,572013781216305199),(1848,999917878961954963),(1849,7231929911395786563693),(1850,5111761502976050173715964948095124),(1851,574473393843658247406673633301),(1852,29017651170518961356374044),(1853,77077839485464328715501702),(1854,9445800424966601416864),(1855,4686022496006420889679),(1856,279805884713302022934367354884),(1857,69824827506767),(1858,72846082666534104833990813),(1859,864795044384989340),(1860,9445881516150320717996),(1861,9076843046387410722951),(1862,140203907670241),(1863,1918587497101152796676),(1864,1783478785128718412),(1866,68725181423645),(1867,1035913684323213340),(1869,130857387729079),(1870,117661570228361),(1871,178674532204588),(1872,81917307691044),(1873,1148550411634647206),(1874,1148555360443424943),(1875,98966516178965),(1876,9408961008055076266200),(1877,495453140528324659),(1878,14905532195049400811564),(1879,28715419661567709145317420),(1881,9445881521099398504638),(1883,9408979022453518598337),(1884,121502545084448),(1886,1139534415213011077),(1887,9445872510600199495868),(1888,454899300049502253),(1892,454910295165779973),(1893,79172421034033),(1894,1315079681447600149),(1895,468429893160902701),(1896,562985691710398512),(1897,1842007985816510510),(1899,68726725238869),(1901,90713736257586),(1902,34156250045217882449068076),(1903,69827377856572),(1904,4169459613796068098093),(1905,572017632124346423),(1906,468418346409451527),(1907,495453140528382039),(1909,34156176249234388490338350),(1910,126457663250575),(1912,563003286044237904),(1913,88255422209552704338296836),(1914,68723436593188),(1915,572024229798355023),(1916,122408203811973330150506500),(1917,68725584339012),(1918,68726255476821),(1919,69825901322327),(1920,33853944789819433645621292),(1922,69826370871355),(1923,1842033274382549031),(1924,68726725271643),(1925,68726724976693),(1926,4021845109568224796722),(1927,27203708975711765798461486),(1928,1787940598146211846),(1930,508942496182009901),(1931,563012080190865453),(1932,4169459613797343174701),(1933,508967238012370989),(1936,436895898468458528),(1937,3763397025106856566790),(1939,4612235519711716900941),(1941,1819524072808636460),(1944,563017029469773901),(1945,1139542110183596189),(1946,554003234286264358),(1947,240189082819664412155060797484),(1948,222852783929048802568687697964),(1949,292764215503224849),(1950,4169432579004298559535),(1952,14610114074992051601452),(1953,468430992672546863),(1954,25994192765705135744663556),(1955,4169432579004164341805),(1956,436895897461628957),(1958,508963938873499696),(1963,572025878461669447),(1964,572025877991931983),(1965,73751153519583464705466516),(1967,68725651497020),(1968,68725584339004),(1969,563017030409134125),(1970,50583374045252),(1971,626471413061253009550160543838),(1972,68726725025851),(1974,4169450606598088564753),(1977,454899300049461268),(1980,490925348289396781),(1981,9224371956933029675195),(1983,4169464120144743088188),(1984,77380144799411771899764896),(1985,508966138500735047),(1988,1139529467276009619),(1990,255033179546521786635035754500),(1991,1148550411634647238),(1992,1085491219885859022),(1993,132506252427473),(1994,3763586205431351590988),(1995,76473450434700800018735264),(1996,67102135280663800793243798),(1997,9408695262138332397718),(1998,13429788191944442880044),(1999,1783494178157273166),(2001,77380587377136757713928349),(2004,463918595878346759),(2009,9335097462319832662180),(2010,9408979015306290380975),(2013,418870503634346005),(2014,243207025671061508),(2016,12953329760),(2017,1819489987813892140),(2018,74357830281905344559399084),(2019,237713202851774116047855476780),(2022,192968183365676),(2024,391858251249393671),(2025,77380144830941916288123055),(2026,53332622712849),(2029,9408884439714182414508),(2032,4612194982366664106044),(2033,563009333223759925),(2034,37783101295547712356753461),(2035,563009331411722260),(2036,67623992074276),(2037,508960088569397265),(2039,139103053717710),(2040,9408915964910768808070),(2041,5172633493308612027649046307143830),(2043,136352328237109),(2044,3136216737647807332357),(2046,16107118697),(2047,4612140935321771057205),(2048,468427692258238472),(2049,88255274473445787856699396),(2050,941349636483694696),(2051,2400521),(2052,3837386691973973835783),(2053,37782363340203724858834988),(2054,5192923329041194570895914067009712),(2055,76775645023141753464963222),(2059,9335137994716412084388),(2063,37479061866046405432614940),(2066,9039904516195933970589),(2068,77380144848956864553672879),(2070,314473646016437503046470606892),(2071,8191178622027588354190),(2072,9003096605238333579428),(2073,71635791567149200395419796),(2074,626473226745166383067178696836),(2076,9445872502354197463197),(2077,38085258954455229361668140),(2078,140202699505868),(2081,7084410015749225414812),(2084,14905478154053499658272),(2085,69826370822199),(2086,436884902009765905),(2091,74357719601440902302277839),(2092,77380587606848379209236637),(2094,71335183677954199131553924),(2095,508962289069236289),(2096,76473561164703736450613405),(2097,85768417058849),(2098,77379554490089513927573649),(2101,1139534415614607388),(2102,66498779238544706290983045),(2107,508962289404715020),(2108,1044961022799683717),(2113,572007736318550042),(2114,1819487788119474205),(2117,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2717209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c337c0b912c9 0x3a5c2cd816f0302 0x183424f85030792 0x280451d889901fe) (w 0x1c2e389270a7a 0xc7e2ed88f481ff 0x1c2ed80ff10dd 0x22544ee839e81ff)) (q (w 0x1384475898b1d2a 0x6046418f5a893f 0x91412388950d86 0x3b484148999316) (w 0x202c3d788031f3e 0x9ec34883090af2 0x62c0cd8e151132 0x1b9c2d1857f085e))) (q (q (w 0x11ac6e5890f06ee 0x23ac4c5857b0b8e 0x1ebe0038285063e 0x2d2a47acf950d21) (w 0x714361839f0302 0x23d41238899112a 0x243c3d787a50a46 0x15fc2e3846b1b96)) (q (w 0x23ac2d1898b0af6 0x1b9c798849f06ee 0x1c142831f1eb2 0x60464f449f885e) (w 0xe7e2bd86c3073e 0x91c48780e1201d 0xe7c44a88f5048a 0x240d087a50a46)))) (q (q (q (w 0x1b9c7988f59093e 0xc7c192857f0b46 0xa14224898b11d6 0x127e00385c7085e) (w 0xe9471d8d8d12a9 0x1e947988f590a46 0x1a2400385c7085e 0xb414288730496)) (q (w 0x2484439424b8342 0x3a6c36b83670c4a 0x15fc2d182851b0e 0x1e9429188028daf) (w 0x3cc434885791d06 0x1b5c45585798dce 0x10bc14288750496 0x15fc2d180070b8e))) (q (q (w 0x10bc2bc424b8342 0x15e62d180070b8e 0x15e436bc28510e5 0x92c12381a10afe) (w 0x217c07f887501fe 0x1c2e38449073e 0x1812125c8970012 0xe3c41e89191b32)) (q (w 0x1b9c05d80b31b1a 0x23d404e8e3a8af3 0x114c1c684cb1af2 0x1764798842f12aa) (w 0x148c5b9409d800e 0x21823d2c847074a 0x171c23587af9b96 0x225c2bd824b000e))))) (q (q (q (q (w 0x27244ac42f0e82 0x2762178f590dce 0xe7a44cc0ff10e9 0x2c7442f87870022) (w 0x218c18287a5088e 0x195400385c70892 0x3cc42178f590b46 0x171c23587af0dce)) (q (w 0x217a1cfc0070af6 0x1954149809d0af2 0x10bc7ac857f0b46 0x22541cf86e71e62) (w 0x3fc24f824b112e 0x21b414288731132 0x274204ec0070ba6 0x3fe16a8edf03b2))) (q (q (w 0x37ec5ca84e51231 0x1f4440b83a50dce 0xe7e11f898a8497 0x127e37484a70e19) (w 0x2312272c4190759 0x10147904579850a 0x1a430a83d28f4b 0x4b40f0802a8f5f)) (q (w 0xae1e183c105f6 0x22c20f0c1cf0b19 0x163645d88af013a 0xa7e14f829d04f9) (w 0x205e27f849b0c35 0x340244ac2bf2015 0x326a44cc6d10a6a 0x30c69148c58ebe)))) (q (q (q (w 0x1b0c0c0903091eb 0x249e2f58d089243 0x255629b8b01157d 0x231e142801f118d) (w 0x35ea4eecca711c1 0x12643ad850502be 0xe9c68f8d52957f 0x3d5a580c6a70d3a)) (q (w 0x4544da4b4b87ba 0xf644a64b958226 0x279466c4c4587b6 0x7dc0ff85b09937) (w 0x13be29884ee8b63 0xb922b8c6ff0ae1 0x17c4684412f825e 0x3e427984c0993f))) (q (q (w 0x23c662388f09a47 0x2b6e3a6863b15b5 0x34be37c85430e79 0x1664011817d05f5) (w 0x15ec35a8e75190e 0x16fc02282149af7 0xc2022c5df034a 0x1d545c54031805e)) (q (w 0x10c42198e3a834b 0x12ca5c5c45708a6 0x142c5d944b38862 0x38ee2e58b8c9b97) (w 0x115c64e83bb161d 0x13744064e83869e 0x1ea471c480d8996 0x10c421983a51b06)))))) (q (q (q (q (q (w 0xf4431147a98d1e 0x3c1c42341eb83d6 0x31661118c589d27 0x2dfe1a58b7f0739) (w 0x1182539ca7304f9 0x57c5614e9986be 0x249e35a89269587 0x1c22097c699025d)) (q (w 0x183c33d4e9ba016 0x3ad61ff855c9d63 0x181476b4ebb8a3a 0x3b7a761c83d074a) (w 0x1845424ec59872 0x3b1e2b28742950b 0x1a9c2168c6b0e85 0x72c50889ec885b))) (q (q (w 0x124c2dc874298d7 0x3b5637987748b73 0x1c7276cc02303d9 0x19642af4ee98d36) (w 0x3b1a32cc4db05a2 0x16ac2d786250316 0xed43844ec78da6 0x25321dac4d70ab2)) (q (w 0x53c7144eef97fe 0xc0c3c04e299af2 0x381c8308fc49e07 0x19660a786589e0f) (w 0x371268bc41f1a2d 0x74c55b4dc58756 0x272255bc6630cce 0xfd477640b18162)))) (q (q (q (w 0xb4c1ed8d829393 0xec442689050e56 0x27d422b86870862 0xec626a85590172) (w 0x17921edc5391f01 0x28c22f2c6bd1baa 0x14bc6d34a31876e 0x15ec2ef8c089b4f)) (q (w 0x2b2e31f8aca9813 0x375636786f90e79 0x1bbc1268309054d 0x26763af899c9ddb) (w 0x2fc58e83031e81 0x5e43e187c10f36 0x1f9403d4f138032 0x15e600f85789e3b))) (q (q (w 0x360a27bc4f71521 0x2caa548c9051c6a 0x2b1c3334b2b8a8a 0x32448b4ac7872a) (w 0x3a860b78ea0922f 0x38ea298c5311a45 0x279c1004d239afe 0xc2c0fc8633031a)) (q (w 0x8065a082009c77 0xc2c0fc8633031a 0x2d7e1618b5e9e3f 0x15b60b584ff0ad9) (w 0x3e3270cce190e85 0x91c48e827f03ee 0x3c861ec855e83ef 0x188a792c5351d11))))) (q (q (q (q (w 0x2744664623879e 0xd1c6a548d991b2 0x21f404e887a9a97 0x3cb63608b9a9e53) (w 0xb5476f81d904d1 0x233c00388c29e5f 0x231e46388d29187 0x40ca2bcc57911a1)) (q (w 0x3cc60f1859903d2 0x109a79fc0470289 0x150c0a04f4187da 0x3d2e2978dd48283) (w 0x3a710c19b1c41 0x2ea27a7d06d00de 0x2ffc0de4f518bea 0xf1e1e38f409ea7))) (q (q (w 0x21f27a0c2cf07c9 0x300a7aac87b050a 0x151c2494f578a16 0x136c4fc4f5986fe) (w 0x27524fcc1490abe 0xa4445049d58bea 0x3d76522812c9eb7 0x3dae2df81ad14c5)) (q (w 0x29ae53583691081 0x16fa7b7c9851959 0x21ca31ec63d06fe 0x48a6e0c2851b82) (w 0x1d6c67442a38546 0x3141374ce98d66 0x17d451c4f7184a6 0x10f424b845e9473)))) (q (q (q (w 0x343c3a14f758d6e 0xeb44c28e989a1f 0x191c2a58d0e9d33 0x4cc0954d0f8d92) (w 0x4ae2848069025a 0x298a7bbc0791691 0x152c19183ad1792 0x18ec5fb8adb0a86)) (q (w 0x150e2f4886f0e9a 0x3c4a7bec2232099 0x884199821b04d6 0x3541b8847a9f03) (w 0x1e745a380be9f0b 0x17ec3874f878f9a 0x3e1a7c5c2cb09ae 0x200c1d28c91029e))) (q (q (w 0x6428e85191f16 0xb2c123826504c6 0x154015805e9923 0x49470280f5001e) (w 0x14240318e7505f6 0xac68783ac8057 0x3e041bd8ed105fa 0x15340a4814f20c6)) (q (w 0x168c6488f7d10a6 0x219432a87010bd2 0x2b412d854304c6 0x218c165824704ca) (w 0x1c844de8875052e 0x3454431402b93d2 0xac43a89bd1923 0x343e0f8826a8057))))))) (q (q (q (q (q (q (w 0x26f42a18d1510e9 0x23d2702c6dd1296 0x308c00785411306 0x2174666863d1ede) (w 0x1b9c4f18bfd0316 0x395c21e8cf910ea 0x17a44de8e0510ce 0x1b744a588650d6e)) (q (w 0x23d632a829510be 0x21cc72780371ca1 0xa5443286dd11ea 0x3d5c7c481a291eb) (w 0x10f466682290347 0x260e4de830510ce 0xb2442e8ccd0345 0x10f458a88751306))) (q (q (w 0x219401b88671cae 0x152461141a390be 0x1adc42e8f6f1307 0x2c56432843d19e6) (w 0x260c72a8ad910d5 0x82c3b88b1509b6 0x153c43288671cae 0x21bc14b81a310e6)) (q (w 0xa5442f85e911ea 0x21cc01586dd1296 0x252c14b85e90346 0x98a015c2950dba) (w 0xce419b8fbb1f02 0x21342d189b5048e 0x68e42f82cb060a 0x300c105ccef18b9)))) (q (q (q (w 0x68c433843d1556 0x21d4165884d015a 0x1d6c3a7886f10e6 0x21a424d8843126e) (w 0x219442f86b70056 0x1b2436e894b052a 0x1e0a015c5e9137a 0x3b047e180d50032)) (q (w 0x9fc70a826304ca 0x32c20d1c2471382 0x27423b8c6e7085e 0x160616587710b02) (w 0x177441a88131961 0x3a3443a86e70b02 0x1b74431886f0216 0x26f414a885f0b46))) (q (q (w 0xa5c433802b085e 0x417c015458190d2 0x35ea2eec58110ce 0x26d4261877192d2) (w 0xa5c22485e910d6 0x2b443a82cb0e02 0xac42f80b910ba 0xb2c4de8655109a)) (q (w 0x5f4013481390be 0x57c29e8d7b1606 0x1c042248a810986 0x17a442f82cb0056) (w 0x15ec57e86c90d6a 0x37fc3b848358e9e 0x2a5442e8835015a 0x1774409886b0412))))) (q (q (q (q (w 0x17a44de885f048e 0x1c0414b802b0892 0xa542c088690caa 0x21ca2c0c6dd1296) (w 0x11242c085dd9c1e 0x3a442ac45818056 0x2ec15281790f82 0x197426982cb1502)) (q (w 0x42c2fe85f50bf6 0x150c16584d30e1e 0x134c16589b510ea 0xd44ac410b8056) (w 0x34ec4f182670a87 0x217a32ec247060a 0xa5c43182950216 0x1124707887310ce))) (q (q (w 0x1222085c5810056 0x16d437083051a8a 0x160635589bd0d92 0x17a42c08c4d0b7d) (w 0x21d41828f7f0336 0x1c743a282b913ca 0x130c4de86a50e2a 0x16062f9840f0d66)) (q (w 0x27940cd8c4d0b81 0x1c743728dc28b6b 0x103c1a784c30b6a 0x160414186250bae) (w 0x1b242f9891f10ea 0x175c35989bd0bd2 0x21cc26a885d069e 0x42c01584c309a6)))) (q (q (q (w 0x198c3128d568507 0x27922c0c5d7081e 0x365438c847d1c42 0x1b243a286f3127a) (w 0x16022dac6b30bd2 0xac2f4834f0506 0x16064ed83ac8507 0x4164308819b0c7a)) (q (w 0x1acc2f487591aee 0x3b6c49c45bf8216 0x279432589db075a 0x1c72370c57b0572) (w 0x160418286170722 0x91c37086510336 0xdfc4f88aa68b03 0xa0c4358c8f0b02))) (q (q (w 0x16d443a85bf10de 0x1354439885d0d66 0x42c01585e909a6 0x130c4de829510be) (w 0xcbc4898d7a8507 0x327c4de830519d2 0x21aa2c0c5e90932 0x21340568581158a)) (q (w 0xac2248c9f10de 0x217c165810b0986 0x370a2c0c9bd0dce 0x1a5c4f885bd0c4a) (w 0x217436486e70b02 0x12646748873152a 0xa0c43485e90216 0xa5442f82470056)))))) (q (q (q (q (q (w 0x186c43a4581937a 0x2a5442e85810c37 0x21a424c8ce910e6 0x42c01585e90506) (w 0x26f414a885f048e 0x26bc43542838986 0x1d3c67c870510de 0xa5442f82cb0506)) (q (w 0x21d22c0c10b0932 0x217c1658581136a 0x9ea2c0c283052a 0x150e123827d0a86) (w 0x217c14182cb1502 0xac085846b052a 0x1ad46424651937a 0x3f8c2f985f510d6))) (q (q (w 0x21bc123826302de 0x21d432882fd15b6 0x21a44de82cb1376 0x217c14185e90b02) (w 0x73466e4581852a 0xabc64b46518c42 0xabe359853f13e6 0x185c48f83c9190d)) (q (w 0x8247ed82af075a 0x15ec08585e90d92 0x5bc32e42099c0e 0x17a44de8939055f) (w 0xac14a885f08d6 0x82443a810b0af6 0xaa34bc58110e6 0x42c42f846b055e)))) (q (q (q (w 0xabe4de820910ea 0x16f2005c00b06c5 0x81e51a81cb040e 0x81c0e489f1012d) (w 0x1784005800f0042 0x82443a8697055e 0x1b242bd8d431c0e 0xac08584490bd2)) (q (w 0x21cc4de829510be 0x1264674400b8b02 0x15143238e24840f 0x103c48685b509f2) (w 0x21cc10388690506 0x8262f4810b0b02 0x278c068818b1825 0xd9c2ac85171a76))) (q (q (w 0x82443a840f14a2 0xac32a800b10d6 0xa0c4de829510be 0x1604439820710d2) (w 0x18f2005c5e90216 0xa5442f89bd13e2 0x17a4085800b10de 0xa0e27c85be8413)) (q (w 0xa0c42e8ea7198d 0x217c01582470412 0x160443989bd052a 0xeb2015c00b10de) (w 0x90c23e853f1ed6 0xac43a863b17ee 0x2c43787591c9e 0x1604439820710d2))))) (q (q (q (q (w 0x2cfa005c10b0bd2 0x17d451c89cb0896 0x2c4a5402b8bae 0xc0c81d400b8dba) (w 0x191c661410b860a 0x82605c884c840f 0xa0e27e8a8d0ae5 0x3a44d884b1054d)) (q (w 0x1074547429587c6 0x160621f8c8c855f 0x17d45d6892d13a9 0x3ae075811e8b6b) (w 0xcda08fcfc304f9 0x1d146ca45bf83e2 0x1dc19581428bc3 0x2c645228b3280ef))) (q (q (w 0x30606080f500ee 0x1dc09180611631 0x22c4168887c8287 0x1a5e37688e08bd3) (w 0x1b2645782851161 0x1b8632385451389 0x26da382c62d1bf5 0x3fbc75b47719e46)) (q (w 0x3c8c0f780969027 0x255241ac5a30316 0xd246c1484382ca 0x23d61658cea90fb) (w 0x2d4a486c7d11ab5 0x1b9455849138bae 0xb547bc870a925b 0xb9415b812e927b)))) (q (q (q (w 0x992097c5350d2a 0x91c67689b5022a 0x2c3413242b785a2 0xd1c1c149af975a) (w 0x2fc44d743839626 0x1d6c37149af8bea 0x273c6c249d58d66 0x27c645388a51146)) (q (w 0x3c0a51ac42f1aa9 0x1b2c5564a3985fe 0x110c2a08f7a94a3 0x1c6c2738718951f) (w 0x2a565e1885e89cf 0x3712553cae708bd 0x2ab600586c70a5e 0xd6a558cb670ccd))) (q (q (w 0x201256dc5f50bf6 0x368c3be89070c02 0x1a1c37480af016a 0x367c386884d0e1e) (w 0x2a6a57ec24705ae 0xb5c57e870d07ae 0x19fc37287889537 0xbcc245467f8e72)) (q (w 0x1e265bb8f3c85e7 0x2c3662285210ab1 0x3c9c292830b0495 0x38f44a689572096) (w 0x10453b4b158dce 0x27240308a7f010a 0xacc5e889189667 0x146c37384d316ba)))))))) (q (q (q (q (q (q (q (w 0x3b147954b3f8a42 0xd7c65c83ac96a7 0x56c4c2805b1736 0x1f663ec885e96ef) (w 0x31a25e1c0cb10bd 0x107c4ce4bd18a66 0x190c102873a933b 0x2fc62a48bfa840b)) (q (w 0x11925fbc2cb1501 0x217a232c3ab0a7e 0xa64050425384a6 0x28619c833d03e6) (w 0x24f25fdc4c70ab5 0x31cc3864c138d1e 0x32e0658f5c989b 0xb3257fc69515fd))) (q (q (w 0xca469742cd8d82 0x2ac63178ab098bb 0xbb2149c293006d 0x76457242ed8ec2) (w 0x283c0e78fe895cb 0x31ce1638c39067a 0x321651884070739 0x217a178c2f110bd)) (q (w 0x5ec42f4185830a 0x9be137885e82f7 0x217a067c25b019d 0x31442f40c7818e) (w 0x336066885e818b 0x217a35cc6b910bd 0x1b1442f46bf8d7e 0x1b0e361885e8d8b)))) (q (q (q (w 0xbe20bfc17f10bd 0x94442f42f984b6 0xb8e171885e84a3 0x217a0c0c18110bd) (w 0xbd442f4187830e 0x25ee4bd885e85eb 0x2a2522ca4510bd 0x273442f40a984b6)) (q (w 0x2ae055885e939b 0x217a5d9cbb310bd 0x170c42f4b5b96b6 0x2cee59d885e8b87) (w 0x217a118c23110bd 0x306442f4c8799a6 0x323612d8e869833 0x3a9a647cdd310bd))) (q (q (w 0x2c6442f4c9784b6 0x32e6733885e9633 0x410a03fc25b00fd 0x96c01b4cc384b6) (w 0x77612d81dc806f 0x217a65bccb710bd 0x96c51e4aeb95d6 0xbee12d82fa947b)) (q (w 0x25a20c4c18910bd 0x320c42f496984b6 0x333612d8d649907 0x217a12dc25b1ce9) (w 0x372c42f49219242 0x33a67b8885e99a7 0x217a604cc0910bd 0x50c42f40c18182))))) (q (q (q (q (w 0x32e065885e8287 0x217e1ac899f1be9 0xf621d80990079 0x23fc21dc3e311c1) (w 0x9a24cfc6e70e5a 0x166a679c0bb1ff2 0x33e630686830782 0x21320dbc6b3036d)) (q (w 0x1e44d94d438572 0xa745b38f0e9367 0x3b7c73f86651e12 0x1b9c793894d12ae) (w 0x1d0c76a873e9a8b 0x191c4c84d558d9e 0x136c57e499186fe 0x147454d855895fb))) (q (q (w 0x16fa54dc4db15fa 0x31c22dfc1a31f86 0x2bf6435886f1316 0x1ac637d82510d61) (w 0x2aa65228aa91631 0xb8e12882e304dd 0x125421e86c1154d 0x2f763688bdc954f)) (q (w 0x2912638c2bf1e81 0x1cd203bc14300ee 0x13cc724414382e6 0x9c47fb44f38a5e) (w 0x23fc26789528e6b 0x26d24a9c9b512ae 0xb444a98d5789c6 0x356e0af8e3092a7)))) (q (q (q (w 0x12e6b7804b08f5 0x233223dcdbf1629 0x53617e8305029a 0x5360a68293115d) (w 0x255a0f0c1d303c1 0x14fc39c42939b06 0x38da58ac6d10df2 0x23164628ebd1a22)) (q (w 0x3446455828f1179 0x229c42a890f1a79 0x2bcc1a2823f047a 0x3384147876317b2) (w 0x7cc0ff88631a22 0xbf40f783070616 0x33946328ae697b3 0x319621e84951c6e))) (q (q (w 0x221a2b8c5350ae1 0x8fc68b4ce19e52 0xd3c5d7891a9a23 0x115c1dc87a8975f) (w 0x1acc0eb43b988a6 0x34ec14f82dc83af 0x1812229c3050672 0xb2c3868a0f0776)) (q (w 0x34f60a4855e9a2f 0x27442d0ca390b41 0x398a6b2c0bb0a86 0x39dc6c74d6f8446) (w 0x35de2698bf70596 0x35ee0fd81ff1381 0x1c3c37585f519b9 0xeb26d1c70d1b3e)))))) (q (q (q (q (q (w 0x11c2d94dc5887e 0x183c0c3859a8b67 0x1a7e34f8bda830f 0x27325edcc550b35) (w 0x2aea388c7112052 0x2aee387870d0cae 0x18a41ba8a9d08e9 0x2d4c19c4a9d8a3a)) (q (w 0x31563a98cc496a7 0x9ba662c0330f0d 0x2f120c2c2f1030a 0x314a02dc23100b6) (w 0x146c5fd423198e2 0x2ffc6da8998978b 0x20dc41d8bcf0f02 0x36d638386051a66))) (q (q (w 0x30926e5cd7b0e59 0xf646064c258a12 0x1c34374855f0cb2 0x200c0de465989b6) (w 0x178636385e09ba7 0x88413181d90cc9 0xaec12e4df5858e 0x19940ed83369bf7)) (q (w 0x76c6da4e058442 0x134c48c83b5053a 0xed637388ff0566 0x36d64b7900b1ebd) (w 0x381e37c84430a61 0x274270ac40f1c4d 0x103c4d24e21839e 0x389e2008662934b)))) (q (q (q (w 0x38f6219824f0d21 0x12645288b750711 0x38cc79a4a518d96 0xce25bac6271562) (w 0x1a3c5384dbb9b76 0x19da538c0b91992 0x1a9c24485691602 0x1e0c7568e1a8cef)) (q (w 0xe7421981130026 0xd242028e170f4a 0xdcc0ed8b8b179e 0x134c1598b3f1232) (w 0x1b9c2e9851b0a42 0xe741b98f109603 0x11445e58b5d0866 0x2464210860508ae))) (q (q (w 0xf8c7824b3f8ba6 0x3cd25e5cbcf1e02 0x3d320f8cb6703e2 0x1b5a664c3d91e32) (w 0xeac5284a07940e 0x27240a24a518016 0x392631989569c2f 0x1b6422280df0925)) (q (w 0x270401a891c81bf 0x91c6cf8d649c9f 0x3d326b2c2cb17ee 0xffc30285590436) (w 0x1f143c087d1107a 0x3f8c2e381790f7a 0x1bac6bb82a514b6 0x15fc15986870dd2))))) (q (q (q (q (w 0x18165fb80bb0596 0xacc30286891b3d 0xf2415146058596 0x2e2a151c5110046) (w 0x3cac6a743c993b2 0xcec5a087928a23 0x28ce519826e94b7 0x1425f5c40f17d5)) (q (w 0x20143c68c3d1faa 0x399e05989d90ef6 0xf7c61883350ccd 0x103c1ca8e831626) (w 0x175c58f8e670bae 0x3ccc38d4e758bee 0x14143a4866d0f5a 0xe540198e749d0f))) (q (q (w 0x217a73ac5d7081e 0xcc733485f8176 0x2c7c58884d1072a 0x31dc38e4e67881e) (w 0x339a753c6e50d0a 0x10c45b74ce783b6 0x3ab658984550596 0x10c42258a4716dd)) (q (w 0x1a442558b6e9d8b 0x97c76284511756 0x12ae0ec8ead04c2 0x400a837d18e9) (w 0x1f543e287f91de6 0x1a2c64c8431074a 0xe741eb8c7486fb 0x1d7c17a871a87af)))) (q (q (q (w 0x97c22586908ff3 0x38d212fc5850e06 0x14044c34c75987a 0x38d651e848a930f) (w 0x164a756c53b20c9 0x126c3928ddb0686 0x38d2392c4fd0ec6 0x15b42b4846307d2)) (q (w 0x14cc75e843d092a 0x1c94438801f10ce 0x15b63b184fd0d7a 0x17cc7418ccf192d) (w 0x361442f8e4f0e4b 0x21bc43582fd069e 0x90c66d8b2710da 0x21941ea876315ba))) (q (q (w 0x2c9e2b68e0f0a66 0x217c2ff8b830e49 0x25ba392c2470aee 0x45c584cd09be) (w 0xb4c3c087bd02f2 0x325c10489650582 0xff45a844cd90ba 0xb9c2b785f310de)) (q (w 0x1334282816b199e 0x1d8c71d872510d6 0x383c29983d5048e 0x15b44328b2710ea) (w 0x9ec5ec84cc85cf 0x1704325818b2072 0x21ac2bd85e30b76 0xf5412387010a9e))))))) (q (q (q (q (q (q (w 0x325c4cb8208899b 0x20c2392c34f10ba 0x17cc6e8858b015a 0x5ac66782ef1f2e) (w 0x15fc1a787250a0a 0x21b436a837f099a 0x1d8c593887505ce 0x15b4707853310ca)) (q (w 0x21b4053886e85cf 0x17642e985db10d6 0x25242b68e0f05ce 0x262c1cf8de485cf) (w 0x268c23e856e873f 0x1c6c2cb820d0686 0x140420586171d6e 0x1b542bd86bb0ec6))) (q (q (w 0x34ac05489f2841b 0x21bc68884b68687 0x174c3b1886d10d6 0x235225bc5db0bb2) (w 0xaae00f85790556 0x20c53c839f0759 0x176c25b82ab092a 0x171c17387630bb2)) (q (w 0xeb452888708557 0x8fc6f282e70556 0x8341d6439f8b8e 0x23b436a857b0686) (w 0x171c13888f30ba2 0x1aec1cf82e70556 0x8342eb88e4841b 0xaac1cf829711e6)))) (q (q (q (w 0xd0e01b88ec841b 0xa5c47988d70ba2 0x1b7a1cfc2ab041a 0xa5c3b18e3f095e) (w 0x23942e68342896f 0xe7c25b829711ae 0x83617382ab041a 0x2192155c7631085)) (q (w 0xae44268343992e 0x14043088de70e36 0x167c1d6439f8ec6 0x288c1de886c896f) (w 0x19d40e585ff0d26 0x3ec2f9878b0e32 0x5ac66782ef05c2 0xbb4637886b0e4a))) (q (q (w 0x13c42968d2b0dea 0x8341738763075a 0x1d8c1cf84b71c16 0x87a07dc94905ce) (w 0x12540418a790556 0x3ec00f8867087a 0x3ee17387631292 0x2b41d68d431bf1)) (q (w 0x10f424a8cdf0106 0x219c17387631c6e 0x87e14b8871003e 0xae4177820910b9) (w 0x5ac40f8dd08557 0xd3c392858b0d16 0x17cc30b82e190d6 0x3ec3b185010e36))))) (q (q (q (q (w 0x83410f88650556 0x17cc30c82e085db 0x13c437a871b09ce 0x219415582ed075a) (w 0x87c07d82e70ec6 0x415a106ce6d041a 0xd3c435421f87da 0x383a170c4570557)) (q (w 0x27a443842e7803e 0x21d2173c86705ce 0x145c4378aa30a7a 0x17c4546856903ba) (w 0x13f43ad849b036e 0x383c173886710e2 0x140498d72836f 0x10dc56b4005848e))) (q (q (w 0x89a13cc8f104f2 0x1643ef814b0cb6 0xce419b8b1d1bb2 0xdbc6f8827914e6) (w 0x16fa113cc47159a 0x534727826b0f06 0x5d411388c7000a 0x3b0442689d10346)) (q (w 0x8342ec8515048e 0x1ce20a6c285003e 0x1d2429e895f0d26 0x262425b42278de6) (w 0x236456a875f0a26 0x231c6f88625044e 0x3d54835815f006e 0x7c0a682b90592)))) (q (q (q (w 0x176428a8867050a 0x83417381b70af2 0x1c646fc8a68829b 0x6de35e84fd0ece) (w 0x1bcc5328c8d0e31 0x9ae3688bf0844f 0xb9e38b8b290e31 0x1b5a176c30b1b95)) (q (w 0x3245bb427584ea 0x3c141838e40873f 0x189c6108cf71e4e 0xf8225bc6e7142a) (w 0xf8662286310a4a 0x13363138f351215 0x3672273c81d10dd 0x2192278c57b0d82))) (q (q (w 0x180447b45019c2a 0x2744ab891907c6 0xb2c193451390d2 0x1b9c28982b30a2b) (w 0xc5443182fd0e5e 0x2744cf45138dce 0x134c26e84cb10d2 0xc9a289c2fd0a26)) (q (w 0x15e62d1856d888e 0x2cfa2cfcf691d35 0x1c1c63887d3107a 0x13745e745bf857e) (w 0x167c2df89b5093e 0x1cbc39686310c66 0x15e443686e71246 0xc5443182fd0a26)))))) (q (q (q (q (q (w 0x15e65ae8bfe8a27 0xc5443185150e19 0x1454431459f8dce 0x1f8c4978e788a2b) (w 0xcdc1dd8d7f0aa6 0x129c28a83391dbe 0x18cc49186310b3e 0x218c17e88ff12ae)) (q (w 0x15b428986e7062a 0x144e18a886305fa 0x144c4ab86270ad9 0xc5618a886305fa) (w 0x25ba289ca6d0e19 0x1994331821b0802 0x113c12e45159dba 0x98a2b6c2bf16fa))) (q (q (w 0x27640bc83791856 0x21d21bcc7c10176 0x19fa18ac3150652 0x14d4500459f8986) (w 0xe540098cc48b7f 0xcc70d45ff873a 0x18661ce83950026 0x219232dc4d510b9)) (q (w 0x19fe43186759aee 0x218a349c4d31481 0xbac67989d10b42 0x111a175c1cd0572) (w 0x12147cd46df860a 0xd47dd8e8e890b 0x1a1c4db845508a2 0xc1448a8dc30d12)))) (q (q (q (w 0xc2c07f8b4e8e4b 0x1d9e60a889c8ec7 0x23323efcf0b0fad 0x299c44e47e3929e) (w 0x16f47f885c0903f 0x20c63128e628b83 0x387a151c2a30259 0x14b48124843882a)) (q (w 0x1bde37b8c6e918f 0x227a46cc4131ed9 0x1d7c27e86f7029a 0x31c45b38bd48def) (w 0x2f1440183a516a6 0x23963738151081a 0x1b5a3d4cb0d0f51 0x2d8405848ed946a))) (q (q (w 0x173c00340b185b2 0x144e289884c85b3 0x12457683e90d01 0x177c3aa8f8f0c76) (w 0x1c8c35284ba87d3 0x1c7c0d244bb8a8a 0x1cec37c8aed14c6 0x1d5431d86cf063a)) (q (w 0x112c5d545458bce 0x1c7e68789c08b9f 0x23c639d896714c5 0x1f9c133868d1d9d) (w 0x1b444fd48f7a03e 0xf8c074492f8de6 0x1a2452c8dc312bf 0x265e5ec8d9a92cf))))) (q (q (q (q (w 0x12d625a83cf0759 0x6ca4d1c5fb16a1 0x27ee72781b38032 0x418c4344a01923a) (w 0x25de03989769447 0x261a51ac15110d1 0x1bcc59c49878ebe 0x227c00f880e9483)) (q (w 0x36340dc8bb8901f 0x37bc401896f0f8a 0x2c441ca80331f06 0x198c0fa84c509a2) (w 0x6e620786690442 0x8862a18e4f1715 0x24d224fc49f17f5 0x3a0c28747c58be2))) (q (q (w 0x179628585e4926b 0x181c19c826108a9 0x2dbc41d8fc30b22 0x2c7c3d28c311006) (w 0x11561238ec1069e 0x33a2303c6b310e5 0x1bf4547483b8d8a 0x29663a78aac8dfb)) (q (w 0x214a532c6d318b9 0x17246684a67946a 0xf6e3a983da8b93 0xb32534c0c91d31) (w 0x1b3c37042cd874e 0x119636884648dc3 0x1fe22f0c6b30bc1 0x58c75647f98a0a)))) (q (q (q (w 0x29e60058d1294db 0x112546c6bb1bf9 0x1d4c79240458c7e 0x2a8e0058bb0951f) (w 0x69a556c7491971 0x56c7a741a78bb2 0x175e2eb8fe095ab 0x7c2097c6d1025d)) (q (w 0x2c6aa41f183ea 0x1c16317870483eb 0x358a2e0c6cf0b81 0x1b3c2dc4aed8b96) (w 0x2036269880c8b73 0x472216c6a10859 0x56c03b411d8dce 0x2aa60ad8aa880ef))) (q (q (w 0xf5a388c7130e21 0xdd41f043d78bb2 0xf862fd865e86eb 0x2dfa1a6c5d30699) (w 0x1a7433b465f8bb2 0x1c4e1d18a2c8cef 0x2f7223dc00708f5 0x6042ce4a2d8a92)) (q (w 0x2ffc5b94b0d8d86 0x2ca62f68b0c964f 0x246c6c782611435 0x41a59cc34f09a6) (w 0x7ec4b34b3f96ce 0x3d8c13e8281049a 0x259e37383051b86 0x8dc5a7c17d0375))))))))) (q (q (q (q (q (q (q (q (w 0x8d402a808e96a3 0x1b14137405d80ba 0x1a54063818496a7 0x19240fa41858d52) (w 0xbc40ab4b6f8656 0x31c09a893b0272 0x55e2f6867c818f 0x22de0058297116d)) (q (w 0x14842a88ab112dd 0x5e2558c6e709ae 0x1e0406c87bd0006 0x396c15d82c70f0a) (w 0x9f40c7826504ce 0x63e123827b0a86 0x359a3c2c7471b55 0x340417288f50292))) (q (q (w 0x1ae4303895d0a2e 0x2c2f88d090d32 0xb9624c87650d96 0x166a303c49917a1) (w 0x235247ac60d06ba 0x117c3558be70ba2 0x235c005849b11a6 0x235e360835d09f6)) (q (w 0x2352596c43d1659 0x174c2ed88d30092 0x1b0459683a711ae 0x389a1d3c4fb06ba) (w 0x8ac61448d38c52 0x15ec2f1859891af 0x12e44394b2d8d82 0x99400c81788973)))) (q (q (q (w 0x1f3c16182491dea 0xb1c78a42498f7e 0x24e40be8be296ef 0x22ca30bc6bb0c2e) (w 0xd742304b7f8a8a 0x2b42da435d8a12 0x31f46454b8b909a 0x2ee61b085b69763)) (q (w 0x6025e2ce170915 0x2fba5e8c16f0cba 0x2ec25dbc97f176e 0x330436b4bb1887a) (w 0x2f8e469880497ab 0x2c74623871f1221 0xc0c1238e4f066e 0x7400d89648e3f))) (q (q (w 0x2cdc785830c803b 0xb0c12e430d8bea 0x9ce139827884bb 0x96213cc3bb1e01) (w 0x14c61649119bb2 0x2fc61838e4897cf 0xc644a68f431351 0x1b9c2bb8ab50e5a)) (q (w 0x26a611e83448e5b 0x2f3223bc6d108ed 0xf0c1024bcd8da2 0x18445208715139a) (w 0x122a102c6bf0de6 0xf0e1c48bdd0946 0x143c41189411925 0x18ec49747158aee))))) (q (q (q (q (w 0x4034546896c9483 0x8be11785df0c16 0xef22ddc37f0b75 0x204a1dec5e70336) (w 0x2ab2370c6bd0dc2 0xc6443548139996 0x2474068849306ce 0x3e4c1e94aad90c2)) (q (w 0x37821e9c347075a 0x2f242cb8d0b1bca 0x25b463782ad0d4a 0xab62f686bb0c16) (w 0x19ea584c5331611 0xef4116857518ee 0x342a5eec5e70c7e 0x60438885618ac2))) (q (q (w 0x183c4d347118bda 0x6042cd49a78bda 0x22646a94bfb8bda 0x2fea60ac6d10a6a) (w 0x2bb2614cae70c1a 0x2ba657483191d26 0x80a615c5df1065 0x80e31d8cfd1406)) (q (w 0xd1437d864912c5 0x294a4b1c73d0e7e 0xeb432481cb02fa 0x375439f86950df6) (w 0x3052529c57b0e7a 0x125415e873f07e6 0x118a616c535087a 0xeb262ecc190416)))) (q (q (q (w 0x2c3a63bc2071e96 0x3b246588b831282 0x21ac123834f0aee 0x2c3e432886d10c2) (w 0x21aa63ec16b1c61 0xd9c020831916a2 0x384c73d86710c4a 0x14d42798e85162a)) (q (w 0x13b6276886a8ce3 0x315439e86f90759 0x364a645c6d10a6a 0x298c2724c9382d6) (w 0x1ddc2f3823f034a 0x2b041d64cb98c76 0x5944aac95509de 0x12544aa4ac1892a))) (q (q (w 0x13bc29d83ac92ab 0x66c0228c4a8a77 0x324c2bd85e70c7e 0xf1c0424045847e) (w 0x368449f8217011a 0xca47f940858c4a 0x220231fc6d30a92 0x18fa49fc4eb06ce)) (q (w 0x16cc1e14c4b81ca 0x29d424586af07e6 0x1b4c2a48329091a 0x1b7425186f314eb) (w 0x218436e877501ca 0x330636e87751c1e 0xde43e0868d2005 0x3b744b787d31902)))))) (q (q (q (q (q (w 0x3ffc30288d086f3 0x22ba662c00709a6 0x1c44f4815902a 0x394136489d913a) (w 0x3304136c5490652 0x3314460489f90c2 0x22bc0038864915f 0x23ac40a8e0f10e6)) (q (w 0x23ac44f88c31183 0x4f609e83a4913f 0x227e430889f064d 0x113c30482bb1099) (w 0x18a44698cc90aee 0x129c7168c3f1862 0x1e94207854d0abe 0x292a461c247188e))) (q (q (w 0x398c4e0818f0b52 0x311c20783350662 0x113c7334cc1848e 0x217c4a08934998b) (w 0x311c0c78577069e 0x17fa49ac543048e 0x3d1a667c0b3089e 0xbf42a14cd183a2)) (q (w 0x337e2698d6499b7 0xbfc5ce4ce99ffe 0x198c2f986090f72 0x30c41f18cc9069e) (w 0x157c25384c30a56 0x1b743d2854d0716 0x30da1c5c40f000e 0xbf41998e630c4a)))) (q (q (q (w 0x24ea5cec6f30da2 0x230c4364c37846a 0x20c43a148c390de 0x21342a182fd0666) (w 0x21bc43686f31982 0x23ac461854910e6 0x11ac67486d108d6 0x227c460886310ca)) (q (w 0x1afc1c548c190d2 0x227c460872110e6 0x2ccc49d48c391d6 0x1524368848b1fe6) (w 0x9140bf826e9983 0x38c13e8c83001e 0x3302664c0ab01a2 0x15246648ff3186e))) (q (q (w 0x1afc5ce82f50da2 0x299c43988670de6 0x128c46181491446 0x1c44f88c10dba) (w 0xaca461c86f11d6 0xbf4198873d0dca 0xfdc5228cc88663 0x1b4439c8c1d0c9a)) (q (w 0x1c3415c8cc88c9b 0x193435386e5124a 0x288c36886c30662 0x157c433886b0a2e) (w 0x134c207828d1c2a 0x230c380877510de 0x227c46086dd0946 0xc62198c8eb000e))))) (q (q (q (q (w 0xeec304896f07ba 0x1d0c31286631e36 0x145c17e82ff0606 0xcc44324303894e) (w 0x316c244431990c6 0x1cf439f86a71a3e 0xc6443443318da2 0x28bc58f87148633)) (q (w 0x21dc27c8d611146 0xf763808655114a 0x22ac3028fff1145 0x1f0441c44898ece) (w 0x351c1d6460582f2 0x311c592818e8c13 0x150a326c24711c6 0xae44268839964a))) (q (q (w 0x182244fc74712a2 0x216402689db0482 0x155c38a839d1106 0x1c040a4865509a2) (w 0x286a304c34f0486 0xd3c58f86091072 0x1d1c0a781510c9a 0xeb2304c007113e)) (q (w 0x5041d6464d99ae 0xd1c5fd414187f2 0x2e241ee43f98be6 0xeb41d782430e8e) (w 0x19321eec24308ca 0x3d543c2832914ca 0xf763a383dd101e 0x1954150845510d5)))) (q (q (q (w 0xf7443386090e02 0x1b7425183191e92 0x8141d642a1800e 0x1b44121846507bb) (w 0xc6415088670e8e 0xa8600386dd0946 0x3942a48dbd14e9 0x21ca22ac6dd0da2)) (q (w 0x21ca304c00719d2 0x18242448455115e 0xa8400386dd0946 0x3b5c1fc886a88ab) (w 0x1c2958efd1df6 0x157c2ad83d91a1a 0x19ac5b143d989a6 0x61c352826b1276))) (q (q (w 0x17b42a48b0d17f6 0xae405682a287f3 0xd1c0118d8f08ae 0x6464a42a389a6) (w 0x286c30189410913 0x3bf45d485771932 0xfe4435834f1886 0x524511886d0546)) (q (w 0x1c8443984d307b2 0x1c150845510ce 0x25ba150c88d0632 0xbfc2d08e4b1876) (w 0x282c6398943093e 0x641238c470596 0xc662e989fd17da 0xcf419c81e11f85))))))) (q (q (q (q (q (q (w 0x7861d2880318e2 0x2e0a150c2a110c9 0xa8443143d98d0a 0x168477c81f68543) (w 0x31cc19c82ff1f86 0x21a222acbed0596 0x38446d342a18542 0x168637987491c9a)) (q (w 0xe741ca803300a1 0x1e347b4856d0cc2 0x86c111824906f2 0x3d846798a1318e6) (w 0x15b657b82cb135e 0x21ca304c5a110e5 0xa84430864d9c8e 0x2ab434c8d948cc3))) (q (q (w 0x19b428282fd0c4a 0x182443987490f5a 0x23ac13886d10a6a 0x19844368ccb10ba) (w 0xa8404e88670542 0x1a347a183788c13 0x9747f382650bfa 0xe3a330c2cb1ec2)) (q (w 0x33d438788d306e6 0xefa335ca990bfa 0x9240c887b506e6 0x1e420c8c2cb06f2) (w 0x16c428a868d06e6 0x19ac0c881c11e86 0x3d8474a86610166 0x64657b86d10596)))) (q (q (q (w 0x86c12487b502a9 0x6447688b770446 0x21bc430856d062a 0x5561658cf31d2a) (w 0x5542bf834f15f9 0xbf40c841558596 0x21bc2b68ded031e 0x33cc0aa8247188e)) (q (w 0x2742a785350596 0x274304886d10ce 0x38320aac8eb0542 0x64664088d30e0e) (w 0x1c5a0aac15510c5 0x85c42982e71b22 0x34fc4e688130292 0xfb44308339066e))) (q (q (w 0xbf43128da10422 0x1eb433686bf064e 0x26843a486f308e6 0x1b442a7872110e6) (w 0x13b2108c86f11d6 0xc9c38b88611026 0x26843a486f30d7e 0x1b442a7872110e6)) (q (w 0x219c43682110572 0x8460aa82a1013a 0x23403180750759 0x272471740758116) (w 0x14d47f981450d4e 0x24c4429408b8da2 0x24ec19b82170446 0x57c071808b05fa))))) (q (q (q (q (w 0x3b2a10bc86f1906 0xbf419583371552 0x1dc02a813685cf 0x7fc3148f38826f) (w 0x236469f83370bfa 0x4dc00741ff8446 0x4de055853501c6 0x8d46ff841b14fd)) (q (w 0x22c49d82e70276 0x5a410b8077026e 0x3d840ff88530a6a 0x21b457b832710c2) (w 0x2c2045c8eb10de 0x1a243428c471706 0x138455289c3016e 0xc9c430808b10ba))) (q (q (w 0x22e475886f10da 0x38aa058ced70a29 0x2b46418191005a 0x200c3458c80816f) (w 0xd1c3eb8efb08a2 0x9bc1228e73188e 0x21740588707016e 0xae416782d1057e)) (q (w 0x2bdc19388610116 0x37b443581810d86 0xa84475886f10da 0x274433821102aa) (w 0x21940aa82e90542 0x2084078838e8117 0x22040ff8a6f0882 0x1c7c00c8da31092)))) (q (q (q (w 0x1fd2058c84d13a2 0x104c46c8adb0bfa 0x4de30883ac816f 0x2f04743815593b6) (w 0x2184665887310ba 0x1b44150808b0c9a 0x12bc38d41ff8bba 0x8463a982430c26)) (q (w 0xeb40e582b11a55 0x90c4c382110c86 0x2c4a108c7ad0cda 0x283c435882304be) (w 0x1b944d383d30e1a 0x107c30a850300d2 0x3154645873d0752 0xb2c3a9831510ba))) (q (q (w 0x2a3c74a86d10a6a 0x97e3028d16842f 0x7fc045821710d9 0x336c64542178542) (w 0x217422a81491c62 0x218442680b310da 0x22c3a98cf3042e 0xa8429a82cb013a)) (q (w 0x7fe44681ff1d2a 0x219a10bc09d10cd 0x7fe150809d03fe 0x7fc0458a9510e5) (w 0xcae03c83ac85cf 0xeb430a806903d9 0x2bec39e817b0df2 0x1b4429a875318aa)))))) (q (q (q (q (q (w 0xeb420c8d5080d3 0x1d4c2f6818119f2 0x183c76c83f886f3 0x14a21d4c17b046e) (w 0x1d4c13543bf83fe 0x9f404d8e3887a7 0x36d43d1824d054e 0x29244a087031f3e)) (q (w 0x310c2bb850f13ce 0xbf44358337069e 0x27417880690752 0x61a034c237039a) (w 0x29244f083470bda 0x1a442e84e1148e 0x1224170406987a6 0x143c5d789410e0e))) (q (q (w 0xd3c6218efd0aee 0xea4135418790d6 0x1a415c82cf030e 0xa84045875310da) (w 0x1a617383bf03fe 0x1064320859f07b5 0xa241354187875a 0xa84045875300d2)) (q (w 0x1a6150809d10ce 0x2192045c4af1b29 0x346c13b406980d2 0x1a443141ff85fa) (w 0x27643c88be280d3 0x91c7b0884d0166 0x9341ec82b2849b 0x2cc4439426b848e)))) (q (q (q (w 0xa9e4c780688543 0x305a159c2a100d1 0x1a4c7068ca70322 0x35ec51b42e189a6) (w 0x150c0fb896116ae 0xb0c17080b30176 0x21bc2808af704d6 0x21a412384d31b3e)) (q (w 0x11ac19787211cda 0x23ac15982a710da 0x1524198426b80d2 0x1d5436e84a3063a) (w 0x21ca135c06904d6 0x1bec6ba42b3841a 0x932170c73d068a 0xb8431282b9146e))) (q (q (w 0x2bdc0b5831d19aa 0x1d5c437886d10ba 0x263c1598e6d1a6e 0x9ac47585350da2) (w 0x11dc108424d80d2 0x62c33881868423 0xbf448e89c101a2 0x21740b58c7d1926)) (q (w 0x1b4443688731a6e 0x2f940e2823f0eae 0x41720c3c2110a6a 0x61c15342118c1e) (w 0x93429a8be50512 0x1a20c3c06904d6 0x2d8a034c1871cda 0x4c4b241878c4a))))) (q (q (q (q (w 0x93600e8b11002a 0x131c26b8707105d 0x1a6034886484d7 0x21940348a1d10cd) (w 0x3940ad863e80d3 0x27f2144c86110a6 0x1dd413642a792d2 0x31cc2a98d9e85c3)) (q (w 0x641238f131e3a 0x28ca173c9fd17da 0x166c2cc83470d5a 0xea62f982f18d86) (w 0x1b7467085e915c1 0x29241a38bda877f 0x217474a887287a7 0xea615c83a887b3))) (q (q (w 0x259412e82d519b9 0x6e40d3441b909a 0x217c58881b99cea 0x229c45088a3145e) (w 0xf1421344419136 0x18404783ef03da 0x3d3417f810a811f 0xd3c0dc839c83db)) (q (w 0x21ac0dcc24d081e 0xfbe431886f10d2 0x109e2e385e30882 0x276c71186170759) (w 0x217427c86f30a92 0x218c33f8ccb10e6 0x109c2bd872310c2 0x262c1f7442780d2)))) (q (q (q (w 0xfbe4348861084e 0x219a213c90f1139 0x178c6bb84418dae 0x234222ac3ef00d2) (w 0x262c00388d50372 0xfbc434842708aa 0x22e42ed88148373 0x6e61f781b9084f)) (q (w 0x21cc37984f91bbd 0xfbe6bb8f4910ba 0x15ec2f18ab90e46 0xd9c072896a88ab) (w 0x21bc435840f1496 0x1a436e84550946 0x11560dc886310d2 0x264c63586af0909))) (q (q (w 0x2ae42bd86bb0766 0x11de0cf85e3105a 0x2ae42de864707dd 0x67c367857b0bc6) (w 0x262c003886687df 0x1154213886907de 0x241a0dcc0690372 0x4b40e682eb1c9e)) (q (w 0x96c2cd802305f6 0xb2c05680b302de 0x21cc15389fd17da 0x332c42e85a11bfe) (w 0x6e43678861048e 0x1c8c03485e30afe 0x96e034857b0bc6 0x381c191850d0759)))))))) (q (q (q (q (q (q (q (w 0x1d243d68add1f6a 0x332c7f2885d10e6 0x262c29a886110d6 0x2eb42e78a48854f) (w 0x96c153886e85d7 0x96e43181b900d2 0x96e12d82170371 0x1234007856700b9)) (q (w 0x1a6c357825718d6 0x14d40cf86cf0516 0x15ec2f18a091572 0x15ac80281ba8517) (w 0x39c241818300aa 0x34fc42981690516 0x176c42e8a531bfe 0x21cc4378e95062a))) (q (q (w 0x264441684770a6a 0x67c2f185bd0c4a 0x96c03486cf0af6 0x2fac331428b8372) (w 0xeb42f984a5034e 0x189442e850d1d0e 0x2b747da8bbf0642 0xd3c3a487ad0cda)) (q (w 0x69e29a886b10e6 0x69c16589af10d5 0x1a4145898b10de 0x219c43181b904b6) (w 0x35820d3c1b9013a 0x337c43041b9951a 0x67c0dc887310d2 0x69c034857f1d46)))) (q (q (q (w 0x1d1c497425b88d6 0xa2e034863b10e6 0x228451787671491 0x176417542a78e02) (w 0x27f467488db069e 0xbae165824717da 0x242434f84871abd 0x67c18a8d810b7a)) (q (w 0xa2c16582eb054e 0x179c31d86cf04b6 0x96e2358069034e 0xa2e0cf89091615) (w 0x28440be860f2061 0xbf45c08b630d2a 0x62c545824704f6 0x1c842bd8ea3077a))) (q (q (w 0x1a40d3863b0d9e 0x22f45c98a40854f 0x176459c86550e42 0x96c45982a7116a) (w 0x65212dc069034e 0x19ec20e84b51cd2 0x3f5442b82410d02 0x23441a785d917ba)) (q (w 0x36bc4e281b90a2e 0x1b5c43988cf0e8e 0x1a42f3863b0d9e 0xa9e2f38d768373) (w 0x1a4153889710cd 0x96c0d388690372 0x367c3c38ec28373 0x35e41a8834901a6))))) (q (q (q (q (w 0xf541238fd108a2 0x3a8c02483671516 0x19542ec88b51f1e 0x22f426988b1085e) (w 0x6e445988150d92 0x6e60d3806904b6 0x1a9410187231f21 0x1ddc3a98535197e)) (q (w 0x179c0dc821704b7 0x21aa0d3c069034e 0x69a0dcc86f051a 0x103c74042a7931e) (w 0x2cc40d342eb849a 0x2934175432190e6 0x176c4e08e4f12b2 0x1a540c386628647))) (q (q (w 0x60c2cd859d0be6 0xa8c4c1857b0bc6 0xbf4251885d10d6 0x145c2af81490646) (w 0x176c1468e15081e 0x11ac03485a30dba 0x21bc2698e950e02 0xaa0c3c321054e)) (q (w 0x61c434402b869e 0x61c4e38866830f 0x2c5425d83ac830f 0x61a190c63b0eaa) (w 0x61e0d380690a8a 0xc8e391831d14a5 0xfbe437802b10d5 0xa9c10688730bc6)))) (q (q (q (w 0x69c0c387571972 0x15ec191442780d2 0x14d4106887307de 0xa9c36787571972) (w 0x1a40d38187042e 0x69e2948187884e 0x15ec0c086c31451 0x81458a83ac842f)) (q (w 0x142102c2430e8e 0x17e46f48177200e 0x292c7c1836d07be 0xd3c1eb8401002a) (w 0x86c4b88638854f 0x17cc33486631f06 0x1b7426184d10f72 0x33ec153837c8647))) (q (q (w 0xdb61a789d71236 0xc8c17a90630715 0xd3c5258b1f06da 0x168c191c6bf081e) (w 0x171c2f1886b08d6 0x21a4174886f0e42 0x2dbc0e5436d90e6 0xeb429f84430d62)) (q (w 0x6041d987231272 0xe2e35f86cf0af6 0x11ac2d187210645 0xba44c5886b10de) (w 0x69c1b6838b10d2 0xc8e4398069030e 0x13540368f211a99 0x18453e406d969a)))))) (q (q (q (q (q (w 0x178c10b436d82b6 0x61c03481b9042f 0x6e6434832309a6 0x21ca191c6cf17f1) (w 0x816367863b040a 0x1b3c1de86a51c45 0xb441ff86188717 0x286c6c7843306fa)) (q (w 0x17641a78b7b13ae 0x11ac2d184d310d6 0xba410284d3042e 0x21a403481b9030e) (w 0x2272102c4410373 0x61c10b8327160e 0x8140dc84d300d2 0xe34714855e86fb))) (q (q (w 0x37041a880070726 0xdf443384d311da 0xdf610281b9030e 0xdf440a82170681) (w 0x61c034820509a6 0xc820dcc8690372 0x1d5431d85e714c6 0x39b40dc4205847e)) (q (w 0x1d2404541b9830e 0x1afc31b408b8a6a 0xc8629a86cf0e92 0x1a40c381b910e6) (w 0xbf406885b88683 0x1abc0c5827b04fe 0x9bc0dd82450d52 0x77c0f483630042)))) (q (q (q (w 0x167401383cb0c42 0x178c0c086c30b32 0x5da0f4c0690af6 0xb3c153801911ba) (w 0x17d44e58ac91206 0x262c435834f0bae 0x69c0f4886310de 0x1a429a83210682)) (q (w 0x27443381b9030e 0x2f041ee41a78372 0x6b41bc41e98ea6 0xefa0d6c7771d46) (w 0x163447881490252 0x19e42f9809d0dba 0xac41548753083e 0x2f243118eb303d6))) (q (q (w 0x298c50182030cf2 0x6b450683ad083e 0x1d4c12d81e910e6 0x69c31d85e70eee) (w 0x6e40c380690d9e 0x35ba034c1871cda 0x88c7f58fd503da 0x69e11a8f76830f)) (q (w 0x2fc5008a390f29 0x42a0d6c0050032 0x15747a682ff1872 0x10547f58c7b1ade) (w 0x442085c1510446 0x2d1c3be411186e2 0x87460341b98f92 0x9743e181d502f2))))) (q (q (q (q (w 0x1ec3c18965109a 0x106a03dca9b01e2 0x247405f8789061a 0x1e5c3e48dd9168e) (w 0x179c31d828a83d3 0x1a1c7e88f2283db 0x2cdc56281a31e16 0x294a0d1c2cb0bea)) (q (w 0x1a4432425b8bc6 0x320c27c815880d3 0xa9e1e58d408517 0xaa61338d4b08ad) (w 0xac63a4857108e5 0x2182190ccd116ad 0x94425e434181ca 0x19b41fb808a84a3))) (q (q (w 0x108438743718da2 0x9fa1bcc4d31b1e 0x2582127c24f0126 0x30ac1d6427f805e) (w 0xdf631d87530eee 0xcc424680d11881 0xcc6034843d0da2 0x2b521c6ca0117d9)) (q (w 0x1b4475289e51a32 0xe4e28586f3087a 0x38021dfc6dd1fed 0x13ac16e88810b52) (w 0x17cc46986631c86 0xcec15c821b0f72 0x129c18183391b76 0x1b742a6855f0986)))) (q (q (q (w 0x1af437987010892 0x2b9a10dc40f00d2 0x32dc669837b0726 0x214c10d81491446) (w 0x1b44437886d1b62 0xefc03486bd0de6 0x23ac36e877510c2 0xc0e43188690a92)) (q (w 0xefc64390630435 0x23ac18186d100d2 0x86e430886d10de 0x217461883471765) (w 0x130c26384db0a56 0xc642a6855f1286 0x103c23580690e42 0xccc418873e8727))) (q (q (w 0xe344fe433385fa 0xf5e11a8a7e871b 0x1ce403c83ed1276 0x3a1eecc1d0e7a) (w 0x2d221efc05300aa 0x1cfc49d813b046a 0x2ac03b83df010a 0x299c199838d1786)) (q (w 0xe4c0a4814f1446 0x103c10d88730a92 0x1124437886d10c2 0x1de475830300d2) (w 0x21a2042c9e70f25 0x220203bc86300ee 0x32427580e71822 0x4ee21e84490206))))))) (q (q (q (w 0x21745e982c90141 0x4ee43780ad0276 0x144435878f1a45 0x124c07380111b92) (w 0x2c441ca836706e6 0x10f409d8b9b068e 0x157c261854d094e 0xf0a028c86f081e)) (q (w 0x3941448b9b199a 0x1441ea8c31068e 0x1b4436e855f0986 0x103c436870104e2) (w 0x1a435e886f1b62 0x14647583270de6 0x1bcc02881491895 0x1dc36e87750a92))) (q (q (w 0x218c434807704da 0x90c20b8de280a3 0x3a03bc6d1184e 0x14c02a812501ea) (w 0x9046a3850900c6 0x374628800e824b 0x50420e807901c6 0x90417e8125075a)) (q (w 0x288c533838d06f6 0xc640568149029e 0x2184436887313fa 0x1a402880770892) (w 0x24b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,30830006724629745713192979),(3,66527433515093),(5,2040039),(14,37936842579973),(15,139102516093015),(17,14228693133),(19,73753035317191154599231637),(20,4685936917166730780727),(21,563012082606972981),(24,47832446869511),(27,139103723774005),(28,2619698896935045136423),(30,28110698524368806665691140),(31,8560081975006121304199),(33,113260906021007),(34,633898146418173692232620032157),(36,9408924972111030304974),(37,70126220505419381507285014),(40,77077876473539064499798137),(44,3099179116718851145732),(45,631422265453848430383857705012),(46,936843840987472005),(47,71334740884036637108084869),(50,5172586446448372684998147017162884),(52,17114497145),(54,279803768650418371858553634845),(55,8117526762517664342163),(56,633901773675301922483341852832),(58,539804727765020336780639010951),(59,9408979020803647135957),(61,2427566483159372213871390738104497787843328737555280609284),(62,68010157747887788702957702),(63,2854839792045954074922703708873042622504157237),(65,9445872500154771898583),(66,1000286987614219289175777484829),(67,7674566190327542120583),(69,77078356160953570773622990),(71,39881383598817348051967330852317307016),(75,628947897750361596845895303334),(78,123703179010133),(80,222852783929048800919285923860),(81,1121518367771648213),(82,69823915677937673894011027),(83,1085494519158989007),(84,100067571884085),(85,118208037281844),(88,94295812869166535035581672588985152210073103098068998),(91,2535581006340507977207987632005137),(96,77077212075463598836686900),(98,117107988783156),(99,9408699751442496397364),(101,66498779175494311507755060),(102,117107988668468),(103,702643465285042229),(107,25389656068923176257732614),(111,999917328065290387),(115,118209782145156),(116,33854018585804027250196524),(117,5718905027003175641100),(119,1769964133459124242),(120,51682885427219),(121,5132011720999380514724550693535892),(123,8191210155471317213326),(125,9335137992515239993397),(127,572025875844210733),(128,981889732597473426),(131,4132331908230449299472),(133,34155991786301098440450065),(135,12819292332),(136,508963938336120839),(142,572025876515356719),(143,14905261975773022355478),(146,347126234108045510646252141571907888095285),(149,64382863919840119001161876),(151,77380661398322226696749271),(155,1139543212782469326),(158,34155475169369098644045873),(161,4612194981816908029997),(166,1139536065151549495),(170,9335137999113787392157),(171,8892402629997059768496),(172,9335043388883103547537),(179,77380144655278989489971345),(189,11611185204),(191,11074052148),(192,15369281588),(194,1130498624762978356),(195,279805884713378598424167153681),(196,70126147164364874680680500),(199,2089335803179020490696668918226990),(200,309519165813135866826718683156),(202,74357719601440902302318798),(209,2535581005736672333260372297818158),(210,77077913376038258994585776),(211,7637731257222756966536),(214,2069013773146144276429606813401109),(216,9371648620262064889941),(217,3099219652964123844614),(219,77380587534781988810170556),(220,14647174209519822618628),(222,14905541230836763238432),(223,314463973687462303789534789676),(225,220455974060076),(235,1148557009912299708),(238,139095066730549),(240,170158465473180469058262676274184978808864),(241,6383316631413488566420),(242,69825297080375),(244,297082179529773031446279824797204077567326874438434820),(245,138554371768461),(246,1148550411634532535),(248,572014334193311791),(250,631421964366411451708906930366),(251,255033179546553311831286497284),(252,30239925592079),(254,563000536124137532),(255,5192928275960777912479512619638839),(256,38387453335714109019439118),(257,633902378396466153429483135184),(258,1148550411634532545),(259,9445881510652964102334),(260,382838957366747165),(261,604182749403052672253066592404),(262,139103321989175),(263,9187451443338951557268),(264,596757225082654602035285229700),(267,8523427155094132138036),(270,980482665629869768148489871388),(271,9076843046387410673871),(272,27808467073966002502295605),(275,2854842515468004562997050579441383273061908533),(276,702614872546328636),(279,77380587593332083373277377),(280,123617277034373528068292625),(281,9003096603039176081581),(284,1139543212379906212),(285,77380587593332631719485585),(289,1148557009375387855),(292,14499703846868267417644),(293,21104030014089462360109902238228889646),(294,4169432588349610565637),(295,30239120072723),(296,74357940935341591244529716),(297,12013690932),(300,4169419075903608242180),(301,633902378211953675046242336958),(302,68723436593172),(303,2535603291679657026567956389470212),(309,20771479603947184743181294286099922988),(311,9002857882567748780084),(313,255041944627725441412058374148),(314,572010484829167671),(315,33249297426088228964261943),(316,33853944789828779494457388),(319,387322213545615364),(321,633901773527669425848832401568),(322,16979255381),(325,76472158932896320192561204),(326,563012082607071317),(329,314474552969038610054706028588),(330,166076406500958993480489496562583478845484),(332,292763115857379348),(335,33539064520726),(336,140202162528380),(337,5111721881338157974600510385954901),(338,563000534983155748),(339,1135039063399112893),(340,584377824689260301902013677588),(341,15301517381),(342,77380587593330983593279700),(343,626472924403076057561642172561),(344,631425893449107672498288910496),(345,123708011151415),(346,9076897086833086128283),(347,4686035980413466746909),(350,9076811516241478590662),(354,4686036011203685031965),(358,8892371100950639321293),(364,544997684231725141),(366,37478951172067865758367772),(367,106115557081245),(368,631425591512845709466798653623),(369,9002853371271070253108),(370,75264524615082316311044151),(371,2535548817783977116510075702648860),(372,524340),(373,2292169807571997433253681202085894),(374,572024226576769071),(376,584377824689692690899568074804),(377,74961665957369359648735382),(378,139100905775156),(380,7084401006900166230069),(381,5111711971772292256281481385705525),(390,311998673001197845845612339246),(391,4648863265240792809516),(392,12953575596),(393,414377898989232148),(394,105015642398841),(395,4538191810746502094868),(397,103914653884478),(399,1135039055815188585),(400,311995045891603033039141576750),(401,77380661366798129219485894),(402,1144046255204147305),(403,1499188),(405,119860458823823),(406,72241841050086835198623894),(408,5192928277476289127576324601733173),(416,14429642806),(417,116558701961237),(422,314474553374961569013124489260),(427,1139543211171651741),(429,97926828761958442332684358),(430,8449581680390233628820),(438,936843840786145416),(440,77078356151935925554438294),(442,572025879065714767),(443,1080949680596918300),(444,901258131664140883093967306796),(445,140202431127709),(446,9408924972111030395086),(449,574473393843658245207314833428),(451,77078245480472634096861318),(453,1148550411634589871),(455,309513120224685469469543284740),(456,9261310487120478986302),(463,73752408055824055629127813),(466,224306412503116),(467,77077470622645396767055958),(468,574473395282612384192801513524),(472,38386973864499873858363421),(473,1139538264443338925),(474,38388006963241044042039381),(476,2576135918400793430707230954848276),(478,1108018014988288175),(479,105565331071029),(483,1080995317242536077),(484,14647129172425581174790),(489,70126146885093315647807548),(491,7674624745370176069774),(492,138548934778933),(493,9408924968811891384480),(494,42540468498610616544949474973264879761),(495,9799082121),(496,97927603583770077453402161),(498,224854020571180),(499,69826572378191),(500,9408924972111030304961),(501,1148557009912471759),(508,9408924971010579005492),(513,1837530776884428881),(516,1026906485068472348),(517,9003056068993060839629),(518,563003284902903825),(523,1139532216055480524),(525,37782621459499023270576132),(534,9408911450314413629510),(541,4095609582160590848076),(547,4686036000755103023157),(553,2576173048440578835925082298351638),(557,1144040757646008425),(560,990910679573102740),(562,1148544363515281623),(564,9261364524272049627284),(571,9408979015306558759095),(572,67625804152854),(573,314474553374970580061811040311),(581,999917878962077846),(583,999917328870719671),(584,981885336094474395),(590,56631157776435),(591,563003285842657312),(596,1040435979809603719),(597,152464613160789033019430487050509177233445),(598,14757823148216879308818),(599,139103322218702),(601,4685896383670841417754),(603,38388006967746843095261249),(604,68177841807444),(607,628949711360505988119847649435),(614,4685981958661636341798),(626,1085491219885859020),(627,1080933736470290519),(628,53332488495121),(629,37480131907821365579317276),(631,9445746396066469290144),(632,1085494519158972589),(633,9408924968811823866001),(635,8080633274370245238932),(636,139103053660317),(646,9445872489157440684189),(647,59380540940373),(648,122106193690957170881167389),(649,4949442797771026957728874957824053),(660,442420),(661,4649007398023202455628),(664,1126023616599310493),(669,77379554494590914934702240),(673,3173222820734921252885),(678,62128917299232),(688,77380587593332633128894628),(689,77078245480485829981446334),(690,1130507972356915350),(700,122408425271983060701405254),(704,9002997515050206601364),(705,76472675441738631404036244),(711,3099219652963989602310),(713,9335174023513430991036),(717,1062977070777794724),(728,468430990793498671),(729,9076694405056833142919),(730,534854477731978015660810477628),(731,9002984003701568995476),(733,74357719601440902302326991),(735,1148550411634614487),(736,77077581330138584218648710),(737,1026939476591665204),(740,508963389520404559),(750,14363033724),(752,1148557009912316124),(754,77380587467212049937047700),(767,15089905070640688439314),(771,9187564039927376830671),(781,9187491979584290922622),(783,88255274455431388474875908),(798,8892375605649576943782),(807,5132024103121295533908185363021988),(808,5111761502975459463507362663669764),(812,4612122903329397538845),(813,85768417288277),(814,38386567995586860485615652),(815,563016480653418504),(823,382836208453320733),(826,70126147101266098096971829),(827,5192918373956085552022920720220375),(843,38387933104204405648506956),(847,1148548762098712766),(849,1153060609405583580),(860,16712114228),(863,16980549684),(865,16443547700),(866,16443416628),(875,8322211925),(877,572019281593229374),(879,4686036000755102965813),(880,77380661434351572800413889),(888,508963388580823108),(891,76473450434696401502257238),(894,120960977658043),(895,9445881502405955821775),(898,38388006967750691788636218),(904,633901773564567415396318699572),(905,314474553042879636692636508204),(906,2515296120857478851923625365831748),(909,1153060608667254972),(911,3210026235790281318447),(913,9408884439714182652111),(914,314470018574778765169786257412),(915,30829859164184106292781062),(918,2576175536109455283082613892792364),(921,77682892848727232232439986),(922,136352327196725),(927,1153061708313116862),(928,47834259185671),(936,1148555360644636767),(942,9445854497302007029976),(945,14905541237433698803765),(952,2576118579078961000193125115068422),(956,436900846605959197),(957,216055242866692),(958,218254266122244),(959,9335174030110769184956),(960,213858904293420),(961,222652312633348),(965,1153060608063275196),(971,3252501),(973,3318037),(974,3350805),(975,3186967),(977,3252503),(978,53332018831392),(979,139104663568468),(980,21104029974474172029588672571012210732),(981,3219739),(982,1148557008301646014),(983,72845898136035275568423069),(984,9335151512112028197038),(985,56631157809239),(989,3318049),(991,3219749),(992,3252517),(994,1139547611097399511),(996,3252519),(998,3350823),(999,216057927548972),(1000,213861052039244),(1001,217707194990636),(1002,216060075294796),(1003,222105241501740),(1004,1013428127953821748),(1005,9261238420729274294334),(1007,14905532220887924064300),(1009,628937616604459443401521553437),(1010,423386197420032007),(1011,37479061866046405432672284),(1013,3350845),(1014,562985691509088288),(1015,15053106167432971141196),(1017,3252549),(1019,3187015),(1020,9335137998564702265396),(1021,3252551),(1022,3285319),(1023,3318087),(1024,292764215503224854),(1025,222657145061452),(1026,217709342736460),(1027,14647120165776485146642),(1028,563017029805154349),(1029,218259904036963),(1030,37783064352511172675223568),(1032,224307217989731),(1035,1148554809278374045),(1036,279805883901555219397194653716),(1037,37480242601799905253621788),(1038,572019281996030039),(1039,7822239228153448603702),(1040,4649011904371877331020),(1043,3318111),(1044,9445872513898264248477),(1049,77380144857964065217847501),(1050,42207978933214922353553953089818779654),(1053,959370085729984564),(1056,21104030004188359786749591658854465580),(1057,508960090381066257),(1060,51133398310982),(1061,9335174029560744943764),(1062,32989040254996),(1063,292763116058705949),(1064,563012082606809105),(1086,314463973945725730219746582572),(1088,57180846399558),(1094,15436030057),(1095,1135033558257049705),(1096,15301812329),(1097,32946770778245046251143196),(1098,309513120482948917892873568300),(1100,9408852906269715611783),(1102,7896161326732369788982),(1115,16710942784),(1122,9335137992516717682876),(1123,74055008477141535223668893),(1131,936844940499099788),(1132,508966138500620305),(1135,9408947481861890392214),(1136,3542202753600629358668),(1138,4686035998007196393489),(1140,1144039658134380649),(1141,131956831363177),(1146,8892375604549931081892),(1147,20605143555348208803257764455995637780),(1150,56631157776466),(1151,69827377741886),(1152,5192928265382676990855906528378902),(1154,69825297276990),(1155,30225359338372845508116486),(1156,1071984270166614182),(1157,572024230469492798),(1158,30226466282644251840389124),(1160,119990057015827849198100484),(1161,563012082607079492),(1162,572017630178107414),(1163,117108525670534),(1164,69827377856604),(1165,468429892758446116),(1166,34088551882774),(1167,1148557009912430812),(1168,1085497268072390708),(1169,563017027993190445),(1170,9408839395470833500310),(1171,1121528813736173783),(1172,38085000668519598985412676),(1173,9076838540037728886919),(1174,1148553160010768507),(1177,9335178533710396661973),(1178,2109625640422907873402265564258310),(1179,9445854497302006997205),(1180,9335097462319832735908),(1181,17114325164),(1182,563017027187785773),(1183,492737616173331054494860558364),(1184,468430992672677956),(1185,68725986926624),(1186,1499200),(1187,524342),(1188,1581176),(1189,983104),(1190,69827377872990),(1191,4685909879624235933725),(1193,314474552710811219017844899869),(1194,9445818456958974992544),(1195,69827377872958),(1196,25995041347460474903633926),(1197,572024229194113079),(1198,572025878461554743),(1199,33854018585813373099032620),(1201,5192928282312324474437675840405664),(1202,30240126828564),(1203,314474553042879642188718202902),(1204,1013398432549085205),(1206,9445872508951536042172),(1207,3320765255823988736044),(1209,77078245457959033134047404),(1210,1148541612990840974),(1211,7305734894393895223431),(1212,468429890140667909),(1213,9445872513898733871156),(1214,77380587606836832189685934),(1215,572019281996005438),(1216,5192928275054083547768540738609174),(1218,121510330744989),(1219,1139543211977056444),(1220,9445872508949925167261),(1221,131956697145449),(1222,117110270566547),(1223,1581110),(1225,140200551833772),(1226,138544975421525),(1227,38387970114800438842490927),(1228,69825498669118),(1229,9335052421375286984858),(1230,9335137992517187469517),(1231,38388006891177951707627582),(1233,38388006967746843095203917),(1234,544997684701659233),(1235,1153054011127627949),(1236,9445602264933595349137),(1237,563017030140600349),(1238,572010484829143110),(1240,33854018585810625662386222),(1241,62568405139633267327172741),(1242,69827377725500),(1243,571992890495352870),(1244,108308875313222),(1245,572025878327337013),(1246,2039862),(1247,14610325736477352624144),(1248,34088551882790),(1252,15436669071),(1254,139100905914420),(1255,8855464076159572877366),(1256,32989040255012),(1257,178676679950412),(1258,9335174032859749687512),(1260,1787975784867209222),(1261,139102919516317),(1262,29017724939481407440912404),(1263,9445872502353861918877),(1265,571992890495377446),(1266,139100905914525),(1267,468430989786751023),(1268,2039860),(1269,3984965149814021595204),(1270,75566866777478066511241399),(1271,62128917299292),(1272,72544035706072435863879734),(1273,76473634987712128990503090),(1274,436895898602479645),(1275,2039872),(1276,869283247157944400),(1277,207992666979528472166406479893),(1278,562985691240636436),(1279,62128917282848),(1282,1787985681679794180),(1283,47834460495901),(1284,8560329705974398378119),(1285,562985691710398496),(1286,77078319244940828349309135),(1287,563017030878896181),(1288,140204578291884),(1290,563017031214440493),(1291,4686036006802416959543),(1292,30240126844950),(1293,55531511914516),(1295,4686035998007666155573),(1296,414377898519330836),(1297,123155771826209),(1298,5172638443557316751253578446143660),(1299,563017031214735452),(1301,9408839379524223475862),(1302,1148536116775272598),(1304,68727664648261),(1306,123149664657425),(1307,495453140528062471),(1309,126459139006569),(1310,702644564997996597),(1311,508963939007643716),(1313,38387379737914290452594750),(1314,103915527053364),(1315,68725651431484),(1316,563000536661000252),(1319,50583239565331),(1320,136904298946775),(1322,56631627538470),(1323,9335151509363719110844),(1324,1148554810285105371),(1325,1000293937535716012892723871773),(1326,70126220757660545743331415),(1327,572025879736918108),(1328,136903559659584),(1331,123154966519841),(1332,8043753310768690602117),(1333,95044101807844200755914526652049112579637614314111020),(1334,1153045214430617745),(1335,3837386685927330865168),(1336,633901773564567340619930181661),(1337,391851654649405462),(1339,126457864577158),(1340,77380661420850671200747726),(1341,105007723020320),(1344,563000534983155732),(1345,562980193548083220),(1346,72845455256526777952116878),(1347,75566940623001156706558099),(1348,1148553160883421371),(1350,9335137995816192155860),(1352,314470925601283958557255327788),(1353,14352138881137014849580),(1355,1148541614467752086),(1356,563017031214342189),(1357,4612122915423690072093),(1358,4169432591650964299855),(1359,4058752127208035762198),(1360,936844940499099784),(1361,631425591586592153365460287678),(1363,69219305198682468769243342),(1364,77077138351537698848776244),(1365,8523409190731657134287),(1367,972895730301067411),(1368,21104030014091880470053096371689832492),(1369,116561924366471),(1370,38387490413869084560539692),(1371,279807698175818434919547650064),(1372,9408884439714383716527),(1373,309519165813135870675143671868),(1374,77380144799411771631329440),(1375,1139547610023649437),(1376,9445818456958974992577),(1377,9445746394416664912029),(1378,563017031214735420),(1379,4990044759106894406200985020563504),(1381,72846303883324159557943441),(1382,468430991934283783),(1383,56631157776406),(1384,10847144912743133528070),(1385,6166110035219378392697363514097697),(1386,8117526762517462917254),(1387,56630687973398),(1388,4612194980716792520757),(1389,802222928558244485494326558790),(1391,8191322743263783526545),(1393,468430992873758767),(1394,38387859393793699971702821),(1395,1031444175731146949),(1396,20937795382504471522075606384950853676),(1397,9445872508950931685428),(1398,906210194384832747672766627910),(1399,16107307089),(1400,1139534415213011092),(1401,139101174472878),(1402,562996688168853533),(1403,68727060734029),(1404,9297978754048064987190),(1406,8855464044823222714428),(1407,1130533264211607716),(1408,21104030033901339171641859110435725358),(1409,9445881518899099713708),(1410,8855464076159304409142),(1412,77380144799410672119767247),(1414,1044961022799544372),(1415,569521334665232169778775949365),(1416,508963939007627272),(1417,382843355748802580),(1419,4169396558455429054545),(1420,1148513574035103796),(1421,2515298598550983041090666382344268),(1422,47832917008403),(1424,572010485097168925),(1425,572010485097603104),(1427,8215282099975579702837564225994828),(1428,1085493419445878836),(1429,140202699579596),(1430,1062976521022120100),(1431,680113367083835445),(1432,140204712845505),(1433,69520577224711166858862737),(1434,9187491975735597891741),(1436,4612154448320481894453),(1437,8117540287063797047348),(1438,14967038156),(1439,38387896282753508818911248),(1440,69822679752751),(1441,1153061708514443439),(1442,6494042131851214160008),(1443,1324114371378864147),(1445,69827377619015),(1447,8560320671284534231176),(1448,8892375604547246407816),(1449,7859159749997756579892),(1450,572025879736918076),(1452,544758907139085345617897300101),(1453,564567156693471044645457993780),(1454,572025879132741702),(1455,68725651234869),(1456,68725651234845),(1457,9408965508355497582782),(1458,14429642884),(1459,69827176046639),(1460,122106193677446371126640672),(1461,508960090381574231),(1462,9445881489759759892637),(1463,77077876478042664596930735),(1464,37480832969669508069965873),(1465,110621398517234025747955790),(1466,4685981958661636489263),(1467,508942496181952557),(1468,68725651152941),(1470,68725651284027),(1471,9408924972110693793856),(1473,3837386691972967055367),(1474,544994935452770340),(1475,468430992672809039),(1477,4381527874628597679117423983648821),(1478,486445941273698372),(1479,468429892825489444),(1480,69825297129531),(1482,572025874367619093),(1483,3837386693624248025165),(1484,544992186538844167),(1485,9003002018100078477460),(1487,314455812589494558115252715524),(1488,1153061708514320556),(1489,572024229395554336),(1490,563007134804353069),(1491,572025876515348512),(1493,37782953708079925550268453),(1496,74357424381469331945603206),(1497,8117535783463230349364),(1498,968378385771675814),(1499,534855082268683806469490794558),(1500,73752924578173869939130501),(1501,468429892288651341),(1502,572024229395554366),(1503,382843356084346909),(1505,117108525670452),(1506,69521425955105634350530710),(1507,3837386693622905561120),(1508,16174760113),(1509,21103766332862303684425424588553699372),(1510,1148550410560610461),(1511,33853944789827131569438764),(1512,69217091170486281784795191),(1513,508960089374457885),(1514,4685864854623414050869),(1515,76473819441645366543835308),(1516,4686031507602916499503),(1518,633899657944392071698770075716),(1519,314465183056012789434441646124),(1520,52232909922372),(1523,792721505079361671),(1524,9445818439365111021713),(1526,562985691240636452),(1527,4685981958661636407358),(1528,572025879065534511),(1529,53331481591837),(1530,604180029024783576819063898120),(1531,563000535318700052),(1534,563017030140698653),(1535,1824027674583752780),(1536,1783495277937418316),(1537,1121517267924459668),(1538,9408961006405808742613),(1539,4612194982366664065072),(1540,1085494519158644788),(1541,1080987069898653895),(1542,563003286044024861),(1543,53332622442513),(1545,563017029201076269),(1546,77077507516135194125549774),(1548,117107988676660),(1549,85771571437601),(1550,633902378359595187678180262094),(1551,70126220951342823417462991),(1552,572025879736934462),(1553,1040453574210543748),(1554,64382863906313925882445969),(1555,1148557009375371469),(1556,72846230222468997331918900),(1558,633902378211949169247122006206),(1559,9408961008055680303320),(1560,468427692862636064),(1561,77380144799408472895103136),(1562,563007134804754509),(1566,57180980633668),(1567,3837386691975785865248),(1569,68726255427661),(1570,69827377635407),(1571,463906499438460975),(1572,76473782561672966346342588),(1574,4612149940872228298812),(1575,311994743623349231121865490508),(1576,7674638256168252850309),(1577,292766964148076561),(1578,1148550411231813822),(1579,38387564205356125449101367),(1580,563012080190595089),(1582,604182749218571719067552497716),(1583,123709890928846),(1584,73752777004220180550238404),(1585,563012082338373661),(1586,76473634920157584555679894),(1587,572019281391902771),(1588,75264524615086170844102863),(1589,631423173033954123608812273836),(1590,8449613206687674122437),(1591,9445872513900143747292),(1593,562985691106353184),(1594,4685981958660294303812),(1595,9445881510652964077758),(1596,508960090515578909),(1599,74357424381469331744276614),(1600,62129319985231),(1602,4612235519711314026504),(1603,1153060607123234868),(1604,572025878327336989),(1606,864795044049289269),(1607,9335178533710127669300),(1608,7084121750183130882103),(1609,77379554359468629979152541),(1611,85767611654165),(1612,468429893161099300),(1613,9335178530960543432861),(1614,55531042127892),(1615,1121530463808921815),(1616,4686017992406457950253),(1617,563012082338471968),(1618,563000535318634528),(1620,131404458352765),(1621,75566940564456010818404530),(1622,9003002018649834406021),(1623,9187469459386929922181),(1624,549493036112338997),(1625,122106193763030708173357100),(1626,9445881516150320775343),(1628,9445881516150925041857),(1629,77077913344508114605703313),(1630,29140346839060),(1631,9445881521099398504670),(1633,7084410015748688412725),(1634,2292169806060692719897391887720452),(1635,292763116192899092),(1636,604179725870752780342490751028),(1637,382841706145816605),(1638,85771907293237),(1639,123616502397244664659222549),(1640,508963937866719277),(1641,9335020892328060756020),(1644,9335178530960543547549),(1646,3689610048812018343940),(1649,4686022491057880162372),(1650,9076770979996205965462),(1651,468429891147636781),(1652,37782510918663762923151413),(1653,571992890830938144),(1654,4686035980413466574877),(1655,9002984002601856114836),(1656,562985691106394148),(1657,46733271146501),(1658,631423777164660360175984369734),(1659,572025879736934494),(1660,77380144830940816575168676),(1661,62129185644621),(1663,9445881507353825247377),(1664,9076798002144061571207),(1665,1121518367436087431),(1666,4686036006804967137335),(1667,9076838537839242788999),(1668,9187577559523157352663),(1669,9335137996365948010660),(1674,4686035998007800373303),(1676,9076798001593970188423),(1677,1153061707440439407),(1678,1085487370991141009),(1680,292764215905853460),(1682,77380587593332631518183569),(1683,138554573168781),(1684,71335183677961896652873934),(1686,571992890830938160),(1687,1153061708849963198),(1688,98531291680774055686422596),(1689,69825498677327),(1690,110621398472192531379150926),(1692,571992890495352854),(1693,571992890495377430),(1694,88517196349520),(1695,508967238012248081),(1698,4686036006805437251688),(1699,72845344589573134576918664),(1700,72846340961463739788607638),(1703,436884902144081949),(1707,572025877320663069),(1708,1067415241073754160),(1709,9445818456959444689053),(1710,118207634522244),(1711,7932955736241568268438),(1716,418865005472260125),(1717,9335178535360133562461),(1718,1148518522240155798),(1719,4169459613798484156433),(1720,2089249138005804045390101610545156),(1723,70126146709437536547643445),(1725,61026586763311),(1726,633893310382759229058416877628),(1728,9408924972660920205478),(1729,38386715538020300621275180),(1731,127008962560183),(1732,4612235519711314026566),(1733,9335137998564367016093),(1734,1842018980395655174),(1738,77380661434359821083853020),(1739,572025878662783005),(1740,563017029805056045),(1743,563000534513369133),(1744,131957436235919),(1745,2535581002712844998079120905904132),(1746,56630687997974),(1748,562985691710226461),(1750,14905541204448148553760),(1752,626473226744648405331644784657),(1753,5071206587893929989214439466221718),(1755,9076870068535266394289),(1756,12483657775),(1757,35738289020960),(1759,572025879535558743),(1760,53332153114644),(1761,572024230267854903),(1762,117112150016204),(1763,5172633493307947778169277663477840),(1764,8449599695888791535749),(1766,269898132273188613892830773280),(1767,1153060607592603709),(1769,314470925453655958923021557792),(1771,140203236122769),(1772,1787976884513071108),(1773,9445746396616225054880),(1774,779210707002597511),(1777,77078356160951921304895701),(1779,1139543210634780829),(1781,9002984002601855524957),(1783,1837521980522930254),(1784,60480052568151),(1785,2109618216107587199033608698953798),(1786,34156213156219589218418733),(1787,9408979023553500029150),(1789,35738087759892),(1792,33539064520742),(1793,495453140528414807),(1794,4169459613796336648237),(1796,4949452701289053749914950640992326),(1799,16980295892),(1800,9445872513899338244253),(1804,631423777755140872551546732710),(1806,38388006963242141405921340),(1808,270246217769164845),(1810,1148557009912447198),(1816,77380144799411770892746909),(1817,508963937866604583),(1820,10256777048639016419346),(1821,4685941425712012869679),(1822,549493036313665555),(1824,38386900045993434027507756),(1825,279803768650386846661162041373),(1826,123709689569425),(1831,34088551882759),(1832,119311306784854),(1833,3763342978061292322820),(1834,127008962683013),(1835,136903760986196),(1836,1108016365720871095),(1837,1819489987679658030),(1838,5152328797761643523430703074508974),(1839,123709488275639),(1840,2140065532221906542598),(1841,508967238012510256),(1842,468430992874053668),(1845,468427693399597124),(1846,1581108),(1847,572013781216305199),(1848,999917878961954963),(1851,574473393843658247406673633301),(1854,9445800424966601416864),(1855,4686022496006420889679),(1860,9445881516150320717996),(1861,9076843046387410722951),(1862,140203907670241),(1864,1783478785128718412),(1866,68725181423645),(1867,1035913684323213340),(1870,117661570228361),(1871,178674532204588),(1872,90719708962869),(1873,1148550411634647206),(1875,626471412470813048267707555908),(1876,9408961008055076266200),(1877,495453140528324659),(1879,28715419661567709145317420),(1880,77380144857964065217446061),(1882,53332622827552),(1884,121502545084448),(1885,53332153065504),(1886,1139534415213011077),(1887,9445872510600199495868),(1889,1010196855121254340687550840876),(1891,5172564151739347282571593406758982),(1894,1315079681447600149),(1897,1842007985816510510),(1899,68726725238869),(1900,71334445664062866655125668),(1902,34156250045217882449068076),(1903,69827377856572),(1904,4169459613796068098093),(1905,572017632124346423),(1906,468418346409451527),(1907,495453140528382039),(1908,9335178530961013309619),(1909,34156176249234388490338350),(1910,571990141984759834),(1911,14942434725584272367692),(1912,563003286044237904),(1913,88255422209552704338296836),(1914,68723436593188),(1915,572024229798355023),(1918,68726255476821),(1919,69825901322327),(1920,33853944789819433645621292),(1922,69826370871355),(1923,344406634034364812913153718494429454237853),(1925,68726724976693),(1926,4021845109568224796722),(1931,563012080190865453),(1933,508967238012370989),(1935,572013781216280623),(1937,3763397025106856566790),(1939,4612235519711716900941),(1941,1819524072808636460),(1942,8449599695888791928980),(1943,572025875709927444),(1944,4949482416688577880360226479358100),(1947,240189082819664412155060797484),(1949,292764215503224849),(1951,8191250689517230866567),(1954,25994192765705135744663556),(1956,436895897461628957),(1960,563012082607030357),(1961,314470925711986937148620578848),(1964,9076838533990616522902),(1965,136904230830134),(1968,68725584339004),(1969,563017030409134125),(1970,50583374045252),(1971,626471413061253009550160543838),(1972,68726725025851),(1977,454899300049461268),(1978,1121517267924459716),(1981,9224371956933029675195),(1985,508966138500735047),(1986,51682885427207),(1988,1139529467276009619),(1991,1148550411634647238),(1992,1085491219885859022),(1996,67102135280663800793243798),(1997,9408695262138332397718),(1998,13429788191944442880044),(1999,1783494178157273166),(2001,77380587377136757713928349),(2004,463918595878346759),(2009,9335097462319832662180),(2013,418870503634346005),(2014,243207025671061508),(2016,12953329760),(2019,237713202851774116047855476780),(2022,192968183365676),(2025,77380144830941916288123055),(2026,53332622712849),(2033,563009333223759925),(2035,563009331411722260),(2037,508960088569397265),(2039,139103053717710),(2043,136352328237109),(2046,16107118697),(2047,4612140935321771057205),(2048,468427692258238472),(2049,88255274473445787856699396),(2052,3837386691973973835783),(2053,37782363340203724858834988),(2059,9335137994716412084388),(2063,37479061866046405432614940),(2070,314473646016437503046470606892),(2071,8191178622027588354190),(2074,626473226745166383067178696836),(2076,9445872502354197463197),(2077,38085258954455229361668140),(2078,140202699505868),(2084,14905478154053499658272),(2085,69826370822199),(2092,77380587606848379209236637),(2097,85768417058849),(2107,508962289404715020),(2108,1044961022799683717),(2114,1819487788119474205),(2117,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2717209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c5be836715d1 0x180c0f080e3098e 0xd7c2c58c3f001e 0x2ecc2bb8bc7068e) (w 0xeb4614850910d6 0x1b44390837b0156 0x4ee32a8069087a 0x20fa0a0c2d10cb1)) (q (w 0x15dc5768ef30f7e 0x37245d9886b068e 0x440348bc30e42 0xfe4574886a83c3) (w 0x130c22e8b7d194a 0xd9c1c0800f03c2 0x1b4439089250926 0x1dc4398655087a))) (q (q (w 0x7861ea80ab00d2 0xae424f8dcd0e15 0x1d0c35486e516a6 0x1fb4007817f018e) (w 0x78406880e31002 0x2ac09d83d50c82 0x250c0a0885d1786 0x1a403b88730da2)) (q (w 0x3c0318be6818f 0x3a09dc39f075a 0x1e402d83fb0702 0x90409d8641083a) (w 0x288c53380c106f6 0x21b444680c70292 0x14409286c510c2 0x16e431886900d2)))) (q (q (q (w 0x144a063c15b0275 0xbf45b186950dca 0x10f41658861123a 0xfcc54b80d1092a) (w 0x21cc03486d1057a 0x1a415e83f31bee 0x37ac38641258da2 0xb2c5b18cf50d2a)) (q (w 0x39c4368873062a 0x125454b843d024a 0xaf41f98df706ce 0x23ac43186d100d2) (w 0x1a424a843d182a 0xe541688aba824b 0x23ac437886d10ba 0x118c26188730fb2))) (q (q (w 0x306436285b7068e 0x1a424a843d1132 0xd9c6fb812510c6 0x125460a82bd07e6) (w 0x1a421e86d100a2 0x9aa092c2a100a3 0x21aa0bfc84d04ba 0xf479686910aee)) (q (w 0xd1c54c817f015a 0x1b442358a3f19ea 0x93412380690892 0xf626d84c3081e) (w 0x11c01e8d3d0289 0x21b41b389c90712 0x130c5cd4047881e 0x1b041b080ad1b46))))) (q (q (q (q (w 0xc84435841b13a2 0x2474007818d061a 0x38c0bfc0dd1432 0xc740238a2d01a2) (w 0x21b4123824d081e 0x1c84430886f10d2 0x23ac028832f00d2 0x6d457f4047824a)) (q (w 0x1a542f9886b0b2e 0x1a7c1a38709144e 0x28fc67a803d16c6 0xc74368836707e6) (w 0x28b4068817e807b 0x9342078d19007a 0x91c437886910da 0x1c840928047131e))) (q (q (w 0xcbc034843d0da2 0x218201ec8eb00a2 0xf424a87570662 0x26ca01ec05100d2) (w 0xa3c028404780aa 0xf60288e6d007a 0x1464e48f3f0711 0x1b82092c14f0281)) (q (w 0x2a426041418e96 0x178c2bd8cab1a52 0x5fe2f985f510d6 0x1b042cb845d1845) (w 0x21ac2f18e550af6 0x371c2f985f502fe 0x1a4207843d0da2 0x3cb4750859c82ff)))) (q (q (q (w 0x15320dac5e315ce 0xf8c7c187dd15a6 0x198c6bd903b0f9e 0x103c2fa8c071e16) (w 0x34a41e781b483c3 0xeb40f0886b0bc6 0x1a9437286f91532 0x168c390817f0d2a)) (q (w 0xf40a08873065e 0x38620a0c86f00d2 0x247450c82fd0316 0x191c1bf849301a2) (w 0x504034843d0da2 0x21a401e83bf10c2 0x13040548caa8283 0x10f436881b50df2))) (q (q (w 0x5fe2bd80690d82 0x22a0a0cffd0281 0x21aa045c6d10d7a 0x317c165817f1716) (w 0x22c439886f10c6 0xf421e84951556 0x22e43080690282 0x13ec63083c10ad1)) (q (w 0x1d5c39e8c770d2a 0x218448e82fd0116 0x10f424a8aab0da2 0x50454b80d1007a) (w 0x294007408b80d2 0x262c1d38e55075a 0x125444c8aab0116 0xf421e846b0282)))))) (q (q (q (q (q (w 0x30c5cd408b80d2 0xe1451f800f068e 0x10f4073849306ce 0x214c7f786d1073e) (w 0x21cc35e86f31b62 0x1a4045803d10de 0xe1412b800e814b 0x1b4407384931f36)) (q (w 0x3c3461e40c3833e 0x3946b6852b048a 0xbf40fa86250cc6 0x157c1648d4f094e) (w 0x288c42e8bd30a9a 0x21cc23b886b014a 0x103c235819f0e42 0x218c434803d10de))) (q (q (w 0x1c0417040a58116 0xa1c24941418dba 0x294323837f03ea 0xf421e86d10282) (w 0x22c14780690116 0x296034808b1cbe 0x3c39b82571b65 0x39c0618a090b7a)) (q (w 0x262c72a86c10af6 0x22c0cf80a50b8e 0x1a401e843d0da2 0xd1c25389288117) (w 0x2e6c2a6855f17a6 0xa2c60c8a2310ba 0x36c44298b6f1a0e 0x21a44378863081e)))) (q (q (q (w 0x1c8423586f31fde 0x1b1401e843d0da2 0x214a052c0690116 0x61c522898515aa) (w 0x21840e6812510ba 0x2dbc6838b0310d2 0xf42d1843d0da2 0x21cc36e877500d2)) (q (w 0x21bc431808b014a 0x30640bd826e814b 0x2dbc68c893b139a 0x171435287390eea) (w 0x9f414082450316 0x7d424982fd01a2 0x2184052864706fe 0xf421e86d10dba))) (q (q (w 0x39b4034808b0d8a 0x4c404440a58116 0x2aac62e40c380ba 0x1b1421e84951132) (w 0x94c745800e8263 0x167457386f91956 0x39540c0857b0e46 0x4c405285c71316)) (q (w 0xf404586c5064e 0xf6034843d0da2 0x2172045c3d50759 0x1cf437282a11356) (w 0x1b443aa831d179a 0x29602d8869007a 0x2fb409281ad13f9 0x8147fb413190c6))))) (q (q (q (q (w 0x29601e86dd014a 0x16e0528e6d00b5 0x2a8c34f83bd1421 0x4ac1d641418c76) (w 0x6143568aa30e46 0xdec522800f16a6 0x3064092885d0156 0x1b4421e8d0710c6)) (q (w 0x72c0bd887300d2 0xe2c31d86d11512 0x29402d85e7040a 0x21a4034803d00ee) (w 0x159483c80e680b7 0x190c0cb89730d3e 0x16aa052c5ed0392 0x95431287330aea))) (q (q (w 0x29450881cb0e86 0x10f436889931d12 0x8cc03486c1007a 0x15dc47386c10bda) (w 0x1dc4778ec70aea 0x123c1b38329007a 0x1de034843d01ca 0x97c2c28ec710d9)) (q (w 0x9743758f0b0032 0x7cc639830f1dea 0x1c84165833d0672 0x25140a4832904e2) (w 0x5141b3803d0caa 0x1a421e848f1392 0x16c03b80e50652 0x1de02d803d03da)))) (q (q (q (w 0x3a8c44840a5911a 0xf403b80a5033e 0x16e02d832700b6 0x25542df81351859) (w 0xf402d8753152e 0x2ee201ec0690da2 0x49442e405b8d82 0x2b9c796407790c6)) (q (w 0xf62a4803c814b 0x5ee2e38a091119 0x2f3a0bfcbff0a99 0x222a0c2c9191b32) (w 0x61e45f88cd1e92 0x21720d6c1b11199 0x134c26a887313b6 0x2194437840f0abe))) (q (q (w 0xa3c3778b0e8363 0x269458d8eeb0afe 0x103c436862716ea 0x193a0dac03d10ea) (w 0xd3c43585e30306 0xdfc6118d31068e 0x1fec43181b50b46 0x13444398c011ea6)) (q (w 0x157c28b84a709a6 0x219443a84a30a9a 0xf423586dd081e 0x3b4a0e4c3d50a9e) (w 0x3cac19c833b03e2 0x72443741e18532 0x157c32d88648393 0xeb20f6c86f081e))))))) (q (q (q (q (q (q (w 0x21d20d8c1b10392 0x15ec49c41c9807a 0x4b443580250bc6 0x308c6988067069e) (w 0x5740da82ef0b46 0x134c251886310e6 0x145c2a7846b0dba 0x157c261851b0a42)) (q (w 0x30043fd8f53081e 0x6c41d781c90a9a 0x169471e406790ca 0x19e033886e8363) (w 0x7b20dac65b0abd 0x1a2459f406780ce 0xd3c19d82192006 0x3cac15d8e5b06a2))) (q (q (w 0x78414c80a11a62 0x1e9459183a5199e 0x6c40c941e18abe 0x38048258e391c9e) (w 0xb6c6c181c10dde 0x91c4b2884d03aa 0x70618282208363 0x2b7c738805d001d)) (q (w 0x7040ad802d10c2 0x10442a888530792 0x145c23581e107fa 0x1fec3e08bff0a42) (w 0x6c2016c7a51802 0xe942af8ccf09a6 0x3e8a02ec7a51646 0xbf43b188730ec2)))) (q (q (q (w 0x218402e85510442 0x218c11f815d051e 0x1e8c3e487e9005a 0x14842518c0117fe) (w 0x19542a7846b0dba 0x7243d2810300ce 0x200c5b48bde805b 0x2dcc1b9900880bb)) (q (w 0x73c13186890d1a 0xa6419e8d8d089e 0xe942ad805d058e 0x15741ff8803108a) (w 0x213202ec7a51646 0x290a0d8c965203e 0x17cc43582fd069e 0xbbc6c5896d02ce))) (q (q (w 0x218c42988730ec2 0xffc261880d00ba 0xb42ae855b0822 0xb60e480670caa) (w 0x1763be80932005 0x2192033c32b0119 0x351c033402d805a 0x187c189406782b6)) (q (w 0x23605c8a1b1442 0x14843738b390309 0x23442e41678a36 0x6d42a883c90002) (w 0x1e944018c010f86 0xb40e4851b0a42 0x2343bc885c811b 0x19a016c865005a))))) (q (q (q (q (w 0x19e1208d471a3a 0xae419a8d590e35 0x4f440c8cb2811b 0x21320c2c803011a) (w 0x150c49a8d7b0e4e 0x278c18280350e62 0x2e441238d390cba 0x9946338184836b)) (q (w 0x1dcc0468cf3198a 0xcbc2a786dd10de 0x155c2618a1f10e6 0x154c5c884d1098a) (w 0x3c1b38aae811b 0x13402980550736 0x6d4430808d00ce 0x52401e85570aa6))) (q (q (w 0x21cc4ed8a6708d6 0x302a046c54f143e 0x7140e3836d0a1a 0x39c456f848b07be) (w 0x1dcc20785590a2e 0x153c01e86dd10de 0x35241a387ae830b 0x179c0cf83990846)) (q (w 0x31fc1b384f9075a 0x3c2228aaf19ca 0x19c026805300aa 0x21841a086d9030a) (w 0x276c0468d330382 0x287c2518a6710e6 0x153c23586dd065e 0x23601681c90292)))) (q (q (q (w 0x21344b281d505b5 0x2c420c2c7eb199e 0x2adc0d88081089e 0x1b6c316830b0cce) (w 0x154c0f284d30aae 0xc2c6bd87308383 0x2041a48b10838f 0x3c6c3338ab71b06)) (q (w 0x34c20f0c3090616 0x1d8c58083490ffe 0xc2c69981671672 0x3e46f383ac82cf) (w 0xf540e0812710de 0x6140d88def015a 0xbbc4a381e5038e 0x155c2a984d310e6))) (q (q (w 0x218c08181490986 0xbbc4da8872830b 0x1ca40f041c18572 0x103c2ac851b0442) (w 0x1d8443941e19a66 0x88417e8167068a 0x21bc69981490aaa 0x1f5407684b282cf)) (q (w 0x10140a987b50f56 0x59c2ac81e50822 0x251c0f0886f047e 0x6145278d330382) (w 0x11ac0e4808d10c6 0x1dea046c103005a 0x150c3d08457003a 0x293c1238e4f1c72)))))) (q (q (q (q (q (w 0x6165bb8f2281db 0x3bb4485809b05d5 0xd418286ef0576 0x26e1238d3913c6) (w 0x1ffc40885871a61 0x1f2c3e6869104ce 0xbac0c9809f0126 0x91c377904b0c4e)) (q (w 0x23443241c19c66 0x1cac18b8730811b 0x234831894683db 0x154c07641f1805a) (w 0xcbc0c38305036a 0x234016803d08d6 0x35a442e418783e2 0x6d6016808d03e2))) (q (q (w 0x115c21882d310f9 0x2e44fa82090442 0x59a0f9c8791a66 0x21341d8823d0572) (w 0x325c42e8c1b03c2 0x11ac0e481b503e6 0x61c0f8808d005a 0xecc439402d90ca)) (q (w 0x67c0728d771a92 0x223444889470af6 0xb42e388611ffa 0x1aec3058f06811b) (w 0x1b542bd88fb151a 0x116c19288e919d2 0xb42e3803d08d6 0x1b5441a4167811a)))) (q (q (q (w 0x1dcc475831f0f16 0x61e2e3803d0dba 0x1aec3058a571a15 0x6d62e38a3b111e) (w 0x7ec19d855303d9 0x6d42d18f231682 0x75415c82bb030e 0x1974261884d02de)) (q (w 0x278c72780ed0a86 0x11ac0b38305143e 0xcbc046802d0a9e 0x1d8411740ed90c6) (w 0x166a0b3c89110e6 0x145c1518c230306 0x22442ec83b502ba 0x134c48c85f30946))) (q (q (w 0x195444681670e02 0x1b740e480ed1ffa 0x3b601685c70a9e 0x3a5c4448bd10471) (w 0x332c50f83770812 0xd1c0b78fb282cf 0x3a5422b8965063e 0xddc2bd84d50172)) (q (w 0x61e2e388eb1316 0x3a54154860b111d 0x28ec74b84d50172 0x19bc43c40b98b8e) (w 0x8e454687b102de 0x15ec1de88730d76 0x91c0c380b91122 0x365c42e416782ce))))) (q (q (q (q (w 0x1b5423581c902ce 0x91c07681870172 0xb6432802d011a 0x1e45428547205d) (w 0x2360ad80e5083a 0x3b4a05cc29110e1 0x4f439883370c5e 0x134426286db1bde)) (q (w 0x1b6c6e940ed8aa6 0x103c7a9855c82cf 0x21d42a485e0830f 0x78643884c3036b) (w 0x59e26884c502cd 0x59c2a981e501d9 0x59e4de88a881db 0xc140b340ed81da))) (q (q (w 0x21bc05c81e101da 0x90c0aa891e81db 0x2624045896e82ab 0x19a045c2b9058e) (w 0x3afc045406782b6 0x41640f782b90576 0x1914157408b99d6 0x22c5338d25075a)) (q (w 0x1d6482c854f13b6 0x55443088750d66 0x1d6482c8291045a 0x311a045c5f10d66) (w 0x22c4384155848e 0x130c26284d101da 0x3b63548ee88117 0x1a94322840b0759)))) (q (q (q (w 0x21b20b3c6830cf6 0x309c59541e18ba2 0x31a0f6c6d11bc6 0x2364c68241011a) (w 0x1b8a063cc0f10b5 0x11ac3ac85f11cae 0x21c4365808b0f4e 0x22e045886483e3)) (q (w 0x189c1488ee310c1 0x6d428b800b10da 0x7c404580a310de 0x3972045c4c310e2) (w 0xbf42b28197035e 0x6be2be8a870672 0x1a943298c8d1891 0x6d62f68d2902ae))) (q (q (w 0x6ba0f8c05312ed 0x221c164832f036a 0x67c53d8bb4835f 0x7c40078257035e) (w 0x1844211824100be 0x151c23e8481018e 0x145c59e847f0a82 0x23e44a788a9029e)) (q (w 0x6be44382c903da 0xad40e581971abd 0x3cac0a381cd0922 0xb242be833905fa) (w 0x22a407286d9029e 0xf5440183ab110e 0x8dc0b6902e828f 0x182c0ab41b58482)))))))) (q (q (q (q (q (q (q (w 0xe2453b83f3028e 0x51e454848f1392 0x22417e816d00a1 0x422c1b283cd0672) (w 0x53c164854f065e 0x1c72028c9c9110e 0x2d4437a86fd05f2 0x1442f6860b014a)) (q (w 0x34640ce80411736 0x6d40a38009199a 0x39436c854f1392 0xcbc4a788a9091e) (w 0x7b447c843d0592 0x95c5da4009910e 0x108c02f82fd001e 0x36b2020c0c70672))) (q (q (w 0x154061405197fe 0x3b4007867303ce 0x2ed44cd82571212 0x10417e83ad00fe) (w 0x184c02880c70672 0xdfc6a481cd046e 0x242f3819f1a0e 0x6bc36c80e5091e)) (q (w 0x53c164894f1152 0x7b447c832f087a 0x18440204009910e 0x2ec428b8b3d033e) (w 0x253c45486d91ce2 0x118c5b28ccd019e 0x53c1648009195a 0x221c0f688f9087a)))) (q (q (q (w 0x1062358e508013 0x32b42318a3d11bd 0x10f447c86d10082 0x1467a98c788083) (w 0x244798041029e 0x132446587a7110e 0x130c44384d509b2 0x14fc09b40098116)) (q (w 0x106121891f0bc2 0x196c43d82c90fc6 0x1562618291103e 0x2cac113861d1985) (w 0x247c2f081d70e8a 0x17e35986cb0016 0x13444428a23030d 0x17c0d6854f09aa))) (q (q (w 0x1fe261832f00aa 0x23240a784d900a1 0x17c0d6807f10f6 0x22c19784c300aa) (w 0x33345d840518012 0x300c6578055947a 0x14402fc43d092e 0x22c004800b0d96)) (q (w 0x21344f840098986 0x151c2a08ae70522 0x3dd41a380a30016 0x130c1658c03015a) (w 0x134c432405190e6 0x21cc004887100a2 0x27f445640518012 0x300c60280ad0522))))) (q (q (q (q (w 0x14426188650be2 0x2182028c4d310e2 0x28c28b829112b6 0x130c02888650dce) (w 0x166a028c4d310e2 0x8dc307817d1db2 0x24028887280ff 0x1462a38c6c8013)) (q (w 0x17e365800b00bd 0x2b0a044ca511f21 0x1d9452883ad083e 0x29e2045c4990c0e) (w 0x14d42b486ff0cee 0x2eda051c74f14b2 0x23a061c305165e 0x3d41ef800f004a))) (q (q (w 0x56c0ac812917ce 0x18411a82f7038a 0x1860048868804b 0x3414430408f957e) (w 0x21b4148808b10de 0x126430d408b8016 0x126400580a2818f 0x18404580c68147)) (q (w 0x186261808f10e6 0x3d6a02fc05f10c9 0x325c43f82c9109a 0x15a463480888117) (w 0x12643a785350146 0x23e06188608113 0x171c43a886d10de 0x21cc4ea87c50522)))) (q (q (q (w 0x22424c86cb0016 0x21da051c4c30116 0x1384445829105ca 0x21da063c4c30112) (w 0x31c4428d050522 0x28c27088831116 0x130c02f808b0112 0x26030800b0012)) (q (w 0x23143af812112a9 0x24438405f95e2 0x2ccc06f83de8013 0x18656f823506da) (w 0xeb2044c053001d 0x57c1ed87531ab6 0x20c58483ac8117 0x27da041c75f133a))) (q (q (w 0x182c0b340098012 0x8ac5a240a398de 0x33e4ca8864818f 0x3a06fcda10e7d) (w 0x28a076c9171b92 0x2443840f58dea 0x4a672a800e8013 0x4de21e86d51a0e)) (q (w 0x2a9a0a3c6d51a0d 0x124a0abc52d0a66 0x3e434e813f1392 0x149a0b3c4430a62) (w 0x38cc100416d86d6 0x27fa0c3c30b03f2 0xb543e9419d8012 0x27944be41ad8586)))))) (q (q (q (q (q (w 0x2b7c2a3813b0456 0x142c35e89db004a 0x276c046402582b6 0x14dc56f408d8d7a) (w 0x13f40ab80828277 0x1d7c1564083892a 0x253a0d7c50500be 0x2d47a241b58592)) (q (w 0x21920ebc247015e 0x63a0f3c871092e 0x218418289e3031a 0x2c436846b0522) (w 0x7b61828542831f 0x63c0f8ca1b137a 0x21c400481e708d6 0x63e43889f710ea))) (q (q (w 0xf720cec19d10dd 0x218c5118a670a92 0x2c37987451662 0x218a0f3c1490d96) (w 0x21ac2f782971aee 0x6740f38873051a 0x1264235886f1cae 0x1264434818f10e2)) (q (w 0x17bc3ae418f90e2 0x23e05c808e83e7 0x252443181e1031e 0x2c436886f10ea) (w 0x32402d41f590e2 0x21c40f3819c83f3 0x35720cec1f50a9e 0x2b9c5958ce51a06)))) (q (q (q (w 0x2b402d820f19de 0x21cc365843d17ee 0x17bc4a586750d6a 0x63c0fa84650012) (w 0x67443988710016 0xa5c56c886280b7 0x21cc02d81e790d6 0x21c4004886f033a)) (q (w 0x21d40f0808e80b7 0xa5c005886d10c6 0xdc2047c871031e 0x21a415887ad026a) (w 0x2c359886f011e 0x23e02d818f10e2 0x21a43a781f303cd 0x21cc0fa886f0d96))) (q (q (w 0x63c4388009011e 0x348442e405b80b6 0x100c4d1408f8686 0x30ba09ac51b17fe) (w 0x26ec439412f825e 0x13e20c7c4970f8a 0x28c5338683083a 0xae44f28ceb045a)) (q (w 0x276c3ac877f0c16 0x17ac50f808f10e6 0x219449388690d6a 0x23e43a818f137a) (w 0x63c432846b03e1 0x24047887510d6 0x23e4a5805b10e2 0x4ba051c5f11809))))) (q (q (q (q (w 0x4be3a6800b0932 0x13e415c834304c9 0x28c12180410efe 0x63e1488861048e) (w 0x21940c78d7710e5 0x286a0c7c5f10146 0x90c02084f90686 0xd3c524404190ca)) (q (w 0x21ac02088730596 0x1060518865031e 0x10443485f1025d 0x21c4004894b011e) (w 0x2a425f400980b6 0x1cfc32482de8083 0x1b3c3ab816b12c6 0x1a54234405b863a))) (q (q (w 0x28e3238984811f 0x324a054c5f31659 0xe1a097c7691fa6 0x16f448485b30d4a) (w 0xdec045418f9b02 0x224c385408b89fe 0x35220cec6e7136a 0x180438741e7833e)) (q (w 0x7d62618cba83e3 0x199c56d862913a5 0x15c07541fb8cd2 0x15e0398be7027e) (w 0x3ae4b786eb17f9 0x166a100c9fd0dad 0x5f430781a91566 0x361a0d4c5ed16a2)))) (q (q (q (w 0x33e4108420586ce 0x219c273886c8413 0x21d4438800b0012 0x1bcc3a8420f90d2) (w 0x1782108c40f0aba 0x218a10cc40f1d72 0x84410c851718f2 0x83e107887110de)) (q (w 0x21c4107814f13ed 0x219a107c86910ba 0x318c43142118012 0x83c438829710e6) (w 0x83e434885d10de 0x298210cc6870e15 0x33fa10dc8710012 0xc7406f42219c8a))) (q (q (w 0x37e06889750a7a 0x89e31382771841 0x21d2116c00b10d9 0x5340f986c718ae) (w 0x17443ad849b10c2 0x8b41b78e0f045a 0x24433887110e6 0x8b468289bc8467)) (q (w 0x31641108852847b 0x8f443a874f14b2 0x281c43242218936 0x83c43882330442) (w 0x2e400488671296 0x6ea107c85d10de 0x8862f789df0456 0x31c03a83c70429))))))) (q (q (q (q (q (q (w 0x24ec07b81cb0456 0x56c6ee807302b6 0x142c2f0887480eb 0xf4446b8a66818f) (w 0xdec2a583ad078a 0x20a4285891f0292 0x157443a86f30e8a 0x103c40e80c70a2e)) (q (w 0x21c41078867045a 0x21cc4a5800910d2 0x31c00485dc818f 0x48414140c790de) (w 0xf7c11040f7836e 0x384459a842b0b2a 0x1a843518ddb0ae6 0x7cc09081990d3a))) (q (q (w 0x141407b85932072 0x245c24d8f890eb6 0x21cc70788731096 0x83c4388009018e) (w 0x17441b78226818f 0x48615c8b6c81ef 0x7840638ca31be5 0x219c116836f0016)) (q (w 0x21a4224840f10e2 0xdbc6f941998012 0x6dc2fd8fe2836f 0x31c0cc8553081e) (w 0x784224894b045a 0x2443388690016 0xbfc430419990e2 0xcf409e80b90672)))) (q (q (q (w 0x252c165851d0a32 0x15dc06389130696 0x21a44388867045a 0x3f8a0dbc1990012) (w 0x6640db85f50aa6 0x66606388691296 0xd6c3f88a9d0fa1 0x135c2078ef106de)) (q (w 0x2c0f0886d13de 0x21a443381990892 0x6de43880c70012 0x20144018dd9023d) (w 0x21842e48353048e 0x2e42bb89130286 0x135c2078ef1036e 0x2c436894b13de))) (q (q (w 0x2443488670332 0x47e4378871018e 0xa5c07b8817117d 0x47c43880c7116e) (w 0x2e444d821b041e 0x21d205cc871052e 0x2c4368d05102e 0x83c43880b9137a)) (q (w 0x2e6437811f018e 0x2b5a07bc22d10e1 0xe946e08d8d1dca 0x23f41a485190a3a) (w 0x219421784d31eca 0x2e42e8836f081e 0x244338869018e 0x367c1bc411f81ee))))) (q (q (q (q (w 0x3ea46c6883d1ffe 0x50e165842f048e 0x219208fc11f10dd 0x8f44a540b98172) (w 0x102a0ccc871018e 0xf5460e83ad0d4a 0x6de2618f9f0ade 0x17bc0db8e771ec9)) (q (w 0x2964363800b0d6a 0x14f43a789fd13b2 0x6de2178fa902be 0x21ac7a885c91f3d) (w 0x21d44fe89d9036e 0x8b44de842f1f52 0x47c4a582110172 0x664438820f018e))) (q (q (w 0x1a9468540b990de 0x3ac45d040c798de 0x31ba08fcae70c82 0x190420b40f581ea) (w 0x1b1c35b8e251b2a 0x2af41d64199984e 0x126c61984ef0a76 0x7863b2815f036f)) (q (w 0xa44430851f0051 0x252c07b887110ea 0x37ca014c00910ce 0xfac81e40f78aa2) (w 0x2e43a68c270332 0x26e42cd419990e2 0x269c0be860f07fa 0x7c407541f386de)))) (q (q (q (w 0x260453940eb89b6 0x24433836f137a 0x2e4014822d0e9a 0x55407541f190e2) (w 0x34c06a80d70596 0xb2c0f9886b03e2 0x8b44de819910e6 0x1d342f8800910ce)) (q (w 0x21c405c80291296 0x15c00740eb839a 0x4cc09c80fd09b6 0x1304214906310ba) (w 0x1a94320837b1a5e 0x11741b0811f08b2 0x23d42cd85990cf6 0x21ac4d3817d0c1e))) (q (q (w 0x2c0c11b80eb0b9a 0x145c28c851d1686 0xb2c35b8c2f0d8e 0x8b42a7819910e6) (w 0x1d342f8800910ce 0x21c405c80291296 0x24567886680af 0x34c06a80d681d7)) (q (w 0x15c60682cb01d6 0x252c4de819910e6 0x21c40048867045a 0x313a014c8650052) (w 0x53202bc5190a3a 0x217467688731266 0x21840db81e10292 0x3aa434e86cd10ea)))))) (q (q (q (q (q (w 0x17c414b8863126e 0x126c35b80b90eca 0xa4438800910d2 0x50c100402990ca) (w 0x2c436829710c6 0x134c05c865510e2 0xa400488670dae 0x166a06ac871137a)) (q (w 0x183c0d482090042 0x2d0c581823702fa 0x2174363853d1ab6 0x9c45ea8af510ea) (w 0x17c43b2842f0892 0x2c05c80d510d2 0xa436b894b10e2 0x21c44de800910ce))) (q (q (w 0x10c01d81ba8043 0x13cc09f807d03c6 0xeb45818bc901f2 0x28347188b431456) (w 0x25a464b853d0d8e 0x2f541008875015a 0x252c2f88765050a 0x219c0108da501a2)) (q (w 0x2406a886910da 0xa4438800b0172 0xe0a004c871137a 0x24448340218596) (w 0x19a409b8033039e 0x17cc0288b11147e 0x1b042ce8599068e 0x21ac20785e30af6)))) (q (q (q (w 0x3ff4437886d10d2 0x5bc12386dd0942 0x118a014c00913a2 0x15ec3608c1f1fde) (w 0x21b443588730bc6 0x2b40148867087a 0x3b7a014c24704ca 0x21b443a886b0152)) (q (w 0x27440b780290077 0xa401d84b88053 0x244e8816f0892 0xbac13f8a188053) (w 0x2bc5888a3f0066 0x8945ff87e08087 0x130c317884313de 0x162423389a50cd2))) (q (q (w 0x2402183470696 0x5cc20780ad0032 0x2547768f228087 0xcc1768059049e) (w 0xd1c5888a3f1d4e 0x2174177850b08ce 0x219c35e843d0086 0x5cc5aa84b910e6)) (q (w 0x21a443a88630052 0x640568ffd10de 0x2412389d104ca 0x24ac07640298892) (w 0x142c2c1806f014a 0x13dc2bd85e30766 0x26a403540338daa 0x49c09183110a12))))) (q (q (q (q (w 0xcc3b580411e62 0x2436e843d0daa 0x1b042bd8e550bc6 0x6b425c8d308083) (w 0x1fdc4d2862f0c5a 0x1ef43e085f3068e 0x5bc0bc85990b3a 0x178c004840f19a2)) (q (w 0x10e436886b0af6 0x14608d81130abd 0x21cc433815d0065 0x219a019c4490972) (w 0x10405f8691086e 0x6b40ae87971016 0x217401986e705da 0x10c4b280ad00a2))) (q (q (w 0x91c138886b0d82 0x21d443682b90892 0x21a4437824d081e 0x5fa019c0091ffa) (w 0x41dc5ff404197e6 0x10408c811713de 0x91c6bd81868087 0x10e021908480d7)) (q (w 0x135c2638e7f1005 0xb0c52f85f50fae 0x393c0e0406f8dce 0xa7414f8e010db6) (w 0x10c03784b90fce 0x103c668803300d6 0x21bc434887510c6 0x2422480291ffa)))) (q (q (q (w 0x1c01688668053 0xa47fe886910ca 0x393c0c240298012 0xc1404d89e300d6) (w 0x21bc4348875081e 0xa600480291ffa 0x174c6bd89e71cc5 0x74477040338012)) (q (w 0xbbc35e8f6680fb 0x21744398bff0a16 0x5e40578b550bee 0x17cc12389d104ca) (w 0x1bc02188f68137 0x934123826702f2 0x33da021c7d30f82 0x1443f3406f826a))) (q (q (w 0x934431809b0086 0x1f4c3e087d70cc6 0x10e825840f1e36 0x266436d8eeb00b9) (w 0x1bc02183051a72 0x1f5c1f287c10efa 0x28dc825802d0fa6 0xcc4338f1b0cc6)) (q (w 0x2074207824d0c4e 0x174c437886910ea 0xa600482470052 0xce31685210e55) (w 0x14843ff83b71a61 0x263401240439ea6 0x1460148946804b 0x6f42af851f0085))))))))) (q (q (q (q (q (q (q (q (w 0xb2021c40f0a9a 0x2401b8867004a 0xcc0df403790d2 0x135c263811d1532) (w 0xb2c4da86e7088e 0x418c533803710e6 0x14419787730086 0x21a443786dd10da)) (q (w 0x21d47fe802910c2 0x10442e40338012 0x1bc439802520c6 0x1dcc3eb83e510a6) (w 0x251c1978f051ade 0x2dd44338f1b005a 0x103c019881d0c4e 0x21bc434887510c2))) (q (q (w 0x2436e80291ffa 0x394179848e804b 0xce35784a88053 0x23a01bc02d0011) (w 0xdec5518075122e 0x117c01989168083 0x1a6c254403388c2 0xce2308033122e)) (q (w 0x10639f80a30081 0xcc00783c1010d 0x2404567403380c6 0x9340f4404386de) (w 0x1c84431828f10c2 0x136c2a689431d22 0x3ff4437840f0abe 0x112401e88670972)))) (q (q (q (w 0x21a4004802500d2 0x1cf4056808e80a3 0x41243ba80a105fa 0x200c028832f0596) (w 0x157c28b85190986 0x12844a1854d1d76 0x21a4437840f0dba 0x1a422484b9003e)) (q (w 0x1b3c004803d10ce 0x19a2028c02510da 0x2d7c6cf85fb043a 0x44403d85531d22) (w 0x2a6c0f487b702a6 0x251c2078247049a 0x12e4434886f0e42 0xf443380690892))) (q (q (w 0x1440048ffd004a 0x11245c582e680bb 0xcc1d640638596 0x1042a5898514d2) (w 0xc540cf898d07be 0x1dd41bd806310c2 0xcbc0928a2314ce 0x1284028814900ba)) (q (w 0x7c434886f0dba 0x219c03484490972 0x247fe8025007a 0x131c5b5403390da) (w 0xf845d287de8083 0x7ec48687f315c6 0xe6c00b88051006 0xd45378e60802f))))) (q (q (q (q (w 0x18ac5bc80810b5e 0x198c334868508f2 0x17ec6518d8916be 0x1bc41cd801709ae) (w 0x1040198a9d06de 0x21a4433840f0972 0xf42248ffd10de 0x5e004802500d2)) (q (w 0x1ac0e386ed162d 0x1a5c4bf4025932e 0x2f644cb8401080e 0x9a2019c5db16ea) (w 0xd60048cbd15ca 0x370c5f786ed02d9 0x16b2020c627060a 0xd201cc5ab0072))) (q (q (w 0x16a01ac62700fa 0x8d45a740518a7a 0x34032843f18d6 0x170455c86471d3a) (w 0x39542f18e591b0e 0x67c367857b0d82 0x23fc4af8956801b 0x1844ed8e4480b7)) (q (w 0x255a02ec1690a6e 0x3cbc55a896f0b62 0x174c1ba8eff16ba 0x186004825d06de) (w 0x308a031c2b3131d 0x13fc24a843d16b2 0x36456840658a6e 0x106c035c0030002)))) (q (q (q (w 0x5c03288650056 0x2174123886710da 0x1f243d182b91506 0x5ac437884d035a) (w 0x1b9c54182ed10ba 0x1be4c7801700c6 0x1a4456884710731 0x202c000801d002a)) (q (w 0x1f244b282470836 0x9f203ac84d035a 0x25e46ec82590e52 0x213417681ad00ea) (w 0x24373824708f6 0x247fe806f131e 0x1be00b806310de 0x14616b805110b9))) (q (q (w 0x21d41478861109a 0x5c031886d00de 0x10f4360851280df 0x21741a182d7092a) (w 0x2401e88750dce 0x1ef4549854280f7 0x6401d817910ca 0xf443a89d102de)) (q (w 0x2a4203ec00910ce 0x10c4226896f187a 0x202c4328cb115ee 0xae416181ad00ca) (w 0x3ff4435807b00fa 0x263c1768a9900de 0x21d4373886f10da 0x18c0048867007a)))))) (q (q (q (q (q (w 0x217203dc01702ca 0xb1415c886500ca 0x59403d8b550056 0x219c01e887510da) (w 0x21bc004801700c6 0x27440b7803a8057 0x10d4642824a8077 0x202c05f86910026)) (q (w 0xb5c16181ad0f2e 0x9243e38b470076 0x274432806f0a9e 0x21bc54c83e70e42) (w 0x3ff401582ed048e 0x5c03186e70012 0x7472089108077 0x9840d68591171e))) (q (q (w 0x2d542fa8a5f0586 0x2a6403782ed0076 0xac00b80630dce 0x263c43780091ffa) (w 0x1b3c29e825a8057 0x144385403b840e 0xec43585f5125a 0x21d43678757063a)) (q (w 0x21bc00b80630056 0x94004402b90da 0x25425880ee804b 0x1f1c4268339020a) (w 0x64c15d8eed1722 0x2ddc72780251e46 0x9612389b7060a 0x24e404b864b0759)))) (q (q (q (w 0x178c72c86bb13e6 0x5bc0cf86d50af6 0xf41328269048a 0x4ec42e403b8012) (w 0x34fc429803b0592 0x178c72c83b30c4a 0x1b544378ffd0af6 0xac43188730012)) (q (w 0x206a01dc01710da 0x10c45df845718ea 0x21ac64e834f19f6 0x21bc7fe854f0076) (w 0x2194004803d10ea 0x5c01588631cbe 0x34fc09d88528077 0x178c72c83b30c4a))) (q (q (w 0x1b544378ffd0af6 0x21b401588630012 0x71409d4051802e 0x2b1a032c50502b2) (w 0x19457788530446 0x21bc0af80e501e6 0x21ac1a785050daa 0xec1a180ad00a2)) (q (w 0x21840cf8e5f10ca 0x5c2a78873004a 0xac431886d1ffa 0x219c01e887510de) (w 0x25a401040258012 0x25c1098865028a 0x178c72c85371cbe 0x21ac072819f0af6))))) (q (q (q (q (w 0x1b7c5aa82fd10c2 0x21d401282cb088e 0x5c433803d0daa 0x21bc015886310da) (w 0x81442040218012 0x2854430886b0bf6 0x2d5476f811d0602 0x3ff422386e70dbe)) (q (w 0xb2c004886f10da 0x218c01081dd10e6 0x3da432840258056 0x2cb42ce85f30796) (w 0x21ac2bd85e30d82 0x1c7c0b780190346 0x21b443789fd17da 0xee0ee88730596))) (q (q (w 0x17d40b78b2d10d5 0xb2c7f382690be6 0x189469f885280a3 0x1b3c4378e59001a) (w 0x1994200813c801b 0x18942b140658cc6 0x3da437286e900ca 0x17d456285b50696)) (q (w 0x2b4006886b15fa 0xec430831500a2 0xb2c01288750d9e 0x77404e887310ca) (w 0xac431802108d6 0x247fe801710da 0x209c020400d90de 0xc146fa87d712fe)))) (q (q (q (w 0x3c142a78247188e 0x3ff400b806310c6 0x219c01e88750c4e 0x86006886f0012) (w 0x1b6475e80e718c9 0x1a344cb8038804b 0x2172015c6270d12 0xd40158cc700ba)) (q (w 0x3c1443985a30a9e 0x189c7fe806310c6 0x21bc004803d10ea 0x17464b402b90c2) (w 0x218401288650056 0x21cc2d1886b0042 0x18c4318d3f10a6 0xf443a8627002e))) (q (q (w 0x21bc7fe800d10ce 0x2e5c43240218012 0x125434386ed1006 0x311c0618dc30fae) (w 0x32843138f05048e 0x96004803d10ea 0x320401280330071 0x3c140108ca10aee)) (q (w 0x5c2a7806310c6 0xf443a86271ffa 0x34437800910ce 0x3c0fc885c8043) (w 0x144c07180dd05ae 0x125421e86c1178a 0x2401e88750dce 0x27740c8884c804b))))))) (q (q (q (q (q (q (w 0x3f04012886513b2 0x412c51b88630fa6 0x153c1238d051c76 0x145c79385a3002e) (w 0xbf43738a9919ee 0x35142fa886b1842 0xf443a86271ffa 0x96437800910ce)) (q (w 0xb2c6be8e4510a5 0x218c3b681671a7e 0x21941ec828f02be 0x9443080e51cbe) (w 0x843808cf70a2e 0x3ff42d180170dba 0x219c01e88750c4e 0x86006886f0012))) (q (q (w 0x3ff411384b7128d 0x21bc16c84b906de 0x960108009001a 0x1d5c18e80df0085) (w 0x247fe85a3002e 0x218c16580b08057 0x153c1238acd0056 0x12e41b78ffd002e)) (q (w 0x24006886f05b2 0xae01288750042 0x9741328edd1d55 0x6c0178fbc806b) (w 0x18a461e839b153e 0x6e1b788210802 0x6c77386571c11 0x21243608035015a)))) (q (q (q (w 0x2b14386886b0986 0x33d454c8a0f1b12 0x1b4c4a382cb0a7a 0x153c0158861062a) (w 0x21941b78ffd002e 0x3443782d90972 0x9443a80210012 0x13d468e823a801b)) (q (w 0x5845f480710622 0x2b2a00bc7610d7a 0x5c579833f0336 0x179c11f87611a4a) (w 0xeb40958564802f 0x3944ed82f71936 0xb341d6401b838a 0xef44c281cb0dfa))) (q (q (w 0x1d7c54682ac8043 0x1241f88f8e804b 0x18d428d82928057 0x1b9c4a18ba316e6) (w 0x12b41d18d34806b 0x31145b94039900e 0x15ec27880208077 0x3b7a010c6d5014e)) (q (w 0x4ba028c2d50c06 0x1763b486811952 0xcbc00486dd0e69 0x3fbc07a865280df) (w 0x182c33d868307da 0x158203dc6bd0bda 0x3af402a407d8bda 0x1cb202ac49500be))))) (q (q (q (q (w 0x5ac4aa405f8872 0x3ad440140818ed2 0x21e5f98b2117fe 0x40c04380171835) (w 0x218c00681b10fae 0x18f41d6408f90e6 0x9ec28384f50316 0x1af40f7830b0f62)) (q (w 0xb041ab885c812b 0x179c4398095011e 0x21d4430884d048e 0x34431828f007a) (w 0xd2c593408f8012 0x1b9c800839d1696 0x338c69840978822 0x1df404f86910b0e))) (q (q (w 0x104404b804f15a2 0x21ac01a897902a6 0x1f243fd87bb108e 0x6b43eb83e50042) (w 0x1b9c54182ed10ba 0x91c32a808f04ba 0xf443a8965109a 0x218c14788610012)) (q (w 0x23e006886d10ce 0x18c0408a8310b9 0xa3c430808f10d2 0x23e006886710c6) (w 0x5ac1a282fd00b5 0x97437383d905da 0x21a403180fb0ed2 0x19540478865005a)))) (q (q (q (w 0x218442682b9047e 0x218c147803d10ea 0x16e004800d10ce 0x1f043e4806b02f1) (w 0x1b9c17681ad0f46 0x5bc11c884d10e6 0x21d4436800d12ca 0x91c0048867007a)) (q (w 0x22442ec806b90c2 0x218c147800900b6 0x21340ea896480b7 0x5bc11c8872811f) (w 0x2184047805a8137 0x21a02dc863051e 0x2824007409f829e 0x6c64d80c90d4a))) (q (q (w 0x1f5a050c1c5131a 0x213c04f868916ce 0x28442e9063198e 0xdc07281e70c26) (w 0x18f4004803d10ea 0x28600685e7033e 0x1a2c5898dcf0b15 0x944358c9d069e)) (q (w 0x1d7c2578e5f10ca 0x342f3819f0c7a 0x28c05088688147 0x9145da40a19bf6) (w 0x24165831504ca 0x28c05088728147 0x21b40378861033e 0x3c22289ec8143)))))) (q (q (q (q (q (w 0xecc0c18bd70396 0x28c43982390d76 0x179c035819f02f6 0x22442bd83bd0bb2) (w 0x34004805b0142 0x1ae43688670daa 0x9a4797809b10d5 0x1ac163800d1ee6)) (q (w 0xf443a886d00b6 0x1ec202dc00910ce 0x182c1de8d2909ea 0x1b542f380a70af6) (w 0x306c043406b8d7a 0x5e00b835710ba 0x26e436800d0fae 0x393c0c980170f95))) (q (q (w 0x25404d830904f6 0x21cc0318869006e 0x21d443082470bce 0x34436828f007a) (w 0x3c8c12740178012 0x25c009804f017e 0x1eec423803502a6 0xd63eb83e50f36)) (q (w 0x2d7c16184d70529 0xd4184904b03ca 0x365c42e802110d6 0xbb4123805b0caa) (w 0xf443a80170dce 0x218c14788610012 0x1124006886d10ce 0x1da47e08954806b)))) (q (q (q (w 0x219c431803510d2 0x1141554035801a 0x393c02782fd073a 0x2702027c00d0ed2) (w 0x13c72987830ec6 0x1741fe842510a6 0xd0c43480b30176 0xbb401a8865005a)) (q (w 0x16c2f380170dce 0xf443a8861047e 0x21b44338863051e 0x8ba00bc009001a) (w 0xe201ac76100d6 0x70c40586910132 0x13c40e5829b0fa6 0x257a01cc6550892))) (q (q (w 0x72c4ab88ff0536 0x1da4022807f05fa 0xb41a1886905be 0xbb4124883f0072) (w 0x91c02d85e70caa 0x15ec1de828f10c2 0xd443986e70daa 0xf443a800d10da)) (q (w 0x22442ec800910ce 0x5e4318009002e 0x339c42e83470bc9 0xdc0b989d105a6) (w 0x1d8401a886910d6 0x21d407f887300c6 0x341478861007a 0x3fc43940398012))))) (q (q (q (q (w 0x5c01c8891006a 0x34431828f10c2 0x219c01e887510da 0x5e02d80ad0012) (w 0x4415c90351735 0x18f41c884f90042 0x62c42e805901ae 0x278c00281b51c9e)) (q (w 0x3443685e7060a 0x21d443486bd0892 0x2b44338af1007a 0x16004801700b6) (w 0x86164809f0a21 0x79c309801b10ba 0x21840cf80e50c7a 0x179c5788869000a))) (q (q (w 0xf443a800d10da 0x5c02d80ad10ce 0x231c1d640058012 0x7b4430819f0c7a) (w 0x261c38d86130396 0xd3c5ee89e520b2 0x943af850510d6 0x2194016834310d2)) (q (w 0x1b5400685e7000a 0xf443a805b10da 0x6e004801710ce 0x253422580990959) (w 0x242413186251756 0x67c7808bb5048a 0xc0443083bb0386 0x283c08e89b505fa)))) (q (q (q (w 0x1b9c16584470dbe 0x179c32a801b10e6 0x21d402d800d10da 0x2400b8867007a) (w 0xb1c7108d2c8037 0x179c07281e6806b 0xe60e6803510c2 0x21d4436800d0036)) (q (w 0x2400b8867007a 0xb401288688037 0x219c436800d000a 0x16004801b1122) (w 0xc1c1808279141d 0x1b9c16589b5088e 0x176432a800510e6 0x21d400b801b001a))) (q (q (w 0xe40048867007a 0x219c01e8875002e 0x16436800d0012 0x197c292851f1f8d) (w 0x6e40188f851c9e 0x1d40ba87d30e26 0xbb44b2825d109a 0x39aa00bc0090dce)) (q (w 0x1f940748059003a 0x2a6c6df80f103ca 0xbb412380070a3e 0xe5200dc0090dce) (w 0x2eac2c4894d08da 0x1a0c435862507fa 0x5bc2f98b2d0cf6 0x179c4da89d11dbe)))))))) (q (q (w 0x774439800d10da 0x24002800710ca 0x4ac2724025848e 0x2174188805d09ee) (w 0x9415c82d7068a 0x6c4348fc10ed2 0x179c32a8017015a 0x8fc0ee887310da)) (w 0x240038865001a 0x17800a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,6845808693),(3,66527433515093),(4,983093),(5,2040039),(6,1966133),(11,58335356737831019936653356),(14,37936842579973),(15,139102516093015),(16,4685909879623766081565),(17,14228693133),(19,73753035317191154599231637),(20,9150593988936689303735),(21,9408924972111030378710),(22,968390476238168117),(25,314474251143515672555689787439),(26,571992890495377453),(27,118211727859765),(29,906210496763906644863879987281),(30,17114521721),(31,8560081975006121304199),(32,58156300961415617951952999654892249143),(33,77380661150554969770483734),(34,633898146418173692232620032157),(35,7637744768021639078021),(36,9408924972111030304974),(37,70126220505419381507285014),(40,572025878931218477),(42,5132058769069468171837347068026933),(43,311994743623349234970693132364),(47,21104029991808657678981247812363452435),(48,4686036001306335158292),(49,15101075580),(50,279807698323500488195140231226),(51,1085487367500996744),(52,17114497145),(54,279803768650418371858553634845),(55,4362526773),(56,633901773675301922483341852832),(59,105563586273377),(61,633902076238798224967381721264),(62,9445872508951535780004),(64,8892344071655957995677),(65,9335137994716412043477),(66,1000286987614219289175777484829),(67,1824027674583236637),(68,80274080735364),(69,9408924968812025651357),(70,76473450389659853459267729),(71,30240126902292),(78,123703179010133),(79,1824027674583506973),(83,1085494519158989007),(85,118208037281844),(91,2535581006340507977207987632005137),(96,77077212075463598836686900),(98,117107988783156),(99,77380587593332633129156772),(101,66498779175494311507755060),(102,117107988668468),(103,138552692973661),(107,25389656068923176257732614),(116,33854018585804027250196524),(123,2109618216107587226056855999053894),(127,572025875844210733),(128,981889732597473426),(131,4132331908230449299472),(133,34155991786301098440450065),(135,12819292332),(142,572025876515356719),(144,9445881489758954430525),(146,68725986828317),(148,1040457422299349126),(152,475406757781021669106756526124),(155,8523427208428701524114),(160,42374254142003659302199251840926204076),(163,1040453574143393927),(166,1139536065151549495),(171,8449622218285445210325),(192,15369281588),(196,70126147164364874680680500),(199,42374132435165730341883203383176126630),(202,74357719601440902302318798),(206,314474552452529779289507725340),(210,77077913376038258994585776),(211,7637731257222756966536),(215,9335137994716412043421),(217,3099219652964123844614),(220,14647174209519822618628),(225,220455974060076),(228,14429438073),(235,25994192765706785750425606),(238,139095066730549),(242,69825297080375),(243,8892375605647429173398),(245,138554371768461),(246,38386567995586860485615637),(249,633898146455067151786763411543),(250,77077913344508110579048541),(251,255033179546553311831286497284),(254,563000536124137532),(255,5192928275960777912479512619638839),(257,633902378396466153429483135184),(261,604182749403052672253066592404),(262,139103321989175),(267,8523427155094132138036),(268,68726725173308),(271,9076843046387410673871),(276,702614872546328636),(280,123617277034373528068292625),(292,14499703846868267417644),(295,30239120072723),(296,74357940935341591244529716),(302,68723436593172),(311,9002857882567748780084),(313,255041944627725441412058374148),(314,572010484829167671),(329,314474552969038610054706028588),(332,292763115857379348),(338,563000534983155748),(339,1135039063399112893),(341,15301517381),(347,4686035980413466746909),(366,37478951172067865758367772),(369,9002853371271070253108),(372,524340),(374,572024226576769071),(376,584377824689692690899568074804),(378,139100905775156),(381,5111711971772292256281481385705525),(394,105015642398841),(397,103914653884478),(401,77380661366798129219485894),(403,1499188),(406,72241841050086835198623894),(422,314474553374961569013124489260),(427,1139543211171651741),(430,8449581680390233628820),(442,572025879065714767),(445,140202431127709),(446,9408924972111030395086),(455,309513120224685469469543284740),(463,73752408055824055629127813),(466,224306412503116),(468,574473395282612384192801513524),(476,2576135918400793430707230954848276),(478,1108018014988288175),(484,14647129172425581174790),(489,70126146885093315647807548),(491,7674624745370176069774),(495,9799082121),(498,224854020571180),(500,9408924972111030304961),(518,563003284902903825),(523,1139532216055480524),(525,37782621459499023270576132),(534,9408911450314413629510),(541,4095609582160590848076),(547,4686036000755103023157),(553,2576173048440578835925082298351638),(572,67625804152854),(590,56631157776435),(597,152464613160789033019430487050509177233445),(599,139103322218702),(604,68177841807444),(614,4685981958661636341798),(628,53332488495121),(629,37480131907821365579317276),(632,1085494519158972589),(635,8080633274370245238932),(636,139103053660317),(647,59380540940373),(660,442420),(690,1130507972356915350),(700,122408425271983060701405254),(704,9002997515050206601364),(711,3099219652963989602310),(717,1062977070777794724),(733,74357719601440902302326991),(737,1026939476591665204),(767,15089905070640688439314),(860,16712114228),(863,16980549684),(865,16443547700),(866,16443416628),(875,8322211925),(877,572019281593229374),(879,4686036000755102965813),(891,76473450434696401502257238),(898,38388006967750691788636218),(904,633901773564567415396318699572),(906,2515296120857478851923625365831748),(909,1153060608667254972),(914,314470018574778765169786257412),(918,2576175536109455283082613892792364),(927,1153061708313116862),(928,47834259185671),(952,2576118579078961000193125115068422),(958,218254266122244),(960,213858904293420),(961,222652312633348),(965,1153060608063275196),(974,3350805),(975,3186967),(978,53332018831392),(980,21104029974474172029588672571012210732),(985,56631157809239),(999,216057927548972),(1001,217707194990636),(1003,222105241501740),(1004,1013428127953821748),(1005,9261238420729274294334),(1014,562985691509088288),(1015,15053106167432971141196),(1020,9335137998564702265396),(1022,3285319),(1025,222657145061452),(1026,217709342736460),(1028,563017029805154349),(1029,218259904036963),(1037,37480242601799905253621788),(1040,4649011904371877331020),(1049,77380144857964065217847501),(1053,959370085729984564),(1062,32989040254996),(1063,292763116058705949),(1064,563012082606809105),(1088,57180846399558),(1094,15436030057),(1096,15301812329),(1098,309513120482948917892873568300),(1102,7896161326732369788982),(1122,9335137992516717682876),(1132,508966138500620305),(1136,3542202753600629358668),(1138,4686035998007196393489),(1141,131956831363177),(1146,8892375604549931081892),(1150,56631157776466),(1151,69827377741886),(1154,69825297276990),(1155,30225359338372845508116486),(1157,572024230469492798),(1162,572017630178107414),(1164,69827377856604),(1165,468429892758446116),(1168,1085497268072390708),(1169,563017027993190445),(1180,9335097462319832735908),(1181,17114325164),(1182,563017027187785773),(1183,492737616173331054494860558364),(1184,468430992672677956),(1185,68725986926624),(1187,524342),(1190,69827377872990),(1191,4685909879624235933725),(1193,314474552710811219017844899869),(1194,9445818456958974992544),(1195,69827377872958),(1196,25995041347460474903633926),(1197,572024229194113079),(1198,572025878461554743),(1202,30240126828564),(1203,314474553042879642188718202902),(1207,3320765255823988736044),(1212,468429890140667909),(1213,9445872513898733871156),(1215,572019281996005438),(1218,121510330744989),(1221,131956697145449),(1223,1581110),(1228,69825498669118),(1231,38388006891177951707627582),(1238,572010484829143110),(1240,33854018585810625662386222),(1242,69827377725500),(1243,571992890495352870),(1247,14610325736477352624144),(1254,139100905914420),(1255,8855464076159572877366),(1256,32989040255012),(1260,1787975784867209222),(1261,139102919516317),(1266,139100905914525),(1268,2039860),(1269,3984965149814021595204),(1276,869283247157944400),(1277,207992666979528472166406479893),(1278,562985691240636436),(1282,1787985681679794180),(1285,562985691710398496),(1287,563017030878896181),(1288,140204578291884),(1291,4686036006802416959543),(1292,30240126844950),(1297,123155771826209),(1298,5172638443557316751253578446143660),(1304,68727664648261),(1306,123149664657425),(1307,495453140528062471),(1315,68725651431484),(1322,56631627538470),(1325,1000293937535716012892723871773),(1326,70126220757660545743331415),(1331,123154966519841),(1333,95044101807844200755914526652049112579637614314111020),(1334,1153045214430617745),(1335,3837386685927330865168),(1336,633901773564567340619930181661),(1344,563000534983155732),(1345,562980193548083220),(1357,4612122915423690072093),(1360,936844940499099784),(1364,77077138351537698848776244),(1365,8523409190731657134287),(1368,21104030014091880470053096371689832492),(1370,38387490413869084560539692),(1373,309519165813135870675143671868),(1376,9445818456958974992577),(1378,563017031214735420),(1382,468430991934283783),(1383,56631157776406),(1384,10847144912743133528070),(1387,56630687973398),(1389,802222928558244485494326558790),(1395,1031444175731146949),(1397,9445872508950931685428),(1400,1139534415213011092),(1401,139101174472878),(1404,9297978754048064987190),(1406,8855464044823222714428),(1410,8855464076159304409142),(1414,1044961022799544372),(1417,382843355748802580),(1420,1148513574035103796),(1422,47832917008403),(1424,572010485097168925),(1428,1085493419445878836),(1430,1062976521022120100),(1437,8117540287063797047348),(1440,69822679752751),(1445,69827377619015),(1453,564567156693471044645457993780),(1454,572025879132741702),(1455,68725651234869),(1456,68725651234845),(1464,37480832969669508069965873),(1465,110621398517234025747955790),(1470,68725651284027),(1471,9408924972110693793856),(1473,3837386691972967055367),(1474,544994935452770340),(1475,468430992672809039),(1478,486445941273698372),(1479,468429892825489444),(1480,69825297129531),(1482,572025874367619093),(1483,3837386693624248025165),(1484,544992186538844167),(1487,314455812589494558115252715524),(1488,1153061708514320556),(1491,572025876515348512),(1498,968378385771675814),(1499,534855082268683806469490794558),(1501,468429892288651341),(1502,572024229395554366),(1503,382843356084346909),(1505,117108525670452),(1507,3837386693622905561120),(1508,16174760113),(1509,21103766332862303684425424588553699372),(1511,33853944789827131569438764),(1519,314465183056012789434441646124),(1520,52232909922372),(1526,562985691240636452),(1527,4685981958661636407358),(1528,572025879065534511),(1529,53331481591837),(1530,604180029024783576819063898120),(1534,563017030140698653),(1540,1085494519158644788),(1545,563017029201076269),(1548,117107988676660),(1549,85771571437601),(1552,572025879736934462),(1553,1040453574210543748),(1554,64382863906313925882445969),(1560,468427692862636064),(1562,563007134804754509),(1567,3837386691975785865248),(1569,68726255427661),(1570,69827377635407),(1571,463906499438460975),(1574,4612149940872228298812),(1575,311994743623349231121865490508),(1576,7674638256168252850309),(1577,292766964148076561),(1578,1148550411231813822),(1583,123709890928846),(1593,562985691106353184),(1603,1153060607123234868),(1604,572025878327336989),(1607,9335178533710127669300),(1608,7084121750183130882103),(1612,468429893161099300),(1614,55531042127892),(1615,1121530463808921815),(1616,4686017992406457950253),(1618,563000535318634528),(1626,9445881516150320775343),(1628,9445881516150925041857),(1631,9445881521099398504670),(1636,604179725870752780342490751028),(1641,9335020892328060756020),(1644,9335178530960543547549),(1646,3689610048812018343940),(1656,562985691106394148),(1664,9076798002144061571207),(1666,4686036006804967137335),(1668,9187577559523157352663),(1669,9335137996365948010660),(1674,4686035998007800373303),(1677,1153061707440439407),(1683,138554573168781),(1688,98531291680774055686422596),(1693,571992890495377430),(1695,508967238012248081),(1698,4686036006805437251688),(1703,436884902144081949),(1707,572025877320663069),(1717,9335178535360133562461),(1720,2089249138005804045390101610545156),(1739,572025878662783005),(1743,563000534513369133),(1748,562985691710226461),(1755,9076870068535266394289),(1756,12483657775),(1757,35738289020960),(1761,572024230267854903),(1762,117112150016204),(1771,140203236122769),(1772,1787976884513071108),(1784,60480052568151),(1793,495453140528414807),(1794,4169459613796336648237),(1806,38388006963242141405921340),(1820,10256777048639016419346),(1824,38386900045993434027507756),(1825,279803768650386846661162041373),(1831,34088551882759),(1839,123709488275639),(1842,468430992874053668),(1846,1581108),(1847,572013781216305199),(1854,9445800424966601416864),(1855,4686022496006420889679),(1860,9445881516150320717996),(1862,140203907670241),(1871,178674532204588),(1875,626471412470813048267707555908),(1879,28715419661567709145317420),(1885,53332153065504),(1889,1010196855121254340687550840876),(1894,1315079681447600149),(1899,68726725238869),(1903,69827377856572),(1907,495453140528382039),(1910,571990141984759834),(1911,14942434725584272367692),(1914,68723436593188),(1915,572024229798355023),(1918,68726255476821),(1919,69825901322327),(1920,33853944789819433645621292),(1922,69826370871355),(1931,563012080190865453),(1935,572013781216280623),(1941,1819524072808636460),(1943,572025875709927444),(1947,240189082819664412155060797484),(1949,292764215503224849),(1964,9076838533990616522902),(1968,68725584339004),(1969,563017030409134125),(1972,68726725025851),(1981,9224371956933029675195),(1991,1148550411634647238),(1996,67102135280663800793243798),(1998,13429788191944442880044),(2013,418870503634346005),(2016,12953329760),(2022,192968183365676),(2026,53332622712849),(2037,508960088569397265),(2046,16107118697),(2053,37782363340203724858834988),(2059,9335137994716412084388),(2070,314473646016437503046470606892),(2085,69826370822199),(2097,85768417058849),(2114,1819487788119474205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2717209 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x11c4237803b072d 0x7400a869115a2 0x1f4c66e880b0002 0x20fc123896504ba) (w 0x1b9c17682490f8e 0x7400983968037 0x1f4c6ec8b4b188a 0xbb40f2804b16e6)) (q (w 0xae46ab40258dce 0x8fc022834510ba 0x255c72082fd0ed2 0x18d44348fc12096) (w 0x6c01285250a3e 0x17641768249107e 0x195437380171122 0x218c0ee88730bce))) (q (q (w 0x14006886d128e 0x27e45bf40178012 0x289465c83fd1cfa 0x1d540d2831d0cf6) (w 0x21cc2f3863b07d2 0x11ac431823f03ba 0x6e002800d10da 0x6c43a80ff002d)) (q (w 0x140ee8873128e 0x39042ec8a6a802f 0x4a200dc6e71e02 0x79c43580e101b6) (w 0x219400d81cd00a2 0x67c52e8869013a 0x47443083010776 0x1b7c22389b51dbe)))) (q (q (q (w 0x3443685e70caa 0x5c0ee88730596 0x21a200dc009000a 0x21b400681311d1a) (w 0x5c19781dd10e6 0x21d40348449000a 0x63a012c0090036 0x1b3c2f3819f062a)) (q (w 0xac0a040318c76 0x734746886b1276 0x21845f6802502e6 0x6c43a86cf0062) (w 0x7744398017065e 0x24436800508d6 0x34409f4005801a 0x40413e854700f2))) (q (q (w 0x141c27a82fd075a 0x306c0488071068a 0x421404387830292 0xf443a835710ba) (w 0x91c35e800d0ec2 0x25e45c182b90012 0xae403e886b0aee 0x8fc4b2884d02de)) (q (w 0xdc00688730ec2 0x142e98f1f10d2 0xf443a886300c6 0x21aa00bc2470012) (w 0x142d1800d00f6 0x2d45cf81d68037 0x341ab885d015e 0x24433803d10ea))))) (q (q (q (q (w 0x5c00d85771706 0x1d8411f82471e3e 0x21a401b800d10e6 0x218c03180050ba6) (w 0x24433803d10ea 0x3bba00bc863131e 0xe7450c85a9080a 0x5400dc0d90732)) (q (w 0x174c0018001003a 0x17c3c140158012 0x15dc5c18c350d22 0x1f5c3d080150836) (w 0x91c4b2825d0f9e 0x242e986e71cde 0x74009801a802b 0xe00485d30006))) (q (q (w 0x16942d385791299 0x1b9c12780990d22 0x4e00485d3048e 0x4c05f80010005) (w 0x39bc0e187d70f32 0x27ec13e40039b2e 0x4e12383091dea 0x4c3e787a10005)) (q (w 0xdc6cb8449002a 0x219c01e88751cde 0xf22001c009000a 0x255c72786312016) (w 0x5ac1a2886505fa 0x1f4c42e82b90102 0x39bc12e8a83109a 0x1da4004803d10ea)))) (q (q (q (w 0x1da45604013801a 0x18c47614015801a 0xdcc51b8b9916ba 0x2cc05d89d903ee) (w 0x1f4c1f2801510ca 0x21d4737800d0caa 0x5600485d3007a 0x393c08689590365)) (q (w 0xb0c77a8eed04fa 0x4c00a830916be 0xf443a800310d2 0x34431823f10ce) (w 0x240028247002e 0x4e0378003928e 0x146c290893f0051 0x214c7ea84e90a2e))) (q (q (w 0x21a4010885d011a 0xf443a800d0dba 0x21cc00480050ba6 0x15457840158892) (w 0x168c0068015002f 0x5636c8873000a 0x345df8a710555 0x1f4c2938b908037)) (q (w 0x17fc1b9882b0792 0x2c4c0f78099072a 0xe845cb8bbb0776 0x1c6c25582b913ca) (w 0xd3c64c85f31282 0x141443585770a1e 0x1d7c00d885d035e 0x54432802d10d2)))))) (q (q (q (q (q (w 0x1954439801310c2 0x219c01e8875001a 0x2400285d30006 0x393c0f681b28027) (w 0x34ec15b89fd13a2 0x2e9a00ac2cb060a 0x131c5ef896f0aa6 0x21a200ec6e71dee)) (q (w 0x2e1c25540219cbe 0x2f2c2bb834f1932 0x844328f61205a 0xeec00a8861003a) (w 0x1b9c16589b5141e 0x1954001801317e2 0x21d400285d3001a 0xe0048867007a))) (q (q (w 0x19ec5798645082d 0x182c03e88f5018e 0x5bc0b9886b0bda 0x4e0068761047e) (w 0x76c03d8b8510d5 0x142d1800d13a2 0xc0048867007a 0x21a401b8013131e)) (q (w 0x219c43980630ec2 0x34431823f0006 0x5607f89468027 0x219c01e88750026) (w 0x16ba009c0030012 0x3bdc0c58805140a 0x914344868d176a 0x2bc05a81cf04c6)))) (q (q (q (w 0xa644278bf31642 0x242e982c7029e 0x314a010c1cd021e 0x2174046885314ce) (w 0x3400b88690042 0x218436c82c70b46 0x4c0028003006a 0x219c004803d10ea)) (q (w 0x21ac0b98e64802f 0x1d7c00d885d035e 0x5c432802d10d2 0x4c0018867001a) (w 0x5e00480050ba6 0x151c2a08ae70045 0x6ac17d8f990b36 0x4545da885d032e))) (q (q (w 0xcf42f680e50292 0x74c056886b048a 0x24f418a84c30be6 0x26d476f8f2f00a2) (w 0x218400b88730dce 0x4c19782c7006a 0xf443a8003039a 0xe004800d10ce)) (q (w 0x2d741ba834d0525 0x242e98eff06de 0xc00384b9128e 0x4e00480050ba6) (w 0x5e42e812101ad 0x241c4348d1b1be1 0x34c00b82d71536 0x91c566831d0086))))) (q (q (q (q (w 0x174c00180070972 0x1d5411f8009000a 0x4c43a8947001a 0x12e400a801390c6) (w 0x2400285d3000e 0xf8c47e40158006 0x1a14343838f1c06 0x367c49e81711102)) (q (w 0x2b3404789d101a6 0x242e9836f048e 0x10c4a3801785aa 0x5443a8755063a) (w 0x12e400688630026 0x2400285d3000e 0x52c4df40138006 0x282c19b80d70efa))) (q (q (w 0x646b88273163a 0x2b3462389fd17da 0x242e98007048e 0x3eec0ce40158596) (w 0x184401801d1e56 0x2d7477f89b517e2 0x174c003836f06ea 0x3da00cc2cb0012)) (q (w 0x2b3c56b8a471102 0x242e9800706de 0x7607b849c8037 0x1c1b78a8104ca) (w 0xa92010c0090ba6 0xdbc0d98907003a 0x24c00485d3000e 0x2fd200ec01b0042)))) (q (q (q (w 0x190400e842d005e 0x2b41ae8581075a 0x242e9836f0042 0xe5200dc01b0d82) (w 0x7620284d703fa 0xc54432801b10d5 0x6443a801510c2 0xcbc03b800d0caa)) (q (w 0x1b742a784a1024a 0x4c165801d08d6 0xc1b780070972 0x6e00480050ba6) (w 0x2e64678858f04c9 0x23f4567868f086e 0x49400e801b00ae 0x4c00c82cb06de))) (q (q (w 0x242e980070972 0x3432a80050006 0xeb431288328037 0x3a2428b852f1dce) (w 0x763a985ed03e6 0x18940c585650e75 0x744358df114aa 0x1d4c62a804301a2)) (q (w 0x21d4369801b10d2 0x5443083150032 0x1c25c800d0caa 0x2400285d30006) (w 0x304c4d640158026 0x155c62640198dce 0x19c026839b0aaa 0x299c00c887506f6))))))) (q (q (q (q (q (q (w 0xdbc006854f00ee 0x31cc165832f10ca 0x174c00384b9002a 0x240098003000a) (w 0x1845ca819c8033 0x174c00383751dfe 0x24f200dc2cb0012 0xdbc123801708f2)) (q (w 0x21ac3438f62802f 0x315428b801d11fa 0x5c43083151d12 0x21a400d88750ea6) (w 0x540e68c730032 0xc00384b90026 0x3400480050ba6 0x1c1455889188007))) (q (q (w 0x164ab88ff1332 0x1fba004c0691199 0x14f4045400d89ae 0x5636b84b88027) (w 0x106429c8203197d 0x50200bc75306fa 0x12427883f11276 0xeb200cc6cf1f1e)) (q (w 0x336200dc4f7184a 0x94200ec00305ea 0x2b9c0e580218006 0x302405383bd1652) (w 0xc36186d50af6 0x960018e6c8047 0x27c4a780850675 0x217417483051446)))) (q (q (q (w 0x223443686a5003a 0x17b40118d0b10d2 0x21d40c080830c16 0xc00f8867007a) (w 0x24540688bb6803b 0x390a014c627060a 0x2664643885d1446 0x1b7443487730db6)) (q (w 0x21d4431830510de 0xc00f8867007a 0x340436a886c8057 0x125460c81570052) (w 0x218c0158af109fa 0x219c01e8875087a 0x39b4001886f003e 0xc439801d1ffa))) (q (q (w 0xc9a00ec0030a52 0xc4f4402d8006 0x74018c871005f 0xd636a8f58803b) (w 0xde0018181202d 0x107476f82b90035 0x19ec340815b0be6 0xb8c4728bc910a6)) (q (w 0x217431286311786 0x1b9c4368bfd12ae 0x1b0c01185ed0006 0xe60018181003a) (w 0x217428b80ab026d 0x30845fe88ff10da 0xc1400e86e710de 0x1dbc18280390006))))) (q (q (q (q (w 0x1c8400e87010a9e 0x1f644a9885c8073 0x74011886910da 0x285a011c00310ce) (w 0x21bc3ec885d05a2 0xc1401c802310d2 0xc00e886710c6 0x72011c0031cda)) (q (w 0x72a01cc0231922 0x21740f78bc305c6 0x3b7c7b482d101d2 0x21b459684f10be6) (w 0x248c47f834d0a4a 0x1b9c361865512ae 0xc182801d0302 0x21740af80ca8077))) (q (q (w 0x3b7c0e284c305a2 0xf2c3108d271232 0x178c5968b0d0be6 0x21bc610886d0af6) (w 0x21c443183050076 0x74380803910d2 0x39b400180230302 0xa9c2ce40238006)) (q (w 0x1c0436185e3165a 0xe60018181003a 0x13a47ea894301ed 0x3144044403b946a) (w 0x56c03c80c1083a 0xdbc01d885300ce 0x645e4886d111a 0x7438084490afe)))) (q (q (q (w 0xcbc01e886710d2 0x2f0c36182e306f6 0x66001854b0302 0x21a41b7803b14dd) (w 0xfd40ad83d68077 0xc8c429821f0c42 0x178c59686cf0c8e 0xec436810b0af6)) (q (w 0x21bc7fe8775081e 0xd741d6854b0032 0x49442e8bc306f6 0x1c04224857f065e) (w 0x21a4250801d0302 0x8c43a803d10ce 0xc174800310e2 0x28447bd81ca8033))) (q (q (w 0x32d462f83ad1b8a 0x7cc49d8ba10a7a 0x23d400b886d111a 0x219c0c085ed0ea6) (w 0x3a7a01dc003007a 0x18ac2fe8adb057e 0x34fc46c80b7066e 0x2a82021c4130446)) (q (w 0x13fc0608aa907be 0xc0b1853d1786 0x11d432b8218808b 0x2aec26788211dce) (w 0x1004022885d05a2 0x214c53783fd080e 0x153c224836f0086 0x21bc43a803d10ce)))))) (q (q (q (q (q (w 0x68401f40439ffa 0x23640ef818910a6 0x17cc1e586211076 0x178c5968039161a) (w 0x3ff4021886d0af6 0x604380803b10de 0xba4001801d10ea 0xc43880230032)) (q (w 0x7673688ba8033 0x64011c02d10c1 0x35ac1784019805e 0x8a201cc0030d86) (w 0x1a9401c82b905ea 0xe6001860b1a16 0xee1e983a91231 0xc1401c8873019e))) (q (q (w 0x2184432806910ea 0x17b40c0801910e2 0x1b442e40398006 0xcb42dd403fa0c6) (w 0x13e42bd85e30daa 0x1f6c014871910da 0xbd466484a31ffa 0xcbc3b9886f0d86)) (q (w 0x21c40348875060a 0xc0ad88610032 0x85c610886c8053 0xfc0148873019e) (w 0xc147f5899910a6 0x2194437806910ea 0x153c00c887110c2 0xc01d40298006)))) (q (q (q (w 0x219c01c80288077 0x255c5be87048053 0xba201cc4d31232 0xa601480458006) (w 0x21d4024cd150029 0xa400c806910c2 0x9d443a404b90e2 0xa400c806910ca)) (q (w 0xc025801d10c2 0x64432401d805e 0x12bc20c87108053 0x74434875f006e) (w 0xc13740378006 0x1360018bc28097 0x332027c0030189 0xc05e40518006))) (q (q (w 0x166001817680ab 0x1afa02dc0030d71 0xc362405d8006 0x18600186c280bf) (w 0x25ea031c00305e9 0xc4e6406b8006 0x1be00180aa80db 0x170a038c00316b5)) (q (w 0xc16e40758006 0x1e60018b3a80ef 0x2c6203dc003191d 0xc575407d8006) (w 0x20600187d880ff 0x334a041c0031241 0xc60440858006 0x2260018aa8810f))))) (q (q (q (q (w 0x602045c0031619 0xc3fc408d8006 0x2460018724811f 0x3b3204ac0031991) (w 0xdc43740038006 0xdc439409790e6 0x402c5e78f68806f 0x248c01d84dd0996)) (q (w 0x15fc4ab86330c62 0x6403488750dce 0x1a443a808d060a 0x21a40308d0910e2) (w 0x25c00c85ed003a 0xc201dc0450052 0x21a401d8867013a 0xee4378029003a))) (q (q (w 0x21a2010c0211b71 0x844b7401d803a 0x3b5c7b483ad09ba 0x17cc30683e31232) (w 0x255c041892312ba 0x21c2bd8061060a 0x11436a80a70dce 0x5c04e887510ce)) (q (w 0x21b400585df10e2 0x7401d8029006e 0x129c397400b90de 0x2c43040178dda) (w 0x198c7ce84508017 0x1e042038349106e 0x1bb41b5818d12de 0x242c5f784cd0d0e)))) (q (q (q (w 0x189c82583051c0a 0x1954475857f008a 0x8643680290016 0x26dc03682450095) (w 0x18942de818b0336 0xd8c43180110122 0x22c0138939068e 0x842bd86d50bc6)) (q (w 0x834046801900c2 0xc4014801d10e6 0x21b468280448023 0x2252010c00b0022) (w 0x3b7c73f81cd0c5e 0x18842ed8d451232 0x21c402285f30796 0x178c045859910ca))) (q (q (w 0x1c0437380210af6 0x195400c80610022 0x2e017808d0016 0x7400c809d10c9) (w 0xbc438800b10ce 0x2600488ca8017 0x2c00c806910e9 0xb4430802f10e2)) (q (w 0x4fc07c80668017 0x56c071807300a6 0x3c023839e8023 0x214c120815b0022) (w 0x25745de851711ca 0x17c437885d00de 0x21cc373830517fa 0x27c52d8d4e8023)))))))) (q (q (q (q (q (q (w 0xc1442e90630033 0xeb401a886c803b 0x2dc406883af171a 0x2d04274845309d6) (w 0x30c46dd833b10a6 0x1c41a3814902b6 0x142c03189db010a 0x22444cc801d0206)) (q (w 0x10f4008870110d6 0x46430800b060a 0x66182814f0031 0x219c438801110c9) (w 0x3a008c86910c6 0x42007c04f00a2 0x3da40024011805a 0x21ca002c5f51e2e))) (q (q (w 0x21ac18280050056 0x2c32a88611316 0x21a443288710022 0x412a002c02d10c6) (w 0x2d0438a80771362 0xce46dd87a51862 0x6418289990676 0x24c02a4011869e)) (q (w 0x11444b3879d06b2 0xee43d48ab5074a 0x2df44ab8c43177a 0x33c37388090e12) (w 0xc144cc844910e6 0x76005886b0032 0x4453383df00cd 0x1bc00e870113b6)))) (q (q (q (w 0x21bc435801910ba 0x2244430800b000a 0x10ec6e140118016 0x3eec64e8687120a) (w 0x6618284df002e 0xc71c879f0f79 0x246c347843303b2 0xd3c228845713d6)) (q (w 0x3bf4621899e8007 0x2eec3fe8d30803b 0xf8c293881b104a 0x5c753895b1b86) (w 0x1741a783050986 0x460088868802f 0x1f6c00184c300d5 0xc1422480950946))) (q (q (w 0x18c02e886b1316 0xfc01c88730016 0x19543b983051332 0x218400287210022) (w 0xb4022887110d2 0x27aa002c02510ce 0x12008c3550bee 0x1244384005805e)) (q (w 0xbc0118005008a 0x86644885c800b 0x21a2012c01510e1 0x2c4354005800a) (w 0xa602d8c9e804f 0x1bdc462831b12a9 0x219a015c86f0ebe 0x254c42e80358102))))) (q (q (q (q (w 0xde18280050a9e 0xd442e82d11c39 0xc140158873006e 0xae011800504e2) (w 0x21b2001c0190005 0x1a742f983bd0a1e 0x1ec047807f0f16 0x663af850500c6)) (q (w 0x219400c800310b9 0x9c002854f10de 0x224418288730056 0x7200cc0230016) (w 0x2194002854f060a 0x8c0158019004e 0x21bc01488708033 0x66002801910ce))) (q (q (w 0x138c432808110b9 0x14300891909ba 0x6600c8044803b 0x2aac007820b00f1) (w 0x17c29b81471846 0x19f2007c495087a 0x179c0ca8db70832 0x21b435086ab03d6)) (q (w 0xae41a68071025a 0x13fc026815f033a 0x2184235854f0206 0x1404e8865005a) (w 0x2c31280150e02 0x1cb40848eec8047 0xb4427183391c3a 0x248c011885d0042)))) (q (q (q (w 0x255c47f85250a46 0xb44308305004e 0x6400a86e7008a 0xbc438800b1122) (w 0x2c0a6401990de 0x238400b80108043 0x256c485862d17c2 0x21941a78ea71b86)) (q (w 0x175404080630a0a 0x84435887110ba 0x64002854f060a 0x2184005887300ba) (w 0x3c147e680408023 0x189c4bf8ca10066 0x175418280050a9e 0xc43240178032))) (q (q (w 0x175400b886d001e 0xc14010886b10e2 0x21cc00c80050a9e 0xe430800b0022) (w 0x18b415f82cf1d5d 0x3b7c00e88ff0c5e 0x17d42ea89191a8a 0xc14433886b10e2)) (q (w 0x2c00c800310c2 0x162001c02f005a 0x112007c7810f7a 0x4600a80038006) (w 0x3c34680010ee1 0x39045188b8f0b16 0x23fc15f82cf0c5e 0x175448c8edf12ae)))))) (q (q (q (q (w 0x341437380030bea 0x9c18280110032 0x2154536801a8003 0x2be4026815f10a2) (w 0x246476f84c30572 0x228c58289cf113a 0xc23580050002 0x6432a832f0eda)) (q (w 0x1c8436e80110e02 0xc4022802d0016 0xc40e488668003 0x1601280038002) (w 0x131c006823112dd 0x156c6528f36801b 0x2f1c61f840d001a 0x5442e585770fda))) (q (q (w 0x313c02b87b2801f 0x3c53783ff081e 0x42e58577186a 0x21d40098042801f) (w 0x24002800f10d2 0x9c2e58003000e 0x7d45b040118002 0x5240a5810710a6)) (q (w 0x24ec6d48337039a 0x1d4c168873f03fe 0x10c42e853d0caa 0x380c0c6862510ea) (w 0x3c434836f14aa 0x2400285770022 0x9c2e58003000e 0xb401888610002)))) (q (q (q (w 0x60008874800b 0x3aec3f68f3b0019 0x214c53384e9081a 0x69c4c240078a9e) (w 0xf7c0ad808900fa 0x128403a80071bae 0x7c439803d0a9e 0x1a4026800510da)) (q (w 0x375c04440078016 0x3a34437885110a6 0x134003886909fe 0x14436886b10ba) (w 0x1a4001801f10e6 0x1e430800b0002 0x20141b483e308e9 0x1ba43a080650372))) (q (q (w 0xd2c1a98f690d0e 0x21bc57e85f5158a 0x21b443588911d1a 0xb44002812510d2) (w 0xc00f8873000e 0x2184005800100d2 0x114017802d0062 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h36 h44 h58 h59 h64 h76 h79 h92 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2717209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1154 u151 151),(R u36 Z2017 36),Z2770⟩,⟨⟨Z370,Z3953,Z370,Z370⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2203,Z2910⟩,⟨(R Z669 u69 69),Z1557,Z2369,Z3158⟩,⟨(R u84 Z924 84),Z1809,Z2545,Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,Z2052,(R Z2803 u117 117)⟩,⟨⟨(R Z429 u137 137),Z4056,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1456 21),(R (R Z2274 u76 76) u100 100),(R u121 Z2937 121)⟩,⟨Z709,Z1592,Z2390,Z3211⟩,⟨(R u84 Z972 84),(R u37 Z1875 37),Z2593,Z3424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z1227 84),(R u121 Z2100 121),Z2840⟩,⟨⟨Z491,Z4114,Z491,Z491⟩,Z1506,Z2325,(R u121 Z2980 121)⟩,⟨(R u79 Z773 79),(R u92 Z1643 92),(R u79 Z2421 79),Z3262⟩,⟨(R u21 Z1050 21),(R u101 Z1932 101),Z2644,Z3491⟩⟩,⟨⟨⟨Z287,(R (R Z3924 u12 12) u76 76),Z287,Z287⟩,Z1305,Z2165,Z2875⟩,⟨⟨(R u79 Z555 79),Z4140,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1530,Z2348,(R u92 Z3097 92)⟩,⟨(R u79 Z811 79),Z1758,Z2466,Z3305⟩,⟨(R u85 Z1107 85),(R u37 Z1971 37),Z2675,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R u36 Z2024 36),(R Z2778 u53 53)⟩,⟨⟨Z402,Z3959,Z402,Z402⟩,(R u92 Z1376 92),Z2217,(R u57 Z2925 57)⟩,⟨Z675,Z1566,Z2373,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z929,(R (R Z1814 u97 97) u100 100),Z2560,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1213 84),(R Z2059 u100 100),Z2812⟩,⟨⟨(R u65 Z449 65),Z4062,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1475 85),(R u37 Z2281 37),(R u121 Z2941 121)⟩,⟨Z721,(R u79 Z1598 79),(R Z2406 u15 15),Z3231⟩,⟨(R Z988 u81 81),(R u101 Z1891 101),Z2613,Z3430⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),Z2117,Z2850⟩,⟨⟨Z503,Z4120,Z503,Z503⟩,Z1512,Z2333,(R u121 Z3027 121)⟩,⟨Z777,(R u36 Z1723 36),(R u79 Z2427 79),Z3293⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),Z2648,Z3501⟩⟩,⟨⟨⟨Z293,(R (R Z3931 u12 12) u76 76),Z293,Z293⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2169,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z562 u76 76),Z4147,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1539,Z2353,(R u57 Z3111 57)⟩,⟨Z818,(R u36 Z1770 36),Z2482,Z3310⟩,⟨(R u85 Z1111 85),(R u101 Z1985 101),(R u84 Z2682 84),Z3603⟩⟩⟩,⟨⟨⟨⟨Z35,Z3697,Z35,Z35⟩,(R u85 Z1170 85),(R u36 Z2029 36),Z2793⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,(R u92 (R u84 Z1429 84) 92),Z2221,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z682,(R u79 Z1582 79),Z2378,Z3200⟩,⟨(R (R Z957 u17 17) u20 20),(R u36 Z1825 36),(R (R Z2567 u58 58) u178 178),Z3378⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1218,(R u57 Z2070 57),Z2823⟩,⟨⟨Z466,Z4069,Z466,Z466⟩,(R u85 Z1487 85),(R u37 Z2291 37),(R u121 Z2945 121)⟩,⟨(R u79 Z752 79),Z1609,(R u79 Z2412 79),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R u37 Z1906 37),(R (R Z2619 u59 59) u179 179),Z3449⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3872,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2856 u117 117)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,Z1516,Z2340,(R u121 Z3037 121)⟩,⟨Z797,(R u36 Z1727 36),Z2437,Z3297⟩,⟨(R u21 Z1078 21),(R u101 Z1941 101),(R u36 Z2653 36),Z3519⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z3937 u12 12) u76 76),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1341,Z2185,Z2891⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4153,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1543,Z2358,(R Z3129 u53 53)⟩,⟨Z900,(R u36 Z1774 36),Z2486,Z3314⟩,⟨(R u21 Z1130 21),(R u101 Z1995 101),(R u84 Z2691 84),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3745,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1190,Z2045,Z2797⟩,⟨⟨(R u1 Z415 1),Z4049,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 (R Z1443 u76 76) 92),Z2255,(R u121 Z2933 121)⟩,⟨Z687,(R u79 Z1587 79),Z2383,Z3207⟩,⟨(R u84 Z968 84),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2589,Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1223,(R u57 Z2083 57),(R Z2832 u53 53)⟩,⟨⟨Z478,Z4075,Z478,Z478⟩,Z1500,(R u101 Z2311 101),(R u121 Z2976 121)⟩,⟨(R u79 Z762 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2416,Z3258⟩,⟨(R u92 (R u84 Z1035 84) 92),(R u37 Z1911 37),Z2639,Z3472⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3911,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1282 u81 81),Z2145,Z2863⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4132,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1520,Z2344,(R u121 Z3041 121)⟩,⟨(R (R Z802 u12 12) u15 15),Z1732,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3301⟩,⟨(R u21 Z1083 21),(R u37 Z1960 37),(R u36 Z2661 36),Z3525⟩⟩,⟨⟨⟨(R u79 Z335 79),Z3946,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1358,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2906⟩,⟨⟨(R u79 Z648 79),Z4166,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1547,Z2365,(R u121 Z3143 121)⟩,⟨(R (R Z906 u17 17) u20 20),Z1784,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3318⟩,⟨(R u21 Z1141 21),(R u101 Z2000 101),Z2766,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1156 85),Z2019,Z2771⟩,⟨⟨(R Z377 u136 136),Z3954,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u92 Z1369 92),Z2205,Z2911⟩,⟨Z671,Z1558,Z2370,Z3166⟩,⟨(R u84 Z925 84),Z1810,Z2547,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3753,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1202,Z2053,(R Z2804 u117 117)⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1461 21),(R (R Z2275 u76 76) u100 100),(R u121 Z2938 121)⟩,⟨Z718,(R u79 Z1595 79),Z2394,Z3225⟩,⟨Z980,(R u37 Z1879 37),Z2594,Z3425⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1228,(R u121 Z2102 121),Z2841⟩,⟨⟨Z492,Z4115,Z492,Z492⟩,Z1507,Z2329,(R u121 Z2981 121)⟩,⟨(R u79 Z774 79),(R u92 Z1644 92),(R u79 Z2424 79),Z3263⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1933 101),Z2645,Z3495⟩⟩,⟨⟨⟨Z288,(R (R Z3925 u12 12) u76 76),Z288,Z288⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2166,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u79 Z556 79),Z4141,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1532,Z2349,Z3099⟩,⟨(R u79 Z812 79),(R (R Z1760 u97 97) u100 100),Z2467,Z3306⟩,⟨(R u85 Z1108 85),(R u37 Z1972 37),(R u84 Z2677 84),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),Z2025,Z2790⟩,⟨⟨Z403,Z3960,Z403,Z403⟩,Z1393,Z2218,(R u57 Z2926 57)⟩,⟨Z677,Z1571,Z2374,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z936,(R u36 Z1819 36),(R (R Z2562 u58 58) u178 178),Z3351⟩⟩,⟨⟨⟨Z87,Z3757,Z87,Z87⟩,(R u84 Z1214 84),(R Z2060 u100 100),Z2813⟩,⟨⟨Z455,Z4063,Z455,Z455⟩,(R u85 Z1481 85),(R u37 Z2284 37),(R u121 Z2942 121)⟩,⟨Z722,(R u79 Z1599 79),(R Z2408 u15 15),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u101 Z1895 101),(R (R Z2615 u59 59) u179 179),Z3443⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,(R u57 Z1245 57),Z2124,Z2851⟩,⟨⟨Z504,Z4121,Z504,Z504⟩,Z1513,Z2335,(R u121 Z3028 121)⟩,⟨Z791,(R u36 Z1724 36),(R u79 Z2428 79),Z3294⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),Z2649,Z3505⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z3932 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1325 92),Z2170,Z2887⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,Z1540,Z2354,(R u57 Z3112 57)⟩,⟨Z819,(R u36 Z1771 36),Z2483,Z3311⟩,⟨(R u85 Z1112 85),(R u101 Z1986 101),Z2684,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3701,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1171 85),(R u36 Z2030 36),Z2794⟩,⟨⟨(R u1 Z408 1),Z4043,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 (R u84 Z1431 84) 92),Z2222,(R u121 Z2930 121)⟩,⟨Z683,Z1583,Z2379,Z3204⟩,⟨(R (R Z959 u17 17) u20 20),(R u36 Z1830 36),Z2579,Z3385⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u84 Z1219 84),(R u57 Z2074 57),Z2824⟩,⟨⟨Z469,Z4070,Z469,Z469⟩,(R u85 Z1490 85),(R Z2299 u173 173),(R u121 Z2973 121)⟩,⟨(R u79 Z753 79),Z1614,Z2413,Z3239⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u37 Z1907 37),Z2630,Z3469⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z3895 u12 12) u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2858 u117 117)⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,Z1517,Z2341,(R u121 Z3038 121)⟩,⟨(R (R Z798 u12 12) u15 15),(R u36 Z1728 36),Z2439,Z3298⟩,⟨(R u21 Z1080 21),Z1957,(R u36 Z2655 36),Z3521⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z3938 u12 12) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1352,Z2188,Z2893⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4162,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1544,Z2359,(R u121 Z3132 121)⟩,⟨Z901,(R u36 Z1775 36),Z2487,Z3315⟩,⟨(R u21 Z1131 21),(R u101 Z1996 101),Z2753,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3746,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1191,Z2046,Z2798⟩,⟨⟨(R u1 Z417 1),Z4050,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1447,Z2261,(R u121 Z2934 121)⟩,⟨Z690,Z1588,Z2385,Z3208⟩,⟨(R u84 Z969 84),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2590,Z3418⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1224,(R Z2086 u33 33),Z2837⟩,⟨⟨Z479,Z4076,Z479,Z479⟩,Z1501,(R u101 Z2316 101),(R u121 Z2977 121)⟩,⟨(R u79 Z764 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2417 79),Z3259⟩,⟨(R u84 Z1038 84),(R u37 Z1913 37),Z2641,Z3473⟩⟩,⟨⟨⟨Z284,Z3915,Z284,Z284⟩,Z1288,Z2152,Z2869⟩,⟨⟨(R u79 Z550 79),Z4133,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1524,Z2345,Z3050⟩,⟨(R u79 Z805 79),(R Z1737 u33 33),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3302⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),(R u36 Z2664 36),Z3545⟩⟩,⟨⟨⟨(R u79 Z346 79),Z3950,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2907⟩,⟨⟨Z654,Z4167,Z654,Z654⟩,Z1548,Z2366,(R u121 Z3144 121)⟩,⟨(R u84 Z920 84),Z1785,(R u121 Z2516 121),Z3319⟩,⟨(R u21 Z1142 21),Z2009,Z2767,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1157 85),(R u36 Z2022 36),(R Z2776 u53 53)⟩,⟨⟨Z400,Z3957,Z400,Z400⟩,(R u92 Z1372 92),Z2211,(R u57 Z2923 57)⟩,⟨Z672,Z1560,Z2371,Z3168⟩,⟨Z926,Z1811,Z2548,Z3326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1203 u20 20),Z2057,Z2806⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1462 21),Z2276,(R u121 Z2939 121)⟩,⟨Z719,(R u79 Z1596 79),Z2399,Z3226⟩,⟨Z981,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2607,Z3427⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,(R u121 Z2106 121),Z2842⟩,⟨⟨Z495,Z4116,Z495,Z495⟩,Z1510,Z2330,(R u121 Z2982 121)⟩,⟨(R u79 Z775 79),Z1656,Z2425,Z3291⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),Z2646,Z3496⟩⟩,⟨⟨⟨Z290,(R (R Z3929 u12 12) u76 76),Z290,Z290⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2167,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u79 Z557 79),Z4145,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1533,Z2351,Z3105⟩,⟨(R u79 Z813 79),(R (R Z1761 u97 97) u100 100),Z2472,Z3307⟩,⟨(R u85 Z1109 85),(R u37 Z1974 37),Z2678,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),Z2026,Z2791⟩,⟨⟨Z404,Z4034,Z404,Z404⟩,(R u92 (R u84 Z1422 84) 92),Z2219,(R u57 Z2927 57)⟩,⟨Z678,(R Z1577 u15 15),Z2375,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z954,(R u36 Z1821 36),(R (R Z2563 u58 58) u178 178),Z3352⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,(R u84 Z1215 84),Z2064,Z2814⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,(R u85 Z1482 85),(R u37 Z2287 37),(R u121 Z2943 121)⟩,⟨Z723,Z1601,Z2409,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2616 u59 59) u179 179),Z3446⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,(R u57 Z1248 57),Z2126,Z2852⟩,⟨⟨Z505,Z4123,Z505,Z505⟩,Z1514,Z2336,(R u121 Z3029 121)⟩,⟨Z792,(R u36 Z1725 36),Z2429,Z3295⟩,⟨Z1076,(R u101 Z1938 101),(R u36 Z2650 36),Z3506⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z3933 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1326 92),Z2181,Z2888⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4151,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1541,Z2355,(R u57 Z3117 57)⟩,⟨(R Z829 u76 76),(R u36 Z1772 36),Z2484,Z3312⟩,⟨Z1128,(R u101 Z1987 101),(R u84 Z2686 84),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3703,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1180,Z2031,Z2795⟩,⟨⟨(R u1 Z411 1),Z4046,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 (R u84 Z1435 84) 92),Z2250,(R u121 Z2931 121)⟩,⟨Z684,(R u79 Z1585 79),Z2381,Z3205⟩,⟨(R (R Z960 u17 17) u20 20),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2586,Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u84 Z1220 84),(R u57 Z2076 57),(R Z2829 u53 53)⟩,⟨⟨Z476,Z4071,Z476,Z476⟩,(R u85 Z1493 85),(R u101 Z2304 101),(R u121 Z2974 121)⟩,⟨(R u79 Z756 79),Z1620,Z2414,Z3242⟩,⟨(R u92 (R u84 Z1030 84) 92),(R u37 Z1908 37),Z2632,Z3470⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3902,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u121 Z1274 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2859⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,Z1518,Z2342,(R u121 Z3039 121)⟩,⟨(R (R Z799 u12 12) u15 15),Z1729,Z2444,Z3299⟩,⟨(R u21 Z1081 21),Z1958,Z2658,Z3522⟩⟩,⟨⟨⟨Z333,(R (R Z3939 u12 12) u76 76),Z333,Z333⟩,Z1353,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2897⟩,⟨⟨(R u79 Z645 79),Z4163,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1545,Z2361,(R u121 Z3137 121)⟩,⟨Z903,Z1782,Z2488,Z3316⟩,⟨(R u21 Z1133 21),(R u101 Z1997 101),Z2764,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3747,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1192,Z2047,Z2799⟩,⟨⟨(R u1 Z420 1),Z4054,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1449 21),(R (R Z2271 u76 76) u100 100),(R u121 Z2935 121)⟩,⟨(R Z692 u142 142),(R u79 Z1589 79),Z2387,Z3209⟩,⟨(R u84 Z970 84),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2591,Z3420⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u84 Z1225 84),(R u121 Z2093 121),Z2838⟩,⟨⟨(R Z480 u12 12),Z4077,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1503,(R u101 Z2317 101),(R u121 Z2978 121)⟩,⟨(R u79 Z771 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2418 79),Z3260⟩,⟨(R u21 Z1044 21),(R u37 Z1914 37),Z2642,Z3488⟩⟩,⟨⟨⟨Z285,(R (R Z3918 u12 12) u76 76),Z285,Z285⟩,Z1293,Z2154,Z2871⟩,⟨⟨(R u79 Z551 79),Z4137,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1525,Z2346,Z3052⟩,⟨(R u79 Z806 79),Z1755,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3303⟩,⟨(R u85 Z1104 85),(R u37 Z1969 37),(R Z2669 u20 20),Z3546⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3951,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2201,Z2908⟩,⟨(R u79 Z657 79),Z1553,Z2367,(R u121 Z3150 121)⟩,⟨(R u84 Z922 84),(R Z1791 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3321⟩,⟨(R u21 Z1143 21),Z2011,Z2768,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3666,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1159 85),(R u36 Z2023 36),(R Z2777 u53 53)⟩,⟨⟨Z401,Z3958,Z401,Z401⟩,(R u92 Z1373 92),Z2214,(R u57 Z2924 57)⟩,⟨Z674,Z1562,Z2372,Z3178⟩,⟨Z927,(R (R Z1813 u97 97) u100 100),Z2551,Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3755,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1205 u20 20),(R Z2058 u100 100),Z2811⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1470 u157 157),(R u37 Z2278 37),(R u121 Z2940 121)⟩,⟨Z720,Z1597,(R Z2404 u15 15),Z3227⟩,⟨Z982,(R u101 Z1889 101),Z2610,Z3428⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1239 57),(R Z2112 u97 97),Z2849⟩,⟨⟨Z502,Z4117,Z502,Z502⟩,Z1511,Z2332,(R u121 Z3026 121)⟩,⟨(R u79 Z776 79),Z1712,(R u79 Z2426 79),Z3292⟩,⟨(R u85 Z1062 85),(R u101 Z1935 101),Z2647,Z3500⟩⟩,⟨⟨⟨Z291,(R (R Z3930 u12 12) u76 76),Z291,Z291⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2168,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z558,Z4146,Z558,Z558⟩,Z1536,Z2352,(R u57 Z3106 57)⟩,⟨Z817,Z1765,Z2478,Z3308⟩,⟨(R u85 Z1110 85),(R Z1983 u167 167),(R u84 Z2680 84),Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3690,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1169 85),(R u36 Z2028 36),Z2792⟩,⟨⟨Z405,Z4035,Z405,Z405⟩,(R u92 (R u84 Z1425 84) 92),Z2220,(R u57 Z2928 57)⟩,⟨Z681,(R Z1579 u15 15),Z2376,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z956,(R u36 Z1824 36),(R (R Z2565 u58 58) u178 178),Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1217,(R u57 Z2067 57),Z2815⟩,⟨⟨Z465,Z4068,Z465,Z465⟩,(R u85 Z1484 85),(R u37 Z2290 37),(R u121 Z2944 121)⟩,⟨(R u79 Z751 79),Z1606,Z2411,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u84 Z1024 84) 92),Z1905,(R (R Z2618 u59 59) u179 179),Z3447⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3871,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u57 Z1251 57),Z2135,(R Z2855 u117 117)⟩,⟨⟨(R Z506 u76 76),Z4124,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1515,Z2339,(R u121 Z3036 121)⟩,⟨Z793,(R u36 Z1726 36),Z2435,Z3296⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),Z2652,Z3517⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),(R (R Z3936 u12 12) u76 76),(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1339,Z2183,Z2889⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4152,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1542,Z2356,(R u57 Z3118 57)⟩,⟨Z883,(R u36 Z1773 36),Z2485,Z3313⟩,⟨Z1129,(R u101 Z1988 101),(R u84 Z2688 84),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,Z2035,Z2796⟩,⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 (R u84 Z1438 84) 92),Z2252,(R u121 Z2932 121)⟩,⟨Z685,Z1586,Z2382,Z3206⟩,⟨(R u84 Z967 84),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2588,Z3415⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z1221 84),(R u57 Z2080 57),(R Z2830 u53 53)⟩,⟨⟨Z477,Z4072,Z477,Z477⟩,Z1496,(R u101 Z2310 101),(R u121 Z2975 121)⟩,⟨(R u79 Z761 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2415 79),Z3252⟩,⟨(R u92 (R u84 Z1033 84) 92),(R u37 Z1910 37),Z2636,Z3471⟩⟩,⟨⟨⟨Z247,Z3908,Z247,Z247⟩,(R u121 Z1277 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2862⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4130,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1519,Z2343,(R u121 Z3040 121)⟩,⟨(R (R Z800 u12 12) u15 15),Z1730,Z2450,Z3300⟩,⟨(R u21 Z1082 21),(R u37 Z1959 37),(R u36 Z2659 36),Z3524⟩⟩,⟨⟨⟨(R u79 Z334 79),Z3945,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1355,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2901⟩,⟨⟨(R u79 Z647 79),Z4164,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1546,Z2362,(R u121 Z3138 121)⟩,⟨(R (R Z904 u17 17) u20 20),Z1783,(R u57 Z2490 57),Z3317⟩,⟨(R u21 Z1140 21),(R u101 Z1998 101),Z2765,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1196,Z2051,(R Z2802 u117 117)⟩,⟨⟨(R u1 Z421 1),Z4055,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1452 21),(R (R Z2273 u76 76) u100 100),(R u121 Z2936 121)⟩,⟨(R Z695 u142 142),(R u79 Z1591 79),Z2388,Z3210⟩,⟨(R u84 Z971 84),(R u37 Z1873 37),Z2592,Z3422⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u84 Z1226 84),(R u121 Z2096 121),Z2839⟩,⟨⟨(R Z481 u12 12),Z4078,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1504,(R u101 Z2322 101),(R u121 Z2979 121)⟩,⟨(R u79 Z772 79),(R u92 Z1633 92),Z2420,Z3261⟩,⟨(R u21 Z1046 21),(R Z1931 u166 166),Z2643,Z3489⟩⟩,⟨⟨⟨Z286,(R (R Z3923 u12 12) u76 76),Z286,Z286⟩,Z1296,Z2164,Z2872⟩,⟨⟨Z554,Z4139,Z554,Z554⟩,Z1529,Z2347,(R u92 Z3088 92)⟩,⟨(R u79 Z807 79),Z1756,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3304⟩,⟨(R u85 Z1106 85),(R u37 Z1970 37),Z2674,Z3547⟩⟩,⟨⟨⟨Z353,Z3952,Z353,Z353⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2202,Z2909⟩,⟨(R u79 Z660 79),Z1554,Z2368,(R Z3155 u117 117)⟩,⟨(R u84 Z923 84),Z1808,Z2541,Z3322⟩,⟨(R u21 Z1144 21),(R u36 Z2016 36),Z2769,Z3649⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
