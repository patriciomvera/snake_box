import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2744255 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318121824393) (lf 8117540287063797563540) (lf 3293533)) (node (lf 11342520453) (lf 1466419) (lf 122060556402848) (lf 10469998620)) (node (lf 117108525670533) (lf 103915996946589) (lf 15906676909) (lf 983107)) (node (lf 423372451980984334) (lf 127557845942408) (lf 3227907) (lf 423372451980984334))) (node (node (lf 2483101701) (lf 1532077) (lf 14564384981) (lf 3252619)) (node (lf 2951695242168969052172) (lf 32988906012692) (lf 9003074085041039229124) (lf 98967321215016)) (node (lf 10268893319) (lf 35738289143840) (lf 1007667) (lf 15772336214)) (node (lf 303139) (lf 1053962173398220994) (lf 3293461) (lf 303139))) (node (node (lf 2617319431) (lf 11611185293) (lf 4501428942933745877018) (lf 15771762704)) (node (lf 14161207443) (lf 1531963) (lf 9076843046387410583718) (lf 116560312827956)) (node (lf 119307817394325) (lf 11953868503918561476612) (lf 9224480056518695862450) (lf 1925244)) (node (lf 99517145063557) (lf 7449731143) (lf 3309867) (lf 99517145063557))) (node (node (lf 13745036271623) (lf 12819226767) (lf 14832804045) (lf 15771828248)) (node (lf 46732801122309) (lf 68723839311931) (lf 1908905) (lf 1925184)) (node (lf 33537319477269) (lf 14430101703) (lf 68727732019293) (lf 33537319477269)) (node (lf 127005338443943) (lf 14430150867) (lf 3293509) (lf 127005338443943)))) (node (node (node (lf 286727) (lf 1044931881915957412) (lf 1761367) (lf 3228003)) (node (lf 11342651529) (lf 11289668610479358230546) (lf 1053968771944571074) (lf 524323)) (node (lf 7822122132367603810436) (lf 4362592315) (lf 13503516619794991923246) (lf 1032259)) (node (lf 2214797329) (lf 745551) (lf 3326211) (lf 2214797329))) (node (node (lf 4630814725) (lf 1925307) (lf 14564384921) (lf 3342715)) (node (lf 792721505079378056) (lf 1098981675319574692) (lf 9003074085041038983332) (lf 116559507521576)) (node (lf 14429642887) (lf 1597507) (lf 67076786634802) (lf 126459138850916)) (node (lf 1351717) (lf 7315497029) (lf 3227941) (lf 1351717))) (node (node (lf 4764917767) (lf 3288719399) (lf 68725718605909) (lf 85772107743256)) (node (lf 29138736029715) (lf 8254890043) (lf 66527500755045) (lf 12080472116)) (node (lf 972861642219094152) (lf 15369674949) (lf 134705476960436) (lf 1032312)) (node (lf 125906229436549) (lf 4058707078566841466894) (lf 3227955) (lf 125906229436549))) (node (node (lf 22541666230281) (lf 26941189333009) (lf 1826911) (lf 10469269532)) (node (lf 99516071190675) (lf 35738221977629) (lf 876643) (lf 14227767363)) (node (lf 51131384569877) (lf 15503777927) (lf 68727664902236) (lf 51131384569877)) (node (lf 15503515783) (lf 14430134419) (lf 3227975) (lf 15503515783)))) (node (node (node (lf 1204357) (lf 385069) (lf 47834259308566) (lf 3195245)) (node (lf 112710479126669) (lf 1466515) (lf 55531981545509) (lf 14362001443)) (node (lf 47830433718291) (lf 8523358271) (lf 1076488969238724782) (lf 14227955796)) (node (lf 35736342732817) (lf 1679555) (lf 3227913) (lf 35736342732817))) (node (node (lf 10000375941) (lf 7315267629) (lf 14564368537) (lf 92368640737296)) (node (lf 3422724115) (lf 1098981675319459988) (lf 56631493189671) (lf 11275165736)) (node (lf 18143619751945) (lf 811075) (lf 2007251) (lf 15301853284)) (node (lf 55528894308389) (lf 13758931085) (lf 3211559) (lf 55528894308389))) (node (node (lf 11208302727) (lf 3154436111) (lf 51132995575837) (lf 10201071640)) (node (lf 15944596496389) (lf 12819341499) (lf 15638257893) (lf 12080627764)) (node (lf 10404369013426366930962) (lf 125907840311429) (lf 8523849851) (lf 10404369013426366930962)) (node (lf 1026919682631049348) (lf 16040714383) (lf 3178813) (lf 1026919682631049348))) (node (node (lf 9731907719) (lf 35737416605713) (lf 69825364418639) (lf 10469531676)) (node (lf 117110136283283) (lf 68723839311901) (lf 1925347) (lf 15301640259)) (node (lf 2214813719) (lf 8486466157489704943750) (lf 68726725247036) (lf 2214813719)) (node (lf 22542605918217) (lf 51132995510293) (lf 3195211) (lf 22542605918217)))) (node (node (node (lf 1597587) (lf 876591) (lf 9076798002144061571222) (lf 3244399)) (node (lf 3154255887) (lf 33538661834773) (lf 486445941139456068) (lf 1925155)) (node (lf 5838659603) (lf 35738356260913) (lf 1908913) (lf 14228111444)) (node (lf 10805813401) (lf 1794255) (lf 3293455) (lf 10805813401))) (node (node (lf 13221666949) (lf 3984766962290204639244) (lf 8255152219) (lf 116557896908816)) (node (lf 10134659219) (lf 135252682358934) (lf 468430992672604198) (lf 11275321384)) (node (lf 17593863929864) (lf 1859779) (lf 2023603) (lf 15436054630)) (node (lf 88255274378863047984037892) (lf 5436465223) (lf 3162411) (lf 88255274378863047984037892))) (node (node (lf 11208417415) (lf 11879702695) (lf 12839492372788972978204) (lf 117657945423896)) (node (lf 46730922074117) (lf 16845889723) (lf 15638257833) (lf 14362001472)) (node (lf 119859250946194) (lf 56630687948871) (lf 8523833403) (lf 119859250946194)) (node (lf 56627600613383) (lf 6107603027) (lf 3350935) (lf 56627600613383))) (node (node (lf 84122371432581) (lf 11879702673) (lf 14967070935) (lf 125354795368476)) (node (lf 99516071190661) (lf 95507501207548606221221916) (lf 68726792429613) (lf 876611)) (node (lf 6375858209) (lf 118760544960648) (lf 69826371108926) (lf 6375858209)) (node (lf 468400752277372936) (lf 50583239688212) (lf 3342667) (lf 468400752277372936))))) (node (node (node (node (lf 155653) (lf 128104984289447) (lf 9003002018649834406036) (lf 3342685)) (node (lf 92919001391241) (lf 3959857203) (lf 6913040483) (lf 10470015004)) (node (lf 117110136348821) (lf 103916332548268) (lf 1957999) (lf 1597560)) (node (lf 1318945) (lf 647245) (lf 3252619) (lf 1318945))) (node (node (lf 4630585349) (lf 1925293) (lf 14564384981) (lf 3187075)) (node (lf 720655664502898824) (lf 29140413874196) (lf 9003074085041039229092) (lf 11274813480)) (node (lf 118207768879239) (lf 292768064666468384) (lf 811091) (lf 14362280022)) (node (lf 319523) (lf 1679437) (lf 3326235) (lf 319523))) (node (node (lf 4764803079) (lf 15906218149) (lf 14967087323) (lf 9664659472)) (node (lf 7748434236364146507923) (lf 4228358203) (lf 9076870068535266164902) (lf 117659824472116)) (node (lf 720660063086346376) (lf 11953940561512599404548) (lf 16443547861) (lf 1032299)) (node (lf 125906229469349) (lf 5302181903) (lf 3326251) (lf 125906229469349))) (node (node (lf 22541666164743) (lf 16040452239) (lf 14832803997) (lf 10201530392)) (node (lf 83417800140907063963435012) (lf 68723570860085) (lf 1925227) (lf 983104)) (node (lf 51129505521685) (lf 15503843527) (lf 68727732019261) (lf 51129505521685)) (node (lf 11342766215) (lf 14698586323) (lf 3342661) (lf 11342766215)))) (node (node (node (lf 548883) (lf 1044928033423917192) (lf 52232641372183) (lf 3309923)) (node (lf 6198790635083801870468) (lf 1482931) (lf 1876069) (lf 548899)) (node (lf 7822230220957683957892) (lf 69823350956091) (lf 13503584176538449985582) (lf 1597566)) (node (lf 4362346521) (lf 876635) (lf 3350935) (lf 4362346521))) (node (node (lf 10000343173) (lf 128655344124076) (lf 14564384921) (lf 83572547584016)) (node (lf 792721505079361672) (lf 1098981675319574676) (lf 1892455) (lf 117659019165736)) (node (lf 1253401) (lf 565315) (lf 2023669) (lf 15301697636)) (node (lf 29140078370853) (lf 5167947789) (lf 3260709) (lf 29140078370853))) (node (node (lf 4765048839) (lf 4228259887) (lf 51133398294557) (lf 10200834072)) (node (lf 46730922074131) (lf 4228341811) (lf 66527500754985) (lf 15772057652)) (node (lf 972865490711134344) (lf 14295801989) (lf 16577781975) (lf 1032316)) (node (lf 810742502202318980) (lf 16040714439) (lf 3277107) (lf 810742502202318980))) (node (node (lf 9739988966106397196292) (lf 35737416622097) (lf 69825364451415) (lf 92369446043676)) (node (lf 117108257235091) (lf 68723839311925) (lf 1007723) (lf 14228676692)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 68727664902204) (lf 6936696433977169445004)) (node (lf 1035923583082487942) (lf 14698569875) (lf 3293511) (lf 1035923583082487942)))) (node (node (node (lf 1597573) (lf 483373) (lf 51682885550102) (lf 3309933)) (node (lf 112710479093893) (lf 12550824083) (lf 59930430971973) (lf 15301640227)) (node (lf 1677910023) (lf 8523341883) (lf 1958065) (lf 15772319828)) (node (lf 35736342700049) (lf 1794253) (lf 3326217) (lf 35736342700049))) (node (node (lf 11074117765) (lf 4094009381) (lf 1777817) (lf 98965710602256)) (node (lf 3422740499) (lf 12819161239) (lf 61029808136231) (lf 15771959336)) (node (lf 17593863946260) (lf 1614019) (lf 2007219) (lf 15435915366)) (node (lf 55528088969221) (lf 15906480269) (lf 3227943) (lf 55528088969221))) (node (node (lf 13355786375) (lf 7449468967) (lf 68725718556701) (lf 10201096216)) (node (lf 29139004497941) (lf 12685107355) (lf 15638257893) (lf 548928)) (node (lf 102814874558611) (lf 125908377182341) (lf 8389615707) (lf 102814874558611)) (node (lf 1368103) (lf 184723389923404) (lf 3195197) (lf 1368103))) (node (node (lf 92919001325703) (lf 35737416572945) (lf 6376054863) (lf 13087506460)) (node (lf 86321931657349) (lf 68723570810925) (lf 2056427) (lf 15302418532)) (node (lf 6375612443) (lf 13356277897) (lf 69827176546398) (lf 6375612443)) (node (lf 26940786647049) (lf 50583239802948) (lf 3244363) (lf 26940786647049)))) (node (node (node (lf 106662426886276) (lf 876603) (lf 9076770979996205891734) (lf 3285391)) (node (lf 3154239495) (lf 29140480991253) (lf 486445941139456036) (lf 983075)) (node (lf 5838659591) (lf 35738221944865) (lf 130857723297968) (lf 125358687682646)) (node (lf 10805813393) (lf 1925327) (lf 3178773) (lf 10805813393))) (node (node (lf 13221798021) (lf 11879686309) (lf 6241869851) (lf 117657408552976)) (node (lf 12013707411) (lf 135251876954262) (lf 495453140528185382) (lf 12080119860)) (node (lf 88520954929289) (lf 1613893) (lf 1859795) (lf 15436071014)) (node (lf 88255274414894044026257412) (lf 6376005711) (lf 3195179) (lf 88255274414894044026257412))) (node (node (lf 13355901063) (lf 12819243183) (lf 14832853205) (lf 125354526933016)) (node (lf 46732801155093) (lf 1548349) (lf 15638257833) (lf 15301640256)) (node (lf 1286173) (lf 56630687883271) (lf 114248139091603012690067514) (lf 1286173)) (node (lf 10846892702916925472774) (lf 5704933395) (lf 3178821) (lf 10846892702916925472774))) (node (node (lf 9731907717) (lf 11879686313) (lf 14967038159) (lf 10469859356)) (node (lf 117108257235077) (lf 95509714830349899919622172) (lf 13429720636300764741676) (lf 1925187)) (node (lf 4228079639) (lf 127556637982856) (lf 3162371) (lf 4228079639)) (node (lf 468400752277356552) (lf 119311307530389) (lf 3178833) (lf 468400752277356552))))) (node (node (node (node (lf 286725) (lf 97318121808009) (lf 9002984002601856041108) (lf 3318163)) (node (lf 10268844169) (lf 3557187603) (lf 106993846205060452603936802) (lf 11274616867)) (node (lf 117110136283269) (lf 103916332482716) (lf 69826438291535) (lf 1015875)) (node (lf 2214830105) (lf 745549) (lf 3260675) (lf 2214830105))) (node (node (lf 2483200005) (lf 1532079) (lf 119311441764505) (lf 3219847)) (node (lf 792713258540826760) (lf 32988905898004) (lf 8707908163813707907236) (lf 11274838056)) (node (lf 14429659287) (lf 35738289045536) (lf 811059) (lf 14362312790)) (node (lf 417827) (lf 5436448837) (lf 3326241) (lf 417827))) (node (node (lf 4764852231) (lf 15906349229) (lf 9224371956933029675162) (lf 9664692240)) (node (lf 1220629) (lf 4094124083) (lf 9076870067985174806694) (lf 125356405981236)) (node (lf 7969714099905612644488) (lf 14295867589) (lf 16443547829) (lf 1925246)) (node (lf 125905424130181) (lf 7449862223) (lf 3211569) (lf 125905424130181))) (node (node (lf 13745036271621) (lf 1450033) (lf 14832738461) (lf 10201563160)) (node (lf 83418980840616371454885892) (lf 68723570860061) (lf 893035) (lf 1015872)) (node (lf 51131384602653) (lf 15503909063) (lf 68727731888189) (lf 51131384602653)) (node (lf 15503532199) (lf 14295916691) (lf 3162439) (lf 15503532199)))) (node (node (node (lf 9518817198302440767492) (lf 1044931881915957384) (lf 51682885648454) (lf 3211625)) (node (lf 9887797121271134789636) (lf 12148170899) (lf 59930162520133) (lf 1597475)) (node (lf 1237015) (lf 4362592303) (lf 16040911055) (lf 117661971955796)) (node (lf 4362346513) (lf 12175328519692063703106) (lf 3178761) (lf 4362346513))) (node (node (lf 11074084997) (lf 3288703013) (lf 1777877) (lf 85771570872336)) (node (lf 1204243) (lf 1098977826827436180) (lf 61029942616135) (lf 125355600674856)) (node (lf 18143619768341) (lf 581699) (lf 2056437) (lf 15772450916)) (node (lf 55528357437477) (lf 7315628109) (lf 3309861) (lf 55528357437477))) (node (node (lf 9597689991) (lf 7449485359) (lf 68725718605853) (lf 92369177608216)) (node (lf 46731190509587) (lf 8254906427) (lf 66527500738601) (lf 12080578612)) (node (lf 972865490711117960) (lf 15369543813) (lf 2023655) (lf 972865490711117960)) (node (lf 1026915284316102788) (lf 13893165199) (lf 3309875) (lf 1026915284316102788))) (node (node (lf 9740061023700435124228) (lf 35737416605737) (lf 6376087639) (lf 98966515908636)) (node (lf 99516339626131) (lf 35738221912093) (lf 1941739) (lf 14362001475)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 68727664771132) (lf 8117288054694580748428)) (node (lf 1384489) (lf 8043744303020015894674) (lf 3342663) (lf 1384489)))) (node (node (node (lf 1204359) (lf 876589) (lf 9076798002144061571270) (lf 3342701)) (node (lf 918828891648401540) (lf 1482805) (lf 57731139018789) (lf 15435874339)) (node (lf 5838675991) (lf 8523341871) (lf 1941737) (lf 14228062292)) (node (lf 10625612834976674545680) (lf 1925325) (lf 3326221) (lf 10625612834976674545680))) (node (node (lf 13221601413) (lf 7315234853) (lf 1794139) (lf 9664200720)) (node (lf 5570224147) (lf 104465551376534) (lf 495453140528414790) (lf 11275272232)) (node (lf 13745371906056) (lf 1630403) (lf 2023651) (lf 15772467302)) (node (lf 55528894341157) (lf 1062970472097415308) (lf 3309863) (lf 55528894341157))) (node (node (lf 10134610055) (lf 7449600047) (lf 68725718491165) (lf 13087473688)) (node (lf 46731190542357) (lf 16845873339) (lf 128108608659625) (lf 1597504)) (node (lf 120407060603027) (lf 8412670172895966150788) (lf 8389615675) (lf 120407060603027)) (node (lf 25841275035655) (lf 1728595) (lf 3277117) (lf 25841275035655))) (node (node (lf 10268778631) (lf 11215841098488869093392) (lf 8523604055) (lf 116558702215196)) (node (lf 99516339658901) (lf 68723570810909) (lf 1941613) (lf 15435874371)) (node (lf 4228128791) (lf 15638143113) (lf 69827176546366) (lf 4228128791)) (node (lf 468400752277372964) (lf 50583239802900) (lf 3260747) (lf 468400752277372964)))) (node (node (node (lf 1089541) (lf 10994736881380318609442) (lf 9076798002144061472918) (lf 3309935)) (node (lf 9961593105863934074886) (lf 33538661720085) (lf 468429893160960036) (lf 1015843)) (node (lf 10268893331) (lf 292768064666468384) (lf 1007715) (lf 126458199326806)) (node (lf 10805780625) (lf 1794243) (lf 3227925) (lf 10805780625))) (node (node (lf 7231862348606289805445) (lf 12685025453) (lf 6376087635) (lf 125353990062096)) (node (lf 14161191059) (lf 135252682260630) (lf 9076870068535266394310) (lf 12080144436)) (node (lf 119307280507017) (lf 55531042086981) (lf 1859763) (lf 1925240)) (node (lf 99517413531813) (lf 7449747535) (lf 3244331) (lf 99517413531813))) (node (node (lf 13356032135) (lf 12819226791) (lf 14832853149) (lf 126454038577176)) (node (lf 46731190509573) (lf 35738222026805) (lf 1908965) (lf 15435874368)) (node (lf 33537051025429) (lf 12027664488512300269574) (lf 16846119099) (lf 33537051025429)) (node (lf 10847144907794593103878) (lf 6107619411) (lf 3227973) (lf 10847144907794593103878))) (node (node (lf 92919001325701) (lf 11879653521) (lf 1826977) (lf 15771861020)) (node (lf 117110136316053) (lf 95509714816837451367415836) (lf 13429788191944845393964) (lf 1597547)) (node (lf 6375858199) (lf 1044953874094915720) (lf 3187075) (lf 6375858199)) (node (lf 97318121824421) (lf 117112149942421) (lf 3178845) (lf 97318121824421))))) (node (node (node (node (lf 155655) (lf 792726454291169416) (lf 9003002018649834291348) (lf 3162467)) (node (lf 11342585993) (lf 3959840787) (lf 15504023779) (lf 12080021539)) (node (lf 6641530511650192507012) (lf 1564735) (lf 69826438291503) (lf 1597564)) (node (lf 4362346525) (lf 876621) (lf 3293443) (lf 4362346525))) (node (node (lf 4630683653) (lf 1925295) (lf 1777879) (lf 3309947)) (node (lf 792721505079378060) (lf 846776247694688404) (lf 9003056068993060733092) (lf 13087604776)) (node (lf 14429642899) (lf 35738154827808) (lf 679987) (lf 14362329174)) (node (lf 811043) (lf 6241755205) (lf 3178789) (lf 811043))) (node (node (lf 2617434119) (lf 15906218125) (lf 1810525) (lf 9664708624)) (node (lf 15944596496403) (lf 4094124059) (lf 1908841) (lf 126455917625396)) (node (lf 972865490711134356) (lf 15369609413) (lf 16443416757) (lf 1015928)) (node (lf 125906229502117) (lf 7449731087) (lf 3162419) (lf 125906229502117))) (node (node (lf 22541666164741) (lf 35737416622121) (lf 121510330736797) (lf 10201579544)) (node (lf 86321931657363) (lf 35738221977645) (lf 909419) (lf 1032256)) (node (lf 51129237020685) (lf 14430036103) (lf 68726792364093) (lf 51129237020685)) (node (lf 15503581351) (lf 14698602707) (lf 3211591) (lf 15503581351)))) (node (node (node (lf 1106053) (lf 1044931881915941000) (lf 51682885648406) (lf 3178861)) (node (lf 86321394720901) (lf 1532083) (lf 59930162520101) (lf 14227767331)) (node (lf 1677910035) (lf 69823350956079) (lf 16040911023) (lf 125358553464916)) (node (lf 35736342732825) (lf 1695949) (lf 3211529) (lf 35736342732825))) (node (node (lf 13221568645) (lf 4094042157) (lf 14564368537) (lf 9663963152)) (node (lf 1543675923) (lf 9002857884217955877012) (lf 61029808365639) (lf 126455112319016)) (node (lf 13745439023113) (lf 680003) (lf 2007267) (lf 15301836900)) (node (lf 29139809902597) (lf 6241755149) (lf 3326245) (lf 29139809902597))) (node (node (lf 10134560903) (lf 4228243495) (lf 68725718556749) (lf 98966247473176)) (node (lf 46732801122323) (lf 4501284810151336230938) (lf 1621353597059760168) (lf 12080611380)) (node (lf 6107144219) (lf 125908377247941) (lf 2023639) (lf 6107144219)) (node (lf 1026919682362613892) (lf 14966972559) (lf 3326259) (lf 1026919682362613892))) (node (node (lf 84122371432583) (lf 26941055115281) (lf 8523604059) (lf 10469507100)) (node (lf 117108525670547) (lf 68723839311917) (lf 1958123) (lf 14362894422)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 563017030879117372) (lf 8117414157133615890572)) (node (lf 26940786663461) (lf 1744981) (lf 3162443) (lf 26940786663461)))) (node (node (node (lf 1597575) (lf 483375) (lf 8191327264458147414166) (lf 3211631)) (node (lf 918828892453707908) (lf 33538661834789) (lf 59930162274341) (lf 876579)) (node (lf 47830433718279) (lf 12819316910) (lf 1941681) (lf 14228095060)) (node (lf 88521223381137) (lf 1695939) (lf 3244303) (lf 88521223381137))) (node (node (lf 11074183301) (lf 7315365933) (lf 6376104027) (lf 9664225296)) (node (lf 3025491222364862709779) (lf 135252682358950) (lf 495453140528414758) (lf 11275305000)) (node (lf 17593863946248) (lf 1728707) (lf 2023635) (lf 15436021862)) (node (lf 88253503491431971867082756) (lf 1695823) (lf 3326247) (lf 88253503491431971867082756))) (node (node (lf 11208351879) (lf 7449468943) (lf 12839352759550854397980) (lf 116558433779736)) (node (lf 29138736029701) (lf 12819325083) (lf 1908967) (lf 14227767360)) (node (lf 102265051635858) (lf 1630279) (lf 8523833435) (lf 102265051635858)) (node (lf 56628003282983) (lf 5839167571) (lf 3326269) (lf 56628003282983))) (node (node (lf 11342520455) (lf 11879702697) (lf 8523604047) (lf 117658213859356)) (node (lf 117108525703317) (lf 68723570745373) (lf 68726792429645) (lf 15436636262)) (node (lf 6375612439) (lf 127557845958852) (lf 69827176415294) (lf 6375612439)) (node (lf 468396903785332744) (lf 46734747664404) (lf 3293515) (lf 468396903785332744)))) (node (node (node (lf 1409359877) (lf 1433773) (lf 9076798001593970114710) (lf 3342703)) (node (lf 113261375774854) (lf 32988906012708) (lf 486445941139210276) (lf 1032227)) (node (lf 118207768879251) (lf 35738289143856) (lf 1007699) (lf 14362173526)) (node (lf 88521156264080) (lf 1925339) (lf 3277077) (lf 88521156264080))) (node (node (lf 1543577607) (lf 12684992677) (lf 8255168603) (lf 126453501706256)) (node (lf 10403111059) (lf 1107989973884518550) (lf 9076870068535266394278) (lf 13087703092)) (node (lf 88520954912905) (lf 55531042021381) (lf 1728691) (lf 1015915)) (node (lf 95119098552453) (lf 6375989319) (lf 3260715) (lf 95119098552453))) (node (node (lf 1122313) (lf 11745419407) (lf 121510733455517) (lf 10201423896)) (node (lf 46732801187861) (lf 35738222026781) (lf 15638241449) (lf 876608)) (node (lf 51129237069845) (lf 12027736546106338197510) (lf 138004414546106) (lf 51129237069845)) (node (lf 11745435815) (lf 5839151123) (lf 3260741) (lf 11745435815))) (node (node (lf 10268778629) (lf 797232803100295312) (lf 1810593) (lf 10469965852)) (node (lf 99516339626117) (lf 103916399665309) (lf 15906676941) (lf 1925315)) (node (lf 279240770828025870) (lf 127557845958792) (lf 3195139) (lf 279240770828025870)) (node (lf 92919941079177) (lf 9003002018649834406084) (lf 3277149) (lf 92919941079177))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf22adc4eb0ab5 0xac215ac2b50a72 0xae2153c2a70a66 0x70415342b18516) (w 0x15442bb42bd81fe 0x1d3e1eb840e8e9b 0x1d462b4851f07e5 0x2523a9c51f0aed)) (q (w 0x36c15043b18762 0x129429784a88eab 0x5bc1698158894b 0x149c207415982da) (w 0x101c29884008953 0x101e1eb83f48803 0x1072297c5510ad9 0xd8420bc4170a6e))) (q (q (w 0xd2c202441d88f6 0x120c25a4757820a 0x1d6e07e84028eb3 0x106a3aec6250be1) (w 0x147c2b9475f86ca 0xffa3b1c40d0ec3 0x151c3ad4765868a 0x70c396822a8eb7)) (q (w 0x3f433a4767837a 0xd1420047698cda 0x170430285f68ed7 0xaea3b6c21d071a) (w 0xf1c3b1476f83c6 0xd9c00d43c78786 0x1dc618382b88ec7 0x170e10e858b0b85)))) (q (q (q (w 0x12723b9c1e30569 0x3dc36047758a4a 0xaaa3b4c76901ea 0x1de62a387778516) (w 0x6a3bdc23b0455 0xa4400d47038e06 0x130e2a684c28efb 0xcd43b1477f83ca)) (q (w 0x1e061eb83f68ec7 0xaea3c1c1990289 0xfda3c2c5370a7e 0x170410e47878a4e) (w 0x1e261e585108b83 0x15341b4877d0575 0x1d4c207477d83ca 0x1e362a782ba8f17))) (q (q (w 0x1c2c090811d0035 0x1e4604281448f1f 0x5323c9c4470ad9 0xd24253479581e6) (w 0x1e662ae85408f2f 0x1d761c6875d0c2d 0x6a40fa479b8a12 0x1e7e18883248f3b)) (q (w 0x16f43d0c6210b01 0xc443a647a3801a 0x343d085f28f4b 0x18842f947a1871a) (w 0x1ea628e849a8f4f 0x28a3d5c2db0555 0x6c424e47ad8122 0x16262c585888f5f))))) (q (q (q (q (w 0x12622c5c28d0185 0x15023d8c3f30a46 0x15761f3855d051e 0x1e923d9c07b0701) (w 0xbac2b647b588d2 0x15aa3dcc5510f6f 0x13d42b447bb89ea 0x160c2c0800c8f7b)) (q (w 0xa8c29383f48b03 0x1e661f387988b07 0xaa23dfc3a90ad1 0x1e8c10e42a98516) (w 0x16f62de821c8f47 0x1f061fa851f0ad1 0xe323e1c51d0931 0xbfc11545f38be6))) (q (q (w 0x147c2b643018602 0x1f163c382a28a3f 0xaaa3e3c0370555 0x36c151423f847e) (w 0x1f2e29085768f93 0x15ee2be857b0019 0x129a2bec1150265 0x35c09c47cd86a6)) (q (w 0x1eee17587ba8f9f 0xa843e8c5210ad9 0x1f5614082b88fa7 0x28a3ebc3530801) (w 0x37c15047d980f2 0x1f76175829e8fb7 0x1f623efc3e10831 0xb4c18147d9811e)))) (q (q (q (w 0x1f8e044814c8fc3 0x19ba3f2c10d0821 0xb6c3bb47e785ea 0xfb606083ec8fd3) (w 0xc9a3f5c33b0801 0x15da3f6c2f1031e 0x1fc623a87ef8622 0xbd43f9c4530ad9)) (q (w 0xa8c292849a8feb 0x1fe622984068fef 0x13c437f83ed0a81 0x1fe21cfc4f3073e) (w 0x114c1fa43ed81aa 0x1ff621383788ff7 0x88610f8221062d 0xaa23ffc47b0829))) (q (q (w 0x11e420a47c78f8e 0xfa420d480187ce 0x20162a781271007 0x1fca403c1270e05) (w 0x17415d47f38aa2 0x141c3b6480980b6 0x121c25f480b8a0a 0x203e12e81ea901b)) (q (w 0x203a408c0510295 0x106c15d82b91012 0xb4156480f824a 0x1e52409c0f9029a) (w 0xd5c262481580fe 0xac0a348178a06 0x3d415348198296 0x20761ab84b89037)))))) (q (q (q (q (q (w 0xa9a40fc4210fbd 0x12f2410c02b005a 0x11d43a648238a06 0x1dee12d877a904b) (w 0x25a413c4750e9d 0x162400640978766 0x13442a584c08767 0x7a415d4589890e)) (q (w 0x20ae16883169053 0x20b62a281c90559 0xa2c158825d0575 0x20be1ab837884bb) (w 0xac2418c483096d 0x97441548338a9a 0x8fc156482b8562 0x20d617887f2847f))) (q (q (w 0x1fc241bc4830971 0x20ac15548398aa2 0x135c1bf482b8516 0x208e1ab88229077) (w 0x12f241ec0df0ff5 0xbc202483f890e 0x210e2a885749083 0x1772422c3691075)) (q (w 0x1e9e1a1838d0f4e 0x211e01982410399 0x157a1d8c0350761 0x13bc288455f89e6) (w 0xdc619a83708a23 0xd52244c3390911 0x109c20e43558666 0x1e262778788883b)))) (q (q (q (w 0x13ea27ec4e509f9 0x68c0ed44fb89ca 0x7760d181dc83b7 0xd0a144c1a50511) (w 0xcb41ae43438656 0xd7e196835e86bb 0x142a0dbc1a1036d 0xcac1a0450b89ce)) (q (w 0x142627385088683 0x6e2242c4e90909 0x6840dd41b98342 0x1e5e2a187968377) (w 0x1f323ecc1970fb1 0xcd43be47cd8a86 0xf1e23883c68efb 0x32405c4e71015))) (q (q (w 0x15fc00645878b0e 0x362c2800c8aff 0x8722c2c5b90439 0x16fc10e45b98b76) (w 0x16ee2e48288843b 0xa222dfc5cb0511 0x171c14445c98b9a 0xa262e782888b8f)) (q (w 0xe322e5c5ef0719 0x17d41c645cd8be2 0x17be2fb838c8b9f 0x12121c6c5f90719) (w 0x182c24245f18c12 0x121630384848beb 0x156a2fbc6290ab5 0x188c2f2455b8c4e))))) (q (q (q (q (w 0x161631185848bcb 0x172a2e3c6230b8d 0x188c24245cb8c46 0x174e31285d2890b) (w 0x15fa2fcc6250c21 0x18942dc457f8c4a 0x173631285cc8b73 0x16722c8c6210b21)) (q (w 0x18842d4459d8c42 0x16ce31085b28b53 0x17a22eec6210bb9 0x18842dd45e98c42) (w 0x17c631085f08b77 0x177a2d5c61b0b55 0x186c00645df8c36 0x87630d821c801b))) (q (q (w 0x16622e7c61b0b9d 0x18142d045998c0a 0x178630285e08b43 0x18022f5c6050bd5) (w 0x18142c346018c0a 0x17be30285ee8b0f 0x168a2d7c5d90b5d 0x17642db45a38bb2)) (q (w 0x164e2ec85928b6f 0x16522ebc5d90bad 0x17642d245958bb2 0xa262ec82888b4b) (w 0x6a2ecc6ff0035 0xcdc00d4397872e 0xcce199801a866f 0x6a302c68d0035)))) (q (q (q (w 0xca400d46078dfa 0xcd619a801a8653 0x6a19cc3390035 0xe7400d43918722) (w 0x1826353801a873b 0x6a305c6f30035 0x1b5400d46118dd6 0x1886383801a8c37)) (q (w 0x6a311c70b0035 0x1bdc00d46258dde 0x18a632a801a8c4f 0x6a32ac6bf0035) (w 0x641d0401b8ce6 0x4e00983a08033 0x17d200bc0170741 0x69c24243a1834e))) (q (q (w 0x17c60d385f0890b 0x1fda2fac54f101d 0x47430d46738362 0x6c424f468d8242) (w 0x6c43ba829e8d4f 0x1b5603a88448d7f 0x1bae17482eb0d01 0x1bbe14282830f45)) (q (w 0x1bce15282a1035e 0x1bde26e83490701 0x4c00b80190e05 0xd341c046fd8e7a) (w 0x47419946ff89ba 0x47438147078242 0x1534260470b8242 0xc823fbc1e50eeb))))))) (q (q (q (q (q (q (w 0xba4193480f8622 0x212606f83f6908b 0x203a425c4e106fd 0xea43b6484d85d2) (w 0x126c24e84e50462 0x11cc23685ee909f 0x1c1c19a837c90a3 0xab2429c11d0242)) (q (w 0xbc433648558382 0x78c19b485785d6 0xf9419948598f0a 0xf6c1ec87a090b7) (w 0x1e1e3c382a090bb 0x217e0eb81d90f45 0x4e2430c0ed0c21 0x6840fa486381a2))) (q (q (w 0x3141fb48658346 0x32c087813290cf 0x21ae246852890d3 0x21b617e821d0ba9) (w 0x100a437c00d0b3d 0x31c2c348718206 0x5c00c861a90e7 0x5c31148758026)) (q (w 0x2aa43bc7450026 0x15da43cc08f00f6 0x44c09b487b8626 0x126c349487d80c6) (w 0x188a43fc1a1034e 0x15ac39f48818252 0xbe2441c4e509d6 0x13ac2b448858ba2)))) (q (q (q (w 0x22260338340910f 0xb94445c5550ad9 0x1d5e2a3875685cb 0x15d2403c129100d) (w 0xfca446c24b049a 0x15e2447c32f0656 0xaba448c24b049a 0x9c24f48938516)) (q (w 0x225e11884fc912b 0x9c1a083b30bc5 0x13a424d48998656 0x4a409386209137) (w 0x221e2728886913b 0x1ec244fc22f0ae1 0x222a3d8c4f7067a 0x123c29448a185c2))) (q (q (w 0x39643780e49147 0x20c2437c0490971 0x4e2452c24d0492 0x126a453c06701b2) (w 0xf1425a48a98906 0x21be023886e9157 0x22b60d980270939 0x2252457c4830931)) (q (w 0xeb424f48958366 0x139c2b9449f874e 0x15642bb48b189d6 0xeb424c48b38616) (w 0x22de1b284bc916b 0x226a45cc48310dd 0x8bc2b5489b89ca 0xc2c19048bb89f2))))) (q (q (q (q (w 0x228e2b088a2917b 0x3923e1c7c30ad5 0xec19948bf815e 0x230e24185289183) (w 0x231617083090641 0x1ea627c87a91175 0x7ea44fc231113d 0x1d7a45dc1b300ce)) (q (w 0xc92463c3e10846 0x11a43a648c9861a 0x5f60be81329197 0xc9a43ac6e110e9) (w 0x16cc0ee48cd85e2 0x23462ac8574919f 0x13ea469c0190669 0x142246ac5ef0c26))) (q (q (w 0xbbc3d148d78c3e 0x23662a9856c8f47 0x170245ec2e11179 0x1dda46dc26704da) (w 0x5c31248dd8206 0x237e39080190026 0x153c1b381290835 0x238e16f832091c3)) (q (w 0xdfa472c3d907e5 0x23a626b88e786ca 0x1602475c2db0641 0x21f643e8869114e) (w 0x21da476c0171181 0x127243bc7450032 0x41400d48ef83de 0xd9c46948f18206)))) (q (q (q (w 0x9e405348d386c2 0x23ce078833484f3 0x23c247ac365082d 0x1ec1bf48f181e2) (w 0x23e6038837e91ef 0xdda244c4f10911 0x101247dc37f005e 0x4a420b48fd81e2)) (q (w 0xfa419b48ff86ce 0xd561aa83789203 0xaaa481c5510ae5 0x2322482c1030602) (w 0xbbc193426b84d6 0x1fee06a87fa9193 0xc92483c49307e5 0x17843094909914a))) (q (q (w 0x9c485c4fb0686 0x1d42486c3f5046e 0x20c23a8c4f7067a 0xc34484490f8a16) (w 0xcfc06c83f89213 0x244e175856a9223 0xaaa48ac60f09f5 0x15404f491781ea)) (q (w 0x11a42bb43cf879e 0x20a62a688289233 0x1e4a48dc4470a5d 0x1440a4479385b6) (w 0x49420c491d8576 0x248603c814c923f 0x1e1609287850835 0x532491c075066d)))))) (q (q (q (q (q (w 0xd0a492c147009e 0x732493c57b0bb6 0x151c15541cd847e 0x14040e384a2847f) (w 0x39c07986089253 0x24b61f0841a9257 0x7aa497c0ed0c11 0xf1c1e4493180b2)) (q (w 0xf261f083fe878f 0x24ce216834907fd 0x24b249ac0ff1059 0x3fc497492d8252) (w 0xbbc44f8326925f 0x10dc21e83f4913f 0x1e040978410926f 0x24e6195832f065a))) (q (q (w 0xcac19780db07ed 0x24f62a885289277 0xe61ff80390805 0x1ba23cac07d0f29) (w 0x114c447493f87ee 0x1d6e217875a9283 0x250e080834b0801 0x1bfa4a2c3490de1)) (q (w 0xd8c25e494780fe 0x252e266849c9293 0x5624a6c1c30411 0x11ec24040938126) (w 0x22de2a588b682b3 0x253e197832d0821 0xcc419581b11295 0x254612181ca9297)))) (q (q (q (w 0x1bb24a9c0890291 0x152c3af49558822 0x255e1a484048ebf 0x1bd24acc36511f5) (w 0x9cc192495b906e 0x257e0c5813692bb 0x258620a805b0831 0x255a1b6c36d082d)) (q (w 0xd9c1bf49578a86 0x25960c5832092c7 0x255a4b3c3e50805 0x1384352496987ca) (w 0xcc4197893c92d7 0x25be1f4875e92db 0xdda4b8c0910155 0xd844b9c4dd0692))) (q (q (w 0x25de0d484a492eb 0xcc419584c90931 0xf261a483c892f3 0x1e7a4bdc307057d) (w 0x1d7c2fa497d831a 0x1d4194829107d2 0x25fe09283810112 0xe024c0c3e70831)) (q (w 0x24fa4bfc97f00fe 0x2544250493f81fa 0x2546298853b094e 0xcb420684750e11) (w 0x25fe197897f0dda 0xcac19780c5127d 0x260e0758968927f 0x4844c2c0750295))))) (q (q (q (q (w 0x2476090891c930f 0x25fa4c4c199028d 0x4944aa497f89ba 0x2556197832d021a) (w 0x25fa4c5c54f057d 0x7944ad497f8866 0x252c352495b83a6 0x794352498d8112)) (q (w 0x263e26484cd0dea 0x133435280890701 0x2646380897f0de2 0x25fc378898d0e01) (w 0x264e4aa814a931b 0x25aa4cac98d0701 0x18dc338884504e6 0x60c0ce81990da6))) (q (q (w 0x10cc4ca898d1326 0x25ae2638990908b 0xab24c6c1e50575 0x25aa4c8c0fd0a8e) (w 0x255412e496b8866 0x1c144a086710602 0xa9c15686e90a56 0x24fc24e81a91322)) (q (w 0x1bc4198832b0df6 0x211435e828b12fe 0x14bc382484592d6 0x20ac29b875b088e) (w 0xec16d87070e12 0x3f42a389910556 0x1e124a0c28b108a 0x25ae2a7805100a6)))) (q (q (q (w 0x256a4bfc94b0e01 0x99418f495b865a 0xad41048993860e 0xcac24e81a912b6) (w 0x14f415d495b8662 0xd2c3be854d0fee 0x256c4c784c90dea 0x25fc352870109c2)) (q (w 0x250435e477d908a 0x1f7a3bec6d30efa 0x1da43bc47df8a9e 0xfbc17582f10d7a) (w 0x1da63be86d305b6 0x25123bcc2810541 0x21323b4c8450ed2 0x1da4382477d830e))) (q (q (w 0x1514156476992aa 0x3a415648458516 0x52a4a0c5450386 0x19c24a2c4330112) (w 0x2332424c1991092 0x18dc33886d304e6 0x2140c181990d4a 0x24fc0a481470112)) (q (w 0x23364aa84330e0a 0xcac1978849028d 0x255421987690dd2 0xcbc43388cd0d7a) (w 0x1da63b486e90656 0x72a424c1990285 0x55406142418482 0x454208415587d6)))))))) (q (q (q (q (q (q (q (w 0xcbc19686ed07d7 0x2112433c7690ca6 0x109c43348cd8386 0xcbc19683ea90cf) (w 0x4c00c8610927f 0x18424aac713002e 0x24024adc0e901f2 0x152c20b841906de)) (q (w 0x78413b820c9203 0x25fe2a682b683c3 0xdc24c7c3d70821 0xddc1c083cb00a6) (w 0xeb421b838c8797 0x231e2a588c6932b 0x76a4cbc03b0395 0x266625a84b904a6))) (q (q (w 0xeca4cdc4870fed 0x18a24cec0cf01c2 0x198400980170032 0xf94078858a933f) (w 0x2686168822a8b17 0xf22377c6ef0541 0xbcc2b643c98a86 0x269608a840e9347)) (q (w 0x2140a149a787ae 0x49421484169353 0x266e26a899a9357 0x1e2a3b2c4610ec9) (w 0x1a4a3c5c4750622 0x132c2648685119a 0x20b607c882c935b 0xc824d7c3070641)))) (q (q (q (w 0x49420d49b185e2 0x17c19d87fc9367 0x1a5425c81f706ae 0x127427084d70d0a) (w 0xf5c34884dd0d26 0x6840d281a30a52 0x1ff62a884c7034e 0x14142e583dd06b9)) (q (w 0x179434a84b70972 0x13dc1a085db09ae 0x14a4349887f093a 0x140d281a309ba) (w 0x1a2c0d381a10012 0x1ff42a884c70d2e 0x151c0828854800b 0x1a2e094876e8013))) (q (q (w 0x1a7a34bc1870265 0x1812002c69d000a 0x1a723b7c121023a 0x78c15a8307104a) (w 0x1a7c07480f90c0a 0xdea3fec54f0d22 0x12e419d83570112 0x69c0d081a3093a)) (q (w 0x153434a89ad000a 0x1a6c3fe88cd0d26 0x1dbc07c88548ffb 0x1ff6145852b0ffa) (w 0x2434788270d3d 0x434092876f0d22 0x8f44d0476f8516 0x70403e82a7041e))))) (q (q (q (q (w 0x22410748558d32 0xc041688305047a 0x9740028699054e 0x26863fe876f0562) (w 0xb5c41585310185 0x18144d081bd0456 0x974002869910aa 0x1dbc15d81e30562)) (q (w 0x181242ac7fd0516 0x21544d0c0e901f2 0x1ff43b782bb03c6 0x63c4d8476f8516) (w 0xc1c34e86890ffb 0x192c07688558cd2 0x21524d6c2b10ede 0x78c4d6860501fe))) (q (q (w 0x192c14582bb0562 0xac10548558ede 0x1e2c34f49ad8382 0x4a44dac6910d12) (w 0x1415989ad0c0a 0x1a224d6c0b9021a 0x181407f86690d2e 0x2e44d682b700b2)) (q (w 0x192c1458855021a 0x1e2a42ac0c50ede 0x1a44344878b822a 0x192c42a854f0d3e) (w 0x1e2c34f48558ede 0x8224d6c76f0c96 0x49c12d86050382 0x140ef825d056e)))) (q (q (q (w 0x26de145854f0d16 0xc0409980d50cd1 0x240e0868f054e 0x43409386050316) (w 0x1a2c3b7864b0d32 0x1a444db828b0a9e 0x19a24dcc855135a 0xa9c34e87fd0602)) (q (w 0x192c34c81c11377 0xc1c4db88550ede 0x1a442a789b90562 0x6f44dd49bd935a) (w 0xfa406182d70456 0xac418389bd0c0a 0x153c34589b71372 0xa2c34c89ad0d22))) (q (q (w 0x1a2442a876f0c96 0x1816234840e85af 0x203a3b7c1e71019 0xd942c4480d8316) (w 0x11a421384148b13 0x1544294857307aa 0x12f434f85030d3a 0x15340d381a506ca)) (q (w 0x1a542668693090e 0x111c3de48558996 0x1a3c1a489330942 0x154429483d507ae) (w 0x121c0d381a50d3e 0x215434884cb0d2a 0x1a1426686930a8a 0x1a7434d800505ae)))))) (q (q (q (q (q (w 0x18bc0ce80a88d37 0x268402b868904e6 0x7dc02f886504ca 0x1a1434d81a10346) (w 0x15e14582bb05ae 0x19a419082f10d39 0x1ef60c181970d12 0x1ef431782730d11)) (q (w 0xac418380570286 0x68c0fb805f10ca 0xb5c342869b0342 0xd5c219837e80af) (w 0x15c2a686950972 0x7dc02f8005034e 0x1a1434d81a10346 0x4944da405785ae))) (q (q (w 0x103a02bc057021a 0x127434947618ec2 0x10b41c0833b0692 0x69c0d083d70d1e) (w 0x1a3c49e869c8d1f 0x140d381a50d3e 0x6840d181f700be 0x1a3e16b86850d36)) (q (w 0x1a4e34f85510d39 0xdfc240847911a5 0x19a4213819b0dfe 0x15a42b5844705e2) (w 0x1a2443f84ff0d3a 0x1434c84f50d26 0x192c034862f00be 0x6840d181f700ae)))) (q (q (q (w 0x1a4416b86850d36 0x109c47440578d1e 0x18bc25b86948c5f 0x69c0d1851b0a06) (w 0x15c34d800504ca 0x7dc02f868f0d22 0x1a140d081a310ca 0x15aa002c69b05ae)) (q (w 0xbac344405789f6 0x69414f80050d0e 0x1600286870342 0x1f8a0d0c3570fc9) (w 0x2240a141a38866 0x69e06287ea834b 0x1a7216bc54d0edd 0x47c4b74005800a))) (q (q (w 0x192e215875e8c5f 0x21e2334c429028d 0x1da432946858336 0xe8619883a08ca7) (w 0x12122f8c3310be1 0x24ec32943318662 0x1a1e07e895a890b 0x260a1e4c4230791)) (q (w 0x10ac31746898862 0x1a3e21686f68c5f 0x20da348c4330da9 0x132445c46938992) (w 0x1a6649c86528d2b 0x56234dc5431265 0x153c4964159884e 0x1a7e21989468d3b))))) (q (q (q (q (w 0x782345c54f0d15 0x108c4ba41e189b2 0x1da627289948dab 0x1d423b7c4c91151) (w 0x153c3c24751889e 0x9ae0c6826a8f0b 0x1ea23dec5471209 0xa344a047a9845a)) (q (w 0x1ec622787b08fcb 0x1ca626584cd0e51 0x18f631e84c90c7d 0x1eba31fc0b91005) (w 0x34443947af8906 0x6447640d1800a 0x1ebe26487ae8fd7 0x200e0ec806303ed))) (q (q (w 0x76a42ac005124d 0x44420748658082 0x1cc0f1820a90e7 0x22a626686b890ff) (w 0x42e00a800f0215 0x103408883590f41 0x23ca3d0c0050e9e 0x1efc1f948b9820a)) (q (w 0x9c3d148ed889e 0x141fa83f30ada 0x15ec2cd80e28f47 0x8b40dd48f3800a) (w 0x248607c8920920b 0x249e08f80e9028d 0x3f42a381cd1321 0x261458008839b)))) (q (q (q (w 0x105a496c0db0ce5 0x200220bc04f00a6 0xd52400c54b06ca 0x15ca038c00f00e2) (w 0x1d821aac55708d6 0x103a499c11508ea 0xd7a49cc11508da 0x11c43b6493b8bda)) (q (w 0x1d5249ec00508d6 0x4544af47558506 0x202e002880a9283 0x217a379c0050de5) (w 0x14427485f800a 0x15ee002857a909f 0x15fa006c0050019 0x1442e457f800a))) (q (q (w 0xece00283b290bb 0x161a2c0c0050b01 0x142e04587800a 0x170e00285c28b83) (w 0x16122dec0050b79 0x142dc4585800a 0x876002821c8b73 0x236a3b6c0050ed9)) (q (w 0x1443648db800a 0x21f6002887c90db 0x22fa072c00501c9 0x1444c48bf800a) (w 0x1bbe00286ee9133 0x1c0a002c0051339 0x17024a3c0e701e6 0x2740c0495b8b0e))))))) (q (q (q (q (q (q (w 0x90c11d851a92df 0x260e2bd858c92eb 0x76e2de85b303b5 0xe324cac4710af1) (w 0x49c20c499d8766 0x1f7a4d0c3e90a9e 0x17f422b47df824a 0x62c2be49ad8b96)) (q (w 0x26de05788f2936b 0x1f4a4dcc24d0a11 0x1f6a4ddc45301be 0x15344c647db85d2) (w 0x3ec2188400931b 0xac1bc49bd8696 0x26924dfc34b0802 0x2540b549a588ea))) (q (q (w 0x51c2ec8085017e 0x19f440a8925029a 0x31406d80df0cc2 0x176a04ac3950446) (w 0x2f42ec416b8b0a 0x13cc3e382ab0a82 0x17a41af47c789e2 0x10cc0a649c18be6)) (q (w 0x52c05c814c9387 0x47409085d8938b 0x1d34237880a938f 0x62409b49c98aea) (w 0x273606d81349397 0xae24e7c1250295 0x532498c2b71262 0x153425e49d181f6)))) (q (q (q (w 0xecc49d49d389e2 0x27562a885689277 0x128246bc5c311ad 0x20424cbc4a3132e) (w 0x3ac0a4405980b2 0xc4418f4811823e 0xd9441c872093af 0x27663a286e10e82)) (q (w 0x274e4ec84ef13a5 0x7324ecc18b0f3d 0x135c4e941cd8516 0x276e13e864093a7) (w 0x89c39687670945 0x1d9e27884ed0452 0x245c3a082eb0d95 0x6440c9867d0cc2))) (q (q (w 0xc9416d85390a56 0x276c18f86e104ca 0x1b8418886e104ca 0x4344bd45398e8a) (w 0x1d1418886e0922f 0xc7c175874092f7 0x25ee370826512f6 0xeca4edc1c10bb1)) (q (w 0x264c37049dd8232 0x277e14582b69327 0x25ec36585391326 0x1cb42a287669327) (w 0x27860c583248ecf 0xaf418389c70cc2 0xbc433e82b70576 0x1b8413285330e82))))) (q (q (q (q (w 0xdf24e3c2db0d96 0xe7c40483fb07fa 0xaec3e38541040a 0x13cc14587770552) (w 0x264c16d89c709e2 0x8164bd86cb0a72 0xe7e11982370935 0xa2c34589db0415)) (q (w 0x14e414582bb024e 0xfee102897b0d96 0x434092895f0cc1 0xfec02f828b0576) (w 0x14e44bd86cb040a 0xbac18f42058dc2 0xa0c142885e87f7 0x13ce188884287fb))) (q (q (w 0x1fba29cc7f10e41 0xcca3e3c7df08d2 0xddc47b880511f2 0xa4418b82be8fdf) (w 0x153c1148227024e 0x1e7c0c180a291ef 0x9941cd8227013e 0x9fc1b980350dc2)) (q (w 0xd9c2ec82270446 0xd9c47b85d90f66 0x88c13f84270fde 0x154429c8205044e) (w 0x1aa01ac6e10e82 0x8cc19342059306 0xd601a874486e7 0x14e60db85a90b79)))) (q (q (q (w 0x1ece2a984490ad1 0x7d23f7c78b0cc1 0x146401a48f790be 0x14410081ea806b) (w 0x7ac02e869c8403 0x80c0fe84a28d3b 0x7f601a84f109da 0x108c34e42038a86)) (q (w 0x1a762b3886c89e3 0x1ebc36581cd0fdd 0xde419d83490e5a 0x7ac02e800f0402) (w 0xd411384f10e42 0x274c39a86b30dc2 0x212a0e6c745085a 0x1cb43498357085a))) (q (q (w 0x8040e981cd0406 0x274c39a8227006a 0x9fc03881ea839b 0x122c34983571096) (w 0x74c39a83950446 0x89c4e980350402 0x11f404a4071839a 0x26841fb86cb0606)) (q (w 0xdc42ec85230ece 0xd5c02e84b903d6 0x1bfc1c0837f0676 0x88c038872d09ba) (w 0x8040e9839b0452 0x274c39a8227006a 0xc7a038c1cd0e26 0x176417581270ee2)))))) (q (q (q (q (q (w 0x14cc02e874106e2 0x1b2c42586ff0a56 0x1acc396876703fa 0x1c426384cb0992) (w 0xd410082650736 0x1b844e98735044e 0x1763c58720806b 0x1c63708035084e)) (q (w 0xd403884330cc1 0x15aa01ac73d0e8a 0x36c3c340718aa2 0x7360d8829e812b) (w 0xa7a0fec05f0419 0x9c45f42018506 0x88e175880c8407 0x7da13fc5850c1d))) (q (q (w 0x9b40fd43038966 0x138428d4395835a 0xe6e01a84ed09de 0x161c42f88db03f1) (w 0x2bc45686fb09c6 0x4dc09c83950d2a 0xa9223ec4830e7a 0x21e42ec44e381b6)) (q (w 0x19f44d088ff0336 0xc443a687fd08d2 0x1a43208035084e 0x1cd435988bd08fa) (w 0x176330805d0cc2 0x11f60d9833f0939 0x13c60ec835b0d25 0x1cb4330818b00b9)))) (q (q (q (w 0x1d1426384dd09ae 0x13b4277839b0a36 0xd63a086e1006a 0x15a202ec2c31085) (w 0xeca1cdc553086e 0x15aa276c111022e 0xa7a277c55505c6 0xcec3c04569892e)) (q (w 0xc3c18585c08c83 0x1d0441c86e08cc3 0x49418b82b08d67 0x89c35987210a9e) (w 0x23b2113c0350452 0x105c2ec422987ae 0x268401a814b1032 0x26ec33e81990f6a))) (q (q (w 0x10a409287c70e26 0x154401a86b30e42 0x1b8411386cb05d6 0xf041c640358e82) (w 0x105e08087d6844f 0x212a01ac0350e89 0x63419045d98112 0x1ace28e84b68cfb)) (q (w 0x1b2e1278255096d 0x254a370c0fb0291 0x15143bb46fb8856 0x18c08b81348e27) (w 0x1cb602581f88e43 0x198239ac35f0086 0x26da39ec32705da 0xf5c3a7840d0092))))) (q (q (q (q (w 0x58418f47418ca6 0xefc2084745864a 0x8cc2e047678e9e 0x7ec2c3824f0586) (w 0x45c192832703f2 0x6ea3b8c12d025e 0x7e40fa813106e6 0xecc1ad84108263)) (q (w 0xfc4c7437389da 0x1ebe0ec835b03f2 0x172416582c5063d 0xfcc3b484988f8f) (w 0xefc21f85f3067a 0xf5c3b8874f0822 0x14a427580cb01b2 0xdcc2c385810f8e))) (q (q (w 0x1ebc06580d907ae 0xb0c34e47af8906 0xe540eb8325064e 0x1a644bc8693025a) (w 0xcb437c888f129e 0xfca34cc0d50f5e 0x14a234ec33d116a 0x13ac10d85bf8b7e)) (q (w 0x1a4c1e0850a8df3 0x225c3b781ef1062 0x1ebe45286150c3e 0x17041c6846b1165) (w 0x7bc41884e70a0a 0x18543d788970ede 0x99c13683730b0e 0x32c06c870509e2)))) (q (q (q (w 0x1f5e1eb84830d3a 0x1e840f783c51061 0xfc4224849d0be6 0x9b41eb85c11142) (w 0x16042c3848304ce 0x3437c80cb01b2 0x120c06580d907ae 0xcac47786928fdf)) (q (w 0x1a743eb87ef065a 0xa541eb848309e2 0xc8409687668faf 0x14a422482cb0be6) (w 0x17042aa88a105c2 0x3641eb85870b02 0xd6445547678196 0xf0448147a18f42))) (q (q (w 0x225e238840d0ffb 0x160437c87a10be5 0x11623d0c3d7001a 0x11622e7c5cf0bfe) (w 0x103427689370c06 0xfdc1d3832b0822 0x1162455c3d707ea 0x1a644da48ad8712)) (q (w 0x1a664da87d7052a 0xecc20880630e59 0xefc1af472d89da 0xefc39a47d78822) (w 0xf5c3a788b58822 0x77410c8770917f 0x45c0fc857f0b62 0x1cb42f688bf025e))))))))) (q (q (q (q (q (q (q (q (w 0x86606580d907ae 0x862433c8670901 0x13a437c4219927e 0x269c08a87d6917f) (w 0x3641eb83b30bda 0x18c4a047d78196 0x15aa3ebc7d711df 0x7dc28e848f05c2)) (q (w 0x22fc0ee87670b7a 0x16042bf800d0b62 0x3641eb812f022e 0x123e133826d0196) (w 0x219a3b3c44911b1 0x1034223819b08d2 0xcb444786710c6e 0xf5c10c82730fae))) (q (q (w 0x22fc3b8421981aa 0xf5c08b848f001a 0x123e3d880cb01b2 0x8664da86990431) (w 0x10441ac89390719 0x120c1b9869d022a 0xdce35886a507ae 0x250231bc4f90ad5)) (q (w 0xefc49d86718086 0xdcc08a874f0822 0x1a9406580d907ae 0x24ea10cc219136a) (w 0xdce06580d9077e 0x77234cc2cb0b91 0x1f5e0fb81fb0492 0x1e8408888270dcd)))) (q (q (q (w 0x269c10c8295126e 0x120c34e847d09e2 0x24e43d0482787ae 0x11f434e88270196) (w 0xa541eb848309e2 0x17f41df85ca8f43 0xe9c49b84591156 0x209e1eb83f507ee)) (q (w 0x13b41d980630269 0x1044003835e90cf 0x173427688670bce 0x24dc36f8473071a) (w 0xf5c1fa83f7074e 0x13b61eb83f7067e 0x1044433c04b03ed 0x1f5a455c11700c6))) (q (q (w 0x15fc20885b1025e 0x3641eb88ab06e6 0x171c442412f8196 0x12442b78529058a) (w 0x10dc21f83f3092e 0x125c4ea86e686e7 0x228c2b545c787e2 0x142446886990586)) (q (w 0x6b42a8888d0b82 0x185c2e383f30dce 0xe342e685ef0e5a 0xdcc3d886df01b2) (w 0x354065812f035a 0x11cc1eb829509da 0x269c3d082190dca 0x1a8a097c2190da6))))) (q (q (q (q (w 0x1162097c12f0432 0x155402b42198bfa 0x172c3b6860f06e7 0x15542b544ed8892) (w 0x17f619588548b8f 0x13b410c46178222 0x13741bd47a18b96 0x19c3d3872b11b3)) (q (w 0x4d41ab83bf00be 0xcac1d381150822 0xfd41fb89370676 0x23e64d3812f07ae) (w 0x22aa1b9c2e106e5 0x16bc39683b3120a 0x340dd88aa8b5f 0x85610a88bf0b56))) (q (q (w 0x5fa396c2c50a51 0x2741848321058e 0x14a204ec26711b6 0x1f1c16184b10ab6) (w 0x27419383250262 0x165c2c3893b0b5a 0x250443e806300d2 0xe3422786e50316)) (q (w 0x253c2d78411042a 0xf5c14a80d90196 0x10441df843708ea 0x4bc47c8115134e) (w 0x8bc0fd421587ae 0x15c42aa82f90466 0x241439a42c791da 0x15ec2d5835b1156)))) (q (q (q (w 0x16bc2f685d10baa 0xfcc1d482c68ab7 0x17c46c42c787ae 0x156c37282c70bab) (w 0xd5c36d86df071a 0xa544a785af0822 0xf5c49c83f30676 0x14a444f85f6858f)) (q (w 0x1f1c16184b110be 0x27419383250262 0x21f42cb80691272 0xfcc1a183870316) (w 0x161c2d685af0bc6 0xf5c20880631276 0xa544a780cb01b2 0x85423a82c71282))) (q (q (w 0x32c06c80d5025e 0x45420883bf11f2 0x7e210ac9a707ae 0x2152163c1f7120a) (w 0x8c3d3455b8046 0x17de2088135077e 0xfdc1d3874f126e 0x45446cc3d707ea)) (q (w 0x85409786b10d4a 0xcec2ea894091f3 0x10441ab812f0d5a 0x85435183d7022a) (w 0xe3433883b2825f 0x10441df86b10d4a 0x1ada2eac4370d46 0x4bc1f985d5089e)))))) (q (q (q (q (q (w 0x1d3c47c80cb01b2 0x4be10a83d7022a 0x6c410ac5670549 0x153439d45d5925a) (w 0x244c36f46718576 0xc9247cc4e509d6 0x1cf645988db0e7a 0x1162259c4b30af1)) (q (w 0xf043b6438b8716 0x241619689031162 0x15f249fc3590ed9 0xa94272882702ca) (w 0xfdc195892d0362 0x1aea2bec3d707ea 0x15f62be8827936a 0x1c8436486170bed))) (q (q (w 0x44442a45f78656 0xfdc1d3832b0e42 0x14a230bc3d707ea 0x156c27584e9050a) (w 0x17dc30b813511b2 0x24dc390857d0bef 0xfd41fb83a70656 0x1754413457d87ae)) (q (w 0x269c2be83d707ea 0x1c842fb457d825e 0xfdc1d3832b126e 0x4bc2be83d707ea) (w 0x23bc1d9457d934e 0x36c36745d5871a 0x123c3f787708bef 0x1ec406580db022e)))) (q (q (q (w 0x185e2c385c8891f 0x123424b85291156 0x10fc1cd83f31142 0xefc2ea83d7086e) (w 0x17dc3d8848f0822 0x1b2435e80cb07ae 0x123e06d86bb01b6 0x11c42a882290719)) (q (w 0x217c09845d588d6 0xd7c04e889f0b5a 0x1a422785970b0e 0x10441c6887d00c6) (w 0x24e40c58941118a 0x16bc2f6811508e6 0x17dc1eb80cb01b6 0x269c24786c90d76))) (q (q (w 0x15f409780db0d7a 0x16c425a87d6813b 0x9243b685b9078a 0x4d2098c1f703f6) (w 0x36403388a702ee 0xa9204ec9a7013a 0x89a247c2e7036a 0x19842bb85790872)) (q (w 0x95448242278b0e 0x1a8a2bec9030e9a 0x27435080db136a 0x1fc4372412f825e) (w 0x19822cbc4390892 0x594035831f072a 0x164c46d873d0322 0x22cc329838d0bde))))) (q (q (q (q (w 0xe56177863682cb 0x153415883071329 0x10341ac86dd0782 0x4641d9838d07ae) (w 0x124086812f0ca6 0x16be19f83d7081a 0x194c2e581650431 0xf04188899482cb)) (q (w 0x4bc2d7816582ca 0xf5c2068049074e 0xd7a10cc33f0e9e 0xecc2f480b31186) (w 0x15441e0838d0be6 0x1aea2d7c0491206 0x165c2d7821902ca 0xfd41d3812f0ca6))) (q (q (w 0xcfc3a7840d0092 0x1f1a0b2c3d707ee 0x2cc2c383b30f5e 0xc7a10cc4830a52) (w 0x85c108824f05fa 0x1ac13981f503ba 0x16dc2c984910fae 0x179c2f685290ba6)) (q (w 0x86449d835f0166 0xe9c20680490ca6 0x10e422584490dca 0x1d3c09783d70712) (w 0x27741c64211867e 0x59409786668433 0x164e26b837685fb 0x165e02483590431)))) (q (q (q (w 0xcec21985930e75 0x4bc32985970b5f 0x103419f8357074e 0xbf4108874f07ae) (w 0xf5c1fb83f502ca 0x2cc00686f882cb 0x59427584e90a52 0xfdc0978653067e)) (q (w 0x1d3c1eb840d0092 0xd7c257852882cb 0x8461c4843906aa 0x270217ec11910a9) (w 0xe9c17e43038606 0x1d3c32982fd8092 0x1b722cbc3d7081a 0xaec183854d0966))) (q (q (w 0x1aec0e9828b056a 0x174e1eb840d021a 0x16ec0ee8211127d 0x17ac2dc85b10b7a) (w 0x174c459826d11b6 0xa40fd81f70492 0x194c2cb80030046 0xf5c2068049074e)) (q (w 0x165e3a582118e9e 0x11243b682e10f41 0x179e17085c68ba7 0x16c42fc83730b71) (w 0x9b42e983590fae 0xa40fd81f70492 0x1b9c17e83a70046 0x8442cb87f90092))))))) (q (q (q (q (q (q (w 0x10341fa83f70ca6 0x4bc0b2874f07ae 0x84607a87aa82cb 0x59417ec8b10e85) (w 0x89e1d9822682cb 0xdce1ac81d70ed9 0x13022cbc8cf0b79 0x11444ce45f983d2)) (q (w 0x7ea228c0dd0896 0xc0a31bc01f004a 0x1d041e0801f004a 0x114c22784491206) (w 0x4bc32986df0dca 0xf5c206804902ca 0xc4425943038e9e 0x9b42de85b30fae))) (q (q (w 0x9431b81f704ce 0x203a259c049003e 0x12cc4db816302d2 0x194c18188b11166) (w 0x10340248165025e 0x174a0b4c74f07ae 0xd64258874308fa 0x113c0e9828b0ce2)) (q (w 0x7dc133826d0e96 0x1d0400f80250c6e 0x10343a7810d0ca6 0x284035430387ae) (w 0xc240ee88db03f2 0xf0c1ac8181061a 0x16c445f84510772 0x15fc2c3800d0b1e)))) (q (q (q (w 0x3740b1816702be 0x12405786530606 0x59e3a783d7081a 0xc0e27584e90a51) (w 0x4bc0b481670dcd 0x10cc0a3416982ca 0x5a614a81688773 0x16f2274c1870e79)) (q (w 0x1d3417282f704aa 0x13a437287f31206 0x342c38581117e 0x1d3c1eb840d0092) (w 0xfcc01389b70ca6 0xa540b280af02d2 0x1034024812f0ca6 0x16f20b4c74f07ae))) (q (q (w 0xb9c152458f84d2 0xc643e546f98356 0xa415182a503f6 0x94c2de473d8046) (w 0x15e414e82e703ea 0x161c46d8311063e 0x194c07080cf0b02 0xe9c39e82268ee3)) (q (w 0x13a2113c3f70df2 0x194c25989b70b0e 0x1aec45980af0092 0x5a409781650d92) (w 0x5a63a783d7081a 0x12ce0d5822f0549 0x16f2274c55910f5 0xe3239ec4b31122))))) (q (q (q (q (w 0x15e42bb83c10aae 0x14941cf855a8f43 0x6ac15182a503f6 0x1cf43d083150b7a) (w 0xfd41fb83a709d2 0x103402483b30b02 0x1cf6329874f07ae 0x15e42ab83c10b9d)) (q (w 0x17841a147a18aee 0x19863ed87a10cc2 0x1ebe21984dd06ed 0xe9c20686610dc9) (w 0x22c41eb83f507ee 0x1124171857c8cc3 0x1cf414282a10cc2 0x194c0d781b10356))) (q (q (w 0xfd41fb83a7081a 0x15f2330c8b107ae 0x89c372844905e6 0xa8c15282850506) (w 0x12432988b10cc2 0xfdc1d3874f081a 0x1102113c3d707ea 0x5ec1e085f30892)) (q (w 0x15443a6890311da 0x22c427487710dca 0x12407080cf0b02 0xf5c20682270ca6) (w 0x5a609781690e9e 0x15cc34c83c10bdd 0x5ee45885210f96 0x16f41b985b30fad)))) (q (q (q (w 0xb0c2bb422783ee 0x6c442a45598ab2 0x15f61d38653035e 0x8140fd46618092) (w 0x161c2de88db04d6 0x1a6602486530b02 0x16641c4843b12dd 0x9cc18c831b044e)) (q (w 0x7dc0fd824911b6 0xa9414186990046 0x194c37c86610546 0x13f21c4c049074e) (w 0x2154339839f0ace 0xfdc1d383b30c2a 0xf5c206804907ea 0xa8c29282a50e9e))) (q (q (w 0x112c22482fa8b33 0x9242c282270ba2 0x8c0fb81fb0966 0xa8c15282830b32) (w 0xe9c32983890afa 0x103402483f507ee 0xd0a17dc74f07ae 0xe9c22c85ff0bbe)) (q (w 0x176c1ac83308713 0x159429483430f4e 0xbea198c3a70712 0x5943a1874f0232) (w 0xc720b2c169025e 0x7e41868205031a 0x161c2c088db0b7a 0xc2416742fb8ca6)))))) (q (q (q (q (q (w 0x14a41d084b105f6 0x161c1eb84390876 0x6c40708653019e 0xe2614e829b0356) (w 0xbee329885f05f5 0x17ca1c5c3870715 0x163a259c44f0892 0x8e417d426f84de)) (q (w 0x161c141829911b6 0x8140fb42398ca6 0x16042de826f0492 0xb8c100426f8ca6) (w 0xc2418685bc8403 0x94410281f88613 0x5742de81810132 0xc240c3831d05be))) (q (q (w 0x60204cc6530b02 0x58c0af84510786 0x19443d786da82bf 0xc7c18681dc8303) (w 0xa0c14c88db03ea 0x142c35982ce861b 0x236c0b8893b063b 0xc841c181ef04ce)) (q (w 0xe241848459063e 0x16040d5829b053a 0x187c05780e10b0e 0x194c00286030716) (w 0x22b21c4c0df0092 0xa6419343c38706 0x814258818d0a52 0x81632981fb03ea)))) (q (q (q (w 0xc2416e8283059d 0x10ec102826d11b6 0x194c2c385810872 0xb7446d88f68873) (w 0xeb411c829f05ce 0x161c21c8459075e 0x194c1e1893b0716 0x180c06f83d70712)) (q (w 0x2bc02480e1000a 0x171c46d43898ca6 0x220c18484fb063e 0x6ac186829e8717) (w 0x220c1c683590716 0xe241758767089e 0x1430a85870b02 0x124070857f0b62))) (q (q (w 0x13f21c4c653015e 0x1afc24f82eb05ce 0xfc41c481b10d4e 0x194c02480050c2a) (w 0x7bc0b8831c8713 0xbec18f8321042e 0x6ac14d829d0612 0x5c632980af0b02)) (q (w 0xbee17382dd0d31 0x24ec0b88239053e 0xe0c1c383a90756 0x187c05780e110aa) (w 0x5c60248653000a 0xa0c18688db0409 0x226c17d829f0a42 0xe241f981710362))))) (q (q (q (q (w 0x15fc2d8858707ae 0x194c057804901c2 0x217c13781f482e3 0x5c437342058ca6) (w 0x5a43a783d7081a 0x236a0b8c12f02ca 0x160404c830911c6 0x2660c386530b0e)) (q (w 0x8e613682ed064d 0x340c388bf0132 0x12405786530e82 0x363a783d7081a) (w 0x18cc219819d0f21 0xfcc13981670c9e 0x4bc00680270c6e 0x59408680c502d2))) (q (q (w 0x360b8874f07ae 0x3600681690dcd 0xfd41fb83a710a9 0x5961d485708133) (w 0x219a0b3c5af0ccd 0x5a608d84110086 0x11cc236838d000a 0x11d4006417187ae)) (q (w 0x90217dc74b05db 0xa141d942418066 0x19cc151833f0ed2 0x11cc0d883f507ee) (w 0x2452186c65307ae 0xa940d786f90af6 0x161218ec2a1050a 0x13ec0fc860f04ce)))) (q (q (q (w 0xefc208803f008e 0xa0c2b5831d0f4e 0xa8444181af0a42 0xc7617586f9054a) (w 0xe321c3c4750e85 0xecc1c3838988e6 0x12ea1c3c653050a 0x11cc10c438b9016)) (q (w 0xc0c15083310822 0xfd4227883d070e 0xf5c32983f7126e 0x178430980568433) (w 0x6ac29082970686 0x17841d0405782d2 0xf1402384bb0686 0xcc43d385290822))) (q (q (w 0x15c18182a10aca 0xfd4227883d0432 0xf5c32983f7126e 0x1b7c113813080af) (w 0x149414182f30492 0xa8c15281f703f6 0x15c00081af0046 0xfdc49b844f063a)) (q (w 0x15e1eb865307ea 0x15bc27283a902e1 0xa6c14c852107e2 0x194c0b841318ca6) (w 0xfcc44181af889e 0xf5c14d82990262 0xa742b8413180ae 0x9440bb80a08433)))))))) (q (q (q (q (q (q (q (w 0xd7c0fa806b0822 0x1704102826f0fae 0x86414f82e305e6 0x16c42bd858d0b0e) (w 0xea41d586530afe 0x17b41a18383074a 0x38432980050bc6 0xf5c0988303019e)) (q (w 0x1e9a102c05707e2 0x13ec2b8421981c2 0x3841a185e10c26 0x5a414e81ab07e2) (w 0x5a414e816507ae 0x15c1eb83f1040a 0x816097800d05f6 0x1632980050711))) (q (q (w 0x89e227826709d9 0x94618f8179064d 0x194c2398227844e 0x5fa14bc3d70606) (w 0x544134824b032a 0x17c429485550eda 0x12c1ad804503f2 0x168c08d84110086)) (q (w 0xc0c329838d0b4a 0xf5c18186530966 0xa5c239844f086e 0x6bc0d5829d000a) (w 0x8141f98437089e 0x15c06781310606 0xbec41e800d025e 0x5c4186400587ae)))) (q (q (q (w 0x6c43d8889b02d2 0x4bc32983d7000a 0x12ca002c2fb001a 0x11d4373404588e6) (w 0x4c6090862080af 0x9c3d34151823a 0x5a20b8c46d08e6 0x2c430b88450352)) (q (w 0x194c10d83030e56 0x13442504195818a 0xd411541af890e 0x86e01a8300840b) (w 0x4a115c0350ef5 0xd400b4013806a 0x6601a8018802f 0x234a134c0350f79))) (q (q (w 0xd43f54297806a 0x167c2d581ba806b 0x6560ca86c88533 0x1044023803f058d) (w 0x5740b0817e808f 0x16ac1df804682bb 0x6542cd859f0b96 0x194c003800101c6)) (q (w 0xa042a287aa808f 0x9c32987a682c3 0x7b402b800c82ff 0xa6e009865480af) (w 0xfcc2b883a902e1 0x37422982f1032a 0x194c002800d07ae 0x65602b81ed013a))))) (q (q (q (q (w 0xaac0b882db02c9 0x194c33c828b0a8a 0x46c4db4165818a 0xa64071429d8ca6) (w 0x182a14cc00702d2 0x1c4c2198815124a 0x3140b286670332 0x193c3d786c482cb)) (q (w 0xa6447980ad02ca 0xbbc14e841106ae 0x5c41d4857105b6 0x2743298005001a) (w 0xfcc013833b032a 0x2b61eb81ed00ae 0x596113826d04a1 0x14a40fa84b10741))) (q (q (w 0xbbc2b288db0376 0x17bc2d4816505c2 0x2c420883bf0966 0x141eb88f3136e) (w 0x10dc02b809d0ca6 0x59622781ed001a 0x99c13684730ba5 0x11c0b2863702e3)) (q (w 0xf5c0568437089e 0x2743298005001a 0x11e0ca805703da 0xc0c39581611105) (w 0x141eb80470d92 0x7b417680c503da 0x194c23987a6808f 0x3449b83f7013a)))) (q (q (q (w 0xf5c02383f5089e 0x5c40fd40ad83da 0xfdc3fc80290046 0x15c02383f5089e) (w 0x7b404e8653001a 0x84202bc0ad07ae 0x220c33d82810a8a 0x197c36483030e56)) (q (w 0x1404e83d700ae 0xbec0f680470ff2 0xfc208404783da 0x92c39a405783f2) (w 0x13c408d815d0822 0x1db42f485810136 0x185c294409b8be6 0xe6c24b848d02d2))) (q (q (w 0x26c2b840ad887e 0x16040b481ad092e 0x2b423982e50be6 0x3404e8653000a) (w 0x1ec406e80cd03da 0xb941eb83f3008e 0x2b61cf82f88137 0x1db40aec8a503e9)) (q (w 0xdcc0ae416186e6 0xefc0b089c082bb 0x13e40b489b70822 0x15b42b88555092e) (w 0x194c002800d0ece 0xcfc3d881ed013a 0x58602383d707e6 0x120c29485550159)))))) (q (q (q (q (q (w 0x38c00380b11382 0xa742ce85d70822 0x59632985f3071a 0x5a429480b111e5) (w 0x10fc1cd8497091a 0x11cc0b241718ca6 0x1404e816102e2 0x1ec404d81ed001a)) (q (w 0x11c1eb83f3067e 0x270204dc3d707ea 0x1c05885290906 0xa742ce841101c6) (w 0x158421b86530be6 0x21442da416588e6 0x9423e84830fae 0x1f0c0b28001003e))) (q (q (w 0x113c006865307ae 0x274002804708a6 0x59604d83f103da 0x2bc20883bf1381) (w 0x10dc32983d7000e 0x1264241844f001a 0x27404d83f10ace 0x172a0cac04703da)) (q (w 0x654071859b08e6 0x194c0b28567112a 0x114c227800d086e 0x7b404e8005008e) (w 0x93c42141658136 0x154444681f504a6 0x11f424187d6832b 0x38c000801f004a)))) (q (q (q (w 0xa1c0ae85c08003 0x126c2b084f90a52 0x5cc05040258906 0x95c29083d3016e) (w 0x7e4418856b00d6 0x85c45281d7015a 0x171a050c483000e 0x2843b685550e5a)) (q (w 0x940d68497011a 0x17ec20889c10906 0x4642c885d70b2a 0x17cc1c685ef0b96) (w 0x23600384370ca6 0x2212050c56110d5 0x11cc04640b78b0a 0xfdc19f844f001a))) (q (q (w 0x26c22983d702ca 0x11c0f6809d000a 0x10441ab8166811b 0x17cc2c084f10236) (w 0x7b404e865307ae 0x2342398047067e 0xfdc227800d086e 0x7b404d83d702ca)) (q (w 0x15ac24b8024811b 0xa1c05980ad0822 0x1702056c4830a52 0x7d43d489b900ba) (w 0x15ac248819503ba 0x104405980a10a52 0x154400380ad1382 0x17632985ef0c3a))))) (q (q (q (q (w 0x14a42b582c50511 0xecc0b48491092e 0x17542db85d700ba 0xcfc04684710aa2) (w 0x114c227816507ee 0x341eb809b086e 0x7b404e8653000a 0x7e202ec6df008e)) (q (w 0x164446d826b00d6 0xdcc2f985ef0eda 0x10441df806b9382 0x2363298007015e) (w 0x236c1df81d500ad 0x166c2d085cb0b0a 0x23432980e311e6 0x58419f82ef02e2))) (q (q (w 0xf5c20383f31142 0x1ec4002800d013a 0x1aa02bc1ed008e 0x6b424b85e70ca6) (w 0x46420889c1004a 0x1c21b86530bde 0x3404e83d708e6 0x17402b81ed0f62)) (q (w 0x236a035c047067e 0x104424b87350bce 0x160408d84f102d2 0x11cc2f985ef0bd2) (w 0x194c1eb833f00d6 0x10dc02387b1013a 0x7b4006805d00ae 0x94451849880d7)))) (q (q (q (w 0xefc2f789c10906 0x1c05780b10822 0x16cc0004007886e 0xfdc00380450b3a) (w 0x194c00283d700d6 0x15c02387b1013a 0x60f6800d00ba 0x1d140fa824f0b79)) (q (w 0x13e40b4826f0b02 0x15c406680dd092e 0xbc417287f907e6 0x194c1eb800108a6) (w 0x7b402e8047013a 0xb6c40d867a8003 0x221c44181a908a6 0x432f86c91136))) (q (q (w 0x11c0f68005013a 0x16290856a8003 0x3423a80010e95 0x64310400183da) (w 0x6400b8626800f 0x4bc326400d8026 0x13841c040258002 0x6840a440458112)) (q (w 0x11e21980891096 0x15e00c80170535 0x1822023c3d7008d 0xf202ec0130032) (w 0x125c0dc403d811e 0x236175857080d7 0x26e1d980430821 0x193a04ec521053d))))))) (q (q (q (q (q (q (w 0x2502056c6650f6e 0xf5c06581150136 0x4c00b80068137 0xb7417385c0800f) (w 0x37604d838c819b 0x223c37380e388e6 0x101c1eb83f3004e 0x46419e87308233)) (q (w 0x31401288cd0cce 0x4661eb83f3080e 0x1ae2097c2f10cd5 0x31408c80470002) (w 0x6640d14119880e 0x466236811882bb 0x148404682eb0ad1 0xcf407180ad0c9e))) (q (q (w 0x101c1f98027111e 0x38e1eb81190dce 0x12d425284d50cb9 0xa7c1df83c50352) (w 0x234175821909ea 0x193c32d85210a3a 0xcec4478407015a 0x4641eb86e707e6)) (q (w 0x2152056c0e3004a 0x3741df8411022e 0x9c44780ad0196 0x1b9c20383d707e6) (w 0x9ac03640ad81c6 0x15ec4a085bd0b1a 0x266c363835b0b02 0xfac32780cb06ae)))) (q (q (q (w 0x15c432786c505de 0x38c05683a9011a 0x9c450888f0002 0x1b9c20383d707e6) (w 0x2b623680250232 0x125c06ec09d0ad9 0x11c350808d05d6 0x129426986ae808f)) (q (w 0xefc1e281a9096a 0x148428e8219053e 0x13d41d4856d0ece 0x1a84356808d05d6) (w 0x2b4023833b111e 0x3141eb83f30232 0x38e00086e7080e 0x15c40d1819910ad))) (q (q (w 0x11cc236817f0752 0xfcc08c80470256 0x1b9c20380c507ae 0x11e05680e30002) (w 0x2b60e986930e71 0x1d2a071c4330bb1 0x10cc0224047808e 0x586241849c8233)) (q (w 0x59613e84e10419 0x26a0b3c2e10641 0x26d204dc9b501b2 0x3d40ae4171818a) (w 0x224219814882bb 0x6561ab80e282ff 0xe32030c061026d 0x26e02384370136))))) (q (q (q (q (w 0x1b20d0c4330295 0x4d40c4833f0086 0x45409988d90822 0xf5c1fb84b30b22) (w 0x4843b9406d88e6 0x6b60cc866e8347 0x7562a281c30551 0x11cc04d815d0ccd)) (q (w 0x435c86d10dce 0x114c341844f0e12 0x36c036409b808e 0x404d8709008e) (w 0x2243c7814a80db 0x199c0cc84330f2a 0x1a0c00086b900da 0x5fa023c04708a6))) (q (q (w 0x11c3a5406d818a 0x26e086874e808f 0x4c00c80170035 0x776452832282bb) (w 0x192407680ff0c51 0x85e2a984408423 0x26210cc10d02fd 0xa14014856b092e)) (q (w 0xa8415283f70a42 0xa444c6422787ae 0x26e04d894484a3 0xc9c19082710611) (w 0x6644d44257831a 0x18b2135c66b0c62 0x9ac0d28199033a 0x1604062810d04ae)))) (q (q (q (w 0xbac11380cf01c2 0x194c00083d7107a 0x1720d2c0490256 0x269c333405d802e) (w 0xfb43414227808e 0x9ae145898c84af 0x6561eb81950819 0x89c00080e30d71)) (q (w 0x11c1eb840d06ae 0x1a8a113c475008f 0x7944bf426f8002 0x14a425783a084e3) (w 0x15642e382cb0142 0x1942050c5510ae6 0xa661138289934e 0x20ba10cc2190e9d))) (q (q (w 0xf5c1fb840d0676 0x8640628141027e 0x26c113829904de 0x26e113829904de) (w 0x1ada09fc183101d 0x11c04d80011072 0x32c06c83b28283 0x9be41c80468433)) (q (w 0x50214cc2550a11 0x1a7214dc227032a 0x197432d87a10906 0x9ac3c5831102be) (w 0xcb40868141119a 0xfcc14d840d0092 0xf5c1fb80af018a 0x89c13780470e9e)))))) (q (q (w 0xfc43d141418136 0x2cc0bd40af815e 0x11244e084af0a52 0xc3c1e080af080e) (w 0x15443a689030452 0x1034024832d1166 0x11c04d874f07ae 0x11c3c58664815f)) (w 0x504057829b0136 0xaf844e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(2,68726724984883),(3,119860593524860),(4,117110136447109),(6,1035947774888738918),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(18,6198790622437203173461),(26,981897982156251301),(28,9003002018649834406021),(30,59243416400319521383055493),(34,118760410521753),(35,4649124500410815144021),(43,981897982156111924),(44,972869339471618183),(46,981897982156013608),(48,144128933447737351),(53,88255606532848564664836100),(54,92919001432085),(56,69827377856572),(70,563009333223759925),(73,544759511306622050728527675525),(74,382843355748802585),(75,1067447680156934276),(76,247613700556306142509884555268),(77,4464589504578656575552),(78,67623992074276),(80,67128589962671338353355842272172171323),(86,8486254443222006538310),(87,54708357927066548812030004),(91,262462633392378466706752110620),(102,14905446628856040955950),(104,14942159953224739758086),(110,563000534983155748),(113,13288939673),(114,207993875794555023565875363844),(133,954862087519248519),(140,13154721945),(151,6198808639032118452264),(152,689133765914558588),(159,88519209394236),(168,84122774044796),(170,8080475631340185878675),(172,120960709157024),(174,981897982155915292),(176,468430992873914404),(178,92919873806472),(179,562985691710447648),(180,3837314625581896466439),(181,1463728156904374316),(184,81919455272985),(190,427876601364160532),(191,92919001432212),(192,891820485070290968),(202,761192455974084693),(208,87971199107208),(209,104464947290247),(210,208273580197482515715561429943644401868823),(211,990910679572062229),(214,88520954216476),(215,1099008066954502340),(219,10773132750418941878276),(220,10773348923201055662084),(221,10773348927599370608644),(230,454896551270432809),(234,125906699329705),(237,32038674249289998237229062),(238,257522661737749244834262409248),(240,127005338443912),(254,1044931881915957257),(256,68723436593188),(257,207994783005536658841307095046),(258,12483674284),(264,6678405983748827086872),(266,4612176961917619044372),(267,4612109407376003186714),(268,15089819494548301324294),(269,103915996954781),(270,1806001728584532012),(272,1564845),(273,572025876515299353),(275,4464589504579193462869),(276,563017029469773901),(277,105015844151461),(284,292758717542432797),(287,959370086871089300),(288,98967322140813),(296,127004935635091),(299,5755951673275744690201),(302,135252078354582),(308,959366238379032733),(309,127005741097110),(312,127006345150633),(316,788217905452007564),(319,1643872141999194156),(324,684598826245988416),(331,981902929958592644),(332,1648378493358686271),(334,26296055164115835592810500),(339,103366241058964),(344,135252682383510),(346,12752044182),(350,846776247090651269),(363,1071984270167023791),(370,68725651234845),(382,876638),(385,7181320242),(388,1783483730917580844),(404,80273342496835),(409,108311694327940),(410,109411205955716),(411,116008275722372),(412,124804368744580),(416,1459212463857246212),(417,1459221259950268420),(426,69826371084375),(430,1468220762757849094),(438,8191327264457945694343),(440,1035945575865442438),(453,21103604058727170984022080847278866470),(454,15053020595190753755202),(456,112709740839044),(458,563017030409134125),(459,113809252466820),(462,120406322233476),(463,468429893160902701),(472,108313439240333),(473,1842008532686258180),(476,87971199107220),(483,38387453479846891496267846),(484,125908847091925),(485,8818588628805050089668),(487,122607224676495),(509,562985691710398512),(510,2150190453584401461496005454520324),(512,990910679573102740),(515,50583374045204),(523,8449599696438547423365),(526,14430101654),(574,3837377684775725506565),(578,5704802357),(580,15436906723),(583,454899300049461268),(594,1062977070777794724),(596,51682885394454),(601,119688268305299409180672066),(609,1071984270166769830),(625,382838957232390169),(628,8523595835),(631,68726724976693),(633,69827377872961),(637,1639370194458083372),(644,1648378493358686254),(648,131407076245678),(655,68725651431484),(663,69827377725500),(668,262460819671553603842240454660),(684,69825297096763),(685,30225949706249592599814150),(686,9076897086833690337467),(687,16846110906),(701,1751936540138848260),(704,1787965337157812228),(705,414377898519330836),(706,1751958533056086060),(707,1823994134176776196),(708,127008962699430),(709,959366236768223379),(713,127008090144964),(715,32040297616812779986280454),(724,3252517),(729,3252519),(732,1769972931565568044),(733,1787960941393371154),(734,1783483730447679532),(735,120897083408414749952999442),(736,1819512527466643500),(737,1842030525603495980),(740,1819486138784964626),(741,14352044320389790793794),(742,14499618272979467206722),(743,307041169708493860410606764060),(748,118760544739481),(750,3252549),(752,3318085),(754,3187015),(755,68726725025851),(757,3318087),(759,14942340130748496445506),(760,218259904036963),(761,14610298737421724516418),(762,69521204589670400624230553),(763,810716108352069653),(764,9076843046387410583687),(766,3689691126247949647876),(768,3318109),(770,122601385639958),(771,80273342496875),(772,756685010740740136),(773,1026900988382969956),(776,954843394345042004),(779,19949416080169151068422148),(781,80273342496832),(784,80273342496892),(785,80273342496894),(786,963850593599782998),(787,1035908187637710950),(788,684627416702812184),(791,127008022667411),(798,8486529173794392449040),(799,9076770979995400183955),(800,108307734503444),(805,1040449725516685462),(809,548888),(810,810728206269186100),(820,968361891083763860),(824,801732003204415590),(825,3984965149811403989012),(830,35738289143825),(834,96767560523909),(835,815235655193903188),(836,125908376821907),(837,118209446748295),(838,84122774044736),(839,15369674888),(840,15503401095),(841,544992186539229222),(842,544992186538844167),(843,292749920375586836),(845,125908847075538),(847,15369183365),(857,554003234286264358),(863,3837377668281373466665),(869,468430992672546863),(874,125908511531215),(880,7969952790685863182469),(885,85766269542453),(887,2150098844208105591415719610859524),(889,2150098844208105591415721020260358),(891,125908578640008),(893,968366838886088852),(894,119860593524856),(895,125908578009221),(897,80273342496888),(899,108312164229252),(901,84122774044792),(912,391835709247488007),(916,1035953266741813289),(934,69827377741886),(935,51682885672982),(936,68726255427661),(937,69825297276990),(938,382838957635182617),(939,972894631594729605),(940,495453140528439366),(941,990909030104211609),(942,13540387581146570522690),(943,1040450275608510614),(944,572017632124526614),(945,118210855846020),(946,1098997070630109389),(947,68725584339004),(949,990910679573176468),(950,262470492037476332793191841836),(951,544994935452770340),(954,1044962122311188646),(955,134153036538004),(956,98410317651988),(958,69823350874141),(959,1071984270166769833),(960,47834460618772),(961,7969700589106730533000),(962,972895730300928153),(963,382843355748802580),(964,131407076188334),(965,69824827367449),(966,118209446723734),(967,84122774044798),(969,121508719468666),(971,1044961022799683748),(972,74357940935341591244529842),(973,274854729019115366590001463342),(974,743151116342337574),(975,69823350833184),(976,21104009714348093806178778924079104028),(978,69827377741889),(979,262473514794756239832709087236),(980,563007134804353069),(982,7563885732482690171016),(983,125907370541209),(984,563007134804648013),(985,68726725238869),(986,122604070346817),(988,572025878327337013),(989,1067421839351357493),(991,563017029805252677),(992,563009333223923732),(994,382843355278901268),(995,14905261974123822055442),(996,382835108740366361),(998,8560320698775009263749),(999,238708374114467845),(1000,68725651243059),(1001,563000534983155732),(1002,135252682129459),(1004,707149263868641413),(1005,382841706011574301),(1006,562985691106394148),(1007,999917878962200729),(1008,103915929829531),(1009,972870438983245972),(1010,1031423831812808851),(1011,702630265642000437),(1012,134152566505533),(1014,562985690770677785),(1017,572025877857533981),(1018,563017029335293981),(1019,1044962122311188649),(1021,562996688168656921),(1022,572025878461669447),(1023,9076770979996205965510),(1024,127008291619031),(1025,3837386660635610390535),(1026,118761685827731),(1027,118207634505848),(1028,135253286338695),(1029,314470321470415540720478142508),(1030,69823350931481),(1031,69823350931488),(1032,7969961830870668173448),(1033,73752444805181622010978437),(1034,972865490979594373),(1035,9076838540034976899143),(1036,972865490711134341),(1038,896273507364388902),(1039,1108007568553975958),(1040,103366240837765),(1041,9076843046387409870919),(1042,69827377684542),(1044,127005539614855),(1045,1108019660899664020),(1046,1031423832416788613),(1049,127006345175190),(1050,572025877857574941),(1051,468430992873930790),(1052,69827377684545),(1053,127008090144904),(1055,9076870068535266418886),(1056,73752444949314401467441285),(1057,69827377872958),(1058,125906229428372),(1059,125355601207437),(1060,707149264204234888),(1062,571992890360987677),(1063,17282012711237326575327518455906025508),(1064,14942340133497879494722),(1065,8560262111843518054532),(1067,810733703222796349),(1068,950352440175247492),(1069,959382732328190084),(1070,262468981064678267941168398340),(1072,64079746868077093224218708),(1073,144131132672245765),(1074,1324083581899038729),(1076,46731391868947),(1078,307041168527758110209454997532),(1079,468430992672219143),(1080,73752592536779443454517405),(1081,423386199231766547),(1082,119860593524800),(1083,119860593524862),(1084,792721505884708997),(1086,14647097636780345917465),(1087,1044928033289609351),(1088,968356942811529342),(1089,876604),(1091,8389484636),(1092,97926090784100853938855945),(1093,68725651243067),(1094,69827176046639),(1097,1098981675319459988),(1099,572025877991931983),(1100,3099395315889445421062),(1102,118207634505852),(1104,68725651284027),(1106,468430992873758767),(1107,382828510462550021),(1108,756674014751826021),(1111,486445941273698372),(1112,8523702366),(1113,69825297129531),(1114,6612323053149729590709282486427670),(1115,1071984270166999255),(1116,959376134184804486),(1117,3837377657284981891077),(1118,572025876515348512),(1120,108312969494662),(1122,68723839295520),(1123,127008023158934),(1124,562985690770808864),(1125,122604070346814),(1126,125906229469332),(1128,69826370846779),(1130,269902968788186869195566759980),(1131,33551602663459632861003820),(1133,14905446628855839596585),(1134,1098995419684708509),(1135,981902380337037398),(1136,118761685926023),(1138,50583642480708),(1139,1044962121640239240),(1140,127008090284168),(1141,103908211408928),(1142,563017029335531597),(1144,959366236432547868),(1146,1040453574210543766),(1148,8389484597),(1149,127557845958789),(1150,73752444949314404689027219),(1151,122060287959175),(1152,8523395679932774531204),(1153,69827377872990),(1155,4021863141561068068946),(1156,3837386693622905561120),(1157,4021840609817492029444),(1158,269901155104287026273338302525),(1159,906210193757602915668940144678),(1160,454914145603756037),(1161,563017030878896181),(1163,1107983376008601623),(1164,122604070322238),(1165,121504558719036),(1166,9076770959651415163015),(1167,9076798002144061571225),(1168,7969808679346279424133),(1169,950343643813716100),(1170,972865490711117959),(1171,7969961813278951940243),(1172,9003056068993060610221),(1173,6198813158030546354216),(1175,6678478045741919027240),(1176,9076834016644946051240),(1177,69826371051545),(1178,1031423832416821381),(1180,50033618206745),(1181,30830486412040401280090116),(1182,2576128491667288936085707345477676),(1184,47833118089224),(1185,990910679572783237),(1186,92919471218838),(1187,707149264137011320),(1188,9076870068535266394319),(1189,544991084745760809),(1190,8560320674033514651814),(1191,5839020054),(1192,70126147096801536703266948),(1194,981901280825409620),(1195,1031443076219551892),(1196,1044962121640239237),(1197,262463237744553761983627837444),(1198,292768063391268881),(1200,9076798002144061571207),(1201,1044953875235274887),(1202,35738289143833),(1203,9003002018649833898131),(1204,1031443076219043987),(1205,972895727280791687),(1206,69827377520690),(1208,7563957791726800871560),(1209,125908578640070),(1210,130857454379173),(1211,1062977070777794597),(1214,69823350833169),(1215,127006345150630),(1216,9076798003793396162710),(1218,972865490711134343),(1219,118757994471559),(1220,972863841443692692),(1221,968378385436033174),(1222,127005539770518),(1223,47834460635158),(1224,959366238378950809),(1227,604186074354943536044875022504),(1228,88859885128367218314510342),(1229,127008962560169),(1231,981897982155882520),(1232,122060287959187),(1233,563017029805056045),(1234,69824827506713),(1236,720660063086346385),(1237,122060220711065),(1238,262471399174598936929398964252),(1239,105007723020320),(1240,562985691710226461),(1241,9076770979996205891737),(1242,47833118089236),(1244,1648378493358686257),(1245,562996686692458525),(1246,120960574496901),(1247,990910679573119109),(1248,262474119257666047147430658054),(1249,87971199090824),(1250,972865490711109768),(1252,2576175541549621358745259415650348),(1253,13745371881480),(1254,382835107062530056),(1255,972895727750684808),(1256,7969952794534355206277),(1258,69827377856604),(1259,69823350931504),(1260,69823350833177),(1263,135252682383526),(1264,35738289045529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744255,get4 s2744255 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744255 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a82059c78b0c9d 0x89c0578001032a 0x2bc023809b0166 0x2be11a829e8137) (w 0x2ce2ba89b9063d 0x1aa0a0c88d063d 0x15ac15282350052 0x1604259406b85d6)) (q (w 0xfdc1f980cf01c2 0x15ac27c818082bf 0x1ac2e082f3022a 0x12cc2f785a90142) (w 0x154411483f10892 0x57c19d825506ae 0x103402489030782 0x256a035c3d7090a))) (q (q (w 0x268c2ac80cf01c2 0x954035852f07ea 0x1d3c20689030092 0xf5c2a8874d090a) (w 0x89c04d80470002 0x43403683f680d7 0x28611383d70e9e 0xfdc0afc0db0cc9)) (q (w 0x284035809b07ae 0x1df418887a08143 0x6520bdc3a70656 0x5ec0234181844e) (w 0x89c1eb840d0136 0x28403582270512 0x57c20340478302 0x60404d804700d6)))) (q (q (q (w 0x26c0d286b6808f 0x1d3c1eb840d004a 0x1a8c0238001044e 0x6e2000c001008e) (w 0x15ca012c2a10466 0x139c275804788ea 0x600087430002 0x1d1a035c8090981)) (q (w 0x8dc05b409b9072 0x57e1d385ce8143 0x2e400781210211 0x5ee41c86ce8213) (w 0x12fa0b2c08702c9 0x117437e41818a1e 0xd64238840c832b 0x6562328194834b))) (q (q (w 0x89e27f83470949 0x502119c8350cfd 0x140c2614141861e 0xa6014878684df) (w 0xa262958535094d 0xde214dc8090669 0x11243b642a9879a 0x9fc27d42c7889e)) (q (w 0xbb62c0830884ff 0x192217cc8390ca1 0xd5c13742fb88a6 0xa8c17381b884df) (w 0x57c1fa43018542 0x604102415f87ee 0xc3601082a48303 0xaea06fc0df0d05))))) (q (q (q (q (w 0x724253431d8172 0x22a43984323869a 0xd7e266865a8663 0xdce36284cd0d41) (w 0x26624282850131 0x4da1c1c50d1291 0x6ac14f438780c6 0xa7e21388008357)) (q (w 0x20b21c4c4250fbd 0x1374113439b8516 0xe862128810844f 0xe0a191c5450645) (w 0xcbc42e438389ae 0xeae1ee8938874b 0x156a1d7c32d1275 0x45414e43c3865a))) (q (q (w 0xcae19587a6853b 0xf0a1e9c32d1381 0xbd44dd43c38086 0xfb60c5866287d7) (w 0x15e2203c947028d 0x17c1bd44399046 0x512228c1370877 0x37c368445980f2)) (q (w 0x1ab426486ae81bf 0xd7c32644738e52 0x1ae4265873a86bf 0x11d421c840c891b) (w 0x132439d44398622 0x132436344918e62 0x12b420644978d8a 0x196c264865c8933)))) (q (q (q (w 0x25140cc810a893f 0x103a257c37102fe 0xdc20044b1822e 0x13b61a987cd09ab) (w 0xc8415083070fa9 0x121c269879689e3 0x96e12d820489a7 0x63c34b89170641)) (q (w 0x1fda27ec2e90ef2 0x127219cc339066a 0xa0c150450b8046 0x131429e897e8a1f) (w 0x1d4c1ab8503060e 0x153420784130ec2 0x14760778654898b 0xb9c152822d064d))) (q (q (w 0x5c00c83328aa7 0xe1a1a7c353069e 0x1e2c35d4387822e 0xc8418588da8aab) (w 0xf74207430b864e 0x205c206455988d6 0x94608e82508ab7 0x156e3a9855b0af1)) (q (w 0x6c435f81a70549 0xa941428898834f 0x1596264872a8ac3 0x15a618782670649) (w 0x6c40e685610d7d 0x15be03388628ac3 0x15ca2bec0670f9d 0x1241e942998532)))))) (q (q (q (q (q (w 0x1142207c40d081e 0x15e2205c3570816 0x132436d4451862a 0x12641aa45738dba) (w 0x34c27e435587ba 0xc36186813889fb 0x14e1c0805306ed 0x12022bcc3df10e5)) (q (w 0xc3c18f457f8336 0x16360c18480861f 0x163e0f2854d13bd 0x1b822c8c3351075) (w 0x143441f459580fe 0x15d418886de8b33 0x1052275c4e709d6 0x13ac3a1459b8a62))) (q (q (w 0x36c0bc817c89d7 0xe3c288897482f3 0x88415f417d843e 0x144629584188443) (w 0x16760c581890c69 0x11ec21383610829 0x268447d83368b3f 0x109c1b0859f11fe)) (q (w 0x272a2d0c47b0a9e 0xa5c2c9406980d2 0x64009800d0666 0x26ca2d1c427002e) (w 0x14ec20a45a58a9e 0x166e295859a8b57 0x16be09481270665 0x9be481826f0819)))) (q (q (q (w 0x7e09b801f0265 0x102a2dac26d1191 0xffa2dbc34909ba 0x6aa2e3c34f08c2) (w 0xb4c18241ab85e6 0x10402184b885a7 0x1052182c695026e 0x1b622e7c335066e)) (q (w 0x1eec25245d18002 0xa9415081a90a42 0x1f419c45d385d6 0x9440f2820b10fe) (w 0x17561d689ac8673 0x1db22ebc4650901 0xf6c1fa45df877e 0x246a067c0cf0bc7))) (q (q (w 0x147c1fa45e985b6 0x17ee23184008a3f 0x161c1ee846b0961 0x36c06980c908ae) (w 0x4d222bc60101ae 0x3642c344b18082 0x151c1ff45ff8196 0x17ee21785fa8c03)) (q (w 0x4e2301c47912c1 0x1012101c1370406 0x3e4312461581f6 0x484312461d81d2) (w 0x3f411f4631823a 0x18de07a8848847f 0x1986039807d0c49 0x77624186cb03b9))))) (q (q (q (q (w 0x213c0f9822d0a71 0x7741938321059a 0x77624180030016 0x169c0db81f1121d) (w 0x170c2c285510c3e 0x6de164800310da 0x21b40db85630935 0x774164839f1212)) (q (w 0x2c42948303087e 0x120c09b81330192 0x7763e881cc836f 0x13520f9c36b0b31) (w 0xd244a842c98076 0x153c2cf42cd92ae 0x1d9422d88770607 0xf242a1842307c2))) (q (q (w 0x153c40f443f8e32 0x14e6093888089ab 0x117e233845f0025 0x158e2a5836b0ffd) (w 0xb24230845b0025 0x1014295859e8b33 0x14e401d80370b32 0x144233dc3e10842)) (q (w 0xdc2cc840508f6 0xdb201bc42107c2 0x3c443b862308f6 0x1804202846108b6) (w 0xf8401b81cf0a8e 0x153c20c40378842 0x11e43b2803486db 0x10841f0836d08f6)))) (q (q (q (w 0xdc01d81cf0a8e 0xd638c843f0cf6 0xde39d849102c1 0x1cc41f081a90ebe) (w 0x108c01d85af0676 0x58638c8749087e 0x25d201bc0370e61 0x23f20e7c21f0f12)) (q (w 0x73c0e8821f8a8e 0x1dc311837706ca 0xe0427083e1005a 0x10fc01a816109c2) (w 0xd638c84230e32 0x58611b8231064d 0x87a0e7c4870ee9 0x10b41c0421f87ca))) (q (q (w 0x188c1f28404846f 0xe041bb80771172 0x1b442708547085a 0x149424e836d8676) (w 0x5942ce8320887f 0x12442c781e5060e 0x5c43bb82db087e 0x6a436885470382)) (q (w 0x59624586e70e4e 0x171408b806104e9 0x92c2e085b90b0e 0x62c030c3270642) (w 0xa1414182a501ae 0x1d0c35c816505d6 0x1c9c3a581a90e12 0xbac2b041658dce))))))) (q (q (q (q (q (q (w 0xb2c0b5443f899a 0xc7c45d8341049e 0xa1c2bd416b83ea 0xa1e1a085db0b0a) (w 0x19c013818b0271 0x5a43848743050e 0x1b9c0d480350e4e 0x1d0c0b582670a4e)) (q (w 0x1b9c2668525093a 0x22220b5c1a90e92 0xc6c46d82030bc2 0x15e42f288b48407) (w 0x185c2ed81d70222 0x7d445d8341050e 0x5ac17082f10406 0x133424e8169087e))) (q (q (w 0x1d0c27c84f702ca 0x1c643a581a90e12 0x1d2437380350e4e 0x26d20b2c5270a4a) (w 0x93c2e085870162 0x7d403389e10596 0x1c243a1816903f6 0x6ba0b4c5270352)) (q (w 0x7b42a1848d0692 0xb84165896482d7 0x1d0c27d860f0b0a 0x75e0b286e70e96) (w 0x4442bc840b0821 0xc6c2dd834909ba 0x22842b685bd05d6 0x5a413381d7075a)))) (q (q (q (w 0xd4393874b0e86 0x5ac29385210dce 0x1d2427a81650e62 0x17c34741698e32) (w 0x5ac0b4826d03f6 0x1d2437387190352 0x5a60b2873109ea 0x161c08b88510951)) (q (w 0xc9c190824b0b82 0x35c1d6818b02c2 0xa1414182a501ba 0x1ae40e186d105d6) (w 0x1d0c0b2873102d2 0x1c9c3a581a90e12 0x23720b2c6e7006a 0xbc436886830a8e))) (q (q (w 0x15ac489816985b6 0x1c643a5852102ca 0x1f740b441658dce 0x1b9c0b2874b0352) (w 0x62c19341698e32 0xcc20b4c6e702d2 0x1fa20b5c6b902d6 0x1f7436881030a8e)) (q (w 0x1b9c3a581a902ca 0xeac1e941d78e32 0xefc39881b709ee 0x15e41ef84110b6e) (w 0x19c08a813301ca 0x7b40b5894100c6 0x5943ee87090e86 0x1c643a584f50352))))) (q (q (q (q (w 0x1b9c3a480350e4e 0xdb401b416b82b6 0x1ae40e181c10b1e 0x1b44190830702d6) (w 0x1d2c0d481650fba 0x75c3a486e70e32 0x120201bc6e70316 0x11a4231819b085a)) (q (w 0x18c03380e50af2 0x9cc3238941136a 0x5943ee87090d72 0x1b9c38c874b0352) (w 0x56c0b480350e4e 0x1cec02f81e081cb 0x1cc4134876f1282 0xa2c01b80e50386))) (q (q (w 0x6a40b287dd0da2 0x1c9c37387190e96 0x18201bc749006a 0x163c39884910f52) (w 0x1c243a181ed0386 0x3963a58321060e 0x1ae403180d111b5 0x26d400f80c701ca)) (q (w 0x1d0c08a8941118a 0x1d2c178818f0e12 0x31e169858a803f 0x5a401b801f0d05) (w 0x1b9c0b287dd0da2 0xd4393874b0352 0xd64206401f8e92 0x11342e0876d10a2)))) (q (q (q (w 0x15b439d8231075a 0x148429382710ad6 0xde38487430502 0x8fc3c780c70c45) (w 0x1b4414581bd0382 0x68c46280370fba 0x56c00f86670352 0xc9c190824b060e)) (q (w 0x1c9c38c874b05e2 0x1d43114035806a 0x1a2434f868f006f 0x67404280aa818f) (w 0xc9c13282730c8e 0xbc435c80c7108e 0x7c33380350e96 0x1a2401b40358e32))) (q (q (w 0x1ae413981fb0662 0x191c044803780be 0x31e0d4802d010a 0x3dc217878f0289) (w 0x10bc23182c881cb 0x31c0cc80e502cb 0x7c33380350d06 0x39201ac7490e32)) (q (w 0x3960b280c78306 0x39401b80850c8d 0x7c33381a902ca 0xde01a87490e32) (w 0xdc072c1870d05 0x31c0724037806a 0x5b43f0816e818f 0xcc0e081bf02cb)))))) (q (q (q (q (q (w 0x39407b8183018e 0x191a019c0e508c6 0xdc0198083031a 0x7c3338719006a) (w 0x11e44c0401f8dce 0x174c24a87308067 0x1e04263833b054a 0xbac06d87490002)) (q (w 0xde1b28592806b 0x17ea063c34b0c29 0x3c420140e581ee 0xa920b4c54707ca) (w 0x216a0b5c22f045a 0x24940a68403005e 0xbe0cc846301ca 0x41a0b6c18d12b9))) (q (q (w 0x18fc20d86550246 0x1d944df84010a56 0xd1421183e108c2 0xa5c1b0801282df) (w 0x6a622d80568347 0x24e1c984650125 0x27a0dbc0f30289 0xbc429741bd84c6)) (q (w 0x48c08f8654837f 0x1fc15487d883af 0x7d6007810683c3 0x1d32101c8fb0ca9) (w 0x208c206417782ee 0x30a127c4751206 0xd1402b40c38526 0x158c01b829f04c7)))) (q (q (q (w 0x1d940d4426987c2 0x125c2a183c90daa 0x6a621083e104d2 0x9a62a185c700ad) (w 0x6f20f9c54b03e5 0x436041bd87a2 0x9c6214842f0d86 0x10ac143c54f123d)) (q (w 0xa5e013832a8527 0x20da154c07f1245 0x13440f942cb83a6 0xa6614c857683e7) (w 0x153c14881270575 0x108c1f088e085a7 0xd0607d88408637 0x17d20ebc07f03ad))) (q (q (w 0x1fc32586550522 0x10941f0831b0112 0x3dc3c141d783ae 0x3ec18d833486db) (w 0x106c0eb83a10292 0xf8409284250a9e 0x406080851c81f7 0x110c23d846100ad)) (q (w 0x11e423d826283af 0x16ba0ebc1d70802 0x100429584190696 0x98e0eb83e10806) (w 0x1b3c29788570d75 0xe721e8c44708c6 0x68c1a58445017e 0x166c20c896107c2))))) (q (q (q (q (w 0x100c200852b0a5a 0x2fe0eb83e107a2 0x2fe05f846104c5 0x262a0ebc1d30d25) (w 0x11a43a683070596 0x14cc36383570832 0x1d7c0b786cf0a56 0x9a436281a90eca)) (q (w 0x1b341c983e1071e 0xc6c080416f82b6 0x2fc0b781a98cda 0x6243d6863282df) (w 0x13c02a81330306 0x31407d864f0202 0xbc44074055821a 0x19b432786bb031e))) (q (q (w 0x5bc07d80550d9e 0x540fa4055817e 0x11e423d8056802b 0x4cc08684d48203) (w 0x3ec062864f030a 0x6a402a8101017e 0x8bc1924055817e 0x1562118054817f)) (q (w 0x4061a585af118d 0x66400880f30125 0x2294182895a82df 0x47430841898906) (w 0x8f412d41a98242 0x42c0bf41f585a2 0x44c176405b80b6 0xda42fc410b821e)))) (q (q (q (w 0x121c494410f8a9a 0xb4415541138a8a 0x304419417f8516 0x2f62a280bd02fe) (w 0xb643bb80b91065 0x153405e854105aa 0x2f62a2828b090e 0x30636b82f10ce9)) (q (w 0x121c0f389290409 0xc720bfc0bd0a8a 0x8f62a6817f0516 0x71c2518245055d) (w 0x5fc11e81810a8a 0xa2c243854d017a 0x5fe3c586e4817b 0xc8c19a41818e96))) (q (q (w 0x153425f84bd03d2 0x1aa0e3c0bd090e 0xa2c243854d03d2 0x18842a8804680d7) (w 0x2f403586250c46 0x121c19181c70a06 0x15341b785f8808f 0xd44286801280d7)) (q (w 0xe5c2d141c78666 0x71c25381c90722 0x79c08982050f32 0x153425584c1097a) (w 0x1ac05e85450516 0x11c1b28487008e 0x484414404789a2 0x44e13886cc817b)))))))) (q (q (q (q (q (q (q (w 0x1b0436680010d85 0x79e12083b4838f 0x12b432e81e504dd 0xf5c263840d1206) (w 0x10dc3cd423d8002 0x15dc2ba824d078a 0x244c1d68883063e 0x906175852f0aa2)) (q (w 0xad4106828f0455 0x136c19c8089131a 0x91621885948457 0x282115c1e50455) (w 0xeb43ae40a18586 0x1544297856b0166 0xf142a8856d086e 0x15aa059c8430e9a))) (q (q (w 0x96e177831f0462 0x9563a682551205 0x1d92131c1250c61 0xf9c3014269885a) (w 0xde213803684df 0x24a138c42f06d9 0x139405040938022 0xb0e27388d68143)) (q (w 0x622165c4c90609 0x3bc3b541898992 0x1ce4264872e85a3 0x70c43f833485ab) (w 0xb66071839b0fca 0xe9c09a83c3131d 0xbb63c083d707ea 0x1d3c00183bf0655)))) (q (q (q (w 0x1992176c98f05da 0x19042e943058bee 0x25da18dc001098e 0xfc404680dd09ea) (w 0x592046c2eb0676 0x11c42e640dd8762 0x8f4114843502cb 0x197c1b18551133e)) (q (w 0x183419c899b0cca 0x12ac24581ed099e 0x89c00084c70ca6 0xc7419c8666863b) (w 0x59218ec001098e 0x197c2a8823d0452 0x59632986650cce 0x10cc04486910b21))) (q (q (w 0xce408786288673 0x8f219cc001098e 0x1994333816508d6 0xc740e2833904a2) (w 0x7b4267860d090e 0x596255848b0002 0x9461ab8115131d 0x89a0b2c1651336)) (q (w 0x1b920f3c4ff03ce 0x426383d70872 0xa5a18ec4870a9a 0xa5e1f983f5110e) (w 0xf5c2a6824f0639 0x93e2438001098e 0x1e0218ec475081d 0xe00180b10656))))) (q (q (q (q (w 0x11d417ec2fd081d 0x1ecc48688e48657 0xf5c1c284490ece 0x119406f83f48673) (w 0x21dc1a381e7088e 0xf5c023854d0706 0x37e1278165090e 0x1e3c311829102a9)) (q (w 0xc6c33380c50d3e 0x43c3a586e7006a 0x1b442438001098e 0x37e023824f01be) (w 0x1b4406f83eb0d05 0x37e127874b008e 0x5561148897052d 0x1994324855108a6))) (q (q (w 0x132c39c416587ae 0x1b7426586a283cf 0x38c38384ae849f 0x1a7c35b804505b2) (w 0x1ce433284cb0866 0x16c1b84045898e 0x199a02dc2d901c6 0xfbc204805b02ca)) (q (w 0x10d41cc848b098e 0x199a02dc00101be 0xc6e0cc816585f2 0x8f633384750479) (w 0xd3411e87071289 0xe64022805b0636 0x406f840907de 0x16c08c816480b7)))) (q (q (q (w 0x406f8399008a 0x93a02dc40907de 0x11402d848d1072 0xfbc00080df0732) (w 0x225c19540458812 0x1cec02dc5510452 0x59621a80df07ae 0x11d411ec4991205)) (q (w 0x5960b283d70002 0xfd41fb844f05d9 0xd436888cd018a 0x122c1eb81150dce) (w 0x42468045086a 0x5960b2874301be 0x45c1d380230bf9 0xfd41fb81390222))) (q (q (w 0xf5c06a818f0d2e 0x1140b281808223 0x25140cc8680808b 0x1b3c37288530efa) (w 0x10cc34f82d90112 0x5962358354822f 0xb6606288cd0609 0x59416c81a502bd)) (q (w 0x45c33286e50222 0x122c26383d70e96 0x132c35b87050e7e 0x44600080df0e72) (w 0x95a08bc0df0e75 0xd436881d50436 0x9dc0ef894c82bf 0x1b9c01a815f0da2)))))) (q (q (q (q (q (w 0x45c26586b90cce 0xd60888001098e 0x225c23a823d05f9 0xd42a883390452) (w 0x44424583d70002 0xd5c071848c806b 0x37c1eb840d047a 0x45e00080350222)) (q (w 0x120418d84750d05 0x4ac088844708a6 0x57e23480350866 0xea42b882f10539) (w 0x263c1b883b7052e 0x93c1ab8075011a 0x9c08c87af0702 0x57c1fa83f30676))) (q (q (w 0xf5c2048339022e 0x44406f848b098e 0x9e00080350866 0x263c3c0810d00d9) (w 0x38c08c83570676 0x552046c03500db 0x40af848d0aa2 0xce406f808d07ae)) (q (w 0x103a046c1110916 0xfcc006844f076e 0xd5c3d7833b068e 0xf5c19c808d081a) (w 0xd408880450916 0x3606f80270e66 0x1e0409a833b0875 0x263c1ab8001098e)))) (q (q (q (w 0x64c043863c804f 0x11cc263840b06f6 0x15941c6403586ae 0x4dc0218219075e) (w 0xfcc224844f0316 0x36406580350676 0x1d3c19683bf004e 0xb542b983d7131e)) (q (w 0x2392013c001001a 0x11243d983390926 0x45401340358002 0x9c036849e804f) (w 0x9e000800d08e6 0xd5c4c7810d0455 0xc72022c02701c6 0x1d4401a865f0956))) (q (q (w 0x199c44b800d0cb6 0x1141eb8665004e 0xa5c48389d4808b 0xf5c01a805a80db) (w 0x1ada02dc0270956 0xcc2046c72f099a 0x4022808d00b6 0xb842e44045801a)) (q (w 0x16e2a880711226 0x8c411a84e30f8d 0xc02d856709f6 0x17bc2f8860f0a52) (w 0x1b6c39584b30b96 0x225c2a8822900da 0xe00083d7006a 0xd444b87510655))))) (q (q (q (q (w 0x5fc01384ab07ae 0x1bc40014035808a 0x12ac00680350e5e 0x1dfa001c045004e) (w 0x9c02284c704a2 0xc00680010662 0x7940fe8940806b 0x11426385130dce)) (q (w 0x340008331004e 0x168a001c0350006 0xdc0f9829f068e 0xcdc2d2400d8956) (w 0x8b424d4027866a 0x1b5c00186d8806b 0x3bc4b340378dc6 0x1b61a881ae80b7))) (q (q (w 0x240a046c3bf0ff9 0x19f2065c3bd0776 0x1fc0db40df85d6 0x446231894281c7) (w 0x1a6a08bc5d70345 0x1c9208cc3e308b6 0x10ac47a41558f16 0x596001874682bf)) (q (w 0x69607c80e90c41 0x6be1a0853f1025 0x5460a3814d02a2 0x5a44c8891d1181) (w 0x14dc21780fd0802 0x5420dbc75b0a7e 0x546217854701fa 0x1b94322831102d9)))) (q (q (q (w 0x1adc3a58151033a 0x54423f87e282a3 0x54607e842f036e 0x59439281250df5) (w 0x17620dbc1510e2e 0x10ac074862106ce 0x1c5c0b2872501f2 0x26120dbc1b702a2)) (q (w 0x1e320f9c1230856 0x7cc39241fd8516 0x8660a8871702ca 0x8640d281250cd1) (w 0x54438b81650e4a 0x9cc0ce864482a3 0x1b940c1874b0f3e 0x5460db81510d6e))) (q (q (w 0x1c20d2c4c9115d 0xc220dbc4f9073e 0x454209421990fa 0x8f641c86d08453) (w 0x93e1a680810701 0x9462b4887d0b79 0x14ec4a8802d0f2d 0x2754050856c84af)) (q (w 0x155436840a18aa2 0x201447f8202852f 0x2014101429d884e 0x140c26181e9084e) (w 0x135c14e84691206 0xa5c36786c306ca 0x11ec4d542038da2 0x14c4036429786d6))))))) (q (q (q (q (q (q (w 0x13fc09282871202 0x1b43da86ba80db 0xcc14b80570da2 0x80c32781250852) (w 0x1b3a02bc6cf0a9a 0x15c36186bb047a 0x1b641c86ba80af 0x193c07d86c30da2)) (q (w 0x23d207dc6cf0406 0x71c09286bb0f6a 0x15c1b9811301f6 0x193c36686d10d9e) (w 0x1b3a02bc1ed0406 0x1b4409286c300da 0x1a8411582030c9e 0x15e101864f00ae))) (q (q (w 0x244419f85670349 0x99c2de406d8312 0x13d426f851a81f7 0x21f44ea86c50d42) (w 0x1b62de82c700da 0x111c45088ed1015 0x5b4319819d0902 0x210c3a6846f04b6)) (q (w 0x10a418886bd0d42 0x215c3f941138aa2 0x216440c81990cda 0x1b4402b86c70226) (w 0x10a420c83d51342 0x44e367854f024a 0x2234281850500d9 0x1b3c2a88843118a)))) (q (q (q (w 0x9944068869045e 0x44c327818b0f3e 0x1af436486d10622 0x15e36680570d8e) (w 0x15c36887b50d9d 0x15c00186c280af 0x3cc22c40578d9a 0x1540bd86c280db)) (q (w 0x1aec36880570d82 0x15e123809680ab 0x15fa04bc5ab116d 0x109c08b411388c6) (w 0x5ee1d387be822f 0x152c1b28427012d 0x14c429b882a812f 0x4f409d81ae8313))) (q (q (w 0xa2c4c8413b8a8e 0x1c940b28716835f 0x80e171888a838f 0x1daa115c3a91215) (w 0xb41bc422f88c2 0x91e26b8958847b 0x196214bc2f500e1 0x152022c657008a)) (q (w 0x36c2c1429d9042 0x1c9c0018718853f 0x19dc001867485b3 0x237c001895485db) (w 0x14402782b485fb 0xc1619a8376809f 0xc2609481270b5e 0x5c00c833306ed))))) (q (q (q (q (w 0x168418480330346 0x68a18dc54f084e 0x109c09388050066 0x107400b41a38a9e) (w 0x153c213812904de 0x8be216822e84df 0x199211ac2350549 0x114c28f415182a2)) (q (w 0xcae16e8754863b 0x3362b480cd0615 0x1484489430b8b0e 0xcc617785c2865b) (w 0x772196c32d0541 0x43a0d3c1a7088e 0x1174009410f8a76 0xf04161433988ca))) (q (q (w 0x19d407f8860867f 0xd46184875e8683 0x514036806f066d 0x4be09786b680db) (w 0xbc433b43558d46 0x2bc2b543638db2 0xcec2e940af85e6 0xdbe231805a86db)) (q (w 0xb421a7c34f07fd 0x1702168c4670846 0x40c02a40d181a2 0x3d607a80548207) (w 0x1521b9c2eb0fa5 0x34c2a9428d851a 0x8b404e437b831e 0xb9c0b083271226)))) (q (q (q (w 0x1c1788874813b 0xab402a415d82ba 0x8b6158805482c3 0x152155c2ab00a9) (w 0xabc02a40fd81fa 0xa9e1538054855b 0x41a157c2bd00a9 0x3fc02a4107852a)) (q (w 0x3b6076805481ff 0x152074c0e900a9 0x3e402a40f181e2 0x416082805481f3) (w 0x152158c2950a91 0x151402a42bd8a8e 0x7060e0805485cf 0x152145c28b00a9))) (q (q (w 0x70c02a42ff85fe 0x7260e480548387 0x7420e5c2950395 0x86c02a41d1852a) (w 0x97612e80548437 0x1521c2c89300a9 0x1d5c02a438f8eee 0xe6647880548727)) (q (w 0x1521cfc92f00a9 0x24d402a43a98eb6 0xec63438054875f 0x1521dbc29512a1) (w 0x211402a43bb919a 0xefe3f28054877b 0x1521e0c92700a9 0x2402a43c39242)))))) (q (q (q (q (q (w 0xe6e1cd80548013 0x1521e8c82b00a9 0x9ac02a42118422 0x7560ea805484d7) (w 0x1521e9c295132d 0x8fc02a43238646 0xf5e31b8054847f 0x1520b4c16900a9)) (q (w 0x87c02a43e38c02 0x11e0238054843f 0x5206ec29501b9 0x7f402a4015852a) (w 0x95e14a825683fb 0x1520d7c1af00a9 0x187402a415182a2 0x6260c4805487cf))) (q (q (w 0x15209dc13b00a9 0xa5416643418682 0x1564388054852b 0x841fb85270f91) (w 0xa415240238046 0xd1c1da402981c2 0x109c47340e18122 0x96412f80a8859b)) (q (w 0xd3a1f9c21b0336 0xd3e21083e10a86 0xcc2017c42f005d 0x3bc1c8433185c2) (w 0xed4337803101df 0x1c43e984f5089a 0x250c077440b818a 0x13d414b86e681df)))) (q (q (q (w 0xd141f18031076a 0x8bc077866f0dca 0x103e21383e111c2 0xafc20581d30715) (w 0xa5c183831309f2 0x1b9c36e84c90e9a 0x2e4234835706ca 0x103c1c889a10c7e)) (q (w 0x1b94077866f05ea 0xf2436d86d30dc6 0x8bc1d188e10a9e 0x14cc213834507c6) (w 0x198a077c3e104d2 0xafa134c749101a 0x61c190830703ae 0x75e34187310e76))) (q (q (w 0x75c3da880d0cc9 0xb4407586eb04d2 0xd5c1b2822f01de 0x201409381a30522) (w 0xf2421381691342 0x21343a540ef8a9e 0x14541da4169830e 0xd1401580310702)) (q (w 0x3bc1c88427045e 0x75e21383e111c2 0x292117c2230cc5 0x12041c0819f0a32) (w 0xc40ab8225013e 0x100423c84450056 0xe41a580130a5a 0x109c4708111137a))))) (q (q (q (q (w 0x3bc1f0854f0b3e 0x11a42e7403183ae 0x18a201cc3110e9a 0xe4310409f804e) (w 0x153c018861b0c46 0x3bc21383e111c2 0xe62a889c88063 0x15b2052c3e10605)) (q (w 0x1c43b855102ba 0x116c2308463014a 0x4a003c031088e 0xb411382890066) (w 0xc621386ff069a 0x1b6a01ac2310069 0x43c30d400d801a 0x109c123880506a2))) (q (q (w 0x622052c36509ae 0xf0a077c287024a 0xbb433f410f833a 0x55e173838e8223) (w 0x7ea0aec3ad09f5 0x13741c0419f80c6 0x7ee1cd826283af 0x55c07a83630e49)) (q (w 0x3d433b415785b6 0x50e0c181870286 0x55c0a1880f0e4d 0xef20a1c3bf0cc2) (w 0x70c0a1812107ce 0xf5c02f81f88287 0x64415a867703a6 0x9cc18f8327060e)))) (q (q (q (w 0x1bc1f389a883a7 0x1c7426581d30c76 0x50c35581fb008e 0x7ec0d0872302ae) (w 0x132c0e9863b033a 0x1aac0fd80470e3a 0x1b6439181570286 0x13bc0d8815c80df)) (q (w 0x1bda0a1c2130402 0x55e34482a90862 0xe041bb80750669 0x10c40ab80c709ba) (w 0x31e1a485430d12 0x4e20abc1ff0575 0x72c0aec0870b3a 0x255c0168243018a))) (q (q (w 0x14d429b82890942 0x17c26e83490a86 0x6419a41a18d1e 0x121c2698383005a) (w 0x25d40ab81ca83a7 0x57602f815c82af 0x22c28b847f014d 0x55c252805702ba)) (q (w 0x25a405c80bb018a 0x13741e580c7066a 0x74c1b883cd0692 0x1a3c08c84610342) (w 0x95c4ab405792e6 0xae1a480810056 0x199406285d30ca1 0xac19a805712d2))))))))) (q (q (q (q (q (q (q (q (w 0x137406383490d1e 0x1a3a015c00712e6 0x3c00a829500ee 0x3e26e80c70056) (w 0x14ec1f284ed020d 0x150c00783ff0802 0x3e26e80c70692 0xedc19b80770701)) (q (w 0x150c1ff841700b6 0x118c00784dd0692 0x1374182400f801e 0x561a4800f043e) (w 0xae191853b0725 0xac1a480530029 0x3e21684dd001e 0xa8a00ac2eb0659))) (q (q (w 0x1a8a015c1f107fa 0x15e35b86b91072 0x2e6003805b8d56 0x143a025c04b03b5) (w 0x1e9435b40bb85ba 0x7241c241198d46 0x9bc4d08609073e 0xdb404a4157884e)) (q (w 0x1ae204ac2eb01b6 0x157410241198232 0x1742a5848705ae 0x12f41b5850109fe) (w 0xf4a0aec54b090e 0x574251804712ea 0x85414f415d890e 0x25435141a181b6)))) (q (q (q (w 0x46423482930c9a 0x57417386b70a62 0x193204ac0b90d52 0x664240415d82f2) (w 0x1ae4421815d0852 0x46423483eb0cd6 0x25428180b90d52 0x25626880470d6e)) (q (w 0xe3205fc0bf0641 0x1aca0aec46f08ee 0x1a8a0bcc88d0492 0x55a0e9c6b709e6) (w 0xbac1c682e70746 0x1ac416d833106aa 0x203c35b86a30d4a 0x12040c181d30a0e))) (q (q (w 0x11a42378477084e 0x1a8c04a86af0232 0x11d435c40958d72 0x25608c80950d56) (w 0xd5419c84650635 0x111c26e852f0b42 0x1adc02b86ab012a 0x49420e40578d72)) (q (w 0x256232845d00ba 0x24c02e84790901 0x564215811f0c12 0x24e4958199012a) (w 0x1adc18881b70071 0x1ad423984e90d46 0x11a423c805d0746 0x56421586a50902))))) (q (q (q (q (w 0x1abc02b86ad0906 0x38c304862f0d72 0x2540cc842b0126 0x57202ec19903e6) (w 0x1d4419085770662 0x15443cf8843049a 0x1a9435883110316 0x2e435480570d5a)) (q (w 0x1adc351805d0c9a 0x1ae202bc05b0d72 0x1aa435b812f0fe6 0x1a8c02b866b0172) (w 0x16e23c86fc80af 0xb2420087070311 0x1760d780fd0752 0x18a2049c57d0615))) (q (q (w 0x199204ac68b024e 0x11c41e340b985f2 0x199a065c0cb0a0a 0x3c24f41198172) (w 0x9ac0048094825f 0x4bc023835f0013 0xa2c00440958516 0x25e26b80968013)) (q (w 0x1d3442184690a06 0xc1c0018659025f 0x16ec05883f482af 0x16f4405843d0a52) (w 0x13dc27c82eb05c2 0x210c4ea852f0a0e 0x55c32e84830e9a 0x1944183865f0ca6)))) (q (q (q (w 0xdd405440b18aa2 0x984315851b0902 0x60c0c684f504ca 0x22f42f3831f062e) (w 0xe3416383310582 0x140c2828507036e 0x120c3a6884308d2 0x197c329865d093e)) (q (w 0x111c2458651060e 0x19640978449089e 0x2a618380b10006 0x1ec02b816d0c55) (w 0x23fc31486ff049e 0x11a426e84271342 0x154400186590aee 0x194418380a90cb6))) (q (q (w 0xaf408182aa8153 0xbc417586490516 0x19442b680b185b6 0x4be05486570aa2) (w 0x26b2058c0b10ca1 0xc8403883ad030e 0x141409784370162 0x197c329874d1086)) (q (w 0x2a432b8651060e 0xe143ce80568163 0x40c44682530012 0xaf432482c30cb2) (w 0xbc417082ef0232 0x2cc1e2824105b6 0x197c329874d1086 0x2632e85510ca2)))))) (q (q (q (q (q (w 0x90408c80950cb1 0x2a432b80b10012 0x2632883070ca6 0x15a04ac4270afd) (w 0x2433340a983aa 0x2c610780568013 0x582097c1c300ad 0x190a0abc0e9051a)) (q (w 0x49412e41598786 0x47c09187028387 0x48e15e83d0823f 0x15a0e9c4cb0001) (w 0x3dc017407380e6 0x7561058056805f 0x76e215862f0b21 0x1bba0f8c3c50585))) (q (q (w 0xfc190837b0496 0xba409c8133064e 0x35418e41f381a6 0x5660ac870283f3) (w 0x6c38380e50351 0x19220d4c11d0242 0x4420fdc1870316 0x7fe2148111830e)) (q (w 0x3e407481870035 0x7fe21781fe8403 0x63400d80790c59 0x24940a6811d030e) (w 0x4420a6c183028e 0x804084805903fa 0x60c0ff814d01fa 0x190c00186388213)))) (q (q (q (w 0xee2088c18d0c76 0x53608480f50306 0x5660c1818d02b1 0x61e13180030351) (w 0x61c03c813b0221 0x48408e813d02b2 0x4240ad814d024a 0x42407a81831386)) (q (w 0x86c12f827880f3 0x24c2084c08f053a 0x6f41e782af012e 0x21e405183f304b2) (w 0x4a4314808f0212 0x2411682b7024e 0x18ac0c1828b02a2 0x46432c854f031a))) (q (q (w 0x1e41f6818b00f2 0x69203cc07903f6 0x15a04bc4f702f6 0x10ac01340a38776) (w 0x44627080568213 0x15208cc3990681 0x11942bf4055857a 0x4f6272827e8277)) (q (w 0x5e20a6c4e70f35 0x13740184159849a 0x5062a881408063 0x32a036c19700d9) (w 0x8c446a40cb86b2 0x8e06c802282b7 0x15a06cc4830595 0x137c02b417984f6))))) (q (q (q (q (w 0x61e26c805682f7 0x15a0c6c27d00ad 0x20c02b41a584ee 0x21e04380568107) (w 0x15a044c08900ad 0x1dc02b407d80fa 0x6a60e0805680ef 0x15a0dec1df00ad)) (q (w 0x71402b41c183ca 0x2060408056838b 0x15a0efc1e300ad 0x81c02b41e38412) (w 0x15e106805683cb 0x72a0f5c1ed03d5 0x7b404541cb83da 0x7b621383768117))) (q (q (w 0x7ee26e83350666 0xcd4199811103d9 0x1b6c06386d683db 0x8060ef861a83ff) (w 0x81e044811106f9 0x81a104c00f0c15 0x81e19983350862 0x81c0d384cd0411)) (q (w 0xbd4217800f0c16 0x188419980e50036 0x826145823e840f 0xaf419b842f0809) (w 0x81e199820701fa 0xe741cb810905f9 0x42638182070722 0x19ca0fdc1fb0c15)))) (q (q (q (w 0x18840d884cd0342 0x424314870301b6 0x18420d0c1ed03f6 0xdca0d0c1a1000e) (w 0x6c20080d3088e 0x18a41998621020e 0x100200dc61b0212 0x186c00d846302e2)) (q (w 0x189408486290666 0x189200dc42d0342 0x6c30881a10006 0x62c30d401b8e06) (w 0x15dc183822c820f 0x6c23486230aa2 0x107a0b8c54f0c42 0xcd42a78171066e))) (q (q (w 0x4243148137021a 0x109c19a837882e3 0x5c60b8805f0666 0x5c408481070c51) (w 0x18940018702820f 0x10b41bb4171820e 0x18441998111066a 0x15e42df41a182e2)) (q (w 0x25c2f7893d07ba 0x17042a884830196 0xcd42c941ed843a 0x5c43088333085a) (w 0x22f41ca81ed0c4e 0xca430d80790ad2 0x424314801b0c0e 0x68438181070c4a))))))) (q (q (q (q (q (q (w 0x182c31186210aa2 0x5c400786108213 0x66c05541098212 0xa8a047c08f031a) (w 0x8606b81350042 0x5e4102828f0575 0x4a403b8057034a 0x1ce40e384cb0a9e)) (q (w 0x5520b8c1cf001e 0x20a433286e50252 0x130429e874b017a 0x13342a681c106d2) (w 0x79a05ec72f05aa 0x71a0aac1df03d2 0x2f4007817106ce 0xb4c08340bd82aa))) (q (q (w 0x3c0e381078102 0x25c4047831a82ab 0x13f43228681031a 0x23e0c1854f0326) (w 0xd0a04cc5270131 0x178c0b8c3f7074e 0x16b42bd85e107b6 0xfc04c83010b4e)) (q (w 0x23c09c81330046 0x23e06d86e50e0a 0xb4c0ea81c5004d 0x4bc0ea40278856) (w 0x5540138665011e 0x71c2c487390996 0x9e245800f0e2e 0x23e0e8818102a1)))) (q (q (q (w 0x5561a584310701 0xb6016834b046d 0x15a0c6c1810e49 0x5e40c686650112) (w 0x1cbc266802d011e 0x752016c725004e 0x634332408f8112 0x1cbc266802d011e)) (q (w 0x20444e402d804e 0x40421188c706fa 0x133416a802d06ca 0x71a016c0270e5e) (w 0x4060e38107059a 0x1cbc16a84cd005a 0x1044e64027804e 0xc340f9402d8d2a))) (q (q (w 0x9a020c0d305d2 0x63c0204027817a 0x17fc2f185868083 0x5e40d28204817b) (w 0x41e0ef878481a7 0x29a02dc47b00b5 0x51a026c0ab009a 0x48408440a781d6)) (q (w 0x29a055c9c50296 0x14f42ad40a7823a 0x43415a82bb060e 0x5e62a681c1098a) (w 0x9020c6c0e70211 0x20c0a5418f8622 0x51c4b5818c8107 0x4d20c6c1250296))))) (q (q (q (q (w 0x250a021c0430092 0x474084404988be 0xbac0d341218242 0x54c0614193899a) (w 0x54e47f81ea8187 0xaaa0d0c1a9035d 0x69615e84030f26 0x41a0bec17d0395)) (q (w 0xd1c0eb41078ec6 0x72e4e880aa838b 0x73e07c81a9054d 0x75e0e0818700ad) (w 0x4f20f3c2e30a1d 0x1b2c2ef41e9875a 0x202c2ba87591206 0x126a0f5c5510906))) (q (q (w 0x4220dac4f9036a 0x4e00c80170026 0x5e039807d0035 0x6608e80e907a1) (w 0x6e0ef812903f9 0xc9a039c5d10dad 0x26bc15c4035806a 0x79c09e80148253)) (q (w 0x22440a80aa802b 0xf2055c4330332 0xbc40fc403d869a 0xdfc22e811683db) (w 0x109c043857f0336 0xacc0fa81e4822f 0x160410185bc8337 0xf2067c485019e)))) (q (q (q (w 0xfda01ec1c900f6 0x494116407b8686 0x15ac227813c8393 0xfc415241f38ada) (w 0xbac0d881dd0d7e 0x106c1d087628363 0xf840928089048a 0x17c0f241dd8846)) (q (w 0x69c36d41e584ca 0x80e17587e683f7 0x81640584510ed9 0x7360d581cd0279) (w 0x1d1a103c2eb13ad 0x1c38a420b845e 0x82e1058748841b 0x81a107c67d0c85))) (q (q (w 0x134203420784ca 0x83c3a38091040e 0x1d240b78311023e 0x6643a382eb00b6) (w 0x10a40cc84810852 0x832026c4470416 0x13433f874708a6 0x16e0ce8082809b)) (q (w 0x20e23c847b069d 0x195a026c04d0dc5 0x8ec0e8409185f6 0xcc009405780ae) (w 0xe0208fc427083a 0x42404080b11182 0x1ee43a3416f8222 0x136371804d0e92)))))) (q (q (q (q (q (w 0x5f20e8c0eb002d 0x13740e2822700fe 0x20c230801282fb 0x15aa041c38908f6) (w 0x81e2a8852f0baa 0x1d22070c4ff01c1 0x1b8c02687230136 0x11b40a78216809b)) (q (w 0x83608e80168417 0x83e33280c70e5d 0x20604080770211 0x196a109c1410de5) (w 0x12143744215801e 0xc4c0b982ce842f 0x1544171828309d2 0x12d402584b682e7))) (q (q (w 0x1600282a08097 0x184a0bac17502ed 0x13bc0a183ad08ae 0x4e40ba81348287) (w 0x4e23c8012826b 0x5d628383151085 0x1617982350009 0x63a035c06b0211)) (q (w 0xfc09c41778ca6 0x1dc080418f8266 0x61c00382cd0382 0x1de0c087390e4a) (w 0x62c434818f0125 0x4060c582508127 0x36c049c0930dc9 0x1cfc3a580070e2e)))) (q (q (q (w 0x1c9203bc0770e0a 0x1d2c03b817f82fe 0x26401287c880ef 0x2d40b8402581b6) (w 0x16b42bd85e1017a 0x9606d80250b4e 0x36c021802d0d25 0x9d44ec402d809a)) (q (w 0xd72032c13900ca 0x12e02589990a0a 0x16e42e2818b00c9 0x12e2032c4eb0176) (w 0x161c021886f0962 0x1941808525050a 0x13ac2e085850b4e 0x5ac4ec40438176))) (q (q (w 0x17ac02540438086 0x12e2dc85b10b82 0x12a032c15913b1 0x10c241802d091e) (w 0xb606d80650656 0x4e4011803f0049 0x960c580db0266 0x5fa01fc0070e31)) (q (w 0x92021c717000e 0x1c14372802d0992 0x24c02681650e7e 0x1c1403b804301b6) (w 0x82012c74b0e7e 0x29436c40218952 0x1c36b402d8dba 0x1a4c0dc40438db2))))) (q (q (q (q (w 0xdfc19d83570f8a 0x17c01188650702 0x4d402680db0222 0x79c2de85a90b66) (w 0x1436c8175084e 0x94016804301b6 0xa62011c4eb0dce 0x23430f858706b6)) (q (w 0x2bc025c5c30b82 0xc5445882290042 0x149c19783df0626 0x15444d2882508ea) (w 0x9401186e7022a 0x2744a780608047 0xbac0c588c5022a 0x8c06480d711f2))) (q (q (w 0x18601189b5004a 0x92032c03f0e4d 0x19403bc0230446 0x1c9a032c0db00c2) (w 0x42c1904093800e 0xbac09980050052 0x24c014c7190316 0x19403b87430e12)) (q (w 0x8e012802300c2 0x1b72030c2230085 0x3626584cd001a 0xb1c04685050975) (w 0x1b740ba802b019e 0x17c033806311d2 0x1214213800d026a 0x13406d81e7000a)))) (q (q (q (w 0x88c36c806109d6 0x84a006c0250046 0x1400a402b85d6 0x252c00786f0802b) (w 0x6ac0254061809a 0xc4c18a88b10452 0x11d401084a907be 0x18408a89a5104a)) (q (w 0x1401540218aa2 0x225c10340058e42 0x73409685270ab2 0x1422b8143019a) (w 0x244c0a08041075a 0x154436b82eb0a5e 0x1340018711042e 0x3401180250042))) (q (q (w 0x1cc426681a6800b 0x36026842d001e 0x1c243a182eb0052 0xbac00640218dce) (w 0x36c01f87190db2 0x1401180250042 0x10b40c986e6801b 0x8602680030e32)) (q (w 0xc38c800f0e61 0x8c0128021009a 0x14ba002c005001a 0x202006c0050122) (w 0x19741b282cd100a 0x860028111084e 0x113c22481731015 0x6d4297880f1086)))))))) (q (q (q (q (q (q (q (w 0x194c01084830992 0x199c18880070cae 0x4a010c005009a 0x21c08b81c508f6) (w 0x18aa009c4270222 0x8432d801301be 0x199c003800d0622 0x360028651000a)) (q (w 0x1400682eb0ca1 0x1992006c0050cb2 0x2e2006c00d000a 0x140068667000a) (w 0x13426681b0801b 0x112423b815a8027 0x14bc3a683fb075a 0xbac009831100e2))) (q (q (w 0x195c006865f0ca6 0x19940028667000e 0x1942009c0050ca2 0x199400682150326) (w 0x1340098045085a 0x4ac0bb4005800a 0x51c0e8814a801b 0x7c0584013800a)) (q (w 0x72c10680128043 0x4440104013800a 0xc9c132808907de 0x10c4009818305d6) (w 0x863a580050dce 0x3ac1008057011d 0x4440aa88530292 0x1404480c70862)))) (q (q (q (w 0x1a02011c0211072 0x1437280ab0efa 0x8e0118021004b 0xbac217813f0025) (w 0x8c36c80050042 0xb64009c0230e4a 0x20e401b4021809a 0x4c0e380210026)) (q (w 0x5cc12d85c28043 0x194c188880f02ba 0xbac2a880050256 0xfac05586768047) (w 0x84009870d000a 0x1d32009c0210e4a 0x14bc1d683110046 0x862a882eb1226))) (q (q (w 0x39c0798107013d 0x10ac04481490256 0x1fd43374023824a 0x1544101880f0dae) (w 0x60c2a781dd004a 0x8c2158089139e 0xc5a012c013000a 0xb4c06182b9037a)) (q (w 0xa62a7829107d2 0x5240c180c509e1 0x14092854f139e 0x8c002402b8026) (w 0x109401540238026 0xa443ed80170e32 0xba400980050502 0x191c214805a802f))))) (q (q (q (q (w 0xae418383210322 0x8c34182e9002e 0x4942a780250dce 0x1502009c013000a) (w 0xc3a00bc4890562 0x5a011c01304ce 0x4c002855f02fa 0x18bc14883e90186)) (q (w 0x47c03a80e3013e 0x10a40a280330256 0x1409280070332 0x10a40c640178a9e) (w 0x1400b80f30332 0x1df40108680802f 0x13ac00b86eb0046 0x20c0d387308047))) (q (q (w 0x1a0c00983eb0e32 0x10a4092854f0066 0x1d2c34182e9000a 0x7ea011c0170046) (w 0x80c1f586d70106 0x8c00b866f0026 0x10a4092854f0066 0x5e01186e5000a)) (q (w 0x422011c0750009 0x76a012c07f0c5e 0x258a012c02512b2 0x1ca2011c4c70046) (w 0x47c011802502fa 0x153c009804d098e 0x10ac00b8005024a 0x31c3984017800a)))) (q (q (q (w 0x9600b87248047 0xae1a581e10091 0x882019c0c70009 0x1b413880dd00a2) (w 0x98c29b853f0c4a 0x150c1a9840306de 0x39407b80170332 0xfe002842f08c6)) (q (w 0x10602681930025 0x10bc020803f0e35 0x1436c8677004a 0x504010403f802e) (w 0x1b6438f802505d6 0x5c026803f05b2 0x8600b87270efa 0x8601080170db1))) (q (q (w 0x51408e802b0261 0x65c07b8431010a 0x9cc4be874a804b 0x1a0401286450026) (w 0x20e43984025800a 0x1421781930066 0x94009804d0042 0x261c03f8108804b)) (q (w 0x6b421880a70396 0x1b92012c005004a 0x4f2015c02502d2 0x540b18239117a) (w 0xa5c297814108aa 0x7fc01182f50026 0xbd421781a70002 0x4c01080250056)))))) (q (q (q (q (q (w 0x1c5c00ac005009a 0x20e402680210002 0x8400080150e32 0x400a86d7009a) (w 0x8a00ac021009a 0x83c01081ff1072 0x1334002812b07de 0x86009804d002a)) (q (w 0xb62011c017038e 0x140118037001a 0x13426580170042 0x48a002c0150026) (w 0x1bc32c400d824a 0x11341054013800a 0x11544ea401587ba 0x861ea8604802f))) (q (q (w 0x142a780fd0019 0x7540fa804e801b 0x4e2011c1df03c6 0x1403c87ed03ca) (w 0x8e0bd8022804b 0xae29781e900e1 0xce4da88c501a1 0xfe002846300a9)) (q (w 0x58201ec0050079 0x141564041800a 0x12600282a6808b 0x3a2025c0050205) (w 0x14078404d800a 0x14600280f8809f 0xaf202ac0050209 0x141734057800a)))) (q (q (q (w 0x186002828a80b7 0x6ea031c00505fd 0x142dd4065800a 0x1b600283ae80cf) (w 0x842037c0050781 0x1405b4071800a 0x1de00283d080eb 0x7f2023c005008d)) (q (w 0x14050407f800a 0x20e00281ae8103 0x622042c00502a1 0x1408c4087800a) (w 0x24600280ec811f 0x3d2049c0050761 0x1407e4099800a 0x27e00280fe813b))) (q (q (w 0x3ba050c005021d 0x1409740a5800a 0x2ae00281a8814f 0x17203cc00500f1) (w 0x140e1405d800a 0x2d60028156815f 0x28a054c0050151 0x1410440a3800a)) (q (w 0x2e600281ce816f 0x69200cc0050031 0x1400d40bb800a 0x30e00281a08037) (w 0x7c2002c0050391 0x1d3442182e105de 0x27c08440b38166 0x3263428108818f))))) (q (q (q (q (w 0x62c12d88c50201 0x1102066c5510622 0x11bc22583d9029e 0x8c04940cf8aae) (w 0x2a4053800f0cae 0x43409440938146 0x2a416d80610266 0x153c03c80a3018a)) (q (w 0x34600781c7010a 0x16c34f80b50211 0x14bc33340b5814e 0x6c05a80a905b6) (w 0x6c05a807108a6 0x1c606880930146 0x2d2068c0030025 0x2a405386630046))) (q (q (w 0x8e049807101a2 0x4e402f817b0161 0xb6c053832704ca 0x1e405180c50152) (w 0x24408440238046 0x1b6051806100da 0x8c038c00f0dad 0x28e01186e48127)) (q (w 0x1b432881f90cdd 0x2a416d801b016a 0x1b605180930046 0x1b4011800f006d) (w 0x1b600787168047 0x23c084803d0c71 0x23fc4d0831102da 0xac06082f1084e)))) (q (q (q (w 0x15a424587b50b6a 0x1e40368719117a 0xc6a015c00f0046 0x11a4340813b0d0a) (w 0x40432288b305be 0x203c05f816d04ca 0x13ac03c83110f3e 0xac01180850e0a)) (q (w 0x1b63a584dd084e 0x2f41ed844f00f5 0x26aa03dc5ff0b0e 0x153c030869f0536) (w 0x1400c83071196 0x32200cc54f00b6 0xe8c31581a304de 0x1e7c01c816d04ca))) (q (q (w 0x192432e86530622 0x122c2da81f305e2 0x11c2b488bd0aa2 0x8c00c80790056) (w 0x1ee245807a811f 0x200c0cf83190165 0x1942ee85c100f6 0x229c27585bd0b52)) (q (w 0x16d42a8848b03e6 0xac0478569117a 0x25b2032c02300f2 0x194005c00b00ce) (w 0x22f42da85690b7a 0x196275802300f2 0x19426586f510f9 0x11c2da85690b7a))))))) (q (q (q (q (q (w 0x1e4015808f117a 0x1a0a032c4eb0046 0xc1c04c832105e2 0x1a7c131800500ee) (w 0x1942a7807900b6 0x3ec19240678812 0x16d410c887d118a 0x1c24033866700f7)) (q (w 0x8c03c84eb0056 0x8ca032c06d00ca 0x1a7c38580770132 0x1b4015854f00b6) (w 0x59c01c405b80ca 0x11c39b870100f2 0x113c011826d00ca 0x8a01cc02b00da))) (q (q (w 0x14bc17085bd10fa 0x1e4133826d0072 0x1b4380802b09d6 0x194011805b0cc6) (w 0xe643e84b28057 0xc4403c802b0649 0x4a015c0650e92 0x1d2202dc02b1072)) (q (w 0x8c023873b03a6 0x71a032c00f0e32 0x1c62033c02b001e 0xac009800f1072) (w 0xc02d874880db 0xac009806700da 0xc27580cc8007 0x1e2c386405b8046)))) (q (q (q (w 0x1b4376805a80db 0x20e4007802b0006 0x194393400380ce 0x1c4001c02b0006) (w 0xc00c86e48057 0x4e00980030ca2 0x1b7437184cb00e5 0x8c023800f0812)) (q (w 0xc37340198006 0x22a009c0190026 0xd1c0e280e100a6 0x1374213811f08ca) (w 0x1684018854f0046 0xf431a401989ba 0x4341848069013e 0x8c09580030032))) (q (q (w 0x8aa00cc42709ba 0x114c3e083f905ee 0x3540fc81850ade 0x122c37280190cde) (w 0x234200cc0230006 0x6436c40238626 0x4e009802b0006 0x3c0098409006d)) (q (w 0x15408440038006 0x144084400f809e 0x10ac0448149009a 0x1fa009c01b024a) (w 0x2bc215815f02a6 0x2fc08040198a9e 0xc6459802b8622 0x7bc2f6835d0d25))))) (q (q (q (w 0x120c06c849d0766 0x17cc0118509067a 0xac23b846f0c32 0x229c4ec886910fa) (w 0x244063402b8ad2 0x11e0bc86dc807b 0x1b6c37184cd00e5 0xc397404d8006)) (q (w 0x14613289d8809f 0x49400988cb0031 0x662a78005060e 0x19e423480990149) (w 0x10a403c89b10e9a 0xc2a78005060e 0x1c6c02786db0cb6 0x26840b740538006))) (q (w 0x1e7c3a6826508d2 0x6c21380790622 0x1c3c06680030e36 0x1c6c39586f1000e) (w 0x1b6c029804f0006 0x538006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,229),(2,135254360178841),(3,1761493),(4,860271100101074968),(5,1787998879443607610),(6,14430150809),(7,14295408774),(9,14429659176),(10,68725584355357),(11,572025879401177117),(12,118207768682621),(13,14429511720),(15,11073994836),(16,122609707180054),(17,8523726907),(18,411045663613329225458018099220),(19,1044926381337550953),(20,7932807099309909762088),(21,11602018585695558603123528256783875288516822040601),(22,6845808704),(23,134154714063001),(24,2576128491364983649169208043110425),(25,170158797496146445116626143607613471006726),(26,31435797993671749508898848),(27,14363033664),(28,2535563671855448907461401531121689),(30,10537312390),(31,118761551708317),(32,134152365310100),(33,5772050496),(34,1098981675118133396),(35,4685932413567103402024),(36,12617810068),(37,14295474325),(38,117661971775529),(39,1015908),(40,97315302416409),(41,8523645014),(43,2007253),(44,972869339471618183),(46,120960776315033),(48,179),(49,12685107357),(52,22541666271249),(53,8560329705974398075012),(55,972895727750684819),(58,32038895677780574146494492),(60,532513),(61,309517049491808622240820625433),(62,84121834528808),(63,14429765782),(64,38388006873149258003234844),(65,14295531673),(66,1015832),(67,14161199252),(70,69827377619015),(74,999920077984997521),(75,4612235524109293625421),(76,10537345173),(77,69827042140225),(78,14295441557),(80,118757524643973),(85,11074052136),(86,8486254443222006538310),(89,314474552821518694062750154798),(91,14295728281),(92,103364361756712),(93,65289853518019163918934138),(97,117108257103912),(101,572025879065714767),(103,69825095966749),(105,12483698728),(108,4464575992126815543303),(132,9798992004),(136,1908776),(137,999917878827524241),(144,10268893316),(166,33551455035463848864268334),(182,35738288988177),(183,972874286334263336),(186,69827377815599),(202,121509860581496),(205,7047507506656709771304),(219,4686036001857030864941),(223,572025878327336989),(224,15503515688),(227,14363033724),(235,127005405282344),(239,11208286248),(245,172884213733463819398723349341585698930732),(246,562996687027806233),(258,21103644623547587729727411729937678380),(276,51682885550105),(281,5755956176877586653249),(286,972886384317866117),(298,69827377741871),(361,14429765779),(362,1035953266943271017),(370,68725651234845),(415,4095636590562067726380),(424,8560329700476840460420),(451,391835709717291015),(458,563017030409134125),(466,32039670540121858879045636),(469,6107619353),(502,83570937307169),(574,3837377684775725506565),(584,1035953267077488745),(628,8523595835),(629,107),(645,3837377684772436910085),(663,69827377725500),(668,118207634505854),(704,1787965337157812228),(707,1823994134176776196),(710,122060556402721),(715,32040297616812779986280454),(717,1103503968993730758),(730,562985690569449504),(734,1783483730447679532),(736,1819512527466643500),(756,121508719485053),(809,548888),(824,801732003204415590),(838,84122774044736),(934,69827377741886),(950,262470492037476332793191841836),(965,69824827367449),(975,69823350833184),(984,563007134804648013),(1014,562985690770677785),(1021,562996688168656921),(1026,118761685827731),(1027,118207634505848),(1038,896273507364388902),(1052,69827377684545),(1057,69827377872958),(1076,46731391868947),(1094,69827176046639),(1118,572025876515348512),(1122,68723839295520),(1141,103908211408928),(1151,122060287959175),(1153,69827377872990),(1156,3837386693622905561120),(1164,122604070322238),(1177,69826371051545),(1196,1044962121640239237),(1198,292768063391268881),(1215,127006345150630),(1220,972863841443692692),(1232,122060287959187),(1234,69824827506713),(1240,562985691710226461),(1260,69823350833177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744255 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1b6c0298839009d 0x164084404f8006 0x2cc04b876c80a7 0x1d3444683c508de) (w 0x22f4188879f1086 0x1560278551072a 0x13ac042865300f2 0x8cc04c898880b3)) (q (w 0x10a400681250e2a 0x1643918663010a 0x1b6400c8084801b 0x360068651001a) (w 0x2b200cc0070e2d 0x2014169835106ae 0x6c0b7801107d2 0x460288111084e))) (q (q (w 0x1c140c5802b0061 0x3427580190022 0x70416a4011809e 0x133400184c7004e) (w 0x16f2008c04f0022 0x231402a888d0016 0x15441ca818b13b2 0x18c024400b809e)) (q (w 0x5bc08480d30156 0x49c0144019807a 0x1aa00cc03d0032 0xd941a888050a76) (w 0x9e21384d712b2 0x13ac005c00b0019 0xae02180118022 0x62018c0110dc9)))) (q (q (q (w 0x7aa00cc4270036 0x19bc22980cf05ca 0xb424181b70032 0xc427586d30f62) (w 0x66008802b009e 0x1414234858d0071 0x11240f5802309d2 0x120c0db87b1088e)) (q (w 0x10540ec881c8047 0x141423483d5074a 0xb14421874d0a52 0x8c2b6808100ea) (w 0x6dc3d8855102ea 0x1b4c275848308fa 0x7aa011c4270a9e 0x114c3fd82e507b2))) (q (q (w 0x1b7424181b70046 0x1b4c3d884eb004e 0x3401880110032 0xb200cc02b009e) (w 0x13c00880190992 0x2a00cc7250023 0x4436c80190e3e 0x17c13281d68017)) (q (w 0x43403c8137064a 0x70415b83070576 0x1d1a008c0610a9a 0xa408440198016) (w 0x6c01e88070047 0x2ac4758048804f 0x1b8c188803d004e 0x5b432140278036))))) (q (q (q (q (w 0x11401d823c8053 0x14bc1b082db0b36 0xae2138447032a 0x42401580950051) (w 0x18447f89a1007a 0xc4448c8311084e 0xfb401386e30aa2 0x64006812b0dc6)) (q (w 0x6fc371400d8016 0x19fc003871508a6 0x3600c800b001a 0x2e006800b0e45) (w 0x17405b85e90109 0x20e40e3400d885e 0x360058409001a 0x6600688390cc9))) (q (q (w 0x1a3404340278016 0x154403080c30176 0xdc042842f013a 0x2c01386510812) (w 0x2c00c86e2804f 0xa63c5800a8033 0x11d41d584e90409 0xcbc4d2402b8016)) (q (w 0xc62738932805b 0x25c06581b70055 0xc401685510906 0xcfa015c00b009e) (w 0x24cc11484e904aa 0x6da016c00b08ea 0xac4d2802d0a46 0x11a015c04f0016)))) (q (q (q (w 0x2c01584c908ea 0xa43728029009e 0x1e2c3714027804e 0x2c013809a8053) (w 0x1992013c0270dc6 0x20e4005878b001a 0xb6372800d8016 0x194200bc4f7002d)) (q (w 0x7aa017c057005e 0x7da018c483036e 0x161c2cb81b30a16 0xf7c08d81b70b82) (w 0x23420684130a46 0x240c00a8031029a 0x194c23a825509d2 0x2c26680170dbe))) (q (q (w 0x9c017866f009e 0x1024026802d001a 0x36006800b004e 0x3402784cd0055) (w 0x64006c027005a 0x34014800a802b 0x2ac0cd400b802a 0x560058666801b)) (q (w 0x2c00a80130e4d 0x5400f80828027 0x5e00583ef002b 0x5c38c84910001) (w 0x2c00184ab0026 0x5e005874a8027 0x3c34181df0049 0x7c02080c50096)))))) (q (q (q (q (w 0x2c02b83ef00c2 0x8a007c013002e 0x2c00d803d0a72 0x16f416d8034802f) (w 0x7405585810092 0xf443488c5002e 0x24243a581ed0d06 0x4393801b01b2)) (q (w 0x1c2439884910906 0x4c00787190e86 0xc00580790956 0x1cea007c00b0e92) (w 0x3405c40138016 0x25fc004812100fa 0x21400981c10ce2 0x4a004c00b00c2))) (q (q (w 0x1d2400780090022 0x2600586e70016 0x3601f80210225 0x2c38c800b0029) (w 0x1a40068646801f 0x1c393842d022a 0xca006c0090016 0x1a0c4d887ed0496)) (q (w 0x1e42da8387001a 0x1c243a1874b0dce 0x2400580070e4e 0x1e0058719001e) (w 0x674050806f00a5 0x1fc183895d0c8e 0x1e42a78125000a 0x439386e70852)))) (q (w 0x2c3a48731099a 0x600180070012 0x1c243a1807b0e95 0x2c003800900f2) (w 0x2c37380010cce 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h81 h91 h92 h100 h112 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u112 Z3298 112) 120) 128)
  have u126 := (R u128 (R u120 (R u112 Z3304 112) 120) 128)
  have u124 := (R u128 (R u120 (R u112 Z3307 112) 120) 128)
  have u96 := (R u128 (R u120 (R u112 Z3310 112) 120) 128)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744255 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1021,Z2165,Z3747⟩,⟨(R u100 Z183 100),Z1235,(R u112 (R Z2483 u104 104) 112),(R Z3959 u126 126)⟩,⟨Z503,Z1543,(R u120 Z2792 120),(R Z4097 u124 124)⟩,⟨(R (R u15 Z748 15) u143 143),(R (R u100 Z1870 100) u104 104),Z3321,(R (R u15 Z748 15) u143 143)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1062 85),(R u112 Z2250 112),Z3854⟩,⟨(R Z377 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2588,Z4017⟩,⟨(R u91 Z546 91),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2925 57),Z4128⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),Z3418,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1108 85),(R Z2299 u173 173),Z3913⟩,⟨(R u65 Z447 65),Z1447,Z2644,Z4039⟩,⟨Z604,(R Z1734 u36 36),(R u121 Z2945 121),(R Z4159 u126 126)⟩,⟨Z923,(R u37 Z1970 37),Z3524,Z923⟩⟩,⟨⟨Z146,(R u85 Z1169 85),(R u112 Z2366 112),Z3935⟩,⟨Z479,Z1504,(R u120 (R u100 Z2692 100) 120),(R Z4074 u96 96)⟩,⟨Z683,(R u100 Z1796 100),Z3166,Z683⟩,⟨Z969,(R u121 Z2093 121),Z3639,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R Z1037 u92 92),Z2170,Z3769⟩,⟨(R u100 Z187 100),(R Z1256 u27 27),(R Z2537 u81 81),(R Z3987 u96 96)⟩,⟨Z507,(R u15 Z1556 15),(R Z2829 u56 56),(R Z4101 u127 127)⟩,⟨(R u15 Z782 15),(R u37 Z1879 37),Z3327,(R u15 Z782 15)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1073 85),(R u112 Z2256 112),Z3872⟩,⟨(R Z404 u104 104),(R Z1336 u92 92),Z2593,Z4023⟩,⟨(R u91 Z558 91),Z1659,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4141⟩,⟨Z883,(R u37 Z1911 37),Z3491,Z883⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),Z2335,Z3918⟩,⟨Z462,(R u21 Z1456 21),Z2649,Z4044⟩,⟨(R Z615 u92 92),(R u100 Z1752 100),(R (R Z2998 u124 124) u126 126),(R (R Z4166 u124 124) u127 127)⟩,⟨Z929,(R Z1983 u167 167),Z3557,Z929⟩⟩,⟨⟨Z158,Z1188,Z2382,Z3941⟩,⟨Z488,Z1512,(R u37 (R u21 Z2719 21) 37),Z4081⟩,⟨Z690,(R u100 Z1801 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z690⟩,⟨(R u91 Z982 91),(R u121 Z2106 121),Z3645,(R u91 Z982 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1044 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3811⟩,⟨Z288,(R u121 (R u91 Z1277 91) 121),Z2551,Z3997⟩,⟨Z516,(R u15 Z1563 15),(R Z2858 u127 127),Z4118⟩,⟨Z791,(R u101 Z1890 101),Z3353,Z791⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1080 21),(R u100 Z2264 100),Z3900⟩,⟨(R u1 Z414 1),(R Z1340 u92 92),Z2610,Z4028⟩,⟨Z576,(R u37 (R u1 Z1678 1) 37),(R u121 Z2933 121),(R Z4147 u127 127)⟩,⟨Z898,(R u101 Z1938 101),Z3500,Z898⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1141 21),Z2347,(R Z3925 u96 96)⟩,⟨Z470,(R u85 Z1475 85),(R u120 Z2674 120),(R Z4049 u127 127)⟩,⟨(R Z643 u5 5),Z1757,(R u57 Z3106 57),(R Z643 u5 5)⟩,⟨(R Z934 u81 81),(R u101 Z2000 101),Z3598,(R Z934 u81 81)⟩⟩,⟨⟨(R u100 Z174 100),Z1196,Z2399,Z3947⟩,⟨Z495,Z1516,(R u101 (R u85 Z2745 85) 101),Z4087⟩,⟨(R u15 Z725 15),Z1817,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u15 Z725 15)⟩,⟨Z992,Z2135,Z3663,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1052 21),Z2219,Z3821⟩,⟨(R u15 Z308 15),Z1294,(R (R Z2562 u58 58) u178 178),Z4006⟩,⟨(R u15 Z525 15),Z1608,(R u128 (R u120 Z2903 120) 128),(R Z4123 u127 127)⟩,⟨(R u112 Z816 112),(R u101 Z1895 101),Z3388,(R u112 Z816 112)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1102 u150 150),(R u37 Z2284 37),Z3907⟩,⟨(R u65 Z434 65),(R (R u91 Z1390 91) u92 92),(R (R Z2618 u59 59) u179 179),(R Z4033 u127 127)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121),(R Z4152 u126 126)⟩,⟨Z906,(R u37 Z1959 37),Z3517,Z906⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),(R Z2353 u48 48),Z3930⟩,⟨Z474,(R u85 Z1488 85),(R u120 Z2680 120),(R Z4069 u96 96)⟩,⟨(R (R Z670 u69 69) u79 79),Z1782,(R u57 Z3118 57),(R (R Z670 u69 69) u79 79)⟩,⟨Z946,(R u57 Z2070 57),Z3613,Z946⟩⟩,⟨⟨Z178,(R u120 Z1218 120),(R u112 Z2409 112),Z3953⟩,⟨Z499,Z1521,Z2771,Z4091⟩,⟨(R u15 Z734 15),(R (R u100 Z1866 100) u104 104),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u15 Z734 15)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3670,(R (R Z1014 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1022,Z2166,Z3749⟩,⟨Z184,(R u57 Z1242 57),(R u57 Z2490 57),(R Z3960 u127 127)⟩,⟨Z504,(R (R Z1548 u96 96) u126 126),Z2806,(R Z4098 u124 124)⟩,⟨Z777,(R u37 Z1873 37),Z3322,Z777⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1064 85),(R u100 Z2251 100),Z3866⟩,⟨(R Z401 u104 104),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2589,(R Z4019 u96 96)⟩,⟨Z547,(R (R Z1630 u64 64) u160 160),(R u57 Z2926 57),(R Z4130 u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,Z3449,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1109 85),(R u101 Z2304 101),(R Z3915 u124 124)⟩,⟨Z455,(R u21 Z1449 21),Z2645,Z4040⟩,⟨(R Z612 u92 92),(R Z1735 u36 36),(R u121 Z2980 121),(R Z4160 u127 127)⟩,⟨Z924,(R u37 Z1971 37),Z3525,Z924⟩⟩,⟨⟨Z149,(R u85 Z1171 85),(R u112 Z2368 112),(R Z3937 u124 124)⟩,⟨Z480,Z1507,Z2700,(R (R Z4076 u96 96) u124 124)⟩,⟨Z684,(R u100 Z1797 100),Z3167,Z684⟩,⟨(R u91 Z970 91),(R u121 Z2096 121),Z3641,(R u91 Z970 91)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1039 u92 92),Z2188,Z3773⟩,⟨Z188,(R u121 (R u91 Z1265 91) 121),Z2541,Z3989⟩,⟨Z510,Z1557,(R Z2830 u56 56),(R Z4102 u127 127)⟩,⟨(R u15 Z783 15),(R u37 Z1885 37),Z3328,(R u15 Z783 15)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u100 Z2258 100),Z3895⟩,⟨(R Z405 u104 104),(R Z1337 u92 92),Z2594,Z4024⟩,⟨Z565,(R u37 (R u1 Z1666 1) 37),(R u121 Z2930 121),Z4142⟩,⟨Z894,(R u37 Z1912 37),Z3493,Z894⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),Z2336,Z3920⟩,⟨Z463,(R u21 Z1458 21),Z2656,Z4045⟩,⟨(R Z616 u92 92),(R u100 Z1753 100),(R u121 Z3039 121),(R (R Z4167 u126 126) u127 127)⟩,⟨(R Z930 u81 81),(R u101 Z1996 101),Z3559,(R Z930 u81 81)⟩⟩,⟨⟨(R Z163 u36 36),Z1190,Z2394,Z3943⟩,⟨Z489,Z1513,(R u37 (R u21 Z2720 21) 37),Z4082⟩,⟨Z718,Z1808,(R (R (R Z3180 u58 58) u64 64) u190 190),Z718⟩,⟨(R Z985 u81 81),(R u121 Z2109 121),Z3649,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1046 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3816⟩,⟨Z291,(R u121 Z1280 121),Z2553,Z4001⟩,⟨(R u15 Z517 15),(R u15 Z1569 15),(R u128 (R u120 Z2894 120) 128),Z4119⟩,⟨Z794,(R u101 Z1891 101),Z3359,Z794⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1081 21),(R u112 (R u100 Z2267 100) 112),Z3901⟩,⟨(R u1 Z420 1),(R u91 Z1384 91),Z2613,Z4029⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R u121 Z2934 121),Z4148⟩,⟨Z899,(R u101 Z1941 101),Z3501,Z899⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1142 21),Z2348,Z3926⟩,⟨Z471,(R u85 Z1481 85),(R u100 Z2676 100),(R Z4065 u96 96)⟩,⟨Z650,Z1758,(R u57 Z3111 57),Z650⟩,⟨Z936,(R (R (R Z2032 u36 36) u48 48) u56 56),Z3599,Z936⟩⟩,⟨⟨Z175,Z1199,(R u15 Z2400 15),Z3948⟩,⟨Z496,Z1518,(R u101 (R u85 Z2746 85) 101),Z4088⟩,⟨(R u15 Z728 15),(R u100 Z1848 100),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u15 Z728 15)⟩,⟨Z1001,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3665,Z1001⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1057 21),Z2220,Z3823⟩,⟨(R u15 Z317 15),Z1296,(R (R Z2563 u58 58) u178 178),(R Z4011 u124 124)⟩,⟨(R u15 Z530 15),Z1620,(R u120 (R Z2908 u104 104) 120),Z4125⟩,⟨(R u112 Z818 112),(R u101 Z1896 101),Z3412,(R u112 Z818 112)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R u37 Z2285 37),Z3908⟩,⟨(R u65 Z440 65),(R (R u91 Z1391 91) u92 92),(R (R Z2619 u59 59) u179 179),(R Z4035 u96 96)⟩,⟨Z596,Z1712,(R u121 Z2942 121),(R Z4153 u127 127)⟩,⟨Z908,(R u37 Z1960 37),Z3519,Z908⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1157 85),(R u112 Z2356 112),Z3932⟩,⟨Z475,Z1500,(R u100 Z2683 100),(R Z4071 u96 96)⟩,⟨Z671,Z1785,Z3129,Z671⟩,⟨(R Z957 u27 27),(R u57 Z2074 57),Z3632,(R Z957 u27 27)⟩⟩,⟨⟨(R u100 Z180 100),(R u120 Z1221 120),(R u112 Z2413 112),Z3955⟩,⟨Z500,Z1524,(R Z2776 u56 56),Z4092⟩,⟨(R u15 Z736 15),(R (R u100 Z1867 100) u104 104),Z3317,(R u15 Z736 15)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2147,Z3689,(R (R Z1015 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1027,Z2167,Z3756⟩,⟨(R u100 Z185 100),(R u57 Z1245 57),Z2511,Z3981⟩,⟨Z505,(R (R Z1550 u96 96) u126 126),Z2823,(R Z4099 u126 126)⟩,⟨(R u15 Z778 15),(R u37 Z1875 37),Z3323,(R u15 Z778 15)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1066 85),Z2253,Z3868⟩,⟨(R Z402 u104 104),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2590,Z4020⟩,⟨(R u91 Z548 91),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2927 57),(R Z4131 u126 126)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),Z3475,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1111 85),Z2325,(R Z3916 u126 126)⟩,⟨Z459,(R u21 Z1452 21),Z2646,Z4042⟩,⟨Z613,(R u100 Z1749 100),(R u121 Z2981 121),(R Z4161 u127 127)⟩,⟨Z925,(R u37 Z1972 37),Z3546,Z925⟩⟩,⟨⟨Z152,Z1182,(R u112 Z2370 112),(R Z3938 u126 126)⟩,⟨Z484,Z1510,(R u37 (R u21 Z2710 21) 37),(R (R Z4077 u96 96) u126 126)⟩,⟨Z687,(R u100 Z1799 100),Z3168,Z687⟩,⟨(R u91 Z971 91),(R u121 Z2100 121),Z3642,(R u91 Z971 91)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1040 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3794⟩,⟨(R Z272 u5 5),(R u121 Z1271 121),Z2547,Z3990⟩,⟨Z512,(R u15 Z1561 15),(R u120 Z2838 120),Z4114⟩,⟨(R u15 Z785 15),(R u37 (R Z1888 u5 5) 37),Z3351,(R u15 Z785 15)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1077 21),(R u112 (R u100 Z2260 100) 112),Z3896⟩,⟨Z406,(R Z1338 u92 92),Z2600,Z4026⟩,⟨Z566,(R u37 (R u1 Z1672 1) 37),(R u121 Z2931 121),Z4143⟩,⟨Z896,(R u37 Z1913 37),Z3495,Z896⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1133 21),Z2339,Z3922⟩,⟨Z466,(R u21 Z1462 21),Z2662,(R Z4047 u124 124)⟩,⟨(R Z617 u92 92),(R u100 Z1754 100),(R u121 (R u91 Z3040 91) 121),(R Z617 u92 92)⟩,⟨(R Z932 u81 81),(R u101 Z1997 101),Z3560,(R Z932 u81 81)⟩⟩,⟨⟨(R Z164 u36 36),Z1193,(R u15 Z2395 15),Z3944⟩,⟨Z491,Z1514,(R u101 (R u85 Z2736 85) 101),Z4083⟩,⟨Z719,Z1809,(R (R (R Z3181 u58 58) u64 64) u190 190),Z719⟩,⟨Z989,Z2112,Z3651,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1048 21),Z2217,Z3817⟩,⟨(R Z296 u69 69),Z1288,Z2557,Z4003⟩,⟨(R u15 Z519 15),(R u15 Z1573 15),(R u128 (R u120 Z2896 120) 128),(R Z4121 u124 124)⟩,⟨(R Z803 u48 48),(R u101 Z1892 101),Z3380,(R Z803 u48 48)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1083 21),Z2276,(R Z3903 u96 96)⟩,⟨(R u1 Z421 1),(R (R u91 Z1388 91) u92 92),(R (R Z2615 u59 59) u179 179),(R Z4031 u124 124)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R u121 Z2936 121),Z4149⟩,⟨Z901,(R Z1957 u104 104),Z3505,Z901⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1144 21),Z2349,Z3927⟩,⟨Z472,(R u85 Z1482 85),Z2677,(R Z4066 u96 96)⟩,⟨Z651,Z1763,(R u57 Z3112 57),Z651⟩,⟨Z942,Z2064,Z3602,Z942⟩⟩,⟨⟨(R u100 Z176 100),(R Z1205 u56 56),(R u15 Z2401 15),Z3950⟩,⟨Z497,Z1519,Z2753,Z4089⟩,⟨(R u15 Z730 15),(R u100 Z1864 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u15 Z730 15)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3666,(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u21 (R Z1059 u5 5) 21),Z2221,Z3824⟩,⟨(R Z323 u5 5),Z1305,(R (R Z2565 u58 58) u178 178),(R Z4013 u126 126)⟩,⟨(R u91 Z541 91),(R (R Z1627 u28 28) u160 160),(R u57 Z2923 57),Z4126⟩,⟨(R u112 Z821 112),(R u101 Z1898 101),Z3415,(R u112 Z821 112)⟩⟩,⟨⟨Z87,(R u85 Z1104 85),(R u37 Z2287 37),Z3910⟩,⟨(R u65 Z441 65),(R (R u91 Z1392 91) u92 92),Z2641,Z4036⟩,⟨Z600,Z1729,(R u121 Z2943 121),(R Z4157 u124 124)⟩,⟨Z920,(R u37 Z1961 37),Z3521,Z920⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1166 85),(R u112 Z2359 112),Z3933⟩,⟨Z477,Z1501,(R u120 (R u100 Z2685 100) 120),(R Z4072 u96 96)⟩,⟨Z677,(R Z1787 u36 36),(R u121 Z3150 121),Z677⟩,⟨(R Z962 u27 27),(R u57 Z2076 57),Z3635,(R Z962 u27 27)⟩⟩,⟨⟨Z181,(R u120 Z1227 120),(R u128 (R u112 Z2471 112) 128),Z3956⟩,⟨Z501,Z1525,(R Z2777 u56 56),Z4093⟩,⟨(R u15 Z743 15),(R u100 Z1868 100),Z3318,(R u15 Z743 15)⟩,⟨Z1016,Z2152,Z3742,Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1036 u92 92),Z2169,Z3765⟩,⟨(R u100 Z186 100),(R u57 Z1254 57),(R u121 Z2516 121),Z3983⟩,⟨Z506,Z1553,Z2824,(R Z4100 u126 126)⟩,⟨(R u15 Z780 15),(R u37 Z1876 37),Z3325,(R u15 Z780 15)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1068 85),(R u112 (R u100 Z2254 100) 112),Z3871⟩,⟨(R Z403 u104 104),(R Z1335 u92 92),Z2591,Z4021⟩,⟨(R u91 Z554 91),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2928 57),(R Z4132 u127 127)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),Z3488,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1112 85),Z2329,(R Z3917 u127 127)⟩,⟨Z460,(R u21 Z1455 21),Z2647,Z4043⟩,⟨(R Z614 u92 92),(R u100 Z1750 100),(R u121 Z2982 121),(R (R Z4165 u124 124) u126 126)⟩,⟨Z927,(R u37 Z1974 37),Z3553,Z927⟩⟩,⟨⟨Z155,Z1187,Z2373,(R Z3939 u127 127)⟩,⟨Z486,Z1511,(R u37 (R u21 Z2716 21) 37),(R (R Z4078 u96 96) u127 127)⟩,⟨Z689,(R u100 Z1800 100),Z3178,Z689⟩,⟨(R u91 Z980 91),(R u121 Z2102 121),Z3644,(R u91 Z980 91)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1041 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3810⟩,⟨Z284,(R u121 (R u91 Z1274 91) 121),Z2548,Z3995⟩,⟨(R u15 Z513 15),Z1562,(R u120 Z2839 120),Z4116⟩,⟨Z789,(R u101 Z1889 101),Z3352,Z789⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1078 21),(R u112 Z2262 112),Z3898⟩,⟨(R u1 Z408 1),Z1339,Z2606,Z4027⟩,⟨Z567,(R u37 (R u1 Z1677 1) 37),(R u121 Z2932 121),(R Z4146 u126 126)⟩,⟨Z897,(R u37 Z1914 37),Z3496,Z897⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1140 21),Z2346,Z3923⟩,⟨Z469,(R Z1470 u157 157),(R (R Z2670 u36 36) u56 56),(R Z4048 u126 126)⟩,⟨(R u15 Z622 15),Z1755,(R u121 (R u91 Z3041 91) 121),(R u15 Z622 15)⟩,⟨(R Z933 u81 81),(R u101 Z1999 101),Z3561,(R Z933 u81 81)⟩⟩,⟨⟨Z172,Z1194,(R u15 Z2398 15),(R Z3946 u96 96)⟩,⟨Z492,Z1515,(R u101 (R u85 Z2742 85) 101),Z4084⟩,⟨Z723,Z1811,(R (R Z3183 u58 58) u190 190),Z723⟩,⟨Z990,Z2117,Z3661,Z990⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1050 21),Z2218,Z3820⟩,⟨(R Z298 u69 69),Z1293,Z2560,Z4005⟩,⟨Z521,(R (R (R Z1603 u79 79) u96 96) u127 127),(R u128 (R u120 Z2900 120) 128),(R Z4122 u126 126)⟩,⟨Z814,(R u101 Z1894 101),Z3385,Z814⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1085 21),(R u37 Z2278 37),Z3904⟩,⟨(R Z429 u137 137),(R (R u91 Z1389 91) u92 92),(R (R Z2616 u59 59) u179 179),(R Z4032 u126 126)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),(R Z4151 u124 124)⟩,⟨Z904,Z1958,Z3506,Z904⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1145 21),(R Z2351 u48 48),Z3929⟩,⟨Z473,(R u85 Z1487 85),(R u120 (R u100 Z2679 100) 120),(R Z4068 u96 96)⟩,⟨(R (R Z665 u69 69) u79 79),Z1765,(R u57 Z3117 57),(R (R Z665 u69 69) u79 79)⟩,⟨Z943,(R u57 Z2067 57),Z3604,Z943⟩⟩,⟨⟨(R u100 Z177 100),(R u120 Z1215 120),(R u15 Z2402 15),Z3951⟩,⟨Z498,Z1520,Z2770,Z4090⟩,⟨(R u15 Z731 15),(R (R u100 Z1865 100) u104 104),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u15 Z731 15)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3668,(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1060 85),Z2222,Z3825⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),(R Z4015 u127 127)⟩,⟨Z542,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2924 57),Z4127⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1901 101),Z3417,(R (R Z824 u79 79) u96 96)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1107 85),(R u37 Z2290 37),Z3911⟩,⟨(R u65 Z443 65),(R u91 Z1393 91),Z2642,Z4037⟩,⟨Z602,Z1732,(R u121 Z2944 121),(R Z4158 u126 126)⟩,⟨Z921,(R u37 Z1969 37),Z3522,Z921⟩⟩,⟨⟨Z141,(R u85 Z1167 85),Z2362,Z3934⟩,⟨Z478,Z1503,(R u120 Z2686 120),(R Z4073 u96 96)⟩,⟨Z678,(R Z1788 u36 36),(R (R Z3155 u126 126) u127 127),Z678⟩,⟨(R u91 Z967 91),(R u57 Z2080 57),Z3637,(R u91 Z967 91)⟩⟩,⟨⟨(R u100 Z182 100),(R Z1229 u96 96),(R u128 (R u112 Z2477 112) 128),(R Z3958 u124 124)⟩,⟨Z502,Z1532,(R u120 Z2791 120),Z4094⟩,⟨(R (R u15 Z745 15) u143 143),(R (R u100 Z1869 100) u104 104),Z3319,(R (R u15 Z745 15) u143 143)⟩,⟨Z1018,Z2164,Z3746,Z1018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
