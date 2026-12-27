import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424627) (lf 57349) (lf 57349)) (lf 7449468967) (lf 1531274456545771540) (lf 1859795)) (node (node (lf 11745239183) (lf 138550545711156) (lf 11745239183) (lf 11745239183)) (lf 1396149973036711958) (lf 53332555767837) (lf 140203773386943)) (node (lf 102814874558611) (lf 140200551866551) (lf 12986944728738600452128) (lf 3309863)) (node (lf 25841275035655) (lf 7315529805) (lf 136904835916005) (lf 3211601))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 26941189333009) (lf 1540282755446358086) (lf 25233924200)) (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (lf 9076626847213796245654) (lf 123709890928845) (lf 3187075)) (node (lf 990878240020267148) (lf 1459221259950268420) (lf 59930162520133) (lf 3522863)) (node (lf 100617059360903) (lf 1695823) (lf 68726792429645) (lf 3277149))) (node (node (node (lf 4765048839) (lf 1277980) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 15101272279) (lf 8523833403)) (node (node (lf 46731190509573) (lf 139654889193596) (lf 46731190509573) (lf 46731190509573)) (lf 12819325107) (lf 69825498701915) (lf 3211529)) (node (lf 6509830173) (lf 13893165191) (lf 1892455) (lf 3277117)) (node (lf 8560118009301034123428) (lf 16040714383) (lf 13503584176538181550126) (lf 3228003))) (node (node (node (lf 92918464454789) (lf 117658213859356) (lf 92918464454789) (lf 92918464454789)) (lf 3557187605) (lf 16846135515) (lf 1153060609606910172)) (node (lf 47832446984211) (lf 1024045) (lf 17114603743) (lf 3277079)) (node (lf 10773348923201055662084) (lf 1044953874766020804) (lf 8781695141208057757862) (lf 3260741)) (node (lf 368677) (lf 1728595) (lf 1657385142991847472) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 121510599237843) (lf 17114800375)) (node (node (lf 927837190414786694) (lf 123157516910646) (lf 927837190414786694) (lf 927837190414786694)) (lf 105015777091763) (lf 68725718556749) (lf 9445881521099197104318)) (node (lf 2214830101) (lf 17114325175) (lf 9445746397716005191888) (lf 3424553)) (node (lf 56627600613383) (lf 7315628109) (lf 136904835915945) (lf 3424597))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (lf 3288703017) (lf 119311441748119) (lf 141303956185305)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 136901614297269) (lf 123709890863261) (lf 3252619)) (node (lf 10403111055) (lf 15369674949) (lf 59930162274341) (lf 3375413)) (node (lf 819750800968704134) (lf 6375989319) (lf 139104127590573) (lf 3244383))) (node (node (node (lf 10134610055) (lf 1736788) (lf 10134610055) (lf 10134610055)) (lf 3691405331) (lf 136904298930389) (lf 16980599003)) (node (lf 10182981046450943836164) (lf 16845856923) (lf 69825364451415) (lf 3244303)) (node (lf 15100813469) (lf 127008023109831) (lf 56631493189671) (lf 3277119)) (node (lf 8560118009301034107016) (lf 53331750412305) (lf 140203773255855) (lf 3391845))) (node (node (node (lf 756683911430455428) (lf 136349911810076) (lf 756683911430455428) (lf 756683911430455428)) (lf 99517816152213) (lf 14967070875) (lf 140754468831452)) (node (lf 12282159251) (lf 8388976669) (lf 140202699579599) (lf 3277083)) (node (lf 125905692598437) (lf 1044953874766020744) (lf 1908841) (lf 3211591)) (node (lf 11879686285) (lf 6107619411) (lf 1007667) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 990910679573217428) (lf 17114783975)) (node (node (lf 97316511015049) (lf 138550679928886) (lf 97316511015049) (lf 97316511015049)) (lf 101717107859607) (lf 105181121531399715726917660) (lf 141304359002337)) (node (lf 86322065875085) (lf 516129) (lf 9445746397715736690848) (lf 3162411)) (node (lf 10847144907794660253702) (lf 15906513101) (lf 15638241449) (lf 3359063))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (lf 3288670225) (lf 8191327264458147414166) (lf 1153058410315055288)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 136351858475188) (lf 139103053717661) (lf 3326211)) (node (lf 855771900466610318) (lf 1026937276964839556) (lf 13134568226422339960868) (lf 3522869)) (node (lf 10920688686960707141640) (lf 14027448519) (lf 1957999) (lf 3342687))) (node (node (node (lf 13356032135) (lf 1884262) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 1794139) (lf 16846119099)) (node (lf 99516339626117) (lf 1024059) (lf 123710025195735) (lf 3490067)) (node (lf 29140078370853) (lf 14027382981) (lf 13208337187768711561254) (lf 3408193)) (node (lf 1433773) (lf 12396644407632502292496) (lf 7449976913) (lf 3539301))) (node (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (lf 828761849185206420) (lf 53332555817045) (lf 69826438225983)) (node (lf 14429642887) (lf 8523341883) (lf 9371954918371161194702) (lf 3195173)) (node (lf 99517413499013) (lf 745551) (lf 8121032807) (lf 3342663)) (node (lf 15906218125) (lf 14295916691) (lf 1666398938913718322) (lf 3408241)))) (node (node (node (node (lf 4630618117) (lf 3309947) (lf 4630618117) (lf 4630618117)) (lf 16040452239) (lf 1761367) (lf 16577781943)) (node (node (lf 7674638256168252850316) (lf 136353669906516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 135802505322663) (lf 123709890977949) (lf 141304291885280)) (node (lf 720662262378037388) (lf 1613893) (lf 194620404039779) (lf 3309867)) (node (lf 127005338443943) (lf 15906611405) (lf 7315693645) (lf 3490135))) (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (lf 97318457409704) (lf 9076798001593970114710) (lf 8523849851)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 483379) (lf 9298167940976811278492) (lf 3514795)) (node (lf 999903581619536014) (lf 1468220762757849094) (lf 1062977070778040516) (lf 3473719)) (node (lf 10920940892388331929608) (lf 14966972615) (lf 8523735119) (lf 3490145))) (node (node (node (lf 1188972292462395396) (lf 92369446043676) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 12550824083) (lf 6376087635) (lf 8389615709)) (node (lf 810733704834072708) (lf 434221) (lf 140202833862871) (lf 3277077)) (node (lf 55528088969221) (lf 14564253833) (lf 127008828350631) (lf 3522881)) (node (lf 1417261) (lf 15101206733) (lf 7047094321) (lf 3457383))) (node (node (node (lf 918828892453707908) (lf 139649252048936) (lf 918828892453707908) (lf 918828892453707908)) (lf 34638307680295) (lf 51133398294557) (lf 1720444884026638398)) (node (lf 1270064576834273307) (lf 69823216705591) (lf 53332689952801) (lf 3326245)) (node (lf 1026915284316102788) (lf 14631420108) (lf 7047258153) (lf 3260747)) (node (lf 4228259887) (lf 981902380739747986) (lf 2023603) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 4228243471) (lf 1531270608053633044) (lf 1859763)) (node (node (lf 13892722831) (lf 139650057355316) (lf 13892722831) (lf 13892722831)) (lf 1396146124410372118) (lf 68725987057741) (lf 9445881521099734106334)) (node (lf 120407060603027) (lf 17114325179) (lf 1585320401457250336) (lf 3326247)) (node (lf 56628003282983) (lf 6241755205) (lf 15638257893) (lf 3342673))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 401455) (lf 1540282755446358038) (lf 3080313)) (node (node (lf 3422724115) (lf 139652339056726) (lf 3422724115) (lf 3422724115)) (lf 9076653869361651826838) (lf 139103322218709) (lf 3195139)) (node (lf 990879889489035404) (lf 14295867589) (lf 59930162520101) (lf 3227955)) (node (lf 127005875364007) (lf 5436465223) (lf 68726792429613) (lf 3293533))) (node (node (node (lf 10134560903) (lf 1376296) (lf 10134560903) (lf 10134560903)) (lf 3959857203) (lf 136904298930391) (lf 8255135803)) (node (lf 46732801187861) (lf 12819325083) (lf 53332690001999) (lf 3227913)) (node (lf 6509830161) (lf 15503909063) (lf 57731273252903) (lf 3309885)) (node (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 140203773452495) (lf 3309923))) (node (node (node (lf 9731907717) (lf 123155772080156) (lf 9731907717) (lf 9731907717)) (lf 3557072917) (lf 14832853147) (lf 140754468946156)) (node (lf 47832446984199) (lf 1024029) (lf 140202699612375) (lf 3293463)) (node (lf 10773348927599370608644) (lf 972891882010476680) (lf 9076843046387410583718) (lf 3293509)) (node (lf 7315234853) (lf 5839167571) (lf 1657384043480219696) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 121510599237829) (lf 16712130791)) (node (node (lf 26940249612297) (lf 125356540198966) (lf 26940249612297) (lf 26940249612297)) (lf 101717107957927) (lf 51132995575837) (lf 9445881518900173848766)) (node (lf 6241394717) (lf 17114325167) (lf 8302034753247350751392) (lf 3457321)) (node (lf 56628540203047) (lf 6241755149) (lf 15638257833) (lf 3473749))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (lf 401453) (lf 122610110881991) (lf 141303956054201)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 136901614297257) (lf 139103322218653) (lf 3260675)) (node (lf 12819062935) (lf 14295801989) (lf 13134568226422340206660) (lf 3391797)) (node (lf 1035923583082487942) (lf 7449731143) (lf 139104127393965) (lf 3277151))) (node (node (node (lf 11208351879) (lf 1753174) (lf 11208351879) (lf 11208351879)) (lf 3959840787) (lf 16711885013) (lf 16980598971)) (node (lf 99516339626131) (lf 1126004372998078618) (lf 69825364418639) (lf 3293455)) (node (lf 15100813457) (lf 118211393151111) (lf 61029808136231) (lf 3326271)) (node (lf 385069) (lf 6510223437) (lf 139654017630414) (lf 3424613))) (node (node (node (lf 86321394720901) (lf 138548935098396) (lf 86321394720901) (lf 86321394720901)) (lf 101716973625493) (lf 14698569883) (lf 2089087)) (node (lf 14429642899) (lf 11658900732827557789724) (lf 14967038159) (lf 3326235)) (node (lf 99517145063557) (lf 1044953874766004360) (lf 7047274597) (lf 3227975)) (node (lf 15906250925) (lf 5839151123) (lf 811091) (lf 3309935)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 11745419407) (lf 972894631594852500) (lf 17114783959)) (node (node (lf 6493974569610265067656) (lf 139650191573046) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105015642841255) (lf 105181121517887267174711324) (lf 141304358969569)) (node (lf 121506572230805) (lf 4228259873) (lf 9445746396616225063072) (lf 3195179)) (node (lf 10847144912193109417990) (lf 14832738501) (lf 16712016041) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 401425) (lf 9076798002144061571222) (lf 1121531562716496056)) (node (node (lf 12013723795) (lf 138553766936676) (lf 12013723795) (lf 12013723795)) (lf 136351858475176) (lf 139103053652125) (lf 3350935)) (node (lf 999887088542466190) (lf 1630279) (lf 130307766132933) (lf 3359031)) (node (lf 10920940892388331929636) (lf 14966989007) (lf 8523735143) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 2031736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148170899) (lf 6376104027) (lf 1144052860663316666)) (node (lf 117108525670533) (lf 3959857181) (lf 140202833862875) (lf 3522835)) (node (lf 55528357437477) (lf 14564253893) (lf 13208364209916567142438) (lf 3440961)) (node (lf 1532077) (lf 15101206735) (lf 7449976881) (lf 3359079))) (node (node (node (lf 112710479093893) (lf 125355600674856) (lf 112710479093893) (lf 112710479093893)) (lf 99517749035156) (lf 68725987057755) (lf 1720444884832075870)) (node (lf 14429905047) (lf 4228309039) (lf 1843297) (lf 3227941)) (node (lf 125906229502117) (lf 181425459019852) (lf 7047274537) (lf 3162443)) (node (lf 1062946280693858444) (lf 14698602707) (lf 2056439) (lf 3441009)))) (node (node (node (node (lf 2483200005) (lf 3342715) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715618958) (lf 52232641470535) (lf 16577650871)) (node (node (lf 7674638256168252850312) (lf 138552693194836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7010591510958326464662) (lf 139103053766869) (lf 141304291852512)) (node (lf 8117288054694580748428) (lf 55531042086981) (lf 15504023779) (lf 3326251)) (node (lf 100616656707719) (lf 14832738445) (lf 7315693613) (lf 3539287))) (node (node (node (lf 4764803079) (lf 100065222246416) (lf 4764803079) (lf 4764803079)) (lf 97318457376912) (lf 123709622509781) (lf 8389615707)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 1007675) (lf 9298154428528259072156) (lf 3547567)) (node (lf 999903581216882830) (lf 1468229558850871302) (lf 1062977070778040484) (lf 3506487)) (node (lf 10920940892388331913224) (lf 16040714439) (lf 8523735087) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 98966515908636) (lf 92918464454791) (lf 92918464454791)) (lf 837769598330101906) (lf 8255168603) (lf 1711436586065690716)) (node (lf 954848892909928580) (lf 434205) (lf 15101321431) (lf 3293461)) (node (lf 55528894341157) (lf 14564335813) (lf 131407143297191) (lf 3547567)) (node (lf 3288703013) (lf 14027432081) (lf 1657385143260479568) (lf 3506535))) (node (node (node (lf 1216014783430647814) (lf 100067638165556) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 30239992635415) (lf 68725718605853) (lf 14093884496544365527102)) (node (lf 10537361555) (lf 69823216672815) (lf 53332555735073) (lf 3162407)) (node (lf 1026919682631049348) (lf 1679437) (lf 66527500738601) (lf 3293515)) (node (lf 7449485359) (lf 1744981) (lf 2056419) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (lf 7449600047) (lf 12544200348022960848916) (lf 1728691)) (node (node (lf 11745222791) (lf 116560447045686) (lf 11745222791) (lf 11745222791)) (lf 1396149973036613654) (lf 53332555702301) (lf 9445881521099734106302)) (node (lf 1286173) (lf 12819292335) (lf 1585320401323032608) (lf 3375401)) (node (lf 30239321546759) (lf 7315497029) (lf 128108608659625) (lf 3375445))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 3288703017) (lf 1540278906820018198) (lf 25233924200)) (node (node (lf 3422740499) (lf 125359358771296) (lf 3422740499) (lf 3422740499)) (lf 9076653868811560468630) (lf 123709890928797) (lf 3219847)) (node (lf 12819112087) (lf 15369609413) (lf 55531981545509) (lf 3277107)) (node (lf 127005338427527) (lf 6376005711) (lf 13429788191944442740780) (lf 3342685))) (node (node (node (lf 11208302727) (lf 1474612) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 16711885015) (lf 13946306041455445753914)) (node (lf 46732801122309) (lf 16845889723) (lf 69825498701911) (lf 3293449)) (node (lf 1297089471455658000) (lf 14430036103) (lf 61029808365639) (lf 3326269)) (node (lf 8560118005452542083208) (lf 1712209) (lf 140203773452463) (lf 3342691))) (node (node (node (lf 11342520453) (lf 125354795368476) (lf 11342520453) (lf 11342520453)) (lf 1387137825643986964) (lf 14967070931) (lf 140754468946140)) (node (lf 1252030384766599174) (lf 3557138461) (lf 14967070935) (lf 3326231)) (node (lf 99517413531813) (lf 1044949476048404616) (lf 9076870068535266164902) (lf 3342661)) (node (lf 892973) (lf 6107603027) (lf 1007715) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 11879702671) (lf 121510330671253) (lf 16712130775)) (node (node (lf 82208726765350394861289480) (lf 126456051843126) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 105015777091751) (lf 68725718556701) (lf 9408965512754617893054)) (node (lf 1946329101) (lf 1144019321196298414) (lf 9445746397716005191840) (lf 3506473)) (node (lf 56628540137479) (lf 14027432133) (lf 16712016101) (lf 3490133))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (lf 3288670225) (lf 119311441649815) (lf 1153058410315186392)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (lf 136901614280873) (lf 139103053717709) (lf 3293443)) (node (lf 14966546583) (lf 15369543813) (lf 13134568226422340206628) (lf 3473717)) (node (lf 1384489) (lf 7449862223) (lf 130307430383788) (lf 3293535))) (node (node (node (lf 11208417415) (lf 1835104) (lf 11208417415) (lf 11208417415)) (lf 11289668611578937106450) (lf 16711950553) (lf 17114816731)) (node (lf 117108525670547) (lf 483381) (lf 12913288357932669026382) (lf 3522833)) (node (lf 123705863938193) (lf 127008023044231) (lf 13208364209916567371846) (lf 3350935)) (node (lf 483375) (lf 53331750395921) (lf 131407076245678) (lf 3457381))) (node (node (node (lf 95118293082253) (lf 139648446742556) (lf 95118293082253) (lf 95118293082253)) (lf 101167217918116) (lf 9224371956933029675162) (lf 69827243663455)) (node (lf 118209782145171) (lf 1564735) (lf 17114587351) (lf 3244321)) (node (lf 125906229469349) (lf 647245) (lf 66527500755045) (lf 3260743)) (node (lf 11611185293) (lf 14430150867) (lf 811059) (lf 3342703)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 990909030104334484) (lf 17114783927)) (node (node (lf 7674566190327676371080) (lf 125358553464916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 100617327796375) (lf 123709890978005) (lf 141304224751841)) (node (lf 121506572230797) (lf 401441) (lf 1859683) (lf 3244331)) (node (lf 100617059377319) (lf 15906480325) (lf 1941613) (lf 3424599))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 97318524493969) (lf 9076770979996205891734) (lf 1153058409375531192)) (node (node (lf 12013756563) (lf 139653278580836) (lf 12013756563) (lf 12013756563)) (lf 136351858458792) (lf 9298167940976811344076) (lf 3416479)) (node (lf 999903581619568790) (lf 56630687948871) (lf 130307766132901) (lf 3408183)) (node (lf 89464347790445215167578120) (lf 16040730831) (lf 7449927759) (lf 3408225))) (node (node (node (lf 1122313) (lf 2064508) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 6241869907) (lf 2072701)) (node (lf 117110136348821) (lf 8389091381) (lf 15101321435) (lf 3178773)) (node (lf 29139809902597) (lf 13356277897) (lf 13208364209366475784230) (lf 3473729)) (node (lf 1532079) (lf 14027448465) (lf 7449747505) (lf 3408231))) (node (node (node (lf 112711552966797) (lf 126455112319016) (lf 112711552966797) (lf 112711552966797)) (lf 101167217803412) (lf 53332555816989) (lf 1720444884832075838)) (node (lf 118209782145159) (lf 8523341879) (lf 53332690051153) (lf 3260709)) (node (lf 125906229436549) (lf 1695949) (lf 66527500754985) (lf 3195211)) (node (lf 1433647) (lf 14430134419) (lf 2023651) (lf 3457393)))) (node (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 47834326425623) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653869361651925158) (lf 121510733455517) (lf 141304157634784)) (node (lf 990879889489084564) (lf 55531042021381) (lf 15436906723) (lf 3408175)) (node (lf 127005875314855) (lf 15906480269) (lf 8389501005) (lf 3178845))) (node (node (node (lf 2617434119) (lf 116557896908816) (lf 2617434119) (lf 2617434119)) (lf 97318323159184) (lf 14564384981) (lf 8389615675)) (node (node (lf 46731190509587) (lf 138555109113976) (lf 46731190509587) (lf 46731190509587)) (lf 4228341787) (lf 1826911) (lf 3383707)) (node (lf 1318945) (lf 14430101703) (lf 1044961022799544484) (lf 3522871)) (node (lf 101716168335525) (lf 13893165199) (lf 69826438291535) (lf 3539297))) (node (node (node (lf 9731907719) (lf 100066027552796) (lf 9731907719) (lf 9731907719)) (lf 1482805) (lf 14967087323) (lf 141304224768237)) (node (lf 954862087049461892) (lf 1024053) (lf 140202833862863) (lf 3326229)) (node (lf 55528894275589) (lf 14564237449) (lf 9076870068535266394310) (lf 3178821)) (node (lf 401453) (lf 123709085556881) (lf 1657385143260479536) (lf 3539303))) (node (node (node (lf 9731956871) (lf 123157382692916) (lf 9731956871) (lf 9731956871)) (lf 34638307581975) (lf 53332555767885) (lf 141304358887615)) (node (lf 12550643867) (lf 11732696719070832541742) (lf 1585320401457348688) (lf 3211559)) (node (lf 1368103) (lf 5436448837) (lf 8121032745) (lf 3342667)) (node (lf 4228243495) (lf 51132995510293) (lf 2056403) (lf 3359091))))) (node (node (node (node (node (lf 141838207991812) (lf 3408249) (lf 141838207991812) (lf 141838207991812)) (lf 91277957943850287122137102) (lf 1531274456545656852) (lf 1126035161941164210)) (node (node (lf 13892706439) (lf 117659958689846) (lf 13892706439) (lf 13892706439)) (lf 11437260579116744491030) (lf 68725987057693) (lf 9445881521099733975230)) (node (lf 6241361947) (lf 140200551833775) (lf 141302345490641) (lf 3408169)) (node (lf 56628540153895) (lf 5167947789) (lf 16712016103) (lf 3391829))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 26941055115281) (lf 1540282755446259734) (lf 25233924200)) (node (node (lf 82814444134824463330082835) (lf 126458870415456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101717107974313) (lf 139103322218701) (lf 3227907)) (node (lf 14966595735) (lf 13758931077) (lf 57731139018789) (lf 3309875)) (node (lf 127005875298439) (lf 7449747535) (lf 139104127590605) (lf 3211615))) (node (node (node (lf 13355786375) (lf 1490998) (lf 13355786375) (lf 13355786375)) (lf 3959873587) (lf 15101272277) (lf 17114833147)) (node (lf 10182836931262867980292) (lf 12550824091) (lf 69825498701903) (lf 3326217)) (node (lf 10805813393) (lf 15503777927) (lf 61029808365607) (lf 3211583)) (node (lf 8560118009301034123400) (lf 6510223439) (lf 131407143362735) (lf 3375461))) (node (node (node (lf 11342585993) (lf 126454307012636) (lf 11342585993) (lf 11342585993)) (lf 101716973740197) (lf 16846151899) (lf 139105000063196)) (node (lf 1252047976952643590) (lf 8389042221) (lf 17114587355) (lf 3162395)) (node (lf 95119098552453) (lf 1044953874094915720) (lf 9076870067985174806694) (lf 3162439)) (node (lf 11879686309) (lf 5704933395) (lf 1007699) (lf 3342701)))) (node (node (node (node (lf 9798992004) (lf 3506553) (lf 9798992004) (lf 9798992004)) (lf 16040468655) (lf 990910679573217476) (lf 16712130743)) (node (node (lf 82209907429028706310520840) (lf 136351656640566) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 105015777091735) (lf 68725718491165) (lf 141304359002361)) (node (lf 6241361941) (lf 516145) (lf 9445746397716005126304) (lf 3522857)) (node (lf 10846928735012546469894) (lf 14832771277) (lf 136904835899561) (lf 3539285))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (lf 401449) (lf 9076798002144061571270) (lf 1153058410315186360)) (node (node (lf 14161191059) (lf 126459138850916) (lf 14161191059) (lf 14161191059)) (lf 101717040857256) (lf 121510330736797) (lf 3318163)) (node (lf 12819062927) (lf 125908377182341) (lf 13134550210374361710628) (lf 3506485)) (node (lf 26940786663461) (lf 6375989263) (lf 138554371571884) (lf 3318163))) (node (node (node (lf 13355901063) (lf 1867876) (lf 13355901063) (lf 13355901063)) (lf 12282405043) (lf 1117015867454570708) (lf 17114816699)) (node (lf 117110136283283) (lf 483357) (lf 12913288357382577635406) (lf 3391763)) (node (lf 1351717) (lf 1035945575865442438) (lf 13208364209916567371814) (lf 3375425)) (node (lf 163831125229612) (lf 6510223377) (lf 139654017433774) (lf 3506533))) (node (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (lf 101167217918100) (lf 1810525) (lf 69827243532351)) (node (lf 12282159239) (lf 4228341815) (lf 17114587343) (lf 3178789)) (node (lf 125905424130181) (lf 745549) (lf 57731273498665) (lf 3293511)) (node (lf 15906218149) (lf 14698586323) (lf 679987) (lf 3375473)))) (node (node (node (node (lf 4630585349) (lf 3277179) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 990910679573102740) (lf 16577781975)) (node (node (lf 7674638247921714299016) (lf 126458065109076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105015642742935) (lf 139103322218715) (lf 141304291885304)) (node (lf 121506840682645) (lf 175926021586976) (lf 6913040483) (lf 3260715)) (node (lf 96218610196615) (lf 13758931085) (lf 8389501029) (lf 3473751))) (node (node (node (lf 1543577607) (lf 1179664) (lf 1543577607) (lf 1543577607)) (lf 97318390276241) (lf 9076798002144061472918) (lf 2056315)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 516155) (lf 8265136760400524181660) (lf 3449251)) (node (lf 999903581619568782) (lf 56630687883271) (lf 130307497435301) (lf 3424567)) (node (lf 10920940888539839889416) (lf 14027448463) (lf 7449927727) (lf 3473761))) (node (node (node (lf 1188959098322862084) (lf 2080894) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12282388627) (lf 8255152219) (lf 68727732019293)) (node (lf 117110136283269) (lf 8389091357) (lf 123710025162959) (lf 3227925)) (node (lf 55528894308389) (lf 15638143175) (lf 128108608413863) (lf 3506497)) (node (lf 12483674284) (lf 123709085573265) (lf 7315529777) (lf 3424615))) (node (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (lf 1499191) (lf 68725718605909) (lf 1720444884831944766)) (node (lf 963870385950048390) (lf 8523341871) (lf 53332690051105) (lf 3309861)) (node (lf 810742502202318980) (lf 1794255) (lf 8121032805) (lf 3244363)) (node (lf 3288719399) (lf 14698569875) (lf 2023635) (lf 3482023)))) (node (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (lf 3288719401) (lf 52232641372183) (lf 25233924200)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 9076653869361651925142) (lf 139103053766813) (lf 3162371)) (node (lf 990879889489084556) (lf 1459212463857246212) (lf 1876069) (lf 3457327)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 8389500973) (lf 3244381))) (node (node (node (lf 4764917767) (lf 138548129792016) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 136903762043093) (lf 8523833435)) (node (node (lf 46732801122323) (lf 139654620758136) (lf 46732801122323) (lf 46732801122323)) (lf 8254906427) (lf 53332690034775) (lf 3178761)) (node (lf 2214830097) (lf 15503843527) (lf 1062977070777794724) (lf 3195197)) (node (lf 128105521160359) (lf 16040845519) (lf 69826438291503) (lf 3162467))) (node (node (node (lf 11342520455) (lf 116558702215196) (lf 11342520455) (lf 11342520455)) (lf 3557187621) (lf 14832853203) (lf 141304224653533)) (node (lf 1237015) (lf 368669) (lf 15101321423) (lf 3211543)) (node (lf 10773132750418941878276) (lf 14564335753) (lf 9076870068535266394278) (lf 3227973)) (node (lf 7315267629) (lf 15101206673) (lf 1657385143260282928) (lf 3342697))) (node (node (node (lf 113809185431687) (lf 136351522422836) (lf 113809185431687) (lf 113809185431687)) (lf 1396149973036711974) (lf 68725987057749) (lf 140204578824383)) (node (lf 14698127515) (lf 12819325111) (lf 1585320401457348640) (lf 3227943)) (node (lf 30239724216359) (lf 6241787981) (lf 13282196222757368004648) (lf 3178833)) (node (lf 3154436111) (lf 1531274456545771588) (lf 2056371) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230e19a84c30841 0x231607080e3000d 0xa6e14d85f90545 0xa8e068817104e9) (w 0x9d2463c24f053d 0x19da464c0d102d6 0xf8c21148cb8c72 0x196c2f383fe919b)) (q (w 0x23462f38676919f 0x1f22469c58b06c9 0x235e3f888d59042 0x236630984e9085d) (w 0x1cca46dc82b0f21 0x208440f48dd9056 0xbec0bf827e91bf 0x1bbc38a8161039e))) (q (q (w 0x1a7c35386a10d52 0x11741bc48e1800e 0xe6e08c811d0736 0x238e2fc86030abd) (w 0x1a0a472c5b30ce9 0xa02473c5f70bfa 0x20bc39d86770bd2 0x1e543cc86b70d72)) (q (w 0x23ae2f7842291d3 0xbc476c0cd001d 0x1042477c40f0822 0x90414048f18bfa) (w 0x23d6323866091e7 0x20a247bc3e30801 0x32c08c48f99056 0x17dc21b48fb81f6)))) (q (q (q (w 0x135c19e84318862 0x23fe195841291fb 0x1a3c47a490181ae 0x240e28b854c91eb) (w 0x2416429844b1091 0x214c483c44d1099 0x20a441588049213 0x18d2486c6231217)) (q (w 0x20ac3c2490f8b26 0x20543ba49118f22 0x245632386649227 0x20a448bc82b0f65) (w 0x17c248dc5031233 0x24523fec6bd0ffa 0x1a3c316491d8d22 0x22a43058587123f))) (q (q (w 0x22a645388ad1156 0x14a455c5710bc1 0x1fdc3cb4921868a 0xc2414d49238fb2) (w 0x1854184829e924b 0x24a64108786924f 0x1634429492b8f6a 0x1644427492d909e)) (q (w 0x24c64938856925f 0x1084499c9170f21 0x24de1a18562926b 0x1d5c49cc7bb0f71) (w 0x211a49dc5030eaf 0xd0c21a49319262 0x24fe4058788927b 0x19ca4a0c4db0865))))) (q (q (q (q (w 0xc8c20749438bce 0x251e3238662928b 0x10da4a4c24f124d 0x10de30984ed068a) (w 0x19da4a5c3450861 0xab4487494d85ea 0x2546415874e929f 0x1d3a4a9c6df01c9)) (q (w 0x5940eb495591ba 0x25662fc826e92af 0x7fe10181ff04fd 0x9fa4adc323082d) (w 0x904132495d8e66 0x25862ca866692bf 0x19cc17e496388de 0x1fba4b2c5e90486))) (q (q (w 0x25a63e989679056 0x25ae2c9860f0c65 0x1fc2357c6af0dc5 0x1ae440746e39042) (w 0x140a3dcc7b90c46 0x1ebc3bd496d8f66 0x25be0e783730e32 0x18c24b8c19b0541)) (q (w 0x94c13749738c1e 0x25de067800e92eb 0x3a4bcc5930c65 0x59413a497b868a) (w 0x25fe176829e92fb 0x1c6e0e786b30e35 0x188c3958821100d 0xfb4208498192be)))) (q (q (q (w 0x261630a829e9307 0x10424c3c8d10841 0x12bc1bc49898962 0xe341b4498b893a) (w 0x1acc372498d86ce 0x263e410872a8dcb 0x1cbe3c687bb0e5d 0x904201899184ca)) (q (w 0x1f343fb878a9327 0x265e2978403132b 0x213a4ccc3450869 0x65414d499b8aee) (w 0xc0618081d6933b 0x20a24cfc597109d 0x268618b895192a2 0xca413986050829))) (q (q (w 0x1eec3c649a382da 0x1824347862e8f1b 0x269e23f8854934b 0x10d24d4c2ad0c5d) (w 0x165433449ab8c0a 0x1d4c4058808935b 0x26c618b8621135f 0x100c4d9c929100d)) (q (w 0x10c24dac3e30c46 0x20ac3e949b789b6 0x26ee31f86769373 0x26f62fb86050541) (w 0xde24dfc23f0541 0x17bc20149c1893e 0x1c6638c81ce9387 0x24724e2c6090c61)))))) (q (q (q (q (q (w 0x259c41449c78946 0x71a4b3c6751053 0x19924e4c58b033e 0x40c23649cb8956) (w 0x26cc30f410387ee 0x1af43e9854c939b 0x27464688422939f 0x9ba4e9c61b0541)) (q (w 0x262c47749d5849e 0x275e405882291df 0x9ca4ecc0d712ed 0x105c1c7836b004a) (w 0xfc41bc800f0646 0x181a4edc60507de 0xde412989dd88c2 0x10441958323001e))) (q (q (w 0x276e4ec89db0826 0x12bc19180d3082d 0xfbc1f88379001e 0x12bc4ad48ef91de) (w 0x2786154884693bf 0xbd413f49e3908a 0x165c29d884e93cb 0xe542d749e78b2a)) (q (w 0xee423484f093d3 0x14f24f5c1390262 0xb6c42249ed8652 0x27bc22589da93df) (w 0xcfc22588ef1082 0x15642ab80510c16 0x276e14582ae91df 0x261a4f7c14f0365)))) (q (q (q (w 0x1adc35c882f0f32 0x131413f87370e76 0x202c3ca498785ea 0x27ce210882f13e3) (w 0x261c2f485ef129a 0x191c3414987898a 0x20bc405873693eb 0x27de40186a68e6f)) (q (w 0x267a4fcc0070e2a 0x7bc2d7499f8a72 0x9924fdc5390a7a 0x1e4439584210bde) (w 0x1c1438386bd0d6a 0x1c22395c1570366 0x27dc3bb47099016 0x6da4fbc373000e))) (q (q (w 0x207432d49fd803e 0x1a944a949ff8d7a 0x1cca352c0070d46 0x200c3bb4917922e) (w 0x2806187827e92a7 0x1082501c24f04e1 0x1af44ae4a05898a 0x3fc24f846c92bb)) (q (w 0x28262d38538940f 0x181a505c5a70a75 0x9fa506c2590c96 0x90413f4a0f8bda) (w 0x270625989c09423 0x3c2d5802f073d 0x3f4055837903ae 0x2704091811f01fe))))) (q (q (q (q (w 0x3c32481029427 0x284c037806b06f2 0x55c29741039382 0x285648c86769427) (w 0x4e409982c30619 0x1ac635986b08587 0x27a2359c2530171 0x14ec0e4853d03d6)) (q (w 0x14aa50bc2ad02da 0x1e1c3e483ff0bd6 0x32c00747c98d6a 0x9bc50dc0d11433) (w 0x21144f18841049e 0x287613b82dd05c6 0x13f250fc2550c0d 0x16544cf4a219272))) (q (q (w 0x288e3dd8798933f 0x9fc2108a258e76 0x17a450e8311108e 0x13fc18c899f0cb6) (w 0x1e143d9881d07fe 0x289e23f83e30666 0x289c35e87910841 0x28a619983e3144f)) (q (w 0xdec18d89fb109d 0x1a9c354877706e6 0x28744238425118a 0xffc2008319003a) (w 0x1af435b87910f12 0x144199881d1046 0x11fc1f185590aae 0x130c477884910aa)))) (q (q (q (w 0x1e261a1884b097e 0x5941518a1904e9 0xc0c0d481d7055a 0x1a3442288410422) (w 0x18dc16e82e3143a 0x99c4ed48c58cb6 0x6f41fb864d0c0e 0xc94319800f06f2)) (q (w 0x267c42783530062 0x1e2446289e70b2e 0x215434c847f1452 0x155c028817d09e6) (w 0x182c2ad833f0ab2 0x23bc42483431096 0x4dc05880f6837b 0x84c10881a313d6))) (q (q (w 0x50441b88410206 0x13fc1e283cf027a 0x131402884f309fa 0x25d2058c84b10ae) (w 0xccc4c341038196 0xbb431b86768f13 0x2a4057829f0c0e 0x2dc08e48c584ae)) (q (w 0xc5c31b813d0c0e 0x3a414f49db8cee 0x95c46289db05da 0x4ec0a38088918b) (w 0x1caa4edc0fb023a 0x14e4395c84f0af2 0x100c30383190cba 0xa344ed80bb015e))))))) (q (q (q (q (q (q (w 0x95c46289e30522 0x1af43c2874f02fa 0x1e5435b882f0f22 0xf8c34788570842) (w 0x1caa462c22f108e 0x2ec017802d0a7a 0x276e0ab81b28e57 0x11ac30349e78af2)) (q (w 0xa432e83790242 0x197629e85390b4e 0x1cac4f3884f065a 0x5f419989e30516) (w 0x9540eb4a19908e 0x14e42d4865d1453 0xccc39589e7109e 0x28ae06889d48cbb))) (q (q (w 0xd4c515865d1089 0x23140078a190c66 0x6740d18843045e 0x12044208789108e) (w 0x1c143d980b108de 0x131421087910d7a 0x5f40de868f10ae 0xcfc2ac855700a2)) (q (w 0x21241a1884b07c6 0x2c6199860b11de 0x20bc27f83111195 0x1e5435e86b70f66) (w 0x11fc1f184210f22 0x19761a1884a837b 0x284235bc6390cb5 0xe6c420479585ea)))) (q (q (q (w 0x13fc05d813d0282 0x1af43c287b30802 0x13c423484210f22 0xee425e84f30d1e) (w 0xd0c42583e30162 0xe6e19988ef1092 0x211c42289e3118d 0xe6c5138854918b)) (q (w 0x15642ab805102fa 0x212c1f180b1097a 0xccc47788490686 0xd641a980328737) (w 0x199c395807103de 0x3c0eb8633045e 0x9541458843118a 0x68c149829504ae))) (q (q (w 0x19244238607033a 0x212c278878908ca 0x215434788570686 0x11bc240847f1082) (w 0x2c425e83b90736 0x5f4279860b0666 0x21242ac855700a2 0x192430340b191de)) (q (w 0x120406184008527 0x11962d581d68737 0x1994324864b06f2 0xaba278c9c10cd2) (w 0x97427881990346 0x18e44cf865a89e3 0xd4c278885508fe 0x182c316862f067e))))) (q (q (q (q (w 0x207405885590aae 0x1af43c2839b1082 0xccc26284210f22 0x13c6477884907c6) (w 0x13c4317898713c5 0x155c0be860b0666 0x13c642b865d0162 0xab432ec2dd1089)) (q (w 0x84414681a90d7b 0x18b4317842b0d16 0x1cae02883e31096 0x155c30586bd0c5d) (w 0x267c4ff46bd8162 0x212c1a984210f22 0x1a1425e842b0c6e 0xccc0d482110d16))) (q (q (w 0xb744f1478980a2 0x156435e878904ee 0x2124278872b08fe 0x18bc316855b11de) (w 0x156605885570c16 0x1e6435c873b1421 0x211235cc2ed0842 0xf8c35c86bd855a)) (q (w 0x84442588470352 0x1a14215828d097a 0x191c316862f0d06 0x10ae028817d0666) (w 0x13c4215855910a9 0x182c47788490162 0x13fa058c55b0aae 0x165c445442b926a)))) (q (q (q (w 0x15661f1842089e3 0x18b235cc93309fd 0x1b404b472b8896 0x1e2632781d6812f) (w 0x140a462ca250505 0x165c32d48ef879e 0x261e1e28504926b 0x1a49fc93f1045)) (q (w 0x2812353c6a90d4e 0x1aa61f184011222 0x4d24cfc5ef0801 0x13140de49ff81fa) (w 0x286606f8284837b 0xa7a513c3850cb5 0x9b2516c1a31452 0x1aec3874a2f849e))) (q (q (w 0x1cf635d873c8e1f 0x1cc2518c19903ad 0x27e40e746bb8d76 0x27e60b98a2e8e63) (w 0x73a519c2a91405 0x24fc20047158e2a 0x179c32d493f8cb6 0x1e1440e8a358802)) (q (w 0x17a42f7893e946f 0x1dde3bb83728bdf 0x1edc3fac7f70fe9 0x28ee28285e31473) (w 0x11b251ec5ff04e5 0x19342738a3f81fe 0x290e11789e69483 0x96a522c02d04dd)))))) (q (q (q (q (q (w 0xaa451740b5816a 0x291e07e82ca84b7 0x14ea524c2a9118d 0x17a433b4a4b8b52) (w 0x1a527c9e5149b 0x100234fc6a10d3e 0x1ca2350c6b50f0e 0x1fdc3854a5191b6)) (q (w 0x294e24084fe8e17 0x109a52ac8c50849 0xc243464a5781be 0x131435c8a0494b3) (w 0xc5c35087508d73 0x2976323868494b7 0xa1252fc3e31409 0xe6c4364a6185da))) (q (q (w 0x2996120828294c7 0x14f2533c44b0c65 0x207c32d4a69865e 0x3ec08e46b58d6a) (w 0x29ae0368098903f 0x181a373c8130dcd 0x2e2536c3f104ae 0x95c0668a6f81f6)) (q (w 0xc0c3464a7187e2 0x1d5e3ab850494e7 0x1ccc415c82b0e09 0x29d607f811c8e67) (w 0x181a53bc3ed0865 0x1e9a164c2c9058e 0x133e26783731226 0x222327c64f14e5)))) (q (q (q (w 0x37c21240898426 0xa1c51284249227 0x19cc41485dc850f 0x29e631c894c94e7) (w 0x241c3164a7b898a 0xc5c4aa8284920f 0x29fe270868294fb 0x182c2ab80b1120d)) (q (w 0x241e226862c8aaf 0x142a540c2a90c5d 0x16542ee4a8389b6 0x2a1e38781b2950b) (w 0x155c42b86931099 0xfd430345578162 0x9942f6852c9513 0x259e4b385dc9517))) (q (q (w 0x19ee2a685e50cf5 0x9b2546c5eb0a99 0x7ac33185ff03ce 0x2a462d98672951f) (w 0x1782549c48d0801 0x202c4174a959052 0x2a662248630952f 0x182c2c0851b0ac5)) (q (w 0x2a7603681229537 0x10ba54fc9d70f95 0x291412d4aa189ae 0x13442174a45849e) (w 0xfd421a4aa387e6 0x1e42552c61b01da 0x244420047919056 0x13843434911919a))))) (q (q (q (q (w 0x2aa62c68632954f 0x1441504aab889a 0x53c13a4aad809e 0x12ee25d8508955f) (w 0x25ba558c3bb0b9d 0x1542559c5bd0b7e 0x25a42a64ab58bd6 0x146c2af49698bba)) (q (w 0x2ae62c38632956f 0x202c3f94abb889a 0x1fce2a787d70bba 0x154246bc8d70bb9) (w 0x1e642f687bb0fb6 0x2af62f2854c8f33 0xa1e2128799050d 0x144e25383d90a25))) (q (q (w 0x14aa3ccc80b0f95 0x2a5c3eb47cb932a 0x1f663fb87d8932b 0x1f323e9c82b0fa5) (w 0x160431947cd8fee 0x275c404482b8c16 0x275e55a84249013 0x187a54bc8db1009)) (q (w 0x2a5c211490b9216 0x2afe1f18ab58c3e 0x29da560c90b1195 0xc642974a778876) (w 0x8c01282749587 0x2b1e2d8855c958b 0x1002564c0fd0239 0x6a24d9c61f1366)))) (q (q (q (w 0xa5e1088297009a 0x158a565c5b3112d 0x180c1364acd808e 0x2b463088562959f) (w 0x1a569c60304e1 0x136421846b18d62 0x2b5e1ef809a95ab 0xc0256cc0810271)) (q (w 0x85414e4301860e 0x191c183868515b7 0x8441504add8c2a 0x19e256fc24f118e) (w 0x2b7c0eb495192a2 0x153a570c5f30c96 0x18644634ae38a2e 0xf8c4e68a9295cb))) (q (q (w 0x177437187869527 0xd1c1b446e38802 0x5f4176829a8f0f 0x1772574c67915cf) (w 0x1d6c3ac4aeb8b66 0x2bb6176829c8eb3 0x1542577c0290245 0x18dc3334af18a2e)) (q (w 0x79c11c4af38b2a 0x2bde118883695eb 0x24a57cc0830785 0x181a57dc0450096) (w 0x18dc3034afd815e 0x3400480da95ff 0x2c0e026829c9603 0x1f5a582c9950cf1)))))))) (q (q (q (q (q (q (q (w 0x128c20847d79016 0x2b1e1998ac6960f 0x19d2488c3e31221 0x26bc18b4b098c72) (w 0xb8c42e49af8c46 0xb8c4334b0b9122 0x254c3af4b0d9172 0x16744a9c32106e6)) (q (w 0x1d6418b4b0f8b2e 0x75c18186869623 0x17cc3454b138f12 0x7b40bc46898d12) (w 0x12c04440298052 0x7b622088fc8113 0x2d2345c60f1491 0x183c54040b5858e))) (q (q (w 0x10de0788436858f 0x291247ec05f1391 0x182c55d49c98552 0x25ae155896a948b) (w 0x2592516c6191459 0x1ab400349658482 0x1a8e35180068d5b 0x29a003c6ab000d)) (q (w 0x1b4405346ab8d9e 0x29e36980a68d9f 0x73a368c711039d 0x1c5c0e746d38e26) (w 0x1c4638f8206839f 0x81a389c71d040d 0x1c8c12642078e42 0x1c76392824c8e2f)))) (q (q (q (w 0xdca126c7270499 0x1dd41b9471f8ee6 0x1c8e3bc83728e43 0xdca392c77b06e5) (w 0x1f0428c43738efa 0x1dce3e285188e4f 0x14623bac7c30a31 0x1ffc2f845198f7e)) (q (w 0x17c640085f08ef3 0x19123bdc8170c89 0x2064322477d9036 0x1aae41086aa8c8b) (w 0x1c423bcc8210ef1 0x202c2f847118fee 0x1b3e3dd86ce8be3 0x29a366c75b0d99))) (q (q (w 0x1d6c10340a78eb6 0x1bee40986fa840f 0x1b423adc8130ecd 0x204c38f46d19026) (w 0x146640985188e3f 0x1cfa378c8150de1 0x2054351473f902a 0x1b4e40a86d28d47)) (q (w 0x1b0a390c8150e41 0x200c36b46c39006 0x1bce40186f28daf 0x1d7a37fc8030dfd) (w 0x200c3b5475f9006 0x1c5e40187168ecf 0x1bd2393c8030e4d 0x1fa43b046f58fd2))))) (q (q (q (q (w 0x1dae3f4876c8ec3 0x73a003c7e9000d 0x1fa439141cf8fd2 0x1b163d786c48e47) (w 0x1b6a365c7af0d95 0x1ebc3b146db8f5e 0x1db63d7876e8ec7 0x1eb23b7c7af0f45)) (q (w 0x1ebc35647a38f5e 0x1c963d787248d5b 0x1be23a5c74d0e95 0x1d3437546f98e9a) (w 0x1c0e3a687028dd7 0x1b72363c74d0d8d 0x1d343a246dd8e9a 0x1d36516829a8e8b))) (q (q (w 0x2a2a3d6c58f142d 0x55c29847af82ae 0x1efe195800e8f77 0x104420b87c187e2) (w 0xb7443547c38946 0x18642b147c585b6 0xa023fbc19d0fd3 0x2ba457147ff8e7a)) (q (w 0x17f433248018b66 0x5ea401c4a30822 0x162c47e81c503ce 0x17fc137417b833e) (w 0x5b412982709017 0x205618089849027 0x9c240bc2331361 0x206e127881982d6)))) (q (q (q (w 0x216a410c5771115 0x3a42dc2dd05c6 0x2332435c9bd0336 0x1f3429649b191d2) (w 0x28b618c8414942f 0x186c07a8afb0541 0x159c2d886749493 0x2532540c5fb0c6e)) (q (w 0xb41364a8b8c82 0x2ba63ae831e9577 0x196a58ac0290245 0x235446f852d0bca) (w 0xf9c1f289f6962f 0x2c6e38781ba9633 0x17ac13a814f0a5d 0x2c7620383ff0176))) (q (q (w 0x2c7258fc1ef0b59 0x1cc258ec92911aa 0x1a1a590c1830312 0x16c42ee4b238c8e) (w 0x6ca593c595164b 0x61c2a74b2982fa 0x26ea595c5170b66 0xf2c1b949bb8982)) (q (w 0x17fc3334b2d878e 0x1b403782730b5a 0x2b8a597c1230052 0x258c2f14b31830e) (w 0x94452349638a0a 0x178433885029667 0x13941f98a06966b 0x3ac05c4a078c92)))))) (q (q (q (q (q (w 0x3ec12980b987ea 0x1fec59a4b378196 0x1fac2e04b358f7a 0x1c943f285a49673) (w 0x26ec48c84fe9677 0xa0259ec4710982 0x1c2c4064b3f8492 0x22c25a1c6271683)) (q (w 0xffa5a2c57d0af2 0x130427f4b4788e2 0x6ca5a5c4711693 0x2d3e2928b4d8326) (w 0x26b25a8c6131645 0xe642d64b5388de 0x2d5e2d885e096ab 0x6ea5acc5210ff9))) (q (q (w 0x73c3a04b5b80aa 0x11d45a4474185d6 0x2d760f381789693 0x10425afc39700f1) (w 0x2d8e06a8b61887a 0x15425b2c4ed085d 0x2da628b8b67830e 0x10425b5c34106c5)) (q (w 0x19925b6c4b101aa 0xcf446c4b6f8732 0x2dce256894496e3 0x13ac5bac4e506f1) (w 0x2de62d9854c96ef 0x14a42f14b7b8a2e 0x2dfe2f4827e96fb 0x2725c0c1850505)))) (q (q (q (w 0x176a5c1c06b00c6 0xf5404e4b858b2a 0x2e1e035806306f2 0x2e2603e806d0125) (w 0x176a5c5c3cb0a09 0xd0c4334b8d875a 0x2e462d985da971f 0x2c5a4a5c0f11295)) (q (w 0x26625c9c59708fe 0x184c346499981e2 0x3ac078800e972b 0x2d8e1f68b62972f) (w 0x2e660fc81fb0ce9 0x9d4139824f0565 0x7dc5bf8b989737 0x742984b9d83f2))) (q (q (w 0x185c1a1842e973f 0xc7c35887649743 0x10f42194ba3803a 0xc245914ba587da) (w 0x2ea62f68550974f 0x2eae0fc81f70509 0x2eb62d0831b0f91 0x2b8a5d7c03f0aa1)) (q (w 0x20325d8c1fb03ee 0x18942968bb38f9a 0xc6c58c4bb58a2e 0x15325dbc401080e) (w 0x2eba5dcc3a9075a 0xbb413f4baf807a 0x2ef628b852a9777 0x14c25cfc159173d))))) (q (q (q (q (w 0x19925dfc3830712 0x19da5e0c2730bfe 0x14aa5e1c2f10c82 0xd0c2ae4bc58712) (w 0x2f2628b8bae978f 0x19ca5e5c5950cc1 0x2f362638503074e 0x148e32b85230ff9)) (q (w 0x1ff25e7c031001d 0x6c0db4bd18a2e 0xfb421e893c97a7 0x2d0e5a181ba97ab) (w 0x19da58acb151735 0x3cc1524bd785da 0x2f6e25e843097b3 0x2f761be83810f91))) (q (q (w 0x37c5edc33317b5 0x2f8603d808c97bf 0x12e25f1c6410ce9 0x20fa5f2c4130726) (w 0x233a41cc8390962 0xda241fc37d0702 0xb843984be7878a 0x2fae3258a4697d3)) (q (w 0x2fb610f82250e31 0x10d25f7c74905f9 0x2fc630d834501ea 0xc5a5f9c3e507fd) (w 0x192c333495192a2 0x2e5c5bb843097eb 0x196c54f852a97ef 0x15425fcc5a106fa)))) (q (q (q (w 0x145c2b78b310756 0xfb45d04bfb830e 0x16c43394ba1887a 0x2ffe199843097fb) (w 0xd0c1b44c0181be 0x28bc4e481789807 0x17ec2af4c058552 0x302639e87dc980f)) (q (w 0x302e26384c10e49 0x303626384c10eed 0x1c125a3c3e5168d 0x23e4527495d92ba) (w 0xfb421f8410949f 0x304641a8678981f 0x232a609c5b10cf1 0x3cc4934c1591f2))) (q (q (w 0x30663478946982f 0x25260dc24f182d 0x11bc3e44c1d8252 0x191c60c86650b2a) (w 0x30862cb85e2983f 0x1412611c47f09fd 0x18042b143cd879a 0x165c3e44c258872)) (q (w 0xcf41bc47c988fe 0x30a61f68900984f 0x10ba615c63b0cb5 0xda2616c33d09d6) (w 0xcc41b34c2f87aa 0x8540d44c31931a 0xd82619c5630aba 0xd8261ac369004e))))))) (q (q (q (q (q (q (w 0x1d3c18b4c378662 0x29f60c38a7c9873 0x27ba61dc0cf0825 0x24ac20047098e12) (w 0x9ba4f7c4ff1257 0x85c2e64abb9576 0x30fe5a889f5187b 0x3a5b7cb6f1831)) (q (w 0x24643394c4187ea 0x18e4339491989fe 0x2541068af49887 0x3116037812295eb) (w 0x96a623c0d504dd 0x191c602866303de 0x1f5c3a94c058d1e 0x1fcc2ca8c189893))) (q (q (w 0x31361da85ce9897 0x1412627c7b909fd 0x2ee428147b98f72 0x314602083389773) (w 0x1f3e3e7878d07fd 0x24a42d0831b119d 0x62c13f45a191be 0x63414148cf85e6)) (q (w 0xe9c1d1854c98a7 0x2625dccbb918ab 0x10ba62bc09b0042 0x155c2af4c5989c6) (w 0x155e304866b0aba 0x5e262dc939101d 0x8403c41798652 0x294a010c0990136)))) (q (q (q (w 0xf4c28840798282 0x20b262ec4df14a7 0x18e45394c5f8ef2 0x1a543184c618b66) (w 0x271634989c498c7 0x259a1dcc3b9069d 0x26ca4b3c5970c72 0xd0c55249b387c6)) (q (w 0x31960f78946954b 0x176a633c4a3082d 0x20cc33c4c698fea 0x31b63fa85e098d7) (w 0x108a566c0451599 0x21ca499c4ff1266 0xf3c2f148738aee 0x8cc1e78a3a98df))) (q (q (w 0x31ce2d9867898e3 0x31d62f08a390a09 0x14f20bcc32b02f1 0x1d741904c7795a6) (w 0x19044b74c798d3e 0x19e433b83ab0b76 0x31ee46d88f90842 0x157a63ec60b0c5d)) (q (w 0x31aa058c55d0162 0x201430f4c7f9446 0x320e28d853a9903 0x32162c0851b0a71) (w 0x10d256dc21715b5 0x5e420b4c8787da 0x1a2a644c44b02f3 0x2c0e127860f1606))))) (q (q (q (q (w 0xa6a645c04d0355 0x285427f4c8d82fa 0x160428d80b0942b 0x16043174c8f8c16) (w 0x16e43394c918c16 0x3256491854c9927 0xdd425b4c97884e 0x20a641485da9933)) (q (w 0x18ca64dc3ed081d 0x327e2c68c9d888a 0xd92650c6091645 0x111455c4987930e) (w 0x111c194840e9947 0x5e62238178994b 0x6aa21dc43b1305 0x128c33449838412))) (q (q (w 0x32a64ca8674994f 0x321a3e5c7cb0805 0x3bc1504cab81ea 0x32be11985e0995b) (w 0x2ab422180f5136d 0x14b24dbc60f049e 0x46a658c5170ad6 0x19d2093c127025a)) (q (w 0x1002659c639121a 0x188a22cc45308b2 0x23744024a97952e 0x32de1408623196b) (w 0x104265cc51b0c0d 0xffa65dc40f005e 0xbd44744cbd9252 0x131403c48e9898a)))) (q (q (q (w 0x330610c8138997f 0xcac20b4cc38d12 0x2ecc2954cc581a6 0x2a5c2124bb38c42) (w 0x170c19f855c952f 0x185c5e34cc78c22 0x332e2bd86209993 0x32f63118cbd100d)) (q (w 0x10d2666c3290825 0x185c49e4ccf8c2e 0x334629b8414927b 0xd9a669c4e10d11) (w 0x12c43334cd58686 0x30de61a8c3699af 0x1e6a66cc6471395 0xca429f47ff8ffe))) (q (q (w 0x337654387d099b7 0xc5c28185d50cf1 0x288c3ac87b31066 0x297c262879b11b6) (w 0x338634a89ca99bf 0x10d2671c6bb0fa1 0x10fc2194ce5867a 0x110c4a04ce78c1a)) (q (w 0x32863478ca09283 0x161c674c60b0c59 0x33b638381ba99d7 0xc5a5f2cbe50821) (w 0x20cc53c4cef845a 0x1a4c3164cf19446 0x16343164cf38c12 0x33de17a867499eb)))))) (q (q (q (q (q (w 0x10ca67cc58119d1 0x2662027c42f009e 0x33ee21f83ed0c1a 0x10c267ec3950b59) (w 0x13a1a5c0f10696 0x33fe30683ed087e 0x10c41d983f306f1 0x11141b4898d086a)) (q (w 0x3406022804d0c1a 0x158a681c0f10871 0x31341b44d019a02 0x341e0a4850c9a0b) (w 0x904684c2f50501 0xf1425e85089a17 0x1a0c61e86869a1b 0x2792687c609187b))) (q (q (w 0x344e3ee8d118e7a 0x34561f6843d16e5 0x252a65bc5e9196d 0x17d44f64d1789d6) (w 0x146c0cf8ad09a33 0x9043bc4ad1868e 0x136c220894a9a37 0x347e1ec850a9a3b)) (q (w 0x243631c890d1299 0x1042690c329082d 0x7c42d74d2387e2 0x349e28d853c9a4b) (w 0x1a22694c4df0a15 0x47a695c3b3076a 0x16243194d2d80de 0x34c611785e09a5f)))) (q (q (q (w 0x3042699c7f50bbd 0x34046194c118e7a 0x34062c383430c1a 0x340269ac91b0cf1) (w 0x5f40e04d378a36 0x34ee0cf81c49a73 0x11fc69ec9cd07fd 0x326e1948c9a9a7f)) (q (w 0x7126a0c3f30865 0x16542f14d43833a 0xc241524d458cce 0x352630d82a49a8f) (w 0x18c252cc61514b1 0x128c20746318d1e 0x35360ce82a09a97 0x64a588c2ed1621))) (q (q (w 0x18546a34d4f8dfe 0x3546153826e9a8f 0x280e153816d1405 0x7126a9c5770c4d) (w 0x355e2c58d5580ca 0xcc26acc06306c5 0x356e1b08c35072a 0x2cca6aec8eb0505)) (q (w 0xd346204b338606 0x357e30b84310866 0xa0c17780a10e61 0x173a6b0c27f119e) (w 0x9441364d63841e 0xcd452f4d6582da 0x35a630c829c9acf 0xdca54bc3e3152d))))) (q (q (q (q (w 0x2f526b5c38908a6 0x186450f4bd58c2e 0xbe417d896e943f 0x35be224862c9adb) (w 0x15342a88201031d 0x35ce28d87f69ae3 0x2be25d9c5971765 0x18e448c4af987aa)) (q (w 0x75a6bac47f1233 0x3143584bf597ea 0x7c404c4d77817e 0xb742d24d7983d6) (w 0xf641bc4d7b82ae 0x23ac1404d7d87a6 0x184c1f98c5891d7 0x35ce2c28d7298b3))) (q (q (w 0x5826bfc4a11289 0x1ab437980e31702 0x17325c0c7190e2a 0x10926c0c2190782) (w 0x1cf446d82830082 0x360e0718811100a 0x27426c2c3a30675 0x14b26c3c2f5098a)) (q (w 0x1c943224d898af2 0x17c441786769b17 0x2bf61628afc8be3 0x27126c6c44d18c5) (w 0x35c40c4d8f889a 0x25c607a89709033 0x26ba614c43d1851 0x8c0e24d9185da)))) (q (q (q (w 0x12f455a4d9382d6 0x68c55b4d958d1a 0x250e4a18422956f 0x292a6cbc60504e1) (w 0x6b41594d9982e6 0xfb421e8ccc8567 0xf3c0a189629b37 0x146c5e34d9d8466)) (q (w 0x328e3058ca2978f 0x1a22582cb050a9d 0x10e26cfc5b1097a 0x27126d0c68d0bfa) (w 0x12f454849c58886 0x18e42628a909b47 0x18e426286729b4b 0x23de23f88f69b4f))) (q (q (w 0x10526d4c4410861 0xd1c2b14dab8652 0x15f43104dad833e 0x244e19989129b5f) (w 0x18ca6d8c3910a71 0x16b26d9c60f0556 0x36de1ce8db583e2 0x18ba6dcc47d1715)) (q (w 0x36ee30782ab0b26 0x1f726dec5fd0829 0x12c43324dbf8d76 0x370e270850c9b83) (w 0x28126e2c37f0925 0x2f365e683a30bce 0x291a55bc619156d 0x1cbc2004dc784aa))))))))) (q (q (q (q (q (q (q (q (w 0x2d861f68b608e5f 0x2a426e4c3990b5d 0xe746924dcb932a 0x2c0e1548b029a4b) (w 0x18c2673c3ed19cd 0x10f464d46318c12 0x206e153881a9937 0x2b8a578c56d15e1)) (q (w 0x15b45e44dcd8ada 0x2c630580b09793 0x32e24a0c60d1281 0x186c6554cb98c16) (w 0x25c630d89709957 0x2caa3e1c4470f85 0x15ac5bd4b2b8ae6 0x2ed62b68bb496f7))) (q (q (w 0x2dba2d0c4890b41 0x240bd4b6f8c8e 0x2fe61bf8bf882f7 0x2eca61fc613187d) (w 0x7846bd4bb38aee 0x2a062f98a809af7 0x8f260fc68f183d 0x159211dc23b03a2)) (q (w 0x2cc211ec5610bea 0x1a3c5b745618ade 0x5ee02f817a8acb 0x2f72598c4891759) (w 0x122441f4b6f86fe 0x26de15489b6907f 0x2f761b3802f1861 0x47a618c1571301)))) (q (q (q (w 0xdca1cbc393072e 0x284a6e7c47108fa 0x17f46684a138a2e 0x12c433286691782) (w 0x33f420a4cd181aa 0x2f0433485fd03de 0x374625880d50cca 0x19a46e9cdb70245)) (q (w 0x2845d787309bab 0x6cc13281f9056e 0x1c3c35d8a110506 0x375e0c382410e7a) (w 0x1c3c6eb81dd0365 0x25740d94dd7830e 0x61c2b78bb1040a 0x284356495d8ac2))) (q (q (w 0x14bc141801d175e 0x263c46a88dd04ca 0x145c12087070e0a 0x37660c3856f02ae) (w 0x1aec6eb801304c9 0x174c2964dd78482 0x6cc2e9cdd70fa2 0x15bc38c8dd9036e)) (q (w 0x9044ae8517030e 0x15824aec56102ae 0x15bc0db81b30ba6 0x9922e9c517030e) (w 0x1a444fa4dd982ba 0x183c155862e9bb7 0xa40a481229bbb 0x192424f86649bbf))))) (q (q (q (q (w 0x378e1ca86689bc3 0x35724b9c2a912e5 0x14ba6aec8dd11b6 0x2e9a671c26519c6) (w 0xae413f4ba78c2a 0x283c2a74de5856e 0x7ee0fd81f9141f 0x379e32386150c0d)) (q (w 0x316e30f8c5b0a09 0x37a639087a70999 0x10426f5c5990a55 0x37b64ec841506a6) (w 0x37be30983f30871 0x37c61b9847707fd 0xa0a6f9c6b118f2 0xffa6fac0e10492))) (q (q (w 0x237c4948489144e 0xffc00e8be8944f 0x17025f4c9290802 0x1b540634df78402) (w 0x76c0b14df98d3e 0x37f62e2823c9bf7 0x27d26ffc5c50d19 0x38c6fc4e018d1e)) (q (w 0x12ac3334e0381c2 0x7dc10085e09c0b 0x324e2f38c929c0f 0x2cea704c8d50f5d) (w 0x77e2ed85e103be 0x354248dc91b1521 0xf40734d51849e 0x10c2705c28104fe)))) (q (q (q (w 0x357a706c043008e 0x2e00584db01d6 0x25ba54aca950cf1 0x14bc29683850b36) (w 0x185c1a18aa29c1f 0x35661958d589c23 0x384e31f84c90ce5 0x19d270ac14b0265)) (q (w 0x1dc419d4e17996e 0x1324265896e9c33 0xf741eb83789c37 0x38763488ba687af) (w 0x13fa70fc6010829 0x36ca710c50306fe 0x10fc4254e238b1e 0x182c4464e2590a6))) (q (q (w 0x642713cdb30c66 0x1e82714c6ad0e02 0x37166e28e2b8e46 0x21225e3c583178d) (w 0x157a716c61d1c4a 0x38be28d819d0b0a 0x145c2d9856b1609 0x38ce34f86be9c63)) (q (w 0x38d638a86ff031d 0x19e271bc6091c01 0x115c6c54e398996 0x362e4948779176e) (w 0x38ee25f847113dd 0x1dec71ec4c50cf1 0x22ea3bdc8f90ffa 0x37e271fc6090c16)))))) (q (q (q (q (q (w 0x28401f877904c2 0x233400e81090a42 0x10041ff865b0842 0x20bc49488df13e2) (w 0x18e46ba8da7105a 0x27da130c4c507c6 0xc6c050803f0746 0x108446684fd003a)) (q (w 0x27c449c840107fe 0x20b441788331252 0x3a6bac4c507c6 0x9b45628da784a6) (w 0xa0c2f6854e958b 0x3b42194e419372 0x2152721c3f50c36 0x3916237847f0cce))) (q (q (w 0x9926f1c3931bc5 0x1940074e4782ae 0x39262c588fd038e 0x392e0e380250381) (w 0x180c2fc858b0abd 0x393e0f881229c9b 0x25bc65982011421 0xb5424484771ada)) (q (w 0xe942ed42d585ce 0x201447c85b90ce6 0x2fba173c80d0fea 0xa9c5174bef839e) (w 0x67c1a685629adb 0x2846fc4e518c2e 0x130c25f87769ca7 0x28a60ca8a289cab)))) (q (q (q (w 0xaac307829b053e 0xa6c51488149caf 0x28a6180868c902b 0x20626a6c6191a99) (w 0x18647174819854e 0x1ddc3b3833a9cb3 0x332c54388109cb7 0x18945a081b8950f)) (q (w 0x39760c38a109683 0x239272fc0e313ed 0x16cc4b34e618c72 0x327e3068c9e9cc7) (w 0x25ba5ffcbff0aa5 0x28843fc4e658b3e 0x28860c381b88ff3 0x397417c81e512b9))) (q (q (w 0x14b438289b911ba 0x145c0ab870711aa 0x322c14f4e678ade 0x33742964c8b853a) (w 0x399e73381b299bb 0x295a70cc6b11c31 0x159c52bc2a50666 0x3842114e698c32)) (q (w 0xffc00e8e029cd7 0xbc055800e9cdb 0x39c635284249cdf 0x2044402873d149d) (w 0x39ce2268632949f 0x10524dec9bd0865 0x11bc1ff4ac39586 0x39de127829c9ceb))))) (q (q (q (q (w 0x2eca73cc41f0509 0x7942964e7b8632 0x8144b74e7d83c2 0xb3416c871a9cff) (w 0x398e2b58e629d03 0x15bc0c381571ccd 0x61c5d489e49ccf 0x20144dc88110e7a)) (q (w 0x3a0e170896e9753 0x38cc02b4e8585a2 0xcdc07189d69c67 0x3a1e0d6823893af) (w 0x57c744c6f30e29 0x18ec23b865a9d17 0x3a3e2fc826c9d1b 0x39e2748c0bf0d49))) (q (q (w 0x20445d48a4f0e7a 0x1fb25d4c18705ea 0x16dc4b747ed8e36 0x276c3e98ae29cf3) (w 0x3a4e2cc8a3a8fa7 0x239274ac3e307fd 0x1fbc41885dd061e 0x16cc2cb89b90fb2)) (q (w 0x16644b74e978c72 0x27cc5484e998b36 0x3a6e1f0840093e7 0x2fca74ec02d02ed) (w 0x8940dd4e9f88ee 0xc742974ea182a6 0xcdc5784ea382b2 0xbc45f14af18312)))) (q (q (q (w 0x2a0e2208a829d4b 0x324e1d18c930841 0x1a9a5e3c617178d 0x178a753c715030a) (w 0x114c32d4ea9845e 0xa9c4634eab8c76 0x3abe31c8a909d5b 0x26d2758cb2d0a05)) (q (w 0x1b0c38a4eb38632 0x3ade223850a9d6b 0x3e275cc03b0d4d 0x1b4c37e42bd857a) (w 0x3af61bf85e29d77 0x167432d837f0bb5 0x20343fa880711be 0x3b062d98cb29d7f))) (q (q (w 0x642761c5970bb5 0x3cc53b4ebb9d76 0xbc438c4a778c36 0x2af44724ec585ee) (w 0x2a5a764c5b31d8f 0xf8c5134ecb9792 0x3b361d58372944f 0x154a767c703031d)) (q (w 0x17942a74ed182fa 0x3b562d98a911da7 0xf3276bc1871be9 0x38c35343cd8906) (w 0x35766fa8d5d1db3 0x1b824ebc18d13ad 0x29ba76dce0b000e 0x375c0db4a6f84ae))))))) (q (q (q (q (q (q (w 0x33ba6ebc1570a2e 0x3143534cef8286 0x3b7e1d585e09dbb 0x1c94770c1530e31) (w 0xec02081b89dc7 0xe942f04ee58676 0xb7c7624ee7875a 0x3bae01f8e529dd3)) (q (w 0x236c1f18abf0842 0x386a776c625100a 0x17842ee8b6f0b36 0x3bbe17882f70ce2) (w 0x31c77280a1152d 0xdcc3bb86dd0ece 0x3bc631288110e1e 0x3bce00981590375))) (q (q (w 0x384c3fe85bb169d 0x1c8438180a50c7e 0x3b943b487710d46 0x3b7a5a7c03f11f2) (w 0x108447c8b4f1926 0x138470e4b4f91b6 0x3bde72d84249deb 0x1dc47728d851dbd)) (q (w 0x2afc210803f0d62 0x236c408870f07c6 0x189440687f5100a 0x3be608489ae9dbf) (w 0x3b7a77dc3a90849 0x2c8a76fcabf01c2 0x31e41ff4efd8d22 0x3c062ce85e29dff)))) (q (q (q (w 0xdcc190845317e5 0xdc54b4bf38eca 0x1c3c0c483370372 0x6aa781c6251022) (w 0x3c1609c804b0426 0x932783cec51c71 0x2f141ff424d8572 0x351c4364bc58636)) (q (w 0xc846f84f0990ba 0x54c5594df18eca 0x3b2a785cae30366 0x1e842484ecb866e) (w 0xdc42484f0d8e46 0x3c466c284209e1f 0x13fc1d184710eed 0xf8c28184211c42))) (q (q (w 0x5242558b149e27 0x61c6fa89f6962b 0x6ec0fb81929e2b 0x1040db4f17836e) (w 0x3c6e3ce84909e33 0x19ca78ec17d0ac5 0x6ea78fc6670c6e 0x3c8600b801f045e)) (q (w 0x58c0dc81cb0325 0x3862791cf171bf6 0xbd45d48285030a 0x10941d488110e7a) (w 0xf8c312880511b6 0x6dc6fd81b89e4b 0x3ca61c18c789e4f 0xa12795c01718f1))))) (q (q (q (q (w 0x133417a8e170a96 0xea43518e190f4e 0x3cbe5908a429e5b 0x2fb4774cee9135d) (w 0x3bd44414f319786 0x21f643d888110fa 0x3cce62183ab12dd 0x132c31c8a2706e5)) (q (w 0x115c7664f358992 0x3b3676286770cf2 0x3cca79bc3111499 0x3cce6218ac1040a) (w 0xcec3b68bed169d 0x1a9405287fd0a2e 0xfc47c8bc3129a 0x115c1b888db0842))) (q (q (w 0x1c3c55f880507c6 0x189440687f51022 0x3cc279cc31d0706 0x1c7c78d87250216) (w 0x64c0a981b29e37 0x2f0c3808ecd17da 0xbd41178b4e9d9b 0x3c6c1d583351c72)) (q (w 0x2945e8833a969f 0xdcc3bb86b10ece 0x23e462186390756 0x1c3c79c8b4f007e) (w 0x20343fa88f91022 0x236c21084010706 0x100c18e8abf100a 0xf8c31288071252)))) (q (q (q (w 0x2f463488cd8969f 0x215c4208cd990aa 0x1ab41264f1b909a 0x93628b87fd014a) (w 0x64c0e681cb05d5 0x3c5c02b822d0366 0x1cfc38186c70a4a 0x2943b487710ffa)) (q (w 0xfc1268e190676 0x93646d8421039b 0x2fb40d9815305d5 0x145c0c387fd048e) (w 0x3843568e190e86 0x236c210803f049a 0xdc422b847908ee 0x1c3c4028abf07c6))) (q (q (w 0x93618e86251022 0x2b8a39fcef5108d 0xb3c6c541af835e 0x29419d84910a2e) (w 0x1c7c35887670f3a 0x10041c183730eee 0x24a4201831d007e 0x1d0e1f18625100e)) (q (w 0x189440687f51a61 0x9343a183ab0746 0x201c49484010806 0x236c2108abf169e) (w 0x1d0e1f18625100a 0x1e761d183ab1a61 0x1ac405286590ff9 0xfc28b833506e6)))))) (q (q (q (q (q (w 0xe8c1d58ec2969f 0x4e46c0868c9e73 0x396a79ec3091e77 0x9343a18b4f1e72) (w 0x10041c1880d0fea 0x201446d8421007e 0x24a4201831d157e 0x9361f18625100e)) (q (w 0x384c19d85450ff9 0x1d0e47c837108ae 0x3cc4791813f00ad 0x1d0c4a98491066a) (w 0x1d6c37c86c70f3e 0x1d943b1875f0df6 0x31e419080a50eba 0x108401f838311f2))) (q (q (w 0x38463c46fb91b6 0xe0c408870f0df6 0x201446d8421007e 0x3c8455f83e30c4a) (w 0x1bee31288110e1e 0x1bec23b82e11e65 0x10841c188f91786 0xf8c312880511b6)) (q (w 0x11bc48e88548df7 0x1bee37d8857109a 0x11dc790879d12a5 0x1fd4408870f0df6) (w 0x201446d8421101a 0x24a420084030706 0x1bee1f18625100e 0x1ff23a1cc130479)))) (q (q (q (w 0x1abc072427b84f6 0x1ff43b68774969f 0x3c8e1b884570676 0x3cac0c389fd18f1) (w 0x93612686fa93fb 0xeac28183131c71 0x2f0c10f896f0746 0xcd40c1896e8df7)) (q (w 0xbdc6a787149e57 0x3cac72d83ab1c72 0x2f0c75086fb0372 0x1c640a981b69a9f) (w 0x38e417d82f904fa 0x1ac43568dcf0756 0x20443878d4f01c2 0xfc407893911f2))) (q (q (w 0x189440288db0842 0x353e2388abf07c6 0x3caa37dc2250df5 0x1c3c28b8f0b1cfa) (w 0x26e440388d51022 0x3a862388625100a 0x15c36386c51d99 0x140c71c814305ee)) (q (w 0x3a8472d83a30756 0x20443878bc30df6 0xfc407893911f2 0x189440288db0842) (w 0x353c2388abf07c6 0x1c540a98a868d8f 0x22c17d82f904fa 0xe8c1d585031c72))))) (q (q (q (q (w 0x38cc35886a71b9e 0x23e46a786c701c2 0x108401f880f1272 0xf8c312880511b6) (w 0x22e18e8383157e 0x734363c2bb0c89 0x1ff20e6c79d0e4a 0x230c76f46fb8576)) (q (w 0x73407086b11b9e 0x1c3c18e808b045e 0xe0c40687f51022 0x201446d8421007e) (w 0x11c455f83e30c4a 0x392045c48108fe 0x373c4a986e50006 0x27f20e6c4710706))) (q (q (w 0x254c72d81cd0006 0x2044387808b0f3a 0xfc1c1880d0fea 0x189440288db0842) (w 0x9342388abf07c6 0x201c49484010806 0x31ca045c3e30c4a 0x158a126ced515ce)) (q (w 0x2f5c14f46e5834e 0x27da3cec5f30c6e 0x11e606084790916 0x6ea4fec01317a5) (w 0x8bc573c0130036 0x2fb26a7ceed17a7 0x1c3c6a74b4f969e 0x1a926a7c6251022)))) (q (q (q (w 0xfc0508d4f0182 0x189440288db0842 0x353a750cabf07c6 0x176a766c08b021e) (w 0x1a9276fc3a30756 0x3cc62108f0b807e 0x3a42110c2210e29 0x18fc1b94e91818a)) (q (w 0x3cce33c86770756 0xcd42d98e1312a5 0x18fc1d58f0c9e7f 0x19e27a0c6770cf2) (w 0x5444704f438b76 0x3a42470c1570482 0x1f40294f45807e 0x229477a88b49e8f))) (q (q (w 0x5543524f499116 0x2d3c0dd4f4b807e 0x9941218f0b002e 0x1c3c5a7c03f1e96) (w 0x24a420188110d76 0x201446d8421100e 0x3d2e55f83e30c4a 0x1d8c3f28d7b0bb9)) (q (w 0x1ff479183210a8a 0x55c1c183e308ae 0x1d8419047e5843e 0x35ee1c184910f42) (w 0x1f9438a875f0641 0xb6c16682dd1af6 0x9940a881570706 0x1aec7a58003048a)))))))) (q (q (q (q (q (q (q (w 0x100c40687f51022 0xfc40389290802 0x189440288db0842 0x1f960458abf07c6) (w 0x1692791c6150549 0x11dc3bb4f4b8712 0x89c1104f4d8912 0x7dc71981b68443)) (q (w 0x7de35387150442 0x6ca110c36d1e1d 0x1f92113cb2103ee 0x201446d84211e8a) (w 0x3c3e55f83e30c3e 0x1f927a7c0a10d49 0x1ff23f2cf0f1d42 0x1c52321c7150c86))) (q (q (w 0x100a750c1b302fe 0x3582787c4011e52 0x88477f4d61830e 0xaec3be4eff86da) (w 0x5544af42bb88ae 0x30c47874f29818a 0x3a827a8cf2907c6 0x3a8616c82cd17da)) (q (w 0x3bfe35887a51dfd 0x358203dc20300f5 0x3bfc70c824102a2 0x7da101c3e30186) (w 0x80c0d981dd1bca 0xf8c77f8e19030e 0x55c75042038186 0x1a9c35689290406)))) (q (q (q (w 0x3847948f5105ba 0x1aec387873d01c6 0x189440389291022 0x9fc15f87fc8407) (w 0x6cc0f08714857f 0x3be413e82f305de 0x1a9c31288110e1e 0x2afc77680e301c2)) (q (w 0x1084101808b045e 0xf8c312880511b6 0x196a6b0c7e5157e 0x3046a74eff8bd2) (w 0x1084101808b1ac2 0x189455f880511b6 0x1dea101c3e30fca 0x1d8416683110a32))) (q (q (w 0xeac19085030eba 0xc12288c30746 0x1aec3878b4f039a 0xfc40789391022) (w 0x189440288db0842 0x11f42388abf07c6 0x3847a8476187fa 0x1aec55f8761007e)) (q (w 0x108440389291022 0xf8c312880511b6 0x98c750476187fa 0x204438786a50ef7) (w 0x28406286ad0d4e 0x201446d8421007e 0x100c55f83e30c4a 0x201c49483e30ec2))))) (q (q (q (q (w 0xdf427e47618c4a 0xffc05080c518f2 0x203c49c87610802 0x108401f88071252) (w 0xf8c312880511b6 0x37c23b0c203157e 0x3146bb83a306fa 0x11fc20083ff09fa)) (q (w 0x24e4210803f0ec2 0x2014407892911b6 0xf8c3128abf100e 0x1f9676687618406) (w 0x13fc00e81411dd9 0x203c494893907fe 0x2d3e1f18623100e 0xffc210801d1dd5))) (q (q (w 0x201c402892911b6 0x353e1f1861f157e 0x1d8404587e5169d 0x361470347618406) (w 0x1c640fb877113b6 0x90c35886ad044e 0x99418e81e5048a 0x1dc60ab84030f5e)) (q (w 0x20443878ea10d49 0x108401f86ad0d4e 0xf8c312880511b6 0x1dc406280bf157e) (w 0x236c2108abf007e 0x1aec40687f5100a 0x55c46a88110e1e 0xf8c31288071252)))) (q (q (q (w 0x8bc77947718ec2 0x1d8410184811dda 0x204438787710116 0x2d3c10147618c4a) (w 0x22e3b8808b0ec2 0x3c62101cba71111 0xdc0db47618076 0x1d863b08425007a)) (q (w 0x1c8c3d082db0921 0x1e8635387e28ee3 0x2cec2f184f50ee1 0x100c22c82d90706) (w 0x1dc61178ee70802 0xdf43f1c3850bc5 0x3af24edc9530fcb 0x215a5a7cf0d0712))) (q (q (w 0x80c456473f8e7e 0x1a4442b42038e7e 0x80e25e8203109a 0x2d3e7738453169d) (w 0xdca101c20310a9 0x1d823f1cb2d0fc6 0x1f8c6b0cd7704c6 0x3b9c40288db0e1e)) (q (w 0x20343fa8771045e 0x189440888071252 0x373a6f8c4bf07c6 0x1c3c6f883ff1ac2) (w 0x8bc773880511b6 0x24a440687f50ee2 0xf8c3128811100e 0xe1416c8b3a9be3)))))) (q (q (q (q (q (w 0x3af61178ee70bc6 0x3af41be8d6106e5 0x2d3c10183ff0992 0x3b9c3b880c31be2) (w 0x1c3c04583e3045e 0x236c40389291022 0x189440687f5100a 0x1dc612f87fc8407)) (q (w 0x1ac26b0c0550371 0x99418e8d6b048a 0x55c20084030f5e 0x9141d48e709be3) (w 0x100c1328df1063a 0x89a6f8c15707c6 0x116c3fe859b0486 0x38641b98517176a))) (q (q (w 0xc6c35284250752 0x37c46bb80bf018a 0x1aec403892911aa 0x201446d81570ec2) (w 0xf8c31288110e1e 0x114c72a8490844f 0x1e9411383ff177e 0x31405f8d770d4e)) (q (w 0x55c3b08df10186 0x1c3c04583e30406 0x235449488110d76 0x189440288db100e) (w 0x89e07086ce8407 0x3ca440781071e1e 0xf8c20082411b06 0x204435d88071252)))) (q (q (q (w 0x130c4a946cf8c4a 0xe0c3678d7b1be3 0x24a4200840308b2 0x204435d8f29100e) (w 0x1dea367c3e30c4a 0x2fc35386ad0e1e 0xf8c1208d830d9e 0x189440886bb1e52)) (q (w 0x3a82367c2030116 0x257c05f86ad0d4e 0x3ca46c186cf02ae 0x1c3c1f182030482) (w 0x80e31288110d76 0x1b3e1d283ad1a61 0x80a3bdc45b0ff9 0x394212420385ba))) (q (q (w 0xdcc3708e718752 0x3141f18d77000e 0x61c2a94007817e 0x3a861c18de88dc3) (w 0x3a8275ec22f169d 0x4fc7744ea18d9e 0x3b145f14ecd845a 0x10941128bed0a96)) (q (w 0x39478b81bb036e 0x1c04001801f002e 0x1c9439086df12a6 0x20443878ea10996) (w 0x1fd440288f911b6 0xe0c0458459101a 0x201c49484010806 0x1bda072c3e30c4a))))) (q (q (q (q (w 0xf479383210ec6 0x41d48425006e 0x1d8e00089530dbf 0x100c22c838301ca) (w 0x1c3c49488db0802 0x18944088807100a 0x396101808b07c6 0x215c323822f12c5)) (q (w 0x1004750c4f509ee 0x203449489390fea 0xf8c3128807101e 0x22c07284c510aa) (w 0x3ba62458b4e81cb 0x20343fa810f1d79 0x3c0c63c4ebd8c4a 0xbb45538611111a))) (q (q (w 0x3bd442e80bd1df2 0x191c42686911396 0x8bc42b87e5003a 0x24a41f18ebd07fe) (w 0x189440687f5100e 0x2b9c4ed47e590aa 0xffc0878b4e9397 0x254a4edc22f1396)) (q (w 0x17ec29c4aa7803a 0x11e605e84789d7b 0x204438783e313b5 0x20343fa88071252) (w 0x1f9426584c90c4a 0x272a3f2c0e50116 0x272e25f84c3045e 0xf8c4e58ea107fd)))) (q (q (q (w 0x20343fa8939098a 0x1c3c4038929101e 0x1f9442a86251022 0x26ba072c08b01ca) (w 0x19bc3fe410b8216 0x272e3678de88fcb 0x1ac24edc0e1167d 0x132c3b183731e42)) (q (w 0x1cf44e582f513b6 0x201446d88110e1e 0x276a59fc80d0fea 0x6da3f2c2490fca) (w 0x37d4358801f002e 0xe0c22c8b3e836f 0x24a41f184010806 0x272a59fc625100e))) (q (q (w 0x37e2750c80d0fea 0x3bae1178ae71df2 0x61401dc03b1e4d 0x61401d84249ddb) (w 0xee37886a301c6 0x3baa779c5a902ed 0xcea77cc285030a 0x6dc3ad8f19830e)) (q (w 0xc8437c875d1dda 0x1c3c39e836f17e6 0x189440389291022 0x38c63c4eed803a) (w 0xdbc77684250142 0x236c101808b07c6 0x3bb600e8625100a 0x3846fa8f190849))))))) (q (q (q (q (q (q (w 0x1eac01d876b000a 0xf8c77684cd0f4e 0x1c3c39e82030116 0x189440288db1022) (w 0x28463c403b803a 0xdb41d486df084a 0x1c3c1f1801d0076 0x189440288db1022)) (q (w 0x22c10180e5167e 0x8bc7748de88077 0xffc40687f508a6 0xf8c31288071252) (w 0x20343fa803b0d9e 0x3c9201dc08b0c4a 0x204439e82f513b6 0x38c7754ee98c4a))) (q (q (w 0x1c3c00e8ee91dd7 0x204439e82f513b6 0xbd477c4eed8c4a 0xbd44ed8eeb1df3) (w 0x1894408870f0e7a 0x80c072803b167e 0x91c3fe403b8116 0xafe12382be967f)) (q (w 0x3bae6fa89fd018d 0x5041b9837d0a09 0x3c6600e8df90d62 0x2d3237dc2470df5) (w 0x1bd40b14b4d83c2 0x78c0b14f258db2 0x1ff415c871c9e53 0x3ca437786f50a32)))) (q (q (q (w 0x394553845b1d56 0x1400e880711be 0x201446d86df0ec2 0x80c31288110e1e) (w 0x1ff215cc3e30116 0xc84051875d0a32 0xf8c553845b1be6 0x201c49480e50116)) (q (w 0xae400e8625100a 0x14647a78efa8a33 0x7446d808b0572 0xae61f18625100a) (w 0x109401e80371e4d 0x1d846fd8ee50a33 0x37ce19d84248e3b 0x1bc43b5871d1e9e))) (q (q (w 0x1adc26687a70f56 0xae41b6836f070a 0x394101808b07c6 0x201c46f88110e1e) (w 0xff4312880511b6 0xea428c42b9803a 0x1b5436c871f0dea 0x236c0028001018e)) (q (w 0x1c761d48e5a8a33 0x1dae46d8f4f084a 0x1c0439086af1ce1 0x4c00d8f170dfa) (w 0x146446d876b0006 0x2b9c1148e1a8e43 0x1f943fe8df9048e 0x3bac393818502fe))))) (q (q (q (q (w 0x12342448f4d0dba 0x80c1f18f350c72 0x2044387873d100e 0x8a60458625100a) (w 0x37ea3b5c63d167d 0x1b643b08f030dea 0x80c1f180c71bf2 0x201446d88110e1e)) (q (w 0x3d3c21246d98c4a 0x1b7e1b683a90dbe 0xa6a37ac47f1365 0x60c77247e581de) (w 0x1afc369875b167f 0x3d3c02b84250d82 0x37ee3b081b30376 0x15c2128b3f0371))) (q (q (w 0x1b6c06380050142 0x1bdc3ad86d10d8a 0xc546fd81630dde 0x14140a0814305c2) (w 0x1c3c1018aa706fa 0x24e440288db1022 0x22c25f84c3101e 0x74312847f05a2)) (q (w 0x1b6237bc3e31a7e 0x1894408873d1dae 0xa140c28f18967f 0x12fc6f84dfb93b6) (w 0xdf418885049be3 0xb8c7018dfb1be2 0x11fc69f801d0dee 0x22c1f184c3097e)))) (q (q (q (w 0x24e4408873d0406 0x6ca37bc625101e 0xb8436981630306 0x1e9c3d186f117da) (w 0x80c04582b9099a 0xb4437b88110e1e 0x201c49483ff003a 0x31a0b1c3e30c4a)) (q (w 0x1bc600287611e4a 0x1c6c794821f0365 0x1ff45f985490df2 0x28405182e1084a) (w 0x1b641b7845b1d56 0x80c04582b902c6 0x201446d88110e1e 0x237c16882e30dee))) (q (q (w 0x201c49483ff003a 0x7436f83e30c4a 0x80c04583e307fe 0x201c49488110e1e) (w 0x58e312880511b6 0xae621283a91bd1 0x236c10183e31ca6 0x114c37b8625100a)) (q (w 0x14645e984890116 0xf8c0b184530912 0x204438782030116 0x58e1718625100a) (w 0x1eac393877b0999 0x37d40bf81cf0e2a 0xea43788df90146 0xb8446d8e03084a)))))) (q (q (q (q (q (w 0x1bdc408870f0e7a 0xffc00e8b3f05a2 0xb8c10188071252 0xf8c312880502c6) (w 0x380c15c46df8116 0x201446d820307c6 0xb8c0b186f70c4a 0x1b7c244808b08a6)) (q (w 0x1894408870f17a6 0x32cc1708ec482c7 0x28c21287fd0a8a 0x146446d86d91ca6) (w 0x289c39084cb0e4a 0x2014408870f0c72 0xf8c10184c905c6 0x1894403808b02c6))) (q (q (w 0x1894408870f17a6 0x2ea411483fe8a33 0x58c26585191dda 0x24a4101808b07c6) (w 0x3a820b1c625100e 0x122437a808b08b2 0x24a41f181630802 0x100a114c625100e)) (q (w 0x201c49481631e42 0xf8c31288110e1e 0x8a426589528a33 0x22c22c84030a32) (w 0xf8c0b184010912 0x58e31288071252 0x3c62114c2f30e31 0xffc1be80bd0ec6)))) (q (q (q (w 0x50424085050802 0x2044387820307c6 0x201446d88071252 0x130c312880f1272) (w 0x58c01d808b097e 0x100455383fe8a33 0x130c403892907c6 0x189401d808b097e)) (q (w 0xe1475446d982c6 0xf8c1ff86d906fa 0x20343fa88071252 0x37dc0ef46d98c4a) (w 0x1b7e39287eb030e 0x3bac2018763036d 0x11f46e786dd0dbe 0x12fc28c86d909ea))) (q (q (w 0x39401d84c3098a 0x24a446d87f502c6 0x2014406873d0e1e 0xf8c3128811100e) (w 0x109201dc2030116 0x2c5a072c1b9006e 0x2ec40d94163955e 0x28c6fc45199e56)) (q (w 0x14a429087610ffa 0x1b6646d845b1d56 0x1b7e01e80370371 0x6cc10081fd1965) (w 0x3c5a378c6391732 0x4c00d8ea30a2e 0x1c6237bc0c70002 0x168c3fe824b0a32))))) (q (q (q (q (w 0x145c4dc852d0cae 0x81467780568a33 0x140c18ae30372 0xb840638ef10e36) (w 0xc7436186d717da 0x39541b9872505a2 0x130c25f8d3f0dea 0x1d64101808b07c6)) (q (w 0x201c59888110e1e 0x189440289b90076 0x195e05082b88b47 0x2fb41d4818101c9) (w 0x1b5436d871f0da2 0x1ada072c0c71bf2 0x28c32b863916b2 0xc7417086d901ca))) (q (q (w 0xf8c4d983ff05a2 0x204438782030116 0x201c59888df1252 0x189440288db0076) (w 0x114c6f441818b46 0xe941d68ec28caf 0x201c598808b0cae 0x168c312880d0fea)) (q (w 0x14aa2d1c03b0302 0x146628b85190a46 0x148e36b86ff0ded 0x195e47c86f11d09) (w 0x92c0528ab31ded 0x149476287790cea 0x1c3c1f1865702a6 0x201447c88db1022)))) (q (q (q (w 0x2cc426587250c72 0x114c01d8625100e 0x396a052c0050116 0x28405184250a32) (w 0xf8c00280a50806 0x235449488110e1e 0x132c392880511b6 0x604229803b1662)) (q (w 0x1894403808b0b46 0x1de41688716814b 0xc7435387610a4a 0x1ddc05285230806) (w 0x114c2d184cb0c72 0x80c04583e30302 0x235449488110e1e 0x236c01d88071662))) (q (q (w 0x2961718625100a 0x37d421281870e39 0x1cf41f1800501c2 0x236c4038b311022) (w 0xec0528ccb100a 0x2a1a125c08b08a6 0x1c3c0fb871502fe 0x7de3538ccb1022)) (q (w 0x7da0c0c2e30301 0x1c3c3b082d105c2 0x332c40288db1022 0x5fc179820683ef) (w 0x1c545f683af075a 0x81e35386ad1e9a 0x81c0718ee90571 0x7dc0a985250ed6)))))))))) (q (q (q (q (w 0x2cc440883e3063a 0x332c40288db100e 0x114c23f803b014a 0x2960c0824b0116) (w 0x3920fbc5970075 0x7dc5cf82d105c2 0x123412580a50806 0x22c1f1818108a6)) (q (w 0x24a4408870f0406 0x236c4038b3111aa 0x29601d8ccb100a 0x140708f151be5) (w 0x3b940fc871881cb 0x1094123828502a6 0x360c0c2876115e2 0x1d9c07286a701c6))) (q (q (w 0x130c25f8e550e4a 0x236c408870f0e7a 0x39666588051372 0x2bc45e28ea31e29) (w 0x1cf41f1851717f6 0x201c46a89291022 0xec66588051372 0x16c44b085dc8303)) (q (w 0x1854184868d045e 0x12f442b88470c8e 0xe7472785ac83ef 0x81e32381230cce) (w 0x396c28b86c70ef1 0x3d3c78c84250146 0xb3c322424b8e4a 0x1ff416787168573)))) (q (w 0x1d8406385250572 0x1c9436b824b000a 0xffc18e831b1caa 0xec10183e30802) (w 0x24a4408870f014a 0x24e440288db100e 0x13142618625101e 0x2c08b097e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,299612925157454736183962026025),(3,56826423871573004819561890274923945990),(5,1040455223477985427),(16,515044718053547161499015979150),(20,125355601207437),(29,4464580495180378578985),(39,9076798002144061571207),(60,1585320401457291293),(61,1216014784571498502),(68,113260906021007),(69,4464580491881843695657),(75,62870636653083719776714888),(82,4612231011162743545897),(83,130869245464505973024653331),(88,9187550532977523703905),(90,100067639189659),(92,968371786755506323),(114,164713947602442979274259454733985207623684),(129,101167217746067),(133,544986686363664413),(147,8228238735114278961292),(177,8458220421366557723544288876077148),(188,68010194880076613185478804),(189,8523422683936004055175),(192,299612925378806657869221912617),(215,886398317425758372751909134373),(219,67963069564372894558337910142627266566),(222,4686035998007800537158),(230,2028481148843450010019422204518406),(231,220455974060076),(239,7464233776522854902899843476865100),(246,123709488226454),(251,911200341589265410787287416873),(253,886458763716739078921877053478),(255,1396146124410445839),(257,4464580488033418518569),(259,77078356079875578978869396),(272,12839492374438441771036),(275,1062178850868946647605405974547),(276,1819488887966720044),(285,11879645328),(286,1071984270166769830),(294,7748766889280406320438367570681950),(301,136901480063140),(304,314474552969088160097041571925),(317,124826092322162294569361431),(323,2109625640725028670359478737354774),(329,9335160511064878760114),(331,105014636109975),(333,855785096552431766),(337,828761848849604741),(345,136351858475049),(349,1837537925522219101),(350,1270064577169817627),(351,124833028297934009629335590),(353,76774980719648480066453646),(355,1153058409375260853),(356,1108009767241474203),(362,6287861451685392711917971521855541),(371,13909417055807135875151),(384,140200551833772),(421,999917878962151559),(441,224306412503116),(459,923346236244992154),(461,12544222866021097578525),(476,1035950524204638342),(486,12987070831176427241489),(491,123709689569425),(533,29319919527919614859722784),(536,999917878962077846),(539,140202229817479),(541,1013430876867567764),(556,1531276106215890964),(562,1139541011611467950),(572,3431477246561202905094),(605,42540407589477549259031706479166587036),(615,4649007398023202455628),(632,1026920778988101686),(649,9445872500154570481824),(683,9408961004756541432034),(684,1540282755446382662),(688,13208364209366676987945),(690,140204713124045),(720,1878069770868924493),(745,886454532439467932373360123940),(759,4612172457770383466516),(760,38387896219722907459764274),(792,1148557009912266936),(801,1022658159721837666451467911212),(807,1148553160883421371),(814,1474685),(829,7748766872050519959116362566647870),(836,1153061708313116862),(837,1121500773102297238),(847,213856219611140),(848,1878051627853299732),(849,216055242866692),(850,243207025469734916),(851,218254266122244),(852,38386973855493776128655380),(853,126033542186047456325828627),(854,222652312633348),(855,3318039),(856,224851335888900),(857,7748447747163028619411),(858,1878069772278399068),(859,1711437685778645084),(860,38386973855493775927328800),(861,3547445),(862,136901614182452),(865,3252489),(866,3318025),(869,3318031),(870,3547409),(871,1657381843852976169),(872,213858904293420),(873,216057927548972),(875,3252501),(878,3350805),(879,10920940892388331806727),(880,108202919607636518030991401),(881,272379453477250400697576718356),(882,74357498236005667501957255),(883,3186971),(885,3350811),(889,3252517),(890,37783396443450692820705300),(893,1860040527677186103),(895,3252519),(897,3350823),(900,15532901661179784798246),(901,3481897),(903,3547433),(904,128452426897000134244352014),(905,125732343802867218601263118),(906,217707194990636),(908,222105241501740),(909,224854020571180),(911,213861052039244),(913,220458121805900),(914,222657145061452),(917,1153058410315186389),(919,1391662868097286164),(920,2140029502323630850052),(921,2548009),(923,3137847),(926,3547447),(927,139103321440310),(928,4575053767648745979932),(929,945856316234855744563084771390),(930,3350845),(933,3350847),(934,8523251547150365327510),(939,1445708812874547232),(940,3547457),(941,3187015),(943,3252549),(944,846840451219166216171825692679),(947,3252551),(949,15237573608719084118071),(950,3318087),(951,3318109),(952,15237560097920201957413),(953,224307217989731),(954,222108194734179),(955,217709342736460),(956,1878068121400131634),(958,15053110685878018850874),(963,8560329700476370092167),(964,140204578291884),(966,3514709),(968,2810153),(970,1396185707164639270),(972,3449189),(974,945862056898437423727169757278),(976,200662080077828),(977,3318111),(982,76171514145718916993065096),(983,881506399244266231986032812052),(988,544988887400448032),(989,107598382910851808959569961),(991,117111210000518),(992,117112149942406),(993,1139534415078260870),(994,16912711733),(996,126035128849273411945013316),(997,267426484283635822124312592404),(998,3481957),(999,1607835650211070020),(1001,272378244514577812723161440294),(1003,3449191),(1004,3481959),(1009,1010270297069634516180458315824),(1010,855785096552431751),(1012,8560329705973257527462),(1014,201764276387884),(1017,33249445004553216239992870),(1018,3481969),(1019,8560329705973257527465),(1020,1661881595122647120),(1022,1860053722890649650),(1023,1544768760739938326),(1024,63477898356985088577031107139026591838),(1025,9445872500154570547348),(1028,3121529),(1029,138001058799764),(1033,8449437547607555735699),(1034,77076031591943567811354774),(1035,544992733677486097),(1036,7859137233649826865285),(1037,824258248953725061),(1039,990879889489035411),(1040,1026920778719633462),(1044,1724939137671037008),(1045,1121523316177961144),(1052,8154420226473410658320),(1055,14021056788617746849869),(1069,12080873597),(1077,63777626210742464689619076),(1081,1026913082138239016),(1086,6641395388264651079732),(1108,67707815459380807133347936),(1109,13577348634285194215472),(1121,12618036870511105556559),(1122,1544764912113598486),(1123,9076653869361651949718),(1124,828761848581169285),(1125,1720444885033271358),(1126,1540282755446382614),(1127,1396172513025081391),(1128,1720444882952806462),(1129,8523332619641111781512),(1130,3416421),(1131,1607845547359404080),(1132,9408812373322977894598),(1133,3383639),(1134,3383607),(1135,3416445),(1136,51510160846302823079829717666335080452),(1137,1071984270166614182),(1138,1720444884832018494),(1139,1153061708313116883),(1140,12655038445049581330454),(1141,103374594981762692249214998),(1142,959353042293014660),(1143,1585320401456857105),(1144,1130524467246309524),(1145,1396149973036736534),(1146,1148557009912430812),(1147,12544348973408069525524),(1148,3383679),(1149,815239504021577868),(1150,1040432680804884615),(1151,972894631594459269),(1152,972894631594729605),(1153,13208364209916567396422),(1154,14563606612),(1155,1153058410315186401),(1156,14563606624),(1157,25703686248),(1158,572025880273731639),(1159,1153058408301527209),(1160,3468402264857574031380),(1161,1540340484101824594),(1162,140754603188444),(1163,2892087),(1164,38388006954232195318513696),(1165,38387896242242555669512224),(1166,140204712927452),(1167,9408979025203304399064),(1168,7932847631706153353351),(1169,2941271),(1170,1148519072331514006),(1171,1148519072331612310),(1172,3416405),(1173,1589821251701587988),(1174,15637348452),(1175,15637749860),(1176,828760198038405174),(1177,29319919527919614859411478),(1178,1711436586065633372),(1179,9076843046387410722982),(1180,3514721),(1181,1445708813008764960),(1182,1040450275608510614),(1183,37783433354950489835978772),(1184,1121520016703504534),(1185,115465033918161135642271766),(1186,990910679573217485),(1187,140754603188460),(1188,1148519072331636886),(1189,122060287959175),(1190,1720444884831944759),(1191,1153058408301502633),(1192,4685968442362444513312),(1193,3689754181594427990020),(1194,2629943),(1195,837769048171552933),(1196,135802035544212),(1197,990910679573176468),(1198,886396201694690895436865437737),(1199,1387138925356941332),(1200,139104999932013),(1201,7464798320405253554815960462262304),(1202,945882303675396962261567692846),(1203,38388006954236044078727216),(1204,33249445004553216240173104),(1205,136903694672041),(1206,1855536379099480096),(1207,3320765255823988736044),(1208,7932928714643804070023),(1209,1153058408301519029),(1210,101167217672339),(1211,959366236432547972),(1212,1121531561642492073),(1213,118210855846020),(1214,828761848849703060),(1215,9076626847213796114495),(1216,544965795038658580),(1217,1035925232349929606),(1218,9408695262688423854230),(1219,871579912660238795510364471328),(1220,9335025395928627650708),(1221,121510330744989),(1222,1044953874564694152),(1223,3416373),(1224,1535756613347213332),(1225,25692699239113973116993556),(1226,3137895),(1227,257522057164249056065618214932),(1228,1108004270019068039),(1229,15301812329),(1230,7010591510958125162646),(1231,1531274456545517588),(1232,210560637861920),(1233,8449599694787132596372),(1234,1148557009912398008),(1235,138544975421525),(1236,9445854497302006636713),(1237,9076770979995400429718),(1238,140754468700269),(1239,66524614623264),(1240,38386863152510234679238678),(1241,4464580490782332067860),(1242,544983389372448788),(1243,9187491976833297457287),(1244,3383655),(1245,1720444883154198590),(1246,609133602681357522099328303254),(1247,9076626847212990808115),(1248,139103053660317),(1249,1531270607113969684),(1250,1148554809278390456),(1251,140204712927445),(1252,136901480063109),(1253,911161953914712908273415716905),(1254,22885113960),(1255,15237506058024618049606),(1256,115465033918152339079282710),(1257,7932928714643804045462),(1258,101167352160404),(1259,108211478896886720403791879),(1260,117110136283270),(1261,1396163717401862163),(1262,9076816019291618558130),(1263,972894631258988692),(1264,136901614280758),(1265,136901613240372),(1266,1396185707164614694),(1267,10920927384338698674214),(1268,138554371514540),(1269,628941247698974383220416757902),(1270,1044961022799683748),(1271,29319919527918515347783700),(1272,3449175),(1273,38387896242240905932324934),(1274,9445881522749001547998),(1275,3320765255821304053764),(1276,1031425482020004013),(1277,9298203974172413624516),(1278,10920940888539839766533),(1279,8191210155471317213334),(1280,1396146124410462246),(1281,1031424932129874068),(1282,12618144956902162448454),(1283,139102919516317),(1284,9335097462319832735940),(1285,9335097462319832735908),(1286,9335160511064274591891),(1287,886458763938104537795170590758),(1288,1396149973036736550),(1289,107598235332395619655786537),(1290,38387896215219308503482400),(1291,15680218908594258329636),(1292,1396198901773951014),(1293,99516339626118),(1294,136901479678077),(1295,9224412492627606724791),(1296,89464348038150891925479432),(1297,3514711),(1298,2810167),(1299,15385147574503235821645),(1300,77078245480485829779841196),(1301,828762948898103429),(1302,990909030103941189),(1303,101167352160420),(1304,1040433780048076967),(1305,1121496924677243028),(1306,114860497212369227316109332),(1307,15200680126069894455316),(1308,3023201),(1309,32644834489262066062721056),(1310,138000857333908),(1311,9224371956933029675165),(1312,1148538865957093533),(1313,1333121018595975206),(1314,136904701649080),(1315,1126004372998078621),(1316,4361173682034490242070852326752391),(1317,9335097462319832473764),(1318,1720444882952634419),(1319,13909417040410885677094),(1320,2810165),(1321,9445746397715736682656),(1322,26297162157928486757777430),(1323,6937193211099269804917620864696407),(1324,1148555359906676919),(1325,27808430166958259168346132),(1326,9445881522749001547966),(1327,12618144956902162473030),(1328,1396220891536605206),(1329,841875999259555773766445973557),(1330,1396146124611698710),(1331,1121531562716471480),(1332,8560320698775009263749),(1333,62870636653085369849487502),(1334,9224480046622218576019),(1335,7748456756011550802067),(1336,959367336481177747),(1337,38387896273773801046261808),(1338,990912325283455124),(1339,1013431976379195575),(1340,1720444885033271351),(1341,14093884498192760496183),(1342,31132127499066211769253910),(1343,9445881521099734106337),(1344,115461677079162465094197310),(1345,1013430876867526816),(1346,1657454962383061040),(1348,9224480046622352752787),(1349,1720444882952609847),(1350,13208364209916567248966),(1351,9445872477612233072813),(1352,1720444884832018526),(1353,37783396443445195127889940),(1354,38387453524886736060530736),(1355,544983389372465174),(1356,9445854497301537136824),(1357,1121523316177813670),(1358,8117346603139205333137),(1359,3121509),(1360,74357239914028594649227462),(1361,9076811514592278274246),(1362,1040450275608289427),(1364,1121531562515169464),(1365,1121531562515243192),(1366,9076694401758298259591),(1368,139654017376430),(1369,38387490413869084560539692),(1370,4464580491881843671062),(1371,8781695141208258961583),(1372,1121531562649387192),(1373,101167217918085),(1374,13208422760010325221446),(1375,4464580491881843695638),(1376,4686036011203080994878),(1377,7221082576900328431826064871538724),(1378,828761848245461126),(1379,9076843046387409870919),(1380,990894733097410708),(1381,1035944471051493460),(1382,9076843046387410083975),(1383,124806919266468),(1384,9408884439714383601799),(1385,1022418282630906004),(1386,9408852906269715513494),(1387,8301827554674377605256),(1388,8191210148874247389329),(1389,9076874545743393079471),(1390,77380661434325732129390767),(1391,9076626847213997645974),(1392,76473819184913246393303190),(1393,13208364209916567396390),(1394,8523251547150365401238),(1395,10920940892388331790341),(1396,1747442840008957956),(1397,13577375654783514107952),(1398,9076626847213796245567),(1399,8117310574342186369157),(1400,108203325431501441642864647),(1401,139102985871469),(1402,515036557509085332374604054664),(1403,9664077865),(1404,1071978770998018193),(1405,6494006103054195196039),(1406,74357276694911356073320595),(1407,1108009767241400443),(1408,116558702747783),(1409,1121500773102297223),(1410,314470019275912684102266372134),(1411,9335065929974743187604),(1412,1720444885033402430),(1413,138550680191030),(1414,138553901416550),(1415,4612176960270029594628),(1416,238057085599776),(1417,9445881518899099713708),(1418,626472621691947233152580427924),(1420,3136320334185749331972),(1421,15975348768584749056008),(1422,1032497610029899206783522218052),(1423,130307430383781),(1424,31131979875570177766735876),(1425,9445881522749001416894),(1426,1657456061760471088),(1427,1657456070417514544),(1428,10921224649951651635236),(1429,13208440770560342286377),(1430,224306882363473),(1431,5132014196879385307516004908302481),(1432,15385147564608570695757),(1433,1148555356483788957),(1434,1069618581174700982469275287584),(1435,118209647976595),(1436,14905536726140107472942),(1437,37480722248671019093557292),(1438,4685909893919564873760),(1440,4464580466589988864008),(1441,4464580466589988847624),(1442,136354743525417),(1443,1531277205727518788),(1444,12987079838376621506589),(1445,12987079838376621940768),(1446,49187399129987718660769329979756716038),(1447,911161349451803100959029461020),(1448,9445881522747390746814),(1449,140754467790941),(1450,130307430523052),(1451,1657456061491839024),(1453,10921089541962830520356),(1454,1026918033095172228),(1455,887303695062114436),(1456,120960709206164),(1457,990910129817165981),(1458,9408947481861890392262),(1459,108202698242201285109932073),(1460,108202698242202934377373737),(1461,7969930302377627287687),(1462,9335025395928627847325),(1463,15385052987366054699085),(1464,1148536666665402575),(1465,1139529467276443853),(1466,122609976590540),(1467,14967038156),(1468,13208440771110232670278),(1469,1612358492500041798),(1470,111225012782220763120140325),(1471,1396183508611162150),(1472,421966752096624259329823143097241952206852),(1473,7674638256169058181253),(1474,1657454962383061072),(1475,65893984233300869403254917),(1476,53199119357155448965890183),(1477,1585320401323008032),(1478,13577290084190966644815),(1479,968383331761438748),(1480,13577375654783514107984),(1481,126035128849273411945013284),(1482,9408965508355497582782),(1483,14429642884),(1484,1720444884831576111),(1485,1116992224665829524),(1486,14094708658021262041135),(1488,127008492937429),(1489,3099395315889445421062),(1490,1108007568553975958),(1491,1153061709319749815),(1493,1396146124343336982),(1494,126035128849273411609469005),(1495,13208337187768711176199),(1497,563016480653590596),(1498,544994935452770340),(1499,841829755485587614731245502468),(1500,886471457437845056170932953120),(1501,1396220891536703526),(1502,13134568226422474448964),(1503,13134550210374026240036),(1504,9445872497403442266260),(1505,210015244501051),(1506,881516070503235683983752314957),(1507,130857387729111),(1508,13208413748962577801223),(1509,1153060609606778989),(1510,7748752081750438496603893685411872),(1511,108312969494662),(1512,140204712927389),(1514,127008023158934),(1515,1720480069539807326),(1516,9076766462650871070886),(1517,972895727079120967),(1518,70126110225840184721842312),(1519,972895723387936791),(1520,45199228300413280565343183557747605510),(1521,1720444884026376251),(1522,623989487689483388551901184148),(1523,1044953874094424145),(1524,8458074317540998078810788578082822),(1525,1139515171880190109),(1527,4648863265240792809516),(1528,972895731106373767),(1530,1139540462862188716),(1531,972895730703843460),(1532,37783433336941040001228877),(1534,1720506457818873950),(1535,7261652348774667755357265938145318),(1536,999917878961037335),(1537,8560329700476840444040),(1538,77078356174455570743861416),(1539,9261373541367982907558),(1540,2941239),(1541,1824027674583752780),(1542,1783495277937418316),(1543,1121517267924459668),(1544,1400689310483333182),(1545,1720506457818644542),(1546,1860056473481756734),(1547,1148536114828992690),(1548,140204713124076),(1549,1148536114828992693),(1550,62870046276205269243494536),(1551,1032519071120181536661388828740),(1552,13577366645385034596400),(1553,12987070831177568526368),(1554,609136625549340423124380074134),(1555,119861197504711),(1556,118211795656837),(1557,1711436585126035547),(1558,1108004270019068111),(1559,8560262141533486194824),(1560,4464566959640202780692),(1561,609136625549358428175966994566),(1562,1044953874766020741),(1563,70126110225840185393381574),(1564,226503556464672),(1565,7969952822025031950483),(1566,77380661420849021262217422),(1567,77380661434351023514378446),(1568,118211661054084),(1569,1720444885033402462),(1570,8117490718327281189009),(1571,959367887847833757),(1572,2941249),(1573,5172640921850745383663522934030374),(1574,139654017458350),(1575,544988887534764064),(1576,1468220762757849127),(1577,11437445226701466550279),(1578,13208337187768711651407),(1579,7674638256168252850309),(1580,1148538315999994054),(1581,4464580493531446640672),(1582,1153045214162182304),(1583,1724945734069534770),(1584,38388006945228844958466096),(1585,9335174032859279851704),(1586,1153061709319348389),(1587,9335065929974743072916),(1588,1914090322020597840),(1589,1927610466885681214),(1590,1914090321751965744),(1591,13577290084191100600337),(1592,3984965147614997905425),(1593,1720444883556876350),(1594,33249297399069380650074144),(1595,70126147029240945290018964),(1596,3689691126247949647876),(1597,8376949631491195938415345142317100),(1598,1153058409375654072),(1599,1544804498559189054),(1600,27649843304),(1601,1062977070912282788),(1602,1121526065091354820),(1603,9076770979996407218326),(1604,75263749797764388233715860),(1605,609136019573626447386241253544),(1606,855785096552300583),(1607,1121527164602982497),(1608,1153058409308528824),(1609,115465033918152339079438415),(1610,12654961887705280823366),(1611,272378244514564324466885181462),(1612,8265136760400524206236),(1613,125908847091925),(1614,1121531562716487864),(1615,136904567349432),(1616,1148557009912316094),(1617,136904701567160),(1618,1031448024491663570),(1619,1153060608667295957),(1620,1616862093402554430),(1621,7969961830873688367239),(1622,9076626847213796245639),(1623,1657385142991847441),(1624,1603340847884836900),(1626,3088695),(1627,554009278781251606),(1628,9224493560170953719986),(1629,990910679573217413),(1630,544986138151632964),(1631,12987079838376353505309),(1632,8818543570815791923350),(1633,77380661294717441678770326),(1634,990910679572783237),(1635,1148545463832297679),(1636,1071984270166999255),(1638,1031443076219551892),(1639,8523368657784919343254),(1640,9445872502353392214173),(1641,1153061708313141438),(1642,8560329700476840345736),(1643,1139548160517644445),(1644,140202833322108),(1645,1062977070777933988),(1646,267426484283635801780595769380),(1647,38386973832974677473476640),(1648,1139548161390157981),(1649,257522057164172478927826354196),(1650,9076770979996205965462),(1651,1121518367436087446),(1652,1153058409375654104),(1653,140754200355032),(1654,15348159470078624301064),(1655,1441205211233591313),(1656,1544804499565822007),(1657,1148554809748234456),(1658,1153058410315161816),(1659,1720444884832075831),(1660,1153058409308528856),(1661,136903627808903),(1662,130307430326444),(1663,1121518367436087431),(1664,9187519004480523124904),(1665,9076798001593970114695),(1666,76775608134150059854250120),(1667,9445746397716005191837),(1668,1396185707164614678),(1669,1396185707164639254),(1670,9445746396616224137297),(1671,77380661420850670529659086),(1672,1950128461331185702),(1673,1616862088905768998),(1674,139102651064525),(1675,118761685901447),(1676,1112516666679009444),(1677,15385134050509878386741),(1678,15101255815),(1679,8302034753247350726816),(1680,1031445275444158612),(1681,990910679572709523),(1682,16913375373),(1683,1044962122512498852),(1684,8302025743848535875744),(1685,1153061706366836926),(1686,8117490718327281238161),(1687,9187586561223779877033),(1688,1657385142991847465),(1689,1914090322020401200),(1690,38387453493361538668937248),(1691,9187519006129790566568),(1692,8560118009301034106919),(1693,70126220762165797121491079),(1694,4464580490782197825604),(1696,9076798003793396162710),(1697,70126220762173494038659208),(1698,111230510583068041207742512),(1699,1148518522240155798),(1700,7932955736241568268438),(1701,9335065929974743187652),(1702,8523224525002509721750),(1703,2454429081983174834108044901842965),(1704,100617462030484),(1705,25233924197),(1706,8560118005452542083205),(1707,8523224517305122979973),(1708,7969952820925654245509),(1709,71637415128356456358346950),(1710,1022658469774725570909608132612),(1711,8523395679932774531204),(1712,10921089541962830520358),(1713,139654017433777),(1714,1031427131354554537),(1715,103367843513969610435764303),(1716,8523251547150365376678),(1717,1837528577726980174),(1718,100617462030500),(1719,9445854497302006997205),(1720,7261830578286269596025549368918022),(1721,1040457421293019305),(1722,948300457214053257685785829461),(1723,1842018980395655174),(1724,8744693534779314937998),(1725,307039356430458420304583819268),(1726,15101280465),(1727,1013428677710069965),(1728,16040902799),(1729,13909236889828251287559),(1730,1468229559052197894),(1731,115465033918153988346667030),(1732,13134568224772870971428),(1733,312047956284874770178542230684041802311858688381468676),(1734,1139547611433017528),(1735,140204444491960),(1736,105011481018400),(1737,70124486754712069675851909),(1738,42374213577183543791396743290506854422),(1739,950360688592978068),(1740,9335097462319832539309),(1741,125908511531156),(1742,111234163051921927255629841),(1743,1153061705090981983),(1744,631423777755100336306609701014),(1745,1720497661725851751),(1746,14093884498193163231319),(1747,99517815898244),(1748,1013431976379072662),(1749,1031445275242807444),(1750,9076843046387410346119),(1751,25233924137),(1752,8560320698774741164228),(1753,1121523865061089449),(1754,130307430383757),(1755,15906668685),(1756,1585320400853245984),(1757,140754199961769),(1758,1130524467044843668),(1759,2941237),(1760,1153060609606721693),(1761,9445881507354093748384),(1762,307037240588872628475169177628),(1763,1126004372998119581),(1764,138554371711148),(1765,1616862093402497118),(1766,13208413752811003355174),(1767,1837521980522930254),(1768,9445872501803636400285),(1769,8744783632610385698964),(1770,77380587534779236272545940),(1771,71951727107388618047669606339116867622),(1772,11363649242107861958661),(1773,9408979023553500029150),(1774,1153058409375260841),(1775,68917073743751320328970388),(1776,140754468692125),(1777,140754468577477),(1778,170428262178854),(1779,9408979012556504359090),(1780,4649011904371877331020),(1781,13134550210374361784388),(1782,8117526774614909689990),(1783,9408839397120100843670),(1786,1396163716931960851),(1787,13503584176538181550119),(1788,1918587496001439842308),(1790,9408884439712303276198),(1791,77078245480481981489201327),(1792,9408979025203304448222),(1793,26296165952668867930267652),(1794,1139548160517742749),(1795,1657381842846081063),(1796,1032535084037082625523725967380),(1797,93702007797182400056147986),(1798,999917878961578119),(1799,7220795340957158942497085518626852),(1800,1040455223679320279),(1801,1720444884026613847),(1802,8302034716959037333646),(1803,115457101791187840623108118),(1804,3763487110841554223108),(1805,38386900045993434027507756),(1806,1148557008301703351),(1807,1022438075987951764),(1808,1585320401457225760),(1809,1121522215793647785),(1810,119311306784854),(1811,75264192533139553281425462),(1812,30829305680793252013326340),(1813,191870819483724),(1814,136903760986196),(1815,9076870067985376010409),(1816,4685936921015491215398),(1817,81073589989720068),(1818,17531416839961858464342022),(1819,1148557009912447198),(1820,14093884489945752133694),(1821,29319808824936074953621524),(1822,14093884489946423287870),(1823,136905774579814),(1824,1022632168259496368033604354070),(1825,999917878961954963),(1826,1126029655725023317),(1827,11363649242107862130708),(1828,8523224521153615020178),(1829,8560118009301034123397),(1830,1071983716921057446),(1831,8744747577974843482260),(1832,8560329705974398263431),(1833,1918587497101152796676),(1834,1783478785128718412),(1835,9187334333253415149718),(1836,1071983720276615337),(1837,3763541157889266212870),(1838,11437445230550093045801),(1839,222855504085979446974875844612),(1840,1720444885033345086),(1841,4686036001307274756144),(1842,37782953658532082909397038),(1843,38387195256937462955900969),(1844,56829324605287432133439569433671221335),(1845,12617996332616565317651),(1846,56494056017969720086927536568496480277),(1847,108312298430598),(1849,1121531562716569784),(1850,1531345375045763140),(1851,9076653869361651949734),(1852,33551491928951996283306028),(1853,887277854189723746),(1854,1603338648727339053),(1855,33551012259561783922475052),(1856,27447959598),(1857,4612091385279905480750),(1859,97318457409577),(1860,161082346160172),(1861,17531343052985563626119172),(1862,1711436585126027349),(1863,135802035544228),(1864,3136189716049103593478),(1865,257522057127387092016683155488),(1866,1531274456680013892),(1867,13245334270802591015013),(1868,4021845121114304888878),(1869,1531339877957410836),(1870,810742502202318997),(1871,1531292598890307652),(1873,107598235323386772274356229),(1874,210015244632123),(1875,143617668984422448746939432964),(1876,1657384043480219689),(1877,1711436585126060123),(1878,9076653868811761819798),(1879,1720444885033345118),(1880,15054128484548451450912),(1881,887275652884635668),(1882,145689183371308),(1883,8302034753247149424800),(1884,1787968085936906244),(1885,30829748429675369062522886),(1886,1130533264413204676),(1887,13909408048608015351885),(1888,572025880273805374),(1890,222109872152620),(1891,945894393560854487196821405758),(1892,115465624213968196416880702),(1893,108203325431501441643225095),(1894,14905541235233198940177),(1895,15089679871965743341574),(1896,13208620918393929523270),(1897,13208422760010325221414),(1898,115465624213968196417077286),(1900,14647106637931078631428),(1901,767548818549701475573201682436),(1902,14647097629632178044934),(1903,1657384043480211527),(1904,14905424107008606674981),(1905,250091091644622525645348741157),(1907,1657381843852976176),(1908,21103948862167824704160484354383069188),(1909,421999322016010305014080302859259090272277),(1911,69293473521491089466293718476896329776),(1913,76473302878739515617616004),(1914,140204712927415),(1916,421999318993973369169251845982638137581586),(1918,9408979023552627589310),(1919,1711436585126035507),(1920,13577366645383625285680),(1922,69521425837986203972141206),(1923,122115601665567492397457452),(1924,53803323994527483543601180),(1925,319785261900906500),(1926,37480242601799905253621788),(1927,841829452995864751357164568580),(1928,846849518089057877544720277510),(1929,980554909204157112351554445344),(1932,58487999436076023557252785735270023174),(1933,69277554835484),(1934,9076843046387410583591),(1935,115461750888668850079776862),(1937,9408695262138332397718),(1940,10773389486384832880644),(1941,2089311044680134223620899460161575),(1942,4259864303160851766532630827468783092450246660),(1943,6003848288856504240121924827627524),(1944,846779399838063845499870527492),(1945,123324527485173324740878398),(1946,126045569810015116986081365),(1947,1720444882952544289),(1948,13577366645385034588231),(1949,631424986976103888759909777558),(1950,631424986976103888759440015510),(1951,7748194936498446184284071316201476),(1952,63473212971787544124152450113423786012),(1953,1720444882952634415),(1954,3136266277794537988117),(1955,7305658333200229924999),(1956,9335079391288017813558),(1957,13429788191944442880044),(1958,1783494178157273166),(1959,243207025671061508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2154002846f03ed 0x189440687f5014a 0x392002c08b098a 0xf8c1ff831d0636) (w 0x201c494803b0116 0x3920fbc0050c4a 0xec04583e3063a 0x3960fb847d000a)) (q (w 0x100c7758df71a61 0x1c9436e87eb01ca 0x120427a847d1b9e 0x12fc002818103ee) (w 0x22c1f184c3098a 0x2044387873d0406 0x20343fa88071252 0x29442a40058c4a))) (q (q (w 0x1439f884c81cb 0x14a4754418181ca 0x3b3435383d10ec2 0x213458a8841017a) (w 0x1c3c28f861d108a 0x1fd440288db1022 0x1c943bb831d101a 0xc6c265871f0efe)) (q (w 0x60442a84c907fe 0x201c49484010176 0x1401d83e30c4a 0x6b40458203014a) (w 0x8bc777810a83ef 0x2dbc1c48ea88217 0x42c045424b9e1a 0x20343fa88070076)))) (q (q (q (w 0x29401d824b0c4a 0x189440687f5100e 0x132c0fb8453000a 0x1eaa085c1810116) (w 0x133417982ef039e 0x100c2f68e030502 0xc6c5e2815902a6 0x80c1f18f0d177e)) (q (w 0x204439e80a50076 0x189440388d51252 0x22c229810b000a 0x16c42b088508303) (w 0x7de59186890c22 0xc0c0eb8c651735 0x215c34881f70616 0x80c30e8845109a))) (q (q (w 0x26e401d808b097a 0x3940858005100a 0x24a41f184010176 0x3960d68625100e) (w 0x272a0fbc6ad1dc1 0x1b3c0c0424b8916 0x394312880d0fea 0x1fd4002824b0116)) (q (w 0x18940728453101a 0x397c77440e58116 0x132401d831d0636 0xbd44ed808b0996) (w 0x1894408873d01ca 0x6c5df41818216 0x3be40878f0d1c06 0x276c0c083ff0806))))) (q (q (q (q (w 0x39426484cb05ea 0x24a446a80050216 0x2044403873d0e1e 0x80c04583e30c4a) (w 0x210c002c0a50076 0x22e03383628077 0x201a052c49906f1 0x3962cb861f02c6)) (q (w 0x2e32085c2411b05 0x165c7558de9074a 0x6060858d7682c7 0x203c49c8db912a5) (w 0x5b413a42038c3e 0xae61c285da8497 0x14b21d7c16f0389 0x151c37d45198a2e))) (q (q (w 0x151e18581d68a47 0x6022d1cecb10a1 0x211c422818187c6 0x1a9c0718baa8c8b) (w 0x195e17989db135e 0xdca363c2e10e31 0x12fc261837d0c8a 0x1b3e32e88548c8b)) (q (w 0x195c363c2d10d8d 0x2840718f188db3 0xc444ed46db884a 0x7472a86d7018e) (w 0x1ac01946d78282 0x21ec16e88908dbb 0x195c36388808de3 0x204439e86f10302)))) (q (q (q (w 0x201c49483ff003a 0x195e4d983e30c3e 0x32da363c1810dad 0x380c37bca270622) (w 0xffc00e88810df3 0x1b6238bc3e31252 0x1c9442a88470dae 0x7425f84c31caa)) (q (w 0x1c761f1892907fe 0x92e18d824b109d 0x2ec12589d50e39 0x24a41ff88110e7a) (w 0x26cc1f1861f100e 0x31da125c25d0076 0x1bc2390c16d0b22 0x92c36746c78d8e))) (q (q (w 0x1c9e16e88548497 0x215442381410df1 0x97438e837d0a0a 0x203c49c88110e7a) (w 0x201c49483ff003a 0x1be64d983e30c3e 0xdcc39286c70cad 0x1cf425f84c31caa)) (q (w 0x201c49483ff1022 0x1be44d983e30c3e 0x1fd418a87e28caf 0x1b1e30f8181101a) (w 0x141437881410e2e 0x130c37c865706fa 0xffc4078939097e 0xf8c30f88071252)))))) (q (q (q (q (q (w 0xa9c01d46579366 0x1b3c32b824b0de3 0x396072884e8497 0xa1232bc303148d) (w 0x1b5402086d105e6 0x1dca063c0c71bf2 0xbcc29085490e36 0x28c4ed8df50ef2)) (q (w 0xb8c7018425018e 0x37a422d8eab05c2 0x1ea43d186d88147 0xb8c70184cd0dee) (w 0xffc1b7836d003a 0xc82063c3e31252 0x38c34f875d02c6 0x237c1d484250142))) (q (q (w 0x20343fa880511b6 0x201c49483ff003a 0x28c4d983e30c3e 0x1cf412e824b108e) (w 0x7440288db1022 0x26cc1f1892907fe 0x187c40388df05a2 0x9cc301853c8147)) (q (w 0x222c437816d0b22 0x14051831b018e 0x26cc05d825d0496 0xffc18c88110e7a) (w 0xf8c30f88071252 0x31e2c28d268147 0x2152125c3371e59 0x642051c65d0146)))) (q (q (q (w 0xb6438c445b8a92 0x28c42a46d9859a 0xec50180e48147 0x28c37889b30176) (w 0x232400740a38d9e 0x93c49380ef01d2 0x28e051885481cb 0x19c37bcd9d106d)) (q (w 0x1b5c62d83c506c6 0x215c323825d0666 0x12fc22786db0632 0x187420c84f30986) (w 0x16544a346db84ba 0xe941d685db0df3 0x129c1bc47178d22 0x376c2e186650e3b))) (q (q (w 0x7840af475d8c22 0x1a7c37786f90a5a 0x97400285171d96 0x7440289b911aa) (w 0x24a420080bd07fe 0x1be61f18625100e 0x18440208a611645 0x1d723b1c8511c32)) (q (w 0x21423aec6910c8e 0x37a4228875d0df2 0x213478d86910e2e 0x195425e83fb0db6) (w 0x1cf442b803b0146 0x24e440288db1022 0x100440687f5101e 0x201c49483ff0636))))) (q (q (q (q (w 0x1b6e42383e30c4a 0xe1414083130bc5 0x380c13986d7047e 0x974101814109f2) (w 0xec36d884f02da 0x20343fa88110e7a 0xffc200801d0176 0x211c31288071252)) (q (w 0x80e25f84c307c6 0x1cf425e824b0ec5 0x7440288f91022 0x201c49483ff0802) (w 0x213434883e30c4a 0x92e20f88570146 0x1d74428833718f1 0x12f4125836f08a2))) (q (q (w 0x100400e88570146 0x1894403892907fe 0x2c4a125c84d07c6 0x16a41bc8ddb0b92) (w 0x9cc33184a70bf2 0xdbe3488647123a 0x1a9c3d484cd08a2 0x12f4125842501c6)) (q (w 0x7405d880511b6 0x3c6c05e8857109a 0x213c0b683ff0406 0x28c32a803b0db6) (w 0x189440389290802 0x1692125c3e3108e 0x176c11580e30f42 0xe941d68ee7084a)))) (q (q (q (w 0x2f4125836d0752 0xffc00e82031e36 0x24a446d87f50802 0x18944038805101a) (w 0x28c32a83e3108e 0x2ec6a842038db6 0x80c01d89b30497 0x1ec086808c8407)) (q (w 0x4e203dc8170466 0x184418186891b02 0x330a046cb1303ae 0x1b1c422410d8616) (w 0x130c25f86450a0a 0x211c1ff880f1272 0x189440389290802 0x30c422464587c6))) (q (q (w 0x21345e886c79082 0x100442b86450daf 0x80c31288071252 0x16b2322c0a307c6) (w 0x48c333806d00de 0xf5419f88d28db7 0x18441858dfe8df3 0x236086808c8e2f)) (q (w 0x51c62d83cf106d 0x1d41bc410d827a 0x47407e80ff03ae 0x1c5c2e189c10246) (w 0xf1415c47638c8e 0xcdc0328363000e 0x3a4212800f0666 0x360409c80df01de))))))) (q (q (q (q (q (q (w 0x16c4086876310a2 0x113c42283090d1a 0x10641fd803b0d8e 0x191c13b84bd0c3a) (w 0x2ec25f84f30c2a 0x1fd440288db1366 0x24a41ff8319101a 0x4361f1861f100e)) (q (w 0x2d5a15cc6d71365 0x392c11e83c5043a 0x1b5e0ce858b11a6 0x80c051810d0571) (w 0x9fa051c8570c8a 0x91c17785c10a46 0x8ac2ca871b0bb6 0x211c4b186670446))) (q (q (w 0x11bc1f188550c8e 0x201427b84f508fe 0x203c49c88110e7a 0x373c30f880d0fea) (w 0x114c26187250fd6 0x2102086c0a308fa 0x120401d80e581ca 0x43608686f10146)) (q (w 0xc943008a4106f1 0x5b42c8853f0a76 0x58c2ed884f0b2a 0xe941d0803b08de) (w 0x1fd440388df075a 0x114c6f48625101a 0x215442080a30912 0x58c246885482c7)))) (q (q (q (w 0x195478d41638146 0x1654634880c8407 0x213434886610c4a 0x122c6f483a5075a) (w 0x28c229846f0406 0x43608681630c8e 0x31a0b1c5970a61 0x434422420382da)) (q (w 0xae60358122821b 0x2132245c0810125 0x89a291c0a308fe 0x7c35389db057a) (w 0x9040c082650806 0x1cf440783e30216 0x201c49488110d76 0x16c465742bd8dd6))) (q (q (w 0x191c41b868d0a63 0x12f442a8309028e 0x185440687f509ea 0x130c6e782bd108e) (w 0x120430f847d1caa 0x191608680a308a6 0x16c43b185a303bd 0x215418486470d1a)) (q (w 0x13d425e80bb1aee 0x20343fa88051372 0x373c15e88470c2a 0x187c23e8e550986) (w 0x43405184530902 0x90c70745a38c8a 0x14a4290822304ca 0x16c40ef85db0bc2))))) (q (q (q (q (w 0x215432383090d1a 0x130c25e83e30806 0x235449488110d76 0x187c40687f5100e) (w 0x168c36341df8c2a 0x373c15e884703be 0x13d423e861f1caa 0x28c22984c30902)) (q (w 0x148c426810d04ba 0x9141668d8a83bf 0x100c18e85170d4e 0x3f40eb45219252) (w 0x148e091811d00da 0xe0c3d88d770805 0x13362298de9099a 0x8843d282bd0f3d))) (q (q (w 0xf8c0858453099a 0x27215ec8071252 0xde403a806107ae 0x1f404081d7001e) (w 0x20dc07e80fb01fe 0x8cc09c8135043a 0xe8425e83091dce 0x37c42088470292)) (q (w 0x187c4068a970fea 0x13cc2298de90752 0x28c244803b03be 0x133639f885480eb) (w 0x77a03ac1df00ea 0x28c03a848d099a 0x168e16e810c80eb 0xaf222dc45b0ff9)))) (q (q (q (w 0x77c27980a30b46 0x77e08680750c42 0x1bbc3fe852502c1 0x89c358869f0efa) (w 0x7c169810705ca 0x30c246895f0806 0x203c35d892903be 0x9044088807100a)) (q (w 0x43403a86210216 0x28c229800507c6 0x28e0b68d6c80eb 0x41e18282ff03ad) (w 0x215a086c5171ae1 0x74785407580ea 0x24a446d83ff0842 0x26cc40388050142))) (q (q (w 0x77e1f1861f157e 0x211c37880e5108d 0x77c240803b108a 0x3a4437a40e580ea) (w 0x201446d8421007e 0x77e55f83e30c4e 0x108401f8e911365 0xf8c313880511b6)) (q (w 0x14844974227957e 0x26d418c8e5b06c2 0xf141d18dcf1aee 0x106422785031e26) (w 0xccc27983fb0c3a 0x11f423883e30842 0x199c2d58b86857b 0x66c11b8a41001e)))))) (q (q (q (q (q (w 0x249440a860504ae 0x211c18486471262 0x16445be884e85a7 0xb9618c806706ce) (w 0x6fc132823f1a8d 0xc54033836705ca 0xb4c74889b50632 0x4f427d8143106e)) (q (w 0x2104113846f057a 0x113c01d884710aa 0x13cc1fd861d0832 0x24e440886bb01be) (w 0xe6c40687f5101e 0xfc19988071252 0x189c40288db0842 0x3940ef8abf07c6))) (q (q (w 0x5046a740e580ea 0x6fe1f1840109fe 0xde427785c915f1 0xe7407e80ff03ae) (w 0x2ec091811d1c9e 0x2154323846f0cce 0x1204420814708fe 0xc746ae877683bf)) (q (w 0x213c42885b50a96 0xf142c8858b0bb6 0xc64033836306ce 0x165441b81df136a) (w 0x215432386671b3a 0x11bc238847f08fa 0x1064227803b037e 0x1cf427983fb0c3a)))) (q (q (q (w 0x24e440389291022 0xccc40687f5101e 0x189440288db0842 0x6fe03a83e301ca) (w 0x50c1e2808b106d 0xffc27f84fd0632 0x187420c844f07c6 0x22e19984f307f6)) (q (w 0x26340efca7506f1 0x230c428858b00ce 0x2ec0c08dcf0742 0x187420c844f07c6) (w 0x201446d84f307f6 0xb92113c46f0666 0x89c4af89b5062a 0x4f427d8143106e))) (q (q (w 0x2104045847f057a 0x108419981bf05b6 0x24a446d89390fea 0x203c40680e30d76) (w 0x2afc4088807100a 0xec22780e50c4a 0x18741f1841907f6 0x35b2045c4f300ea)) (q (w 0x21402940e582ca 0x393c3334085832e 0x89e0a188ee837f 0x211a15ecf450841) (w 0xb4e55f80df1292 0x2102172c39106c9 0x1d416942ff9436 0x1bc442342d3908a))))) (q (q (q (q (w 0x3d32169c2d3108a 0x113e18e86a71e72 0x353a229c46f1239 0x201c494840105c6) (w 0xd92290c3e30c4a 0x3ec1c8800f00be 0x3494727811b0b5e 0x14ea08dc5910a7e)) (q (w 0x48c1398d250c06 0x58c427816d0b22 0x2ec1fe8e530036 0x21040a48655108a) (w 0xd922d1c46f091a 0xbfc520805f1afa 0x4429e811b0c02 0x213c787859102da))) (q (q (w 0x168c2018319089e 0x11bc24688410292 0x211401d86550a42 0x235449480e301c2) (w 0x2afc40687f5100e 0x1084199808b109a 0xb4c312880511b6 0x20da08dc07507c6)) (q (w 0x1ee09e814b00f6 0x16545da836f109d 0x7640b2894702be 0xe8402c807b011a) (w 0x129c3ae837910a2 0x1b04377891d092e 0x1a9c351869f0d92 0xf8c20080bb0182)))) (q (q (q (w 0x2044366803b000a 0x138431288071252 0x3c6c2298691108a 0x38406f811b10aa) (w 0xb4c4268abf01c6 0x3a03ac08b00ea 0x288c210407b84ae 0x22e045884c811b)) (q (w 0x46e40288db0579 0x1d2169c4530801 0xb6c4208cd905ba 0x51203ac0750116) (w 0xc744fb408b811e 0x5161d085ce811f 0x353203ac07510ad 0x88c4d7436f849e))) (q (q (w 0x2b240eb444f85e6 0x1fda2d1c1f50a43 0x19162c58d4d0c06 0x3a3a360c19d1ad1) (w 0x66c3f246c982ca 0x19bc17d845a8dd7 0x75a22dc2810506 0x8040c846f58c96)) (q (w 0x1dee3b6833a8e7f 0x1040c8c1910e02 0x385c142854b0402 0x23e446d83e3084a) (w 0x1cf417a84cb100a 0x1403a861f1022 0x152c10081908efb 0xbd433c8a4f0756)))))))) (q (q (q (q (q (q (q (w 0x108401f88f9000a 0x187c40288db07c6 0x3a0c8c075157e 0x1314426477f81de) (w 0x2b5a3d0c0750f3f 0x1e8e0338081046a 0x211a3d2c0e9001d 0x4323d3c03b1aa2)) (q (w 0x43642788511792 0x9ca3d4c163109d 0x39843ba87fd047e 0x6c3d4851f02da) (w 0x23e446a83e3003a 0x3cd4358803b100a 0x38c39e82f513b6 0x18e451387250efa))) (q (q (w 0x201c3d384cb0992 0x1dd603a861f1022 0x164429e851b10a1 0xc744278e6102da) (w 0x1ac43ba84030632 0x201c49483e31e6a 0x276c01d880511f2 0x187c408873d05ea)) (q (w 0x1e9c3be80e300ea 0x146c5c888508eeb 0x213c0b685910a7a 0xdcc18d837d070a) (w 0x1ea618c801d0d62 0xd0402f80850585 0x3ec1bc800f010e 0xdec008811d01fe)))) (q (q (q (w 0x21047868e030292 0x1ea41ff846f08f2 0x201c494866b07c6 0x12f401d880d0fea) (w 0x1e8426584c9098a 0x1cf417a89db04ee 0x38c06f861f1022 0x1e9c3be877500ea)) (q (w 0x146c5bc8850810f 0x5b42c8853d0a2a 0xdcc358831d109e 0x26cc20183190706) (w 0x1df420f80e3010e 0xf8c3d382f513b6 0x201c49488110e7a 0xec30f88051372))) (q (q (w 0x21e03a84cb0992 0x3bc08386c90541 0x93c37886eb0336 0x2ec549884705fe) (w 0x27c55d80da88f3 0x1b26423824f0d62 0x162c0548d9301b5 0xdca3bac645033a)) (q (w 0x28c42746c98d92 0xcdc42847a1863a 0x132c26486c90eea 0xfec2128333108e) (w 0x211c3d088db07c6 0x3534051810c8d93 0x1bc436480df083e 0x26e40028847049e))))) (q (q (q (q (w 0x132c26487250e02 0x11e4786810500ea 0x26cc1c184c5100a 0x2ec20184cb0992) (w 0x187c403892907c6 0x19b413d410d80ea 0x146c428854d0aa2 0x16440b6853d0a2a)) (q (w 0x38c358831d109e 0xbd43be89db083e 0xc641c18373021a 0x21c05d89b30806) (w 0x24a4408873d07c6 0x187c40289b9100e 0x1d426584c90076 0x2144378836e810f))) (q (q (w 0x92c201410d908e 0x187c403892907c6 0x24a428b8bc484f7 0x9ec423447991aa) (w 0x747a7427b8076 0x236c1f18421007e 0x9ec55f861f100a 0xf8c7984551810e)) (q (w 0x211a336c80511b6 0x2afc336803b0f42 0x19b613d861f010e 0x1bc479f8801108d) (w 0x19b40018847021a 0x37c01d88f91372 0x201446d83e30842 0xe0c0438abf0c3e)))) (q (q (q (w 0x9ec03a85511366 0x38ba043c0870322 0x43630c8d731562 0xb74043c0871089) (w 0x213c28a8bc484f7 0x6742c58e590abe 0x16c42d988510c32 0x3c341c4837f0bb6)) (q (w 0x23543fa84030186 0x187c403880d1252 0x1324262808707c6 0x34f413d80750996) (w 0x154601d884707c6 0x19b608389ff03ad 0x21a364c5bb0bb9 0x13141c18f0d05b6))) (q (q (w 0x1bc603a84cb0992 0x21423bac27b0aa2 0x176c2d885b31cb2 0xc6c1be8385109e) (w 0x20dc1e285308efb 0x19415c8365047a 0x3a4212800f0666 0xae62c5819d01be)) (q (w 0x180c15281bf020d 0xc1466041bf8bf6 0x14c63fb855f1562 0x6742c582b9037e) (w 0x254c76588510c32 0x13243358007006a 0x236c2a883190996 0x20343fa88051372)))))) (q (q (q (q (q (w 0x52406280bb0c4a 0x215412e86c70956 0xf8c4d9884d04f6 0x12f403a84c50eea) (w 0x20343fa877d010e 0x211c2a880750c4a 0x1a9c7a640078076 0x100c1ff80bf018a)) (q (w 0x236c15e84028077 0x2afc40388051252 0x1c04383e30c3e 0x3b54110833a8573) (w 0x3b1471a876d0ede 0xb6c7a082f705b2 0x21c03a80051786 0x23e44dc84f30706))) (q (q (w 0x201446d8421007e 0x1c55f83e30c3e 0x2142110c2b904f6 0x9ee0be819d1b9a) (w 0xb647628ab30cf1 0xaf619a83830e4a 0xeac28183110cf1 0x11c415e8e5b0746)) (q (w 0xfc1c18bc3109a 0x23e446683e30842 0x201446d880f1272 0xae411080870c3e) (w 0x1dda110c075000e 0x2afa15cc18f0dfe 0x1004003861f0236 0x21c11083e3139a)))) (q (q (q (w 0x9940f08160800f 0x1de42a4833a8237 0xa04380866f0eda 0x132c20f845b0506) (w 0x7fc04589ae8443 0x22e36c82f5173a 0xe2c37686bf00b2 0x1a9c34f86ad06fe)) (q (w 0x100c01d80c51e1a 0x23e440389290d9a 0x204416d873d100a 0x1bc201dc2410c42) (w 0x132c264803b05aa 0x1cf4110842501c2 0x90408588071022 0x201446d800500ea))) (q (q (w 0x1c1f180870c42 0x284439f86788077 0xaf626a83788443 0x64403a84c50075) (w 0x904045403b800e 0xdcc02c838706fa 0x1426284c90996 0x1cf440288f90d9a)) (q (w 0x30c1ff80751022 0x1a9c37686ad0302 0x42c062869f0d7e 0xf8c01d8401017e) (w 0x1c31088071252 0x160038191010e 0xe0c00f852518f1 0x39ca003c40304ca))))) (q (q (q (q (w 0x2ac42af403b8b26 0x1d6226890e80b3 0x349401940878d26 0x28e42f0408b8a7e) (w 0x6466a888448303 0x218a16ac00510a5 0x2ac21c3c48d08fe 0x393414d838b842e)) (q (w 0xe8e0ce86451a9a 0x41a22dc3831e19 0x120449540e581ca 0x1dfa2a8c3e3197e) (w 0x19164ea80cb01a2 0xb5432280e50d15 0x2a44e480da81cb 0x39416a83fb13aa))) (q (q (w 0x396171884081b7 0x14740eb8afd001d 0x272412d80a302ca 0x2b7c150819b04de) (w 0x183c06d836f0d16 0x4da06dc24f05aa 0x1c408c46459b02 0x1bc62c98d548ddb)) (q (w 0x1fda39fc68f1229 0xa6c2c488e30716 0xe2e30782a10c06 0x292a06dc0db1089) (w 0xa9c43f477582d2 0x36e00280db0556 0x1dde2628cf11199 0x2cca3bec99515c5)))) (q (q (q (w 0x301a3d0c1d70f12 0x18442c587170b8a 0xc6c78647a78332 0x23545e28f328f53) (w 0x1ed42f286b11252 0x35d435c86770182 0x154465f8b3d098a 0x50424083e305ea)) (q (w 0x131447488cc8f57 0x16e02d8b888f63 0x75a3f1c5b31579 0x162c69d47e59496) (w 0x162c1a38bdc9003 0x359456787e4902b 0x1f960e281c90412 0x205e2c485c50aad))) (q (q (w 0x230c1b989d70d61 0x14f44f4853a90df 0x21fe3ac87fa90f7 0x22062b285ad1831) (w 0x157a3e7c7cf0a5d 0x1f92477c6750b62 0x2e6436447e582da 0x153c13c8674921f)) (q (w 0x1f1c4dc88f90ffa 0x9e628b85b31962 0x34ba495c7350501 0x76c2ee492f8c16) (w 0x8740a78d389263 0x259c13c854f1293 0x145c2cb8e9705ea 0x215c42886390b66))))))) (q (q (q (q (q (q (w 0x9e6423884f10aa 0xa1e19b818d050d 0x19041238c5f17c5 0xa042f4867492a7) (w 0x9e24c6c73d11f2 0x21c52280750d2a 0xb542c980db07c6 0x386418e8b1c810f)) (q (w 0x6f453c83ab105a 0x38c07084c508fe 0x2fa20dec47f04c2 0x16fc53c882d05a2) (w 0x98407080e3037a 0x211c1f18777098a 0x215423f884f01b6 0x75a0dec087109a))) (q (q (w 0x180c128881712fa 0x17c400426184de 0x53c17182ff04f3 0x17943c587cd0a5a) (w 0x98405d893f0802 0x9862cb847f07c6 0x75a3bbc0bb04e9 0x25bc128880183ea)) (q (w 0x24d431d82e104de 0xc6c461876b104a 0x1f3c3c987c70f9a 0x53c0b28b931962) (w 0x211c1f180bb0eee 0x214428b859708fe 0x1dae06d82d504c2 0x1c8c17186e901f1)))) (q (q (q (w 0x21bc46180e1014e 0x236c4dc831b063a 0x1f2c31d863d0f1e 0x24fc2008a370bde) (w 0x98442885170ed6 0x11fc0de88570b2e 0x213416a83e310aa 0x213c06d8847010e)) (q (w 0x1eac0718932814f 0xf8c24080bd0282 0x83c72441bd898a 0x2c40eb8a3104c3) (w 0x9bc301825104a6 0x164c05d827502ca 0xdd419888d28bdf 0x8f41078d63189a))) (q (q (w 0x17c0cf88fd068e 0x3c17f89748c7b 0x1ba642088c90c7a 0x164c1fd85ef0aa2) (w 0xff46ba45ef8cd6 0x23543bc852f0c7e 0x53c11f8c73105a 0xf8c05d827504de)) (q (w 0x1c8e17a8517098a 0x11c418e80e110dd 0x1f5c2008403119a 0x20bc494847913e2) (w 0xbd43918c73105a 0x2144262884f07c6 0x1a3c4d445ef8bde 0x1dae42b87238c12))))) (q (q (q (q (w 0x211c42680a70bde 0x21c16a859301b6 0x9d41288956810f 0x8dc02d40a784de) (w 0x18f62c9863c8bdf 0xee0b68e8f0075 0x20b449487770801 0xf8c17a84c51196)) (q (w 0xd743d6477788fe 0x18cc0b6872115a6 0x62c2a747ab8b26 0x167473247cb8b6e) (w 0xbfc02f87ac8f9f 0x21540b682e3159e 0x1ddc42b86090f56 0x5b44238855109a))) (q (q (w 0x21c16a80db0076 0x1dde34a807481b7 0x1f9402f816d1589 0x164c04380db0f57) (w 0x12a41bc40db85aa 0x36c42247ad8932 0x178c1d385dc81b7 0x234e1118316902f)) (q (w 0x214a4abc5c90d19 0x36e00280db055a 0x18243498593120d 0x25f62558d0692eb) (w 0x19ea06dc0db1089 0x1e5c51187d91066 0xcd426585bd0842 0x170c3088dda8b7b)))) (q (q (q (w 0x1c7624b871c8cf7 0x1b224cac15d1325 0x2dec42846c98446 0x26ce16e80da9353) (w 0x23924e5c3330841 0x16c411e477d8efa 0x27a60ce838a939b 0x100c4cb87710f09)) (q (w 0x132c19a8c968ee3 0x26ce4d98854944f 0x238a525c1071cad 0x6746a6829b0cfa) (w 0x2a1e0a18c7094c3 0x3a549c14f1961 0x30c2a84aa7955a 0x29862c48a60955f))) (q (q (w 0x25ba559c5b912dd 0x18ca23bc48908ee 0x20cc12644898b1e 0x2af63cb8a230fb2) (w 0x13f24ffc30313fd 0xc141524abf9e22 0x2b260ce810d158b 0x210256bc14f1a85)) (q (w 0xd640e34afd8292 0x222258ac19d0fee 0xcd44fb407580ea 0x63439849f7866e) (w 0x273619989cc962f 0x384c19b81fd0571 0x2dec6398ed5144e 0xf8c28b85b308f2)))))) (q (q (q (q (q (w 0x1e5c3ec8793035a 0x2c764668a231066 0x1f2c38c815b1c1d 0x1de43ec87250c82) (w 0x1e5c23e847111aa 0x23344888a270f26 0x145c12084c507c6 0x18fc4374a278b66)) (q (w 0x1de44f887d71bb2 0x20b441786bb08f2 0x13141f18c73106a 0x289c07085170482) (w 0x289e1e785e090df 0x994787801f0805 0xc5a599c98f1252 0x2b4259ec1430466))) (q (q (w 0x1b9c3774ad18b22 0xb340b0847101f2 0xc07086ab05b2 0x24a459982650802) (w 0xf8c16d8241131e 0x1aae041809a81f3 0x38a441887f51c0d 0x1bf417a87950442)) (q (w 0x1ea420046e78d46 0x1ea649482db0806 0x35ea047c31b011d 0x9942018401003e) (w 0x1cd44c7892905b6 0x2cfe12083e30502 0x75a4cac31d1329 0x3cca5abc237046a)))) (q (q (q (w 0x20d41ff8a5f08fa 0x1cec39e89291446 0x28125acc3e30e6a 0x16f47998221144a) (w 0x6b41f183731aea 0x1ffc4664a2581b6 0x50c49d8b3c8fff 0x145c0c586429277)) (q (w 0x1ed413f82d9157e 0x1e14494873d11b6 0x24ea321c2410f1e 0x152c110493b879e) (w 0x236c47c8a5f0cf2 0x1cf435187950dfa 0x264c3c7878502ba 0x38c17a83e30806))) (q (q (w 0x10020aec7b101c2 0x38ec75849938c86 0xf8c16c83110e36 0x17b42f4877094bf) (w 0x1b223b8c245011e 0x1a9c1b987150b32 0xb3435d8dd90d62 0x23c201878f05b2)) (q (w 0x2afe30c8ac8811f 0x12442dc876f1e0d 0x1fc4047445b88b6 0x17c2047c7710f52) (w 0x100416c80071d8a 0x1e201831d0d5a 0x132417a87a91255 0x124612083e30996))))) (q (q (q (q (w 0x17c60c6833714a9 0x1cc617782f30e61 0x1b9a3b8c23318dd 0x11c41fe8b2d16b2) (w 0xbd406280bf035a 0x3112495c0db1aee 0x1cdc3734a558966 0x373c59685b91c72)) (q (w 0xbd406d81ad08e2 0x190c5124ac98d62 0x325446146438802 0x11c46e789f70b6a) (w 0x8a2461c3e308fa 0xbd459f422985de 0x16a44a34a258992 0x13f41e58c7a967f))) (q (q (w 0x3af43304b799376 0x2132330c5a7064a 0xb544d98b7d8d2a 0x12462488a249713) (w 0x1314512c68f10ad 0x2e364d982d51712 0xa7419f8d631c99 0x59c01881070dae)) (q (w 0x392400780651aae 0x27a40ce817b01d2 0x97428f8b1d10a2 0x1fd44d9868f01b6) (w 0x183c5c688cd0f2e 0x3a413046d785aa 0x27a40ce8e59021a 0x5f41d7800e84c3)))) (q (q (q (w 0x2af476a80ef01d2 0x163c033826110a2 0x1a3c36b884f106e 0x1e5c3ec89b305aa) (w 0x2e344668a231066 0xb5411388470556 0x233446d87b31712 0xaac4f44261971a)) (q (w 0x3b544288847075f 0x1e5c51187d91066 0x3a4401f803d0842 0x26cc16a868f07c6) (w 0x98406f80db171a 0x8cc0c082268daf 0x3ec08f49e9879e 0x59c1ea800f1382))) (q (q (w 0x8dc02d81c9013a 0x20dc0a3806700da 0x164c42885b313d2 0xaac42083af1496) (w 0x2e3416a89b30d1e 0x211c06d8b89155e 0x1a3c42b826101be 0x342a02dc2d51366)) (q (w 0x2e34466879b0e7a 0x20b2130c0db00b6 0xf8c639886f1666 0x8821d7c2f50482) (w 0xffc5ac878511f2 0x13f2110c2f507c6 0x114459686e7122e 0x88418c86f906f2))))))))) (q (q (q (q (q (q (q (q (w 0x35dc0d688511256 0x314110c6ad0e02 0x19c52a80e101c6 0x24ec41b8261028e) (w 0x2ec02d82f5171a 0x36c5c48aaf1082 0x233c38c46e79366 0x20d439e82d9059a)) (q (w 0x1ab4373886f98e6 0x38c1208b8d018a 0xbd406d826101c2 0x29540ef46e780b6) (w 0x19c37c89c1028e 0x1c043b4864283bf 0x1a8c35886a71592 0xf8c4ca831b0d5a))) (q (q (w 0x38437383af05ea 0x2e3402d826101c6 0x304a321c0db1712 0x213c5998c8f105a) (w 0x1be4321815c8df3 0xbd437383af10a2 0x2e2416a81ad07c6 0x38c06d8241171a)) (q (w 0x215c02d826101c2 0x16e16a89b30d1e 0x31a130c2f714bd 0x2102321c14f0632) (w 0x1314484884d12fa 0x16c4d98005097a 0x3382373c0db0186 0x21042c9862d0be6)))) (q (q (q (w 0xb540028909109a 0x36c061805b1366 0x1ec40718220922f 0x19c52a80bf018a) (w 0xbd449d8837028e 0x164c6ee88470dce 0x2ec02d82d5122e 0x26cc06d80c31082)) (q (w 0x1ec407186ad10de 0x3774423824105ea 0x31437389170b26 0x16c16a80db017e) (w 0x88635887728187 0x1da46e7899306e5 0x1a8c35886a70636 0x13141f1899502ba))) (q (q (w 0x1ec407080e305ea 0xb546dd88468dcf 0x3b24428477380b6 0x20b42c7862d0c16) (w 0x23c599884f0faa 0x38c070841f1212 0xf8c26584c90922 0x26cc16a8655000a)) (q (w 0x36c12080c300b6 0x2142047c77305ea 0x1ea2248c59319d2 0x24a459980070c7e) (w 0x16f441a882d0d76 0x38c070849118e6 0xf8c04787ff1212 0x26cc16a8655000a))))) (q (q (q (q (w 0x36c12080c300b6 0x3cca003c77305ea 0xc6c1b886a91aea 0x5743738ac90d62) (w 0xebc42886f9132a 0x13143d880e301c2 0x1dcc12082f5000e 0x36c0d683e30186)) (q (w 0x125c332400785aa 0x18b2047c6470eba 0x215c30489090b26 0x170c70043af800a) (w 0x19944e0849189de 0x215c32388511082 0x16c00382db1c7e 0x1d7606d89b305aa))) (q (q (w 0x2c4a3b9c00710ad 0x51c04947a989de 0x380441b8d8100ce 0x7ac0f884ef150e) (w 0x220423789c10b2a 0x182432386650cc6 0x176c51c850290df 0x27042d487a8922f)) (q (w 0x1ea632386650cc6 0x13bc1bc89c10cc1 0x1ea41858ca109ce 0x164c43787a98c12) (w 0x1d742a087731082 0xb544d983af05b6 0x1e06d800700b6 0x174a02dcbfd0161)))) (q (q (q (w 0x55447042d59372 0x1d764628422875f 0xeba2f8c0e30be1 0x1e3c3c2873d0df6) (w 0x23164c884008ee7 0x9940aa82210ee5 0x886120878f0d76 0x38641d089c11ba9)) (q (w 0x19a42ca87ba8ee7 0x24ae23783fd11c3 0x26460eb85c706f1 0x264e39e82f51cb9) (w 0x171c1df83c10585 0x8644f58a9a9367 0x28e62e78215042e 0x11e43bc863f13ed))) (q (q (w 0xf8c4668c970f26 0x37c12647798a2e 0x236c4dc88f90846 0x9144fb89f2957b) (w 0x190479549f38bd2 0x1f1c38782d49593 0x145c0ab852d0fa2 0xafe46e82be85ab)) (q (w 0x191c34283bf1645 0x281470989f68d0b 0x2c7407088cc963b 0x2c762d983e3098a) (w 0x2c724d9c9b31471 0x11e451188311d46 0x1f543ed87d911aa 0x11e628b83e31656)))))) (q (q (q (q (q (w 0x241a51cc5ed132d 0x1f343d74b1d8b0e 0x2d663c7878b0d76 0x2c25c4c2150535) (w 0x90c5904b8d8b62 0x26e43fe859b15c6 0x2e4628b878516b2 0x241a5cfc9ad0f5d)) (q (w 0x2cfc58949078b1a 0x28f2589cb230616 0x291c0eb4a3d8052 0x2ea62938402967f) (w 0x2bb611f8aed1499 0x1cbe062872f1bb1 0x1d725d5c21913d5 0x396a3aec0e3030a))) (q (q (w 0x28e43974bb19dbe 0x2de2397c0c5063a 0x14f251cc8f90f6a 0x14f25bcc5391de6) (w 0x21ca5e2c32d02ea 0x15f442c48738afa 0x21e62be887890b3 0x210a5e4c5c50abd)) (q (w 0x15f443a4bd38afa 0xcb40b780c690eb 0x1c2c3ec85d297d3 0x3b522e9c1570e72) (w 0x1eba5f6c9b911f2 0x24a446a840116a6 0x1642b14b53931e 0xa940d18b3e97e7)))) (q (q (q (w 0x2eac2b14bfb8c32 0x95414588e303ae 0xc7435888c28517 0xf8c28b8157132e) (w 0x15c445748c38ae6 0x26d432189809757 0x75c5188bc88c87 0xc945044bc98c22)) (q (w 0x205602f88149413 0x2812603c2af18f9 0x41c5fd4c139e66 0x236c47c8c1297f7) (w 0x265413286b10e52 0x26c4070824107c6 0x9924cac4c505ea 0x371c0eb49b1949a))) (q (q (w 0xbd42e98e5c9827 0x18be157862e989b 0x215a28cc56f0a31 0x281262fc2af134a) (w 0x3d3c01f8baf1246 0x6cc0838c8c9247 0x37d41778b8098cb 0x55439e8e5d119e)) (q (w 0x1004462878f02a2 0x2e060c3824107c6 0x31a6324849f0ccd 0x151a637c17d1399) (w 0x5f411e43038606 0x19e419989e50b62 0x236c47c8a05149a 0x13143c787850e7a))))) (q (q (q (q (w 0x15e45ac454785ea 0xde263bc8b518e3 0x182c63b8e010b86 0x161c19f8f1c98ef) (w 0x22d41bc85fb1486 0x31dc2ca8c190cc6 0x1e7c3c7870f0c16 0x236c1f18421097a)) (q (w 0x31c4200479f8f0a 0x3cdc4f74c7187c6 0x10043c288f9098a 0x161c78e4c7787c6) (w 0x165433185fb1486 0x1e3c387860b18e2 0x213c19983e30802 0x1e7e1f184010f3e))) (q (q (w 0x215a454c9091151 0x38ca248c60b0922 0x290c63cc1bb0072 0x1ae43cd81430e1e) (w 0x8bc26281570842 0x1e442114c7d8af2 0x3864020803f13ce 0x279e262822f18fa)) (q (w 0xe84248884f109a 0xf8c06280bf06f2 0x22ea248c79f0a82 0x16546c4479f9e5e) (w 0xb342f6879f1832 0x1f343878157118a 0x10043c782d90f16 0x1e7c2bc872e8f3f)))) (q (q (q (w 0x1e7e0ab88c5048a 0x2312646c3e3109e 0x2b2263bc3e318ee 0xf2c5488bed1c26) (w 0x55c45785730b66 0x1aa426284fd18ee 0x1ed43c288f9191a 0xf8c20082d91252)) (q (w 0x17a41228b908d53 0x1e7c39788c50b66 0x2294453857302ae 0x1aa61f184010d52) (w 0x1f440c48e331635 0x165428c8cdd150e 0x145c11788571832 0x2fc06288510ade))) (q (q (w 0x6ea564c84d02ae 0x248c71988cd0f22 0x16cc63e89e9066e 0x15bc28b8c4d045e) (w 0x3141f184c510a2 0x2b244268157017e 0x264c41a8c729247 0x1aa4491884e9593)) (q (w 0x11bc24f84b30922 0x127e1ea80948923 0x1aa642789ad18e1 0x2d4c05887f11649) (w 0x22b411785790b0e 0x19942ca85fb0c8e 0x22d2491c3e30cd2 0x248e4918b1b922a))))))) (q (q (q (q (q (q (w 0x1fc43b08bb11409 0x15e45a987070f26 0x15041f1847d08e2 0x39a25c8c59502ae) (w 0x19dc0be85b105da 0x20b452185dd169e 0x18bc38387930fe2 0x8bc2bc858716a6)) (q (w 0x17ec2ff86371722 0xf8c33486650b2a 0x16a317c60b0caa 0x213a02dc5fb0c6e) (w 0x41435489230c5e 0x91446146a98922 0x33743e381890ffa 0x8bc2b985170a32))) (q (q (w 0x18dc32388ad1176 0xf8c33486650b2a 0x14661f1879f02ae 0x2c6a461c03f1199) (w 0x2a445d849238a32 0x1fc44168761140a 0x15e45a987070f26 0xf8c262847d08e2)) (q (w 0x1fc42ee4b1b82ae 0x15e42d98b53169f 0x31c458d88a7045e 0x19a433285950c6e) (w 0x18dc5394b1b87c6 0x29ce33486650b2a 0x13142b98b918b66 0x2c6c45288af045e)))) (q (q (q (w 0x1aa624886a91246 0x1d82491c91510ad 0x1f1c6bb870f11b6 0x279c4958dcf0fa2) (w 0xf8c2628a730b72 0x8bc0ab80bf018a 0x1fe42f0492b8af2 0x8bc4f383c70b72)) (q (w 0x248a3fcc4c50af2 0x2e4449549e78922 0x21342628579045e 0x124435489e7109e) (w 0x30642ca8b588923 0x1aa616d886d0af2 0x1aa635482db10c9 0x1954454839b1081))) (q (q (w 0x22a61f186a90a82 0xe6e452839b10c9 0x218e63b82db10c5 0x11bc31784811099) (w 0x22a4427815710c6 0x11bc28c462f8922 0xf8c35484010736 0x218c2378b1a8737)) (q (w 0x219228cc39b02ae 0xe6c28c88a5155e 0x124436384910c5e 0x12463058b1c8737) (w 0x19a45a98595169d 0x8bc1f185b30af2 0x317428982bc8a33 0x113415ec14912fa))))) (q (q (q (q (w 0x2972317c39b0a27 0x11bc49148638b9a 0x1e7e24883e30f3e 0x114c2798b811e91) (w 0x12443cf88af116a 0xb6c590886688a7 0x90c387859b1486 0x1cbc3c78b59048a)) (q (w 0x15e40ab8401118a 0x146416d8866848b 0x213c1f1824508de 0xe6c31784530922) (w 0xe6e46b8cb0848b 0x210c122862f0d8d 0x114e083874c848b 0x114c08386030515))) (q (q (w 0xf261e485028517 0x2ac07f8b8701b9 0x16ac0f581f1023e 0xa2c5fd40ab828e) (w 0x51c36d86670156 0x9043ae89948517 0x31dc23e84c507c6 0xbdc559451982ae)) (q (w 0x47a317c93b13d2 0xe741c88023183a 0x3bc07485ad001e 0x391436d828b0156) (w 0x2542055c46f07f6 0x20cc2d8893904c2 0x13142fd805b0162 0x51c055405b859a)))) (q (q (q (w 0xb34317883700b6 0x15e4117841905b2 0x31dc238847d098a 0x16e2c3860b02ae) (w 0x2ac54a85fb1719 0x4f42c3860b0622 0x16c0a1883709f6 0x13142bc822f0832)) (q (w 0x1464423815718ee 0x383a02dc68f0d2a 0x31ec3e68d6705e2 0x994394872d11b6) (w 0xc740c1859b13e6 0x16cc4cb87d30736 0x15e411783e30a2e 0x31dc238847d098a))) (q (q (w 0x213c02d885102ae 0x2ae35686d880b7 0x1a54512805b1099 0x1aa453188ac80b7) (w 0x213455788408163 0x1a541f1805b0162 0x284202dc2450d1e 0xbcc0bf8a430e66)) (q (w 0xf8c3ae80aa8163 0x1e5a058c0b10482 0x2cb421185b918da 0xf8c6bb8e911b9e) (w 0x1d82130c471098a 0x1d82145c7070f26 0x20d4417870f13e2 0x14662dd8ab2873b)))))) (q (q (q (q (q (w 0xb342f2839d0ce6 0xa2c46a852f05b2 0xff423e847104c2 0x55c058822f07c6) (w 0x31405f84c50af2 0x1de4121871884c3 0x1ab474881830b36 0x16cc19b87d30736)) (q (w 0x2c413087f918fa 0x2fc06283e3098a 0x21342bc822f02ae 0x16c512884f0d2a) (w 0x25ba02dc843048a 0x2c60eb83a103ea 0x504121c7a91081 0x120412142458b1a))) (q (q (w 0x163442b824513de 0x2e9c62f424387c6 0x90c25e858d10ae 0x224c30789068487) (w 0x11bc3324261915a 0x38fc1308b810517 0x163431685f30c12 0x16c12189090a3e)) (q (w 0x16a40838c128487 0x289412142618cce 0x16343d486c68487 0x2894121805b10ae) (w 0x2c41bc42439086 0x19a4324864b0b52 0x11f423886610cca 0xc4451c40b188de)))) (q (q (q (w 0x10044f787851252 0xf8c16c82cd0162 0x323c428439d898a 0xe72317c5b10b66) (w 0x183c157439d8b1a 0x24242c6862d0c6a 0x16c121839d0cc3 0x108c7628c7e873b)) (q (w 0x3141f18e910d5a 0x6c2354c4c5017e 0xf401b8a050f22 0xc4463541b1807e) (w 0x6c421189331446 0x9dc31780b10d52 0x8bc2c684c507c6 0x2c616682d904c6))) (q (q (w 0x214433c89931069 0x301c42382f50c5e 0x210c2c684c50162 0x90c02d839d0cc2) (w 0x165464288508163 0xc640e685df1ace 0x100420188cd09f6 0x20c449489f10fea)) (q (w 0x254433c882d105e 0x18bc262851f07c6 0x1edc7a58d32839b 0x38ec4f787e1165a) (w 0xc44368871b14be 0x131432a83e305ee 0x28121cec2cd05b2 0x73441789f11186))))) (q (q (q (q (w 0x18bc26283e30cf2 0x147c117862f073a 0xe764d98c8e839b 0x254441684fb0d41) (w 0x15cc2d98c73152a 0x373c2004661845e 0x5fc11085b90e36 0x1e5433c82d9059a)) (q (w 0x3845998735105a 0xbd43d8875d1592 0x147c1f181cd0482 0x1c6c75841cd898a) (w 0x21340e688428443 0xc4411041cd8d2a 0x20cc33c8e1305ee 0x108c46d8a230f66))) (q (q (w 0xb6416686a90362 0x13141f1862f04c6 0xe720d8c277045e 0x254406f8851027a) (w 0x211c31787b11592 0x8bc262866b0832 0x211a110c1b10d2a 0x210c0d8822105ea)) (q (w 0x2c434a884d039a 0x16e422805b0486 0x1f2c75181f70365 0x17b468840b193ae) (w 0x6c633c8b05106a 0x218a0e6c70f1ac1 0x68c56241f78d0a 0x90e11186d88443)))) (q (q (q (w 0x214a350c5c5156d 0x170c52c46a980b6 0x1cbe2da8e788e53 0x12cc1ed806f073d) (w 0x25421cfc5a7064a 0x12ce2628cdf158e 0x3caa399c0fb01b9 0x1864110475d9d4a)) (q (w 0x2dc23583f88443 0xfe63fa8ea8816f 0x95450f80b70595 0xb2e0158b5e816f) (w 0x37ba235c4411c21 0x93c40c477989c6 0xaee32c82ba8f23 0x284a1b7c2a706dd))) (q (q (w 0x15c457546598ade 0x1ede2ba8a208f3f 0x28a23fcc56b1d2d 0x185c61248198c2a) (w 0x22a630d89bc90c7 0x2c52456c2ab14c1 0x38c14348c38b16 0x7ee0c581fa850f)) (q (w 0x1e723e9c56f0fa5 0x15bc16a479d8bfe 0x231617c895285ab 0x324a1cdc56b0735) (w 0xab413a48d7874a 0x1ea62c687a89257 0x33f20dfc5f5037d 0x181420a853703de)))))))) (q (q (q (q (q (w 0x12c413785ff0cce 0x199229bc0d504ea 0x2a642f989538946 0x33446e849938d2a) (w 0xee156803a932f 0x23a2f7c1470bdd 0x1a3c3d4408f8d22 0x26f60d38cac8f53)) (q (w 0x27d24f3c6950921 0xde44f9c5c309de 0x37842b2868f0c16 0x50452d4a138d1e) (w 0x213411783e31082 0x12dc22e8b2305da 0xfec2b2866508de 0x182c509868f0c8e))) (q (q (w 0x210c42b868f0922 0x284e0838b0288bb 0x1a3c56e83091915 0x215c127860f0552) (w 0xde250fc45d00b6 0x13bc2738a218aca 0x15842d889f51453 0x1a3c30487851372)) (q (w 0x1a3c14583e30802 0xf8c4f74a398c8e 0x12f4323828b14b7 0x28e442782451626) (w 0x2c2122c68f0c12 0x26e415f87cd1bea 0x1e2c39e870f11b6 0x61c1f1878f0f0a)))) (q (q (q (w 0x8bc16980b18a2e 0x2134483884f0ae6 0xf8c4f08851048a 0x24b2122c68f0c12) (w 0x269442388511472 0x287c42b8843048a 0x2c4a122c05b08ba 0x161c16342bf89c2)) (q (w 0x27544de82fe85a7 0x93c30782a90aa2 0x11744848ab888bb 0x183c02d82a9048a) (w 0xd94314836288bb 0xc6402e8aad14e6 0x20dc1e282ff08de 0x34c44ea84010806))) (q (q (w 0x16cc3c287ef13d2 0x15bc2a88abd045e 0x183c15483e3109e 0x18a642884c5049e) (w 0x27544fc8a1305fd 0x15cc55e87b3197e 0x214415484c507c6 0x318c42646298c52)) (q (w 0x183c22e86291212 0x1176122805b0552 0x15e459685b91529 0xc743588dcf045e) (w 0xf8c200840308e2 0x8bc2594629898a 0x146c64789b3027a 0x38c0708629109e))))) (q (q (q (q (w 0x21343d8854701be 0x1064305858713ce 0x12ce17a866b07c6 0x213c426856f08f1) (w 0x6dc6b5447990a2 0x1004201873d0e1e 0xa1c05887dd0fe6 0x2cac2d98e310b7a)) (q (w 0x61c28b856f045e 0xbd41f18851109e 0xf8c2628660836f 0x6c62d981b0850f) (w 0x19942ca846f0dc5 0x242431685f30cc6 0x15cc11785b3050e 0x163417a83e310a2))) (q (q (w 0x117442384b3036e 0xa1c42641b7848a 0x12cc0db869510a2 0x91422e884705ea) (w 0xaac42341b79086 0x19944f989c0848b 0xb6c323868f1082 0xa1e305884510ae)) (q (w 0x21043d4856b109d 0x215c42882db000e 0xa1e0db8287108a 0x17ec325877503ad) (w 0x377403a440384c2 0x1bc203ac4f30d2a 0x19c56b445d82de 0x89c576883704ca)))) (q (q (q (w 0x288c35d87b31066 0x37c466879b11b6 0x1314335819d0746 0x20c11b80968967) (w 0x20dc525835b06ba 0x53c0a180df0a7e 0x197c63b89ef1222 0x13141f1846f1382)) (q (w 0x2abc4208db31bba 0x3a422e800e812f 0xc140ca8a4b0dd6 0x210404b840303a2) (w 0x21442b5884f155e 0x25e30780070966 0xb411381df106d 0x236c6ab80310f66))) (q (q (w 0x3a407788cd001e 0x19ac0ce83a301be 0x164c04b41df898a 0x36ca04bc847048a) (w 0x21121adc8891212 0x91403a835b012e 0x1d614381b70b26 0x574293836d1329)) (w 0x1ec407184c50dce 0x12f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,92915712581717),(5,1040455223477985427),(16,515044718053547161499015979150),(20,125355601207437),(29,1121522216397611177),(39,9076798002144061571207),(44,628947897455209185316324098214),(45,76473745379914302614069333),(58,626472922152041776090265862164),(60,1585320401457291293),(61,100617327526020),(66,7305698876042572267655),(67,564556275180318198496364240948),(68,113260906021007),(69,623991905946860888497117528197),(70,1932095923027591238),(71,1148557008704381150),(75,21103624336187130504631226864360554516),(81,125906363785385),(82,1013431426019328157),(83,828761848916811924),(85,238716070226083844),(88,6916559197506957462902682801274921),(90,100067639189659),(91,619039843447665090482360770743),(92,968371786755506323),(97,6235571511246948311061),(99,1040457421158686884),(109,761165517469425716),(114,1278077),(124,69288037761435769936287948907093327878),(129,101167217746067),(131,12819292332),(133,13909236889828251312135),(134,9371986446864738533545),(141,762659319474213650280250245124),(147,8228238735114278961292),(162,139654017171535),(177,13134644787616005259300),(188,68010194880076613185478804),(189,8523422683936004055175),(192,1589831148581290032),(200,100616656551988),(215,886398317425758372751909134373),(216,38387232159454250710523942),(219,76473745325844716591947796),(222,2576123541720889508418066762145813),(223,5132011720999380514724550693535892),(230,15975497418159247663142),(231,220455974060076),(239,42041521058933657065424772424857739349),(246,123709488226454),(251,77380661434359820144066734),(253,108210298305266000844955695),(255,1396146124410445839),(257,1040457421158785193),(259,77078356079875578978869396),(272,1040432131183337622),(275,193520556818449),(276,222105577119788),(285,11879645328),(286,1071984270166769830),(289,27112415281),(290,136901614182454),(293,100617462030357),(294,7748766889280406320438367570681950),(301,136901480063140),(304,76473782494107423305220253),(316,1040432680335081607),(317,108205613125040443199701093),(323,626472922152068815830106415124),(325,140754468946013),(329,9335160511064878760114),(331,105014636109975),(333,855785096552431766),(337,828761848849604741),(345,136351858475049),(348,222852783928999253625931096070),(349,224308828790877),(350,1153060607929024669),(351,9445881522749001474273),(353,76774980719648480066453646),(355,1153058409375260853),(356,1108009767241474203),(357,108313439338637),(361,1153058409308151989),(362,3984960646211910934569),(370,8744801638765108428936),(371,13909417055807135875151),(383,99515802632220),(384,140200551833772),(385,17114325164),(421,999917878962151559),(439,1040432131384615062),(441,224306412503116),(451,1008892086827327573),(453,628948804112468715316786282646),(459,923346236244992154),(461,4058770141607484588068),(462,42208039758159905648755276961551663201),(463,1139536613564719249),(471,6287861431433450082987026082316294),(476,1035950524204638342),(484,12986944728737727643665),(486,12987070831176427241489),(491,123709689569425),(508,1914089222240337961),(513,626467786025539745885078233245),(533,29319919527919614859722784),(536,999917878962077846),(539,140202229817479),(541,1013430876867567764),(551,66524144853024),(553,1040432681274671254),(556,1531276106215890964),(557,519972560664883561162714785503413254062108),(562,1139541011611467950),(565,127008694296791),(571,37782363340203724858834988),(572,569521335107706310325571084329),(580,9187586560124268249257),(581,6494042131851214160008),(584,140754200355041),(591,7637672702180257267848),(605,42540407589477549259031706479166587036),(614,123703514857526),(615,4649007398023202455628),(632,1026920778988101686),(649,1153060609539711133),(652,4685972943763988234284),(656,8117351113336103870612),(657,8117351106738832703633),(664,345767763258634889699717764107472911728790),(667,1139527816062607517),(675,844345233013134768511977668663),(680,4685909891720541347860),(683,9408961004756541432034),(684,1540282755446382662),(688,13208364209366676987945),(690,140204713124045),(720,1878069770868924493),(721,8117342099539577962543),(745,11474338740137988890665),(759,779215654804922503),(760,3800421137435417001991),(791,1121522209820368993),(792,1148557009912266936),(798,5152348603290967159966235400134788),(801,4685803646063108954741539705626644),(802,8818579617206003564698),(807,1148553160883421371),(811,1148555356483764381),(812,13134545706772720951337),(814,1474685),(822,67102135280663800793243798),(829,9408979015306290381007),(834,9445881522749001294014),(836,1153061708313116862),(837,1121500773102297238),(847,213856219611140),(848,9408884439714383716527),(849,216055242866692),(850,243207025469734916),(851,218254266122244),(852,9334863241596990316629),(853,7674777876553801015432),(854,222652312633348),(855,3318039),(856,224851335888900),(857,7748447747163028619411),(858,1878069772278399068),(859,1711437685778645084),(860,38386973855493775927328800),(861,3547445),(862,136901614182452),(864,8523251547150365376681),(865,3252489),(866,3318025),(867,98966516178965),(868,1657394489109315631),(869,3318031),(870,3547409),(871,2064564),(872,213858904293420),(873,216057927548972),(875,636352261994505596298714333205),(876,27112415278),(877,626473226154834510923420565649),(878,59243416400319521383055493),(879,10920940892388331806727),(880,108202919607636518030991401),(882,74357498236005667501957255),(884,5152306513329631457036889635495964),(885,855785096552456327),(886,6383294111765882896517),(889,3252517),(890,139105066664108),(891,111234163051921929940041825),(892,186345022586164565319092088395449452532377161300066310),(893,1860040527677186103),(895,3252519),(897,3350823),(900,15532901661179784798246),(901,3481897),(903,3547433),(904,128452426897000134244352014),(905,125732343802867218601263118),(906,217707194990636),(907,1148555359436914863),(908,222105241501740),(909,224854020571180),(910,139103322218702),(911,213861052039244),(912,8449491592453157101716),(913,9408979025202364457129),(914,222657145061452),(915,2064437),(916,9408965504507206820023),(917,1153058410315186389),(919,4095641104608263618604),(920,2324537475457372700676),(921,7822230221507842449540),(923,3137847),(926,3547447),(927,140204713124060),(928,4575053767648745979932),(929,945856316234855744563084771390),(930,3350845),(933,3350847),(934,8523251547150365327510),(939,1445708812874547232),(940,3547457),(941,3187015),(942,519972560380947156965336300174239827566631),(943,3252549),(944,846840451219166216171825692679),(945,631425893412218686297471164564),(947,3252551),(949,9335174025159745282174),(950,3318087),(951,3318109),(952,1657384043480358929),(953,348491185187193262451927474782562024472580),(954,9335097462319832473769),(955,1139547610023395497),(956,1148538315932745878),(957,1824013929413140486),(958,314473646274736963223181312038),(959,100615448576132),(963,8560329700476370092167),(964,140204578291884),(966,3514709),(968,959367338091946117),(970,1396185707164639270),(972,3449189),(974,115461676867485035196833886),(975,13577375661930608123952),(976,1148517422460141725),(977,1013406134768500881),(978,100615448477828),(979,1148544913472086185),(980,1148557009912373405),(981,9335097462317013967017),(982,123709890871453),(983,881506399244266231986032812052),(984,4685909891720541560854),(987,89464975227449398050234376),(988,544988887400448032),(989,107598382910851808959569961),(991,117111210000518),(992,117112149942406),(993,1139534415078260870),(994,16912711733),(996,126035128849273411945013316),(997,13208337187768711438383),(999,4612176960270029504558),(1001,33249260523574189116170278),(1003,3449191),(1004,3481959),(1009,13208440781555660283974),(1010,76473118411300978417803400),(1012,8560329705973257527462),(1014,201764276387884),(1017,33249445004553216239992870),(1018,3481969),(1019,8560329705973257527465),(1020,1616862093603823717),(1022,1860053722890649650),(1023,28412966877252667945926678),(1024,12483657775),(1025,9445872500154570547348),(1028,3121529),(1029,138001058799764),(1033,8449437547607555735699),(1034,69823878770936525482008711),(1035,1657384043480211504),(1036,9408965508355497320620),(1037,824258248953725061),(1039,990879889489035411),(1040,1026920778719633462),(1044,1724939137671037008),(1045,1121523316177961144),(1052,8154420226473410658320),(1055,14021056788617746849869),(1068,756690507426242588),(1069,12080873597),(1073,70126220933327874010955926),(1077,63777626210742464689619076),(1079,42540468506039163106082549783834984545),(1081,125355600846953),(1082,1035920281392980070),(1084,1144006672785547369),(1085,9298203974172413362340),(1086,6641395388264651079732),(1087,3023169),(1088,1148557009912365228),(1108,67103352950426848959185046),(1109,13577348634285194215472),(1110,77682892871240829436764310),(1121,69823804988448438048129193),(1122,4685968444562810036279),(1123,9076653869361651949718),(1124,828761848581169285),(1125,1720444885033271358),(1126,1540282755446382614),(1127,1396172513025081391),(1128,1720444882952806462),(1129,175926021578784),(1130,3416421),(1131,14094852773211485642831),(1132,9408812373322977894598),(1133,3383639),(1134,3383607),(1135,3416445),(1136,7221171720672783912073588459872297),(1137,1071984270166614182),(1138,1720444884832018494),(1139,1153061708313116883),(1140,12655038445049581330454),(1141,103374594981762692249214998),(1142,959353042293014660),(1143,7748489605220487460358430080843838),(1144,1130524467246309524),(1145,1396149973036736534),(1146,1148557009912430812),(1147,12544348973408069525524),(1148,3383679),(1149,815239504021577868),(1150,1040432680804884615),(1151,972894631594459269),(1152,972894631594729605),(1153,13208364209916567396422),(1154,14563606612),(1155,1153058410315161825),(1156,14563606624),(1157,25703686248),(1158,572025880273731639),(1159,115465993148859566548385839),(1161,1540340484101824594),(1162,140754603188444),(1163,33249445004549917436936224),(1164,38388006954232195318513696),(1165,38387896242242555669512224),(1166,140204712927452),(1167,9408979025203304399064),(1168,7932847631706153353351),(1169,140754468700286),(1170,1148519072331514006),(1171,1148519072331612310),(1172,3416405),(1173,1121495824360308884),(1174,15637348452),(1175,1121523315305283753),(1176,13577299093589848334373),(1177,29319919527919614859411478),(1178,1711436586065633372),(1179,9076843046387410722982),(1180,3514721),(1181,53332622688273),(1182,1040450275608510614),(1183,37783433354950489835978772),(1184,1121520016703504534),(1185,115465033918161135642271766),(1186,990910679573217485),(1187,140754603188460),(1188,8560118005444689322021),(1189,122060287959175),(1190,1720444884831944759),(1191,1153058408301502633),(1192,4685968442362444513312),(1193,1153060609606820053),(1194,2629943),(1195,77078245480477032680243375),(1196,135802035544212),(1197,990910679573176468),(1198,886396201694690895436865437737),(1199,1387138925356941332),(1200,139104999932013),(1201,7464798320405253554815960462262304),(1202,945882303675396962261567692846),(1203,38388006954236044078727216),(1204,33249445004553216240173104),(1205,136903694672041),(1206,1855536379099480096),(1207,3320765255823988736044),(1208,7932928714643804070023),(1209,1153058408301519029),(1210,140204444491945),(1211,959366236432547972),(1212,1121531561642492073),(1213,118210855846020),(1214,9445872500154973225117),(1215,9076626847213796114495),(1216,544965795038658580),(1217,1035925232349929606),(1218,9408695262688423854230),(1219,871579912660238795510364471328),(1220,9335025395928627650708),(1221,121510330744989),(1222,130881457555906122228359190),(1223,3416373),(1224,8818584118607547416748),(1225,1139547610023633080),(1227,1153060607123431581),(1228,1108004270019068039),(1229,15301812329),(1230,7010591510958125162646),(1231,1531274456545517588),(1232,210560637861920),(1233,8449599694787132596372),(1234,1148557009912398008),(1235,138544975421525),(1236,1612415118959484998),(1237,9076770979995400429718),(1238,140754468700269),(1239,66524614623264),(1240,945879281988037223644999745556),(1242,544983389372448788),(1243,9187491976833297457287),(1244,3383655),(1245,1720444883154198590),(1247,9076626847212990808115),(1248,139103053660317),(1249,1531270607113969684),(1250,1148554809278390456),(1251,140204712927445),(1252,136901480063109),(1253,1540340480276619346),(1254,1044962118283944007),(1255,15237506058024618049606),(1256,115465033918152339079282710),(1257,7932928714643804045462),(1258,101167352160404),(1259,108211478896886720403791879),(1260,117110136283270),(1261,1396163717401862163),(1262,9076816019291618558130),(1263,972894631258988692),(1265,136901613240372),(1266,1396185707164614694),(1267,139104932913377),(1268,495453140125728785),(1269,628941247698974383220416757902),(1270,1044961022799683748),(1272,3449175),(1274,9445881522749001547998),(1275,31133160660864922755940356),(1276,1031425482020004013),(1277,9298203974172413624516),(1278,10920940888539839766533),(1279,9408839379524223475862),(1280,1396146124410462246),(1281,1031424932129874068),(1282,12618144956902162448454),(1283,139102919516317),(1284,1139538264443338957),(1285,9335097462319832735908),(1286,9335160511064274591891),(1287,886458763938104537795170590758),(1288,1396149973036736550),(1290,38387896215219308503482400),(1291,15680218908594258329636),(1292,1396198901773951014),(1293,99516339626118),(1294,136901479678077),(1296,1148557009912283342),(1297,3514711),(1298,141304224751742),(1299,13577299091390355341329),(1300,140204713124063),(1301,828762948898103429),(1302,990909030103941189),(1303,101167352160420),(1304,1040433780048076967),(1305,1121496924677243028),(1306,114860497212369227316109332),(1307,15200680126069894455316),(1309,32644834489262066062721056),(1310,9261292445234313199757),(1311,9224371956933029675165),(1312,1148538865957093533),(1313,1333121018595975206),(1314,136904701649080),(1315,1126004372998078621),(1316,4361173682034490242070852326752391),(1318,1720444882952634419),(1319,13909417040410885677094),(1320,2810165),(1321,9445746397715736682656),(1322,9334975827192111595665),(1323,6937193211099269804917620864696407),(1324,1148555359906676919),(1325,29319919527919615060738068),(1330,1396146124611698710),(1331,1121531562716471480),(1332,8560320698775009263749),(1333,62870636653085369849487502),(1334,9224480046622218576019),(1335,7748456756011550802067),(1336,959367336481177747),(1337,633901772789344736108650151984),(1338,990912325283455124),(1339,1013431976379195575),(1340,1720444885033271351),(1341,14093884498192760496183),(1342,31132127499066211769253910),(1343,9445881521099734106337),(1344,115461677079162465094197310),(1345,1013430876867526816),(1346,1657454962383061040),(1347,486445940870971409),(1348,9224480046622352752787),(1349,1720444882952609847),(1350,13208364209916567248966),(1351,9445872477612233072813),(1352,1720444884832018526),(1353,1603372184301789285),(1354,38387453524886736060530736),(1355,544983389372465174),(1357,1121523316177813670),(1358,8117346603139205333137),(1359,3121509),(1360,74357239914028594649227462),(1361,9076811514592278274246),(1362,1040450275608289427),(1363,74356280539203979342659716),(1364,1121531562515169464),(1365,1121531562515243192),(1368,139654017376430),(1370,4464580491881843671062),(1371,8781695141208258961583),(1373,101167217918085),(1374,8377090783555639093826377032065106),(1375,76775312972715938335236246),(1376,4686036011203080994878),(1377,7221082576900328431826064871538724),(1381,1035944471051493460),(1382,9076843046387410083975),(1383,124806919266468),(1384,1148544913941799047),(1385,1022418282630906004),(1386,9408852906269715513494),(1388,8191210148874247389329),(1389,9076874545743393079471),(1391,9076626847213997645974),(1392,76473819184913246393303190),(1393,13208364209916567396390),(1394,8523251547150365401238),(1395,10920940892388331790341),(1396,1747442840008957956),(1397,13577375654783514107952),(1399,8117310574342186369157),(1400,108203325431501441642864647),(1401,139102985871469),(1402,515036557509085332374604054664),(1403,9664077865),(1404,1071978770998018193),(1405,6494006103054195196039),(1406,15100813340),(1407,1108009767241400443),(1408,116558702747783),(1409,1121500773102297223),(1411,9335065929974743187604),(1412,1720444885033402430),(1413,138550680191030),(1414,138553901416550),(1415,4612176960270029594628),(1416,238057085599776),(1417,9445881522749001474270),(1419,255033179546521786635035754500),(1420,3136320334185749331972),(1423,130307430383781),(1426,1657456061760471088),(1427,1657456070417514544),(1428,10921224649951651635236),(1429,13208440770560342286377),(1430,224306882363473),(1431,5132014196879385307516004908302481),(1432,15385147564608570695757),(1433,8458012418423302814398211323740166),(1434,1069618581174700982469275287584),(1435,118209647976595),(1436,14905536726140107472942),(1437,37480722248671019093557292),(1438,175928370511889),(1439,9224227818652189425821),(1440,4464580466589988864008),(1441,4464580466589988847624),(1442,136354743525417),(1443,1531277205727518788),(1444,12987079838376621506589),(1445,12987079838376621940768),(1446,49187399129987718660769329979756716038),(1447,1873557925374263344),(1448,9445881522747390746814),(1450,130307430523052),(1451,102266461036689),(1453,10921089541962830520356),(1454,1026918033095172228),(1456,120960709206164),(1457,990910129817165981),(1458,9408947481861890392262),(1459,108202698242201285109932073),(1460,108202698242202934377373737),(1461,7969930302377627287687),(1462,9335025395928627847325),(1463,15385052987366054699085),(1464,1148536666665402575),(1465,1139529467276443853),(1466,122609976590540),(1467,14967038156),(1468,626467786025566774630070681732),(1469,1612358492500041798),(1470,141304224751712),(1471,1396183508611162150),(1473,7674638256169058181253),(1474,1657454962383061072),(1476,8818399452329718177942),(1477,1585320401323008032),(1479,968383331761438748),(1481,126035128849273411945013284),(1482,9408965508355497582782),(1483,14429642884),(1484,1720444884831576111),(1485,1116992224665829524),(1486,14094708658021262041135),(1487,59156893428488453847951138301866745876),(1488,127008492937429),(1489,3099395315889445421062),(1490,1108007568553975958),(1492,102762568938409255967694868),(1493,1035953266741813348),(1494,126035128849273411609469005),(1495,13208337187768711176199),(1497,563016480653590596),(1498,544994935452770340),(1499,841829755485587614731245502468),(1500,886471457437845056170932953120),(1501,1396220891536703526),(1502,13134568226422474448964),(1503,13134550210374026240036),(1504,9445872497403442266260),(1505,210015244501051),(1506,1044961022799421573),(1507,130857387729111),(1508,77077581330138582339649705),(1509,1153060609606778989),(1510,7748752081750438496603893685411872),(1511,108312969494662),(1512,140204712927389),(1513,11275280489),(1514,127008023158934),(1515,1720480069539807326),(1516,9076766462650871070886),(1517,972895727079120967),(1518,70126110225840184721842312),(1519,972895723387936791),(1520,45199228300413280565343183557747605510),(1521,1720444884026376251),(1522,623989487689483388551901184148),(1523,1044953874094424145),(1524,127008962322565),(1525,1139515171880190109),(1526,15237582619218283315238),(1527,4648863265240792809516),(1528,972895731106373767),(1529,76775866388575340004229286),(1530,1139540462862188716),(1531,972895730703843460),(1532,37783433336941040001228877),(1533,75566386945932977119666326),(1534,1720506457818873950),(1535,7261652348774667755357265938145318),(1536,999917878961037335),(1537,8560329700476840444040),(1538,77078356174455570743861416),(1540,2941239),(1541,1824027674583752780),(1542,1783495277937418316),(1543,1121517267924459668),(1544,1400689310483333182),(1546,1860056473481756734),(1547,1148536114828992690),(1548,140204713124076),(1549,1148536114828992693),(1551,1032519071120181536661388828740),(1552,13577366645385034596400),(1553,12987070831177568526368),(1555,119861197504711),(1556,118211795656837),(1557,1711436585126035547),(1558,1108004270019068111),(1559,8560262141533486194824),(1560,4464566959640202780692),(1561,609136625549358428175966994566),(1562,1044953874766020741),(1563,70126110225840185393381574),(1564,226503556464672),(1565,7969952822025031950483),(1566,77380661420849021262217422),(1567,77380661434351023514378446),(1568,118211661054084),(1569,1720444885033402462),(1570,8117490718327281189009),(1571,959367887847833757),(1572,2941249),(1573,5172640921850745383663522934030374),(1575,544988887534764064),(1576,1468220762757849127),(1577,11437445226701466550279),(1578,13208337187768711651407),(1579,7674638256168252850309),(1580,1148538315999994054),(1581,4464580493531446640672),(1584,38388006945228844958466096),(1585,9335174032859279851704),(1586,6004048859930054068357312018718756),(1587,9335065929974743072916),(1588,139104060399773),(1590,1914090321751965744),(1591,1044962114592628775),(1593,1720444883556876350),(1594,33249297399069380650074144),(1596,6003850748717688448635337563045892),(1599,1544804498559189054),(1600,27649843304),(1601,1062977070912282788),(1602,1121526065091354820),(1603,9076770979996407218326),(1604,75263749797764388233715860),(1605,609136019573626447386241253544),(1607,1121527164602982497),(1608,1153058409308528824),(1612,8265136760400524206236),(1613,125908847091925),(1614,1121531562716487864),(1615,136904567349432),(1616,1148557009912316094),(1617,136904701567160),(1618,1031448024491663570),(1619,1153060608667295957),(1620,1616862093402554430),(1621,7969961830873688367239),(1622,9076626847213796245639),(1624,1603340847884836900),(1626,3088695),(1628,9224493560170953719986),(1629,990910679573217413),(1630,544986138151632964),(1631,12987079838376353505309),(1634,990910679572783237),(1635,1148545463832297679),(1636,1071984270166999255),(1638,1031443076219551892),(1639,8523368657784919343254),(1641,1153061708313141438),(1642,8560329700476840345736),(1643,1139548160517644445),(1645,1062977070777933988),(1646,267426484283635801780595769380),(1648,1139548161390157981),(1649,257522057164172478927826354196),(1650,9076770979996205965462),(1651,1121518367436087446),(1652,1153058409375654104),(1653,140754200355032),(1654,15348159470078624301064),(1655,1441205211233591313),(1657,1148554809748234456),(1658,1153058410315161816),(1659,1720444884832075831),(1660,1153058409308528856),(1661,136903627808903),(1662,130307430326444),(1663,1121518367436087431),(1664,9187519004480523124904),(1665,9076798001593970114695),(1666,76775608134150059854250120),(1668,1396185707164614678),(1669,1396185707164639254),(1670,9445746396616224137297),(1671,77380661420850670529659086),(1673,1616862088905768998),(1674,139102651064525),(1675,118761685901447),(1676,1112516666679009444),(1677,15385134050509878386741),(1678,15101255815),(1679,8302034753247350726816),(1680,1031445275444158612),(1681,990910679572709523),(1682,16913375373),(1684,8302025743848535875744),(1685,1153061706366836926),(1686,8117490718327281238161),(1688,1657385142991847465),(1690,38387453493361538668937248),(1691,9187519006129790566568),(1696,9076798003793396162710),(1697,70126220762173494038659208),(1698,111230510583068041207742512),(1699,1148518522240155798),(1700,7932955736241568268438),(1701,9335065929974743187652),(1702,8523224525002509721750),(1705,25233924197),(1707,8523224517305122979973),(1708,7969952820925654245509),(1709,71637415128356456358346950),(1711,8523395679932774531204),(1713,139654017433777),(1716,8523251547150365376678),(1717,1837528577726980174),(1718,100617462030500),(1719,9445854497302006997205),(1721,1040457421293019305),(1723,1842018980395655174),(1724,8744693534779314937998),(1726,15101280465),(1727,1013428677710069965),(1728,16040902799),(1730,1468229559052197894),(1731,115465033918153988346667030),(1734,1139547611433017528),(1735,140204444491960),(1736,105011481018400),(1738,42374213577183543791396743290506854422),(1739,950360688592978068),(1740,9335097462319832539309),(1741,125908511531156),(1742,111234163051921927255629841),(1743,1153061705090981983),(1744,631423777755100336306609701014),(1745,1720497661725851751),(1746,14093884498193163231319),(1747,99517815898244),(1748,1013431976379072662),(1749,1031445275242807444),(1750,9076843046387410346119),(1751,25233924137),(1752,8560320698774741164228),(1753,1121523865061089449),(1754,130307430383757),(1755,15906668685),(1756,1585320400853245984),(1758,1130524467044843668),(1759,2941237),(1760,1153060609606721693),(1761,9445881507354093748384),(1762,307037240588872628475169177628),(1764,138554371711148),(1765,1616862093402497118),(1766,13208413752811003355174),(1767,1837521980522930254),(1769,8744783632610385698964),(1770,77380587534779236272545940),(1771,71951727107388618047669606339116867622),(1772,11363649242107861958661),(1773,9408979023553500029150),(1774,1153058409375260841),(1775,68917073743751320328970388),(1776,140754468692125),(1777,140754468577477),(1778,170428262178854),(1779,9408979012556504359090),(1781,13134550210374361784388),(1782,8117526774614909689990),(1786,1396163716931960851),(1787,13503584176538181550119),(1788,1918587496001439842308),(1790,9408884439712303276198),(1793,26296165952668867930267652),(1794,1139548160517742749),(1795,1657381842846081063),(1796,1032535084037082625523725967380),(1797,93702007797182400056147986),(1798,999917878961578119),(1799,7220795340957158942497085518626852),(1801,1720444884026613847),(1802,8302034716959037333646),(1803,115457101791187840623108118),(1804,3763487110841554223108),(1805,38386900045993434027507756),(1806,1148557008301703351),(1807,1022438075987951764),(1808,1585320401457225760),(1809,1121522215793647785),(1810,119311306784854),(1811,75264192533139553281425462),(1812,30829305680793252013326340),(1813,191870819483724),(1814,136903760986196),(1816,4685936921015491215398),(1817,81073589989720068),(1818,17531416839961858464342022),(1819,1148557009912447198),(1822,14093884489946423287870),(1824,1022632168259496368033604354070),(1825,999917878961954963),(1827,11363649242107862130708),(1829,8560118009301034123397),(1831,8744747577974843482260),(1832,8560329705974398263431),(1833,1918587497101152796676),(1834,1783478785128718412),(1836,1071983720276615337),(1838,11437445230550093045801),(1840,1720444885033345086),(1841,4686036001307274756144),(1843,38387195256937462955900969),(1844,56829324605287432133439569433671221335),(1845,12617996332616565317651),(1846,56494056017969720086927536568496480277),(1847,108312298430598),(1850,1531345375045763140),(1851,9076653869361651949734),(1853,887277854189723746),(1854,1603338648727339053),(1855,33551012259561783922475052),(1856,27447959598),(1857,4612091385279905480750),(1859,97318457409577),(1860,161082346160172),(1861,17531343052985563626119172),(1862,1711436585126027349),(1863,135802035544228),(1865,257522057127387092016683155488),(1866,1531274456680013892),(1868,4021845121114304888878),(1869,1531339877957410836),(1870,810742502202318997),(1871,1531292598890307652),(1873,107598235323386772274356229),(1874,210015244632123),(1875,143617668984422448746939432964),(1876,1657384043480219689),(1877,1711436585126060123),(1878,9076653868811761819798),(1879,1720444885033345118),(1880,15054128484548451450912),(1881,887275652884635668),(1882,145689183371308),(1883,8302034753247149424800),(1884,1787968085936906244),(1885,30829748429675369062522886),(1887,13909408048608015351885),(1888,572025880273805374),(1890,222109872152620),(1891,945894393560854487196821405758),(1892,115465624213968196416880702),(1895,15089679871965743341574),(1896,13208620918393929523270),(1897,13208422760010325221414),(1898,115465624213968196417077286),(1900,14647106637931078631428),(1901,767548818549701475573201682436),(1902,14647097629632178044934),(1905,250091091644622525645348741157),(1907,1657381843852976176),(1914,140204712927415),(1918,9408979023552627589310),(1919,1711436585126035507),(1920,13577366645383625285680),(1922,69521425837986203972141206),(1924,53803323994527483543601180),(1935,115461750888668850079776862),(1937,9408695262138332397718),(1940,10773389486384832880644),(1943,6003848288856504240121924827627524),(1945,123324527485173324740878398),(1949,631424986976103888759909777558),(1950,631424986976103888759440015510),(1953,1720444882952634415),(1955,7305658333200229924999),(1957,13429788191944442880044),(1959,243207025671061508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2844502854310a1 0x3e439a87930df2 0x6b41f18007012e 0x38c262824105ea) (w 0x99204bc7b101c2 0x1aec4948b331752 0x2cca07cc79b0f26 0x150c50887350ad6)) (q (w 0x1ffc07080f90ab2 0xf8c12085f1000e 0x57616d884081f3 0x214407c84bd12fa) (w 0xbd4426869513ce 0x2df431a40f9812e 0x25c48480f886b7 0x21140db828700ea))) (q (q (w 0x1d42c9876a80eb 0x1ba44284097836e 0x213c06d856b0aa2 0xab4391825d07f6) (w 0x36e15685930f56 0x25c06d890906b5 0x6dc2c98075055a 0x67430c853080eb)) (q (w 0x47c0328732812f 0x7ac0f781f10386 0x180c0df8e0517f6 0x12ac0ce80970bf6) (w 0x17fc15240978292 0x1d442940db8be6 0x3e62fd866680eb 0xda411e83b70b9d)))) (q (q (q (w 0xd1c0cf8053010a 0x16e42d98e1880a7 0x6de0f285dc810b 0x6fe0838ad90cd9) (w 0x7c627785c315f1 0x6ca143c0151c65 0x1fb42e0435b8ae6 0xe8e07f813486db)) (q (w 0xede47c898f1361 0x1c1222ec74f0ea2 0xede0ab8707076e 0x2102259c4dd14a5) (w 0xaa44ea45278282 0x14c602d80750176 0x2f022a1c04506c9 0xcc41ff803108de))) (q (q (w 0xdca2a8c3fb0632 0x15666e78b2d1d26 0x6961a381a51535 0x51c597831d1ce9) (w 0x151c0de88411bf2 0xf8c42784790af2 0x38c050825d0176 0xbd449d88370f62)) (q (w 0x2b9a0dec4c51086 0x37e438788510ae6 0x4f40a08835073a 0x106431789510cf2) (w 0xbd4262822f04ba 0x1ec407180a101be 0x6f22a3c84710ae 0x211c2a384790b0e))))) (q (q (q (q (w 0x14c4426884310ae 0x3ac20dec07500b6 0x24cc46d84710f66 0x156223cc3e30846) (w 0x11e623c84c3097e 0x214a084c109062d 0x301442341bd837a 0x15e460f8cec8a8f)) (q (w 0x7400d8013045e 0xde2009ce03109e 0x213a00dc587198e 0x1f642d888510ac2) (w 0xa0425e873913ea 0x6c0fb82ed0ffe 0x180c009868f0c12 0x7440f78273047e))) (q (q (w 0x37844a385651102 0x1a3c12e80bb020a 0x114459640138a8e 0x19942ca84b71476) (w 0x1a3c32389470aca 0x50411785790d62 0xa2c42788410182 0x191c1fd80a101c6)) (q (w 0x2554084401b8d1e 0x32840c282ed050a 0x24cc23c84bd0d62 0x2f40a0822f0af2) (w 0xa2c42788410182 0x6c347864707c6 0x2c4a009c5470026 0x1aa403a80131452)))) (q (q (q (w 0x210c0de868f0c12 0x75c2c186a08027 0x6e180851b016e 0x2cf2009c01310a5) (w 0x6160a183cf0eae 0x6f6277830b12ad 0x1b40fbc083093d 0x4e009884c8517)) (q (w 0x146c2c085c30aad 0x183c1548d8c88f3 0x12ac6ef8bc0893f 0x14c442345478d2a) (w 0x2cac62481088a63 0x213c4208851045e 0x215c17a884313ce 0x1d405d85470a62))) (q (q (w 0x241a298c05b0026 0x151e34a8ce10be6 0x9ca24fc49f108d 0x15cc08487530e12) (w 0x21442fc8187045e 0x1a5405d89e7120e 0x215c421884105ea 0x4c03a849f0a8e)) (q (w 0x1f72084c53100b6 0x15442b08363039a 0x16c41dd83b506ea 0x1a542708ddb1a1e) (w 0x15a44f386090c8e 0x2c40c3844d19e6 0x15a44278851045e 0xf8c4f3844d19e6)))))) (q (q (q (q (q (w 0x210c60288470176 0x4243048695057e 0x4e009807500b6 0x381202dc5bb12a1) (w 0x12ac6e98123147a 0x4e00988528163 0x2392084c20b0d11 0xcfc0f841cd9da6)) (q (w 0x20dc6ea89c103e3 0x1d8c71b420b9276 0x1b1c05d820b097a 0x24ec41b420b909a) (w 0x127e4e08664857f 0xafc25e8e370b86 0x191c363820b028e 0x82e03a8851109a))) (q (q (w 0x4c2a0856b10dd 0xafe03a884f0d8e 0x82c1768685093d 0x215c3238609057e) (w 0x289403a884d0d8e 0x16fc60888ce8417 0x31fc50242bf85ea 0x131436c87730b76)) (q (w 0x24ec2b58837028e 0x211406180c50d5a 0xf8c3d880a101c6 0x131442786c70176) (w 0x164c6ee884705ea 0x214224fc0750026 0xaac36b81df0ad6 0x1d43638013108e)))) (q (q (q (w 0x38640a2823c8a63 0x2844502817d0666 0x20d4417873d13e2 0x19ac0fa85bb0cf2) (w 0x38c35686d9098a 0x3142b587b110a2 0xbd442280c3017e 0xf8c105849f0a62)) (q (w 0x164c03a884f109a 0xafc36c40c38026 0x35dc35687df0afe 0x6b412087b101c6) (w 0x1d406280bf0026 0x1a920a2c4c5108a 0xf8c50288cd066e 0x9545ab420b898a))) (q (q (w 0x13f224fc29d038e 0x100c4fb846f0796 0x127c0be81950aaa 0x20dc2f282ed00ce) (w 0x89c3398c731c26 0x288c3ec87b31066 0x18bc105879711b6 0x91430781df10a2)) (q (w 0x215c2628145108e 0x1ea400380bf018a 0x147c03a86c7108a 0x247a003c0130b1e) (w 0x1c06141458c12 0x144c3634007909a 0x1e03a80070d2a 0x4c003824b00e9))))) (q (q (q (q (w 0x1dac00340c3908e 0x21433c41df8026 0x24cc35c88f901c6 0x32fc0a084810f66) (w 0x27c08188410182 0x21626282f507c6 0x2140b6863d001d 0xfec428892b02d6)) (q (w 0x1c8c03a80bb055a 0x213400980070b26 0x30c009859303be 0xcb402f800e810b) (w 0x30639088130fca 0x304427856b010d 0x2ec156825d010a 0x4c003859300ea))) (q (q (w 0x4c00382ad0eee 0x88c38d400790a6 0x15d442840138456 0x15f443840759086) (w 0x293c6378678810b 0x23e446d84c5140a 0x31a41bc4087900a 0x6e323801b0b52)) (q (w 0x21a060c3d31a51 0x2f4c002408785ea 0x3a0efc0070187 0x15b445d420b868e) (w 0xbb433c424b916a 0x8f430185b1054a 0x108c19980df0ac6 0x186446d88f9140a)))) (q (q (q (w 0x5242d1449f898a 0x14c615d8d1a8a27 0xf8c3118087108d 0x2eaa2a3c0050ad2) (w 0x17ec33245518aee 0x155e4cd80048aab 0x9545e44559800e 0x6741808d690c06)) (q (w 0x43610b810c8aff 0x9dc78482a50036 0x39641dd819d0c32 0x2f24441401b9ae6) (w 0x6c11f825504ca 0x10040a785a70902 0x24a424f80c70a72 0x201418c80df0d76))) (q (q (w 0x26d454b8811100e 0xf8c1fd84190c46 0x15a428d8775033a 0x35cc1998007000a) (w 0x214200dc55903be 0x1400d85a38ae2 0x100a00dc84d000e 0xeec4e088570d42)) (q (w 0x67424f8d731cb2 0x77c002856907c6 0x1c31188050ab2 0x21342b888510d8e) (w 0x6e00380050036 0x204435d895f108d 0x31c0a788450c46 0x2902201c9b50632))))))) (q (q (q (q (q (q (w 0x27041bc800f07ee 0x331c5f48ad11412 0x100c363854710ae 0x6c0ef80050ad2) (w 0x21342ac851b000e 0x100e2d180048037 0xa9200dc0070036 0x99411f891d021a)) (q (w 0xc6423780c7029e 0x39641f189b50802 0x2a5c06f819d0c32 0x15640ef8d730666) (w 0x201c49488110d76 0x25a2a3c0070c46 0xfec2a386c7011e 0x37c00d80050ad2))) (q (q (w 0x236c21084bd152e 0x35cc1998623100a 0x1c1f1855903be 0x19ac03d8abe812f) (w 0x25c43e8be9068e 0x35cc1998a9701be 0x15640ef80070caa 0x168c13b801b09e6)) (q (w 0x3b1203dc007000a 0x1084526803f0ef6 0x116c1b884c9119a 0x99416c891d1126) (w 0x11bc1c180c7029e 0x26d432184010632 0x13cc0ef83e30caa 0x24a440886bb0036)))) (q (q (q (w 0x201447c88db100e 0x1ec16d85410c46 0x2aa04bc0070ab2 0x1b1c08584ab0a26) (w 0x188c00d83e3108e 0x77c28d877500f6 0x1c00285690ab2 0x25c06280bf0176)) (q (w 0x37c685401b908a 0x1400d85a280f7 0x3acc101401b800e 0x77c2ac801b000e) (w 0x1c00285a3012f 0x2ec5018846818f 0x42e2ac81df0036 0x42c426808710ad))) (q (q (w 0x142b4862307c6 0x2102063c0c7000e 0x12045e482530cae 0x2fa4568884d001e) (w 0x24a41ff80c70c8e 0x80c18c83e3100e 0x156428d87750c46 0x142b481df0036)) (q (w 0x31e0038403000e 0x148409187a300ed 0x31c08788410292 0x15a428d8a0b0eea) (w 0x24a41ff846f02da 0xf8c05d8623100e 0x6c04b82030632 0x15645f48007000a))))) (q (q (q (q (w 0x1e003840303be 0x6e4c788d5173d 0x16e762805b0e31 0x1c946c284550841) (w 0x263c70440778eda 0x31e2bc8b4f012f 0x35ba085c68f0e55 0x117418b410f8d2a)) (q (w 0x64e01c819283bf 0x2cd413285d112c9 0x1c3c4c7809711f2 0x55c2bc87070e0a) (w 0x290c0c981ba812f 0x1b4c3a486fd012e 0xb640ef82f7039e 0x8bc0ab8579059a))) (q (q (w 0xcfc1918378812f 0x16541b4836b18d2 0x15e454a80c7078a 0x1b4c37e8192818f) (w 0xedc52180c70402 0x150416682d90622 0x6ea063c055045e 0x210418880c7076e)) (q (w 0x215c26280970282 0x18642a0844b0216 0x55c2bc80071092 0x43c4264097845e) (w 0x1c4248619012e 0x2114421884f0b0e 0x322204bc84710a6 0x2de40f7865f005a)))) (q (q (q (w 0xca44f6872b0a72 0x2de40168c66818f 0x160c19489ed088e 0x12b41bc410b8a36) (w 0x160406341cf8936 0x146c42988490c16 0x140a04bc007012e 0xfc44c441818302)) (q (w 0x1747a341df819a 0x2de40168aee876f 0x12c42c1832913da 0xb420b44038a36) (w 0x26ba197c32f14d2 0x13143ce44559d8a 0x69c1a383b688b7 0x11bc34d8664876f))) (q (q (w 0x215c262845b09fe 0x210222dc4f30c3a 0x1ebc427445d9b82 0x335c3a685950b52) (w 0xb6c4d7884105da 0x116c3238bd3045e 0x116e00388491086 0x48c06983b7001d)) (q (w 0x20dc03684b114e2 0x5040a184531082 0x1c424845b027a 0x23441d58e7e876f) (w 0x108c213894307d2 0xeae2628bc31c42 0x8146ca83e912dd 0xf1c2ca85dd0b62)))))) (q (q (q (q (q (w 0xbb44b18cd70796 0xb6c4d782cd1082 0x215c3238bd3045e 0x212430c88430756) (w 0x34c09143ab800e 0x3c258845380d6 0x3bc0748841106e 0xeac09e81410286)) (q (w 0xad416c83b701be 0x204435d88451092 0x23e446d880711aa 0x1fd44078939100a) (w 0x1c30e8623101a 0x16542e88f1e8757 0x25c1d58846876f 0x3b1412183168757))) (q (q (w 0x9940be89be8487 0x1aec38781571486 0x144e041813888b7 0x160c4f644df89be) (w 0x76c2f145218a36 0x42c42741db83c6 0x1864421884508b6 0x68c10d410b909a)) (q (w 0xde411d81d70b8e 0x4a4035807300e2 0x48c07f80fd0256 0x3a400780d3023a) (w 0x2134251810b01de 0xad416d88410292 0x212442288470c3a 0x21343118811000e)))) (q (q (q (w 0xe2a039c0970756 0x25e0ce82ab115a 0x42e03580610125 0x95c3fb8cbb0415) (w 0x20020f1c6030c0a 0x48c36c80fd00e2 0x4406986ad023a 0x199c0158dbc80e3)) (q (w 0x5240698dd30246 0x73c333402b8946 0x170c0a781c303d6 0x95447182651792) (w 0x191c0ce823f0c06 0x29a2105c19d1a8e 0x295a11dc51b02de 0xbb42d8823d11c6))) (q (q (w 0x127c2f388d10ce6 0x23e446d8619098a 0x4360868e5884ab 0xe2e16782df0e31) (w 0x90e12181cb0db1 0x131412183c700ed 0x3bc02f80528757 0x77c007445b8b16)) (q (w 0xb6c420802b093f 0x32941f8800e8057 0x127a2a3c58b0476 0x151c015449f81a6) (w 0x211c22384a308b6 0x1cc42280071092 0xae32a84cd0cd6 0x95222dc91d10ad))))) (q (q (q (q (w 0x351212ac19d0b16 0x2a43bf44cd862a 0x191c22986db0416 0x51c42084b1108e) (w 0x20dc03382db1082 0x162c323899b1b3a 0x2b44536800e8417 0x162c30c851b0476)) (q (w 0x95442b86470416 0x1aec0038849108e 0x203c49c88051022 0x2134311880d0fea) (w 0xae42280730056 0xbb42b386031ad1 0x250c46883330b62 0x236c47c8423084e))) (q (q (w 0x914533420b8c32 0x186401588530b12 0x1c03988471092 0x3f469685ac8057) (w 0x8dc11a81d717ea 0x8ee066881e80e7 0x1cc28d80591535 0x162430581c3046a)) (q (w 0x182c2c38a66848b 0x182c2c3872a84ab 0x3c13c8842884f 0x38c0708071075e) (w 0x52442b823b1a16 0x12c4166814f17a2 0x1c42482db1082 0x215c262894c875f)))) (q (q (q (w 0x722229c6370c8e 0x20dc033814700e6 0x162c290899b1b3a 0x20343fa880f1272) (w 0x201447c884d08a6 0x210425888530c46 0x1ce003884905b6 0x30c42a3c521109d)) (q (w 0x1cf41d780731086 0x2604311814f1022 0xac442980071092 0x1ce422802b04ee) (w 0x264c0878589055d 0x182c003884904ee 0x37645288a04875f 0x80411e8e290666))) (q (q (w 0x1e544ed80e302fa 0xbd412085411a16 0xb6c22e42018b62 0x12c429384fe88bb) (w 0x384356455988de 0x288c6ec8d8701c6 0x80439a873b131e 0x18bc16c8719109e)) (q (w 0x234433c86410b76 0xbd42628241129a 0x912100c589035a 0x53c1218841027a) (w 0x376413286ad05b6 0xfc420742458cd6 0x213c5f48329001e 0x14c2ac8067048a)))))))) (q (q (q (q (q (q (q (w 0x38c0be890500ce 0x342c3ca89db01be 0x1d6439e86bb1272 0x20dc10088351066) (w 0x90400388491276 0x2134262866b0c3a 0x1cb2100c58905ea 0x391c2bc8e9907f2)) (q (w 0xb6438d884f165a 0x19042dd862f0b72 0x9044a689bb0cf2 0xe74427424585ea) (w 0x342c723813d01be 0x1d6439e86bb062e 0x210c1178245106a 0x9dc20c82f50402))) (q (q (w 0x131433588450482 0xac03983af109a 0x80634784268057 0xac42b80071092) (w 0x18dc477402b80e6 0x3482039c5f30bf6 0xd4c20a4245888e 0x2ff4734439d8fee)) (q (w 0x2f5c2fd85ff0c6e 0x370431b88db11f2 0x1566262819d075f 0x1efa1d7c4c5075d) (w 0x17f43ce841501d2 0x13141d781a71b82 0x28fa1d7c8f90962 0x16f6258864907de)))) (q (q (q (w 0x25e2c480971bb9 0x170634a84491005 0xdac20883470f81 0x17c62c3844b06d2) (w 0x18041f88acd001d 0x17c42088417004e 0x17c630585870896 0x342c474873713a1)) (q (w 0x16a314c4c505ea 0x16e11782df059e 0xfc41a886e5001d 0x10442f8832b0c02) (w 0x18be2c3860b082e 0x78a31ec2051509 0x351c3018605073a 0x86a0f1c19d0b16))) (q (q (w 0x66411a80810616 0xe760a385230b8a 0x387c1f089130fed 0x3bc007832b082a) (w 0x12c42c581e301d2 0x335c6da812083c7 0xc8c0bd800f01f6 0x191c20a8dab0656)) (q (w 0x291c232417b8962 0x18be225862e8c87 0x57232bc3e90845 0xc8c1bc80c10292) (w 0x111c2088c6707de 0x128c422802b0176 0x19860038849109a 0x32634f86d50191))))) (q (q (q (q (w 0x2ec2ac82b5075d 0xebe00388490056 0x140c5a483c70e49 0x15660a082431c42) (w 0xebc423845308b9 0x23e449c85591082 0x2044402880f0eb2 0x1c42486230d36)) (q (w 0x1314279884510a6 0x151a1d7c8570cc2 0x39aa229c14f02ae 0x51c291445d87d6) (w 0x3d3c1f584228a47 0x273450245478192 0x2794468867902fa 0x131446e88db11f2))) (q (q (w 0x12c40ae466185ea 0x44007462f8c5e 0x2104064805303be 0x1ecc41b855900ce) (w 0x37c07180a10e9e 0xbd431486611276 0x18bc42382af0482 0x2114482858714ce)) (q (w 0x2134262860b0c3a 0x1c42483af0b82 0x14e42b802b0176 0x32617d817f1421) (w 0x14c00389c71091 0xe76258839c81c7 0x212405d81e302b9 0x188c40288db000e)))) (q (q (q (w 0x1094261833a83c7 0xfac050875b156a 0xe402b8e330d7e 0x8bc57381b30376) (w 0x236c408870f1b3a 0x1fd44078939100a 0x114c19dc623101a 0x78c1d7c84317a6)) (q (w 0x2114323802b0a82 0x212402980e3109a 0xde20f1c853000e 0x3674663899b1412) (w 0x5ec41b860107de 0x5742c58647073a 0x20343fa880f1272 0xac41d788450c46))) (q (q (w 0x212401580bb0a82 0x21340298647000e 0x211442981e301c6 0xac10080528057) (w 0x3aa2015c0071092 0x1f404a4053878a 0xe341da837881c7 0x78e05d8a2c82f7)) (q (w 0x103a100c9b912b9 0x1eea158c49b07de 0x17ac56141e383c6 0x236c475438d87c2) (w 0x189440888050e7a 0xa146048560873b 0x328471b82ed0b62 0xf4c28443af830e)))))) (q (q (q (q (q (w 0x2a406c43eb888e 0x111c1ec850888a7 0x15662fe8d4a87b3 0x1562087c5f3021d) (w 0x128c65386650a66 0x11242518665021e 0x14ce26e867a821f 0x156638781871bad)) (q (w 0xc5a242c4850a09 0x11bc4704629843e 0x1c71084ff1746 0xe3455a87610142) (w 0x13fc237801b0176 0x201c46a88110e1e 0x203c49c880511b6 0x2860ab857b0c3e))) (q (q (w 0x21121c6cae70a8d 0xbdc3144547932e 0x64e0c981b28c53 0x6e46a81e30035) (w 0xe2a0f1ce130e49 0x265c43684750e4a 0x22d410280a11106 0x19942ca86470bba)) (q (w 0x388423783c70cd2 0x203c49c84ff0a06 0x8bc18b880d0fea 0x28631388110eb2) (w 0x220c1c5899710d9 0xf2c102801b0e4a 0x191c75485dd116a 0x19a433285950bfa)))) (q (q (q (w 0x251c42b401b845e 0x25bc10285dd0b2a 0x130c25f83cb045e 0x18be313880d0fea) (w 0x25bc330c2050bb9 0xb7c31746739676 0x2c9c344462f856e 0x1414317886d128e)) (q (w 0x12fc00d846f0962 0xbb405084bd0986 0x1d64403822f062e 0x1fd440789391022) (w 0x210c4398627101a 0x20c1e28d788037 0x20e40e78ea90b5a 0x251c33285950732))) (q (q (w 0x5040a188570c8e 0x1fd432a801b027a 0x210c4398627101a 0x16c5a487248037) (w 0x1c045a6405b9c42 0xfc1d580770e82 0x2861f48a050846 0xc3c548805b1b8a)) (q (w 0x199431b8677129a 0x140c710846f179a 0x1c32a862909fe 0x24e4408870f0eb2) (w 0x2f0c46d8843101e 0x201447c801b098a 0x19da1d5c8730c4e 0x23e433286370622))))) (q (q (q (q (w 0x16b62628627100a 0x16b4317c4b11081 0x21cc00d83ab0282 0xeae31b8bca8037) (w 0x16b654885e71579 0xa1a33dc18717d9 0x1edc4eb81b31bea 0x265c2014287830e)) (q (w 0x8e410781088807 0x17746cf84fe8213 0x251c332859508de 0xc5c17688570c8e) (w 0x203c49c88110eb2 0x189c40687f5045e 0x3aa41e280208473 0x13bc2ca85a90212))) (q (q (w 0x20e44368083128e 0x195425884ad039e 0x4f40a081431246 0x20343fa88430472) (w 0x73a010c01b0c4e 0x21d4332851b198e 0x15a443c85710c8e 0x282010c01b0042)) (q (w 0xedc02d8dc50f3e 0x140c17a846f078e 0x18a44d784ff1c42 0x1d6411780070caa) (w 0x203c49c88110e1e 0x2f0c46d880d0fea 0x15f4313880511f2 0x100c42840a1898a)))) (q (q (q (w 0x8bc53985b31082 0x50409e84c50afa 0x2840a0862f0142 0x213400d80211086) (w 0x2a441d5879e8037 0x20343fa880511f2 0x2af420e89428043 0x26e446d85b316f6)) (q (w 0x18f433340a191f2 0xf2c24241098716 0x12c406a82068473 0xede71584928757) (w 0x100e2da83351205 0x140a20ec0d5165d 0x201447c88db179a 0x1072242c80f1272))) (q (q (w 0xeac015441d8962 0x1ebc2a5833a8c5f 0x1aec3878a4302ae 0x177440388d51022) (w 0x188c40687f5045e 0x1dc59c433b8af6 0xcec3a08153176a 0xfc2ca85dd040a)) (q (w 0xadc21084230cce 0x13ec6e289af07d2 0x15ec003865508de 0x20343fa880511b6) (w 0x26ba03bc22f0c46 0x87e1c582f3043e 0xcee5218e070db1 0x1b6231ec5991d51))))))) (q (q (q (q (q (q (w 0x42234fca4303fa 0x8bc1e389af0e4a 0x13fc281846f08ea 0x203c49c857b1c42) (w 0x188c40687f50282 0x214439483788213 0x199c24d84ad108e 0x8146e685dd0b2a)) (q (w 0x1c944b7821f03fa 0x130c25e88051372 0xb3c16f89af097e 0x15ec311880d0fea) (w 0x4243238141045e 0x50434d82390c8e 0x210c279801b0c3a 0x426311880f1272))) (q (q (w 0x24e427f80770a05 0xa7203bc623101e 0x18541848e47047e 0x2bc40be8847071a) (w 0xad44288a430ab2 0x21041d5802b108a 0x1c1178077027a 0x204435d870f0af6)) (q (w 0x42440289b911b6 0x191c33588430c46 0x13cc00d861d0d36 0x2104317885080ef) (w 0xf1c2018503027a 0x13cc00d861d0d36 0xe361e5863c843f 0x210c2bd821f00ee)))) (q (q (q (w 0x203c49c88051372 0x424311880d0fea 0x107434f884480ef 0x210441b8725028e) (w 0x8bc408870f135e 0x191c40789391b3a 0x13cc00d861d0d36 0x20343fa84c30af6)) (q (w 0x12fc08488430c46 0xeac422421f80ee 0x4f427c88410676 0x1c3c2bd8725043e) (w 0x20343fa81091022 0x187434d88430c46 0x12fc26184f30036 0x20343fa838d00ee))) (q (q (w 0x213c42186230af6 0x53c5ad836480ef 0x42619485210b06 0xde210fc34115f1) (w 0x13fa19dc3db07aa 0x19821c6c4bf08ea 0xb7c167871b1676 0x8bc59683c7062e)) (q (w 0x20343fa88110eb2 0x203c49c8e210a06 0xe3432a88430c4e 0x1076313880f1272) (w 0xc5c16f82cf0ce5 0x10742618843045e 0x147c32a838d0472 0x24e4408875900ee))))) (q (q (q (q (w 0x189c40687f5101e 0x78475a8056883b 0x152c0dc81b3002a 0x814199810910a2) (w 0x10842ca803f0bba 0xadc1f486670846 0x210c11783171b8a 0xf3c1e3869b0c8e)) (q (w 0x140c710846f078a 0x1874003865509fe 0x1d6403b84f30036 0x201446d88110e1e) (w 0x20343fa880f1272 0x37da084c41d0c4e 0xbf40d985dd030e 0x7840f2874b0fd6))) (q (q (w 0x19cc59687250396 0x191c4b183cb056e 0x210c117869b062e 0x42426284c3097e) (w 0x13cc00d861d0caa 0x1c3c3ac80770a3e 0x1fd440789391022 0xde2084c627101a)) (q (w 0x17dc1f781cb837a 0x191c2588dab0a46 0x3bc49241e1873e 0xc4472e88470342) (w 0x211c1888e5c85fb 0xad442882fd04c2 0x334007802b108a 0x191c0f080d301aa)))) (q (q (q (w 0x210441b84b10d36 0x13cc00d861d1086 0x189c408873d00ee 0x42608481430282) (w 0x78630382691b55 0x784130c3ef06f1 0x282429c8cc70cbe 0x146c30885210056)) (q (w 0x1a6c43a83290c8e 0x13cc00d861d0ae2 0x6e084856900ee 0x1c941c582f311a5) (w 0x42606f8ab480ef 0x1b62070c0e11db1 0x8e403b41e18e4a 0x152450085dc84d3))) (q (q (w 0xfa421087fd0a8a 0x1dbc2ca82bb0926 0xb6436c8cd70e36 0x195427f8e21059a) (w 0x24e4323866b000e 0x236c40687f5101e 0x90442888cf100a 0x210431388110e7a)) (q (w 0xaee12e802b05b6 0x51c03383d50d55 0x178c6ce821d106e 0xedc1bd838906f2) (w 0x191c00386550a0a 0x20343fa880f1272 0x78217ec8410c4e 0x12fc2de82fd0796)))))) (q (q (q (q (q (w 0x233c15d84bd0986 0x1cf400d88511082 0xb6c12086271022 0x3d1a0f0c25d0056) (w 0x5f406f83e91396 0xe7438d8b2d001e 0x1334038823b1422 0x19c18882cd05b2)) (q (w 0x1fd4323801b08ba 0x50c41b813d101a 0x20144dc88db13ae 0x1cf41208851119e) (w 0x210425886271022 0x97401582db03c2 0x1c427c84cc80e3 0xb6c0f088410962))) (q (q (w 0x189c40687f50c8e 0x7861c6826880e3 0x3540a389a3040d 0x20dc0f08841040f) (w 0x13fc23783cf078e 0x20443ac801b0a06 0x2114313880f1272 0x12c4103423b80e2)) (q (w 0x36740f088371082 0x6c422823b0986 0x24e440887590c8e 0x189c40687f5101e) (w 0x3544d141e180e2 0x211442083ab0962 0x1c40f0813d0282 0x162c04340718036)))) (q (q (q (w 0x19e4210854b10a2 0x131417a8a4f11a2 0x236c038801b10ae 0x1c6313880511f2) (w 0x21e2c8832906c9 0x23542e8825f1961 0x351a0f0c627100e 0x1ff411f81e104f6)) (q (w 0xccc043884f0a2e 0x115c55a842101be 0x19c16d8dc507d2 0x191c6ce83c7106e) (w 0x211c00d80070caa 0x974015885100e2 0x1fd440289b911b6 0x140c1e28e21101a))) (q (q (w 0x189c407893909fe 0x90c2d981e283c3 0x38840f08857090a 0x21443ac88f91272) (w 0xac4088805101e 0x1f920f0c25d0c4e 0x42443541e38b22 0x14745368de707c2)) (q (w 0x211c30a86470036 0xc046b4410980e2 0x35b40848165033a 0x6c3c882a70146) (w 0x4260388847049e 0x26740cd8977014d 0x81e3c882a70536 0xa9c10386eb0f49))))) (q (q (q (q (w 0x28464042078f22 0x20dc03381e3109e 0x28615385b313d2 0x67406f820b1901) (w 0x215c050885106de 0x78442282a70212 0x28603888470036 0x4262f5841b0a99)) (q (w 0x176c7038ecf1ad5 0x1fd440789390a0a 0x7f44d741e1901a 0x2cb4381818f0446) (w 0x2e1429c418f83c2 0x21c2c88329078a 0x2b8c2a7884f0a2a 0x6b41998337031e))) (q (q (w 0x20144dc84bf0986 0x63a043c80d0fea 0x21c2128553007a 0x367441b80670212) (w 0x236c4dc89390fea 0x189c402880f101a 0x6c0d6802b10a2 0x29642d884bf0986)) (q (w 0x1c442384bd0c8e 0x81c05084c510ae 0x28426288570612 0x21e03888470036) (w 0xf2c2ca872f0bb9 0xb3416c84cd19ae 0x214455a83e9062a 0x189c40687f50056)))) (q (q (q (w 0x21042588647108a 0x3a050c0870282 0x295403780d301c6 0x139c277837907b6) (w 0x18543238f3b14e2 0x2820c7c0670612 0x211c00d818f01be 0x50c41b813d00e2)) (q (w 0xac04381411082 0x31cc18980208143 0x23e405088570d36 0xac4288627100a) (w 0x210425884f30c3a 0x14da050c0870282 0x874085418f854e 0x3a407788ab001e))) (q (q (w 0x296479d85b11b02 0x1fd432386150612 0x131427c880d10ae 0x2844288627097a) (w 0x210441b818f0056 0x21c09e81410286 0x1c6038801b108e 0x27b2043c8f90b59)) (q (w 0x5b429040a18b22 0x6c2d1802b1336 0x5b4015401b80e2 0x128c22d40718a42) (w 0x235c0f28b3a8217 0x384c3cf8d310702 0x203446d88f90fea 0x16cc1178627100a))))))))) (q (q (q (q (q (q (q (q (w 0x7862f28a90831f 0x290200dc01b1099 0x343469841e387de 0x247442b85b30042) (w 0x8bc310880d0fea 0x6c2b884a3088e 0x16643ae40219086 0x2dec5718e130b36)) (q (w 0x1fd442b85b30f3e 0x201440689b911f2 0x6c34885710c42 0x844278843045e) (w 0xdac02383608417 0x19540c788568477 0xa920c7c51f0ae2 0x1a440c7425f81de))) (q (q (w 0x210c00d820b0042 0x166415c402190a2 0x385a0c7c5db1c0e 0x384629420b883e) (w 0xbbc11487150d5a 0x2dec1058c7284d3 0xbd422d420b8b66 0x82c42b427b8946)) (q (w 0x23e4427827b138e 0x6c31388051372 0x9ee085801a8417 0x38d4707815b1089) (w 0xbb417882f7040e 0x1e7a103c847035a 0x52c41b823312c2 0x31cc31b84bd0a16)))) (q (q (q (w 0x63c1e2820711ca 0x100c5718e13066e 0x26e447c87f516f6 0x201c402880d11aa) (w 0x145c25181ad0c3e 0x9ec42784470b66 0x154400d80210416 0xde40a480c0831f)) (q (w 0xfc4504832f01b2 0x329412282b10c02 0x128c22383290b22 0x9740c780210036) (w 0x329430080a0840f 0x6c251884502da 0x21440c78021040e 0x28673e87408043))) (q (q (w 0x36b20c7c02b0041 0x81e30085f70b16 0x82e3338b1f04e5 0xb2a13dc3950ccd) (w 0x26c04a836303d2 0x1814191820a83d3 0x128c5838c670bfa 0x1740f442b9888e)) (q (w 0x4fc41b83df00fa 0x97a0f4c841027a 0x1864127825f834e 0xc5c17682f5108e) (w 0x354007834703d2 0x1d6415c80cf01ae 0x8bc31088110216 0x63c01084471086))))) (q (q (q (q (w 0x186473b410b8036 0x1f0a0f4c19d054e 0x81e2238b07040e 0x358c47e826b0385) (w 0xda411e83d3138e 0x3c1a3819f00be 0x162c10380cf01ae 0x63c0858207888e)) (q (w 0x21ca085c01b0042 0x6c0c7810b040e 0x83c0e1410b8042 0x35f41a383608387) (w 0x5e415880cf001e 0x5d400d84a3088e 0x14e403885a9031e 0x146c29083290b06))) (q (q (w 0x22d200dc0210216 0x82a010c8bb05aa 0x17f43028cd7072a 0x14dc3158b6d082e) (w 0x1732038c4b101aa 0x8542ad810b8776 0x1a242fe80db0872 0x12d20bcc6150d0e)) (q (w 0x1104217418f88c6 0x1a0411e420789b2 0x110c679420b90c6 0xae64048620841f) (w 0x30642b28535163d 0x19e215dc2c704b6 0xa6c45482ed097a 0xb562c3855c8597)))) (q (q (q (w 0x6ca17ecb2d0a01 0x5fc753432f802a 0x53c28a853a86df 0x1c2c3ec81b30a9e) (w 0x165c2bc85dc86f7 0xbec0c5877c8713 0x157402881a8871b 0x1a4461f40518abe)) (q (w 0x125c32486648353 0xc3610b830c873b 0x135c220833d085d 0xede61a800e8757) (w 0xf4e22084d714a5 0x185c21786010acd 0x106e65a8a1087d3 0x81a20ec6131bb5))) (q (q (w 0x12740f142078c26 0x3d4076800e83c7 0xb841688e1a883f 0xb8416887148847) (w 0x115e34085ce884b 0x116e30984d91df9 0x19a433386470d35 0x1f5c0d7852c88bb)) (q (w 0x3184416882f11aa 0x165c28b8eaf0b66 0x11d62398372835f 0x10ba21dc0d50875) (w 0x1692242c5f90c0a 0x14f2249c71b0fce 0x16246a144ad8b02 0x138c1bc44b58556)))))) (q (q (q (q (q (w 0x1d9c38a44cd89d2 0x18e4485867489f3 0x107626c841c8a03 0x347a29ac2f51c2d) (w 0x31476d44a98952 0x368229bc241017e 0x4e430983bd0782 0x151605f8edc877b)) (q (w 0x18922a4c3e70801 0x15bc0d7454b8aea 0xbe617c8be2835f 0x159e2a78c510a99) (w 0x28d2239c4731855 0x188c403892911be 0x16f62f28a168b5b 0x10ea2f5c0f31a8d))) (q (q (w 0xf7c541443b894a 0x18f607981be8c5f 0x198622285930289 0x173a334c59d0cb5) (w 0x15762b1855d042a 0x19ea339c43f0825 0x11144bc467b8ae6 0x1a7e2c38c328d03)) (q (w 0x1e2a350c06d0231 0x16f6200893f0b7a 0x8c61e782310bc5 0x103a34fc60b0d3d) (w 0x243c4b746a58896 0x123c23d82d705d2 0x1aae1ed83648d53 0xd84356cdb113f5)))) (q (q (q (w 0x3b9c2dc8c428d63 0x17ec1c9827a8d73 0x1adc17386a884f7 0x201c46f85970c72) (w 0x20343fa880511f2 0x11343498dc28d53 0x1b5602e80e28d7f 0x1b5e2c3833f186d)) (q (w 0xba423d848f12dd 0x145c66e42d785ae 0x61c53242e9830e 0xd6e117835a88f7) (w 0xfb4018802d0ce5 0xeec1df84308063 0x185c1a48aa0891f 0x1b6e28b8ce28ce7))) (q (q (w 0x912371c3f11875 0x55c36d4245894a 0x1b9e2688d408db7 0x1042256c51b0959) (w 0x129475b46e9893a 0xfc406784108de3 0x11fc41f87b88df3 0xdd41bb84b88dfb)) (q (w 0xdd41da86d68e03 0x254216ac2d50aba 0x15822eccd350bb2 0xb8423b47039952) (w 0x8bc4b385b905a2 0x2dea384c57905ea 0xbd4718470b8ff2 0x123c09285108e43))))) (q (q (q (q (w 0xccc4d582a48e47 0x153e2a7854d02fa 0x1cf40c38b7f0e05 0x10d2381c5610fba) (w 0x34545d284e5184e 0x6c2394c0f307da 0x6c62b982f5030e 0x357a396ccbb001d)) (q (w 0x1f5c5074733972e 0x136c286473b8e7a 0x165c2b58bbc8a1b 0x1d2e23f8a5a8e93) (w 0x20ba3a6c24706dd 0x1cee33a88350e76 0x181a07ec0fd0231 0x2b4219875388ce))) (q (q (w 0xae435b40ad8152 0x3cc30d84388573 0x1916322868c8eaf 0xed41d888e711b1) (w 0x10fc1f6842e8763 0x79c2bf475b8c1a 0x1d7628b8bb28aff 0x16cc4dc88f91d8d)) (q (w 0x1d8e5d78c528ec3 0x10e23b3c5e719ed 0x158a14ac605052a 0xd0c28d8583042a) (w 0x172e2e585cf0c2e 0x2be20d4c4d90351 0x51c31e476b891e 0x146c2c28e508c7b)))) (q (q (q (w 0xd361a68cce8edf 0x186c12b80ed0541 0x1dde73e8e8a8ee7 0x33fc67380a9001d) (w 0x1df6078834c8ef7 0x310c1028bc31d05 0x11b23bfc6390cee 0x2623c2c40f1cde)) (q (w 0x193461e409980fa 0x32ec3bd8c0e8f23 0x1fca3bdc3ed087e 0xbd42d9873b0bca) (w 0x1e5e10b85ce8f27 0x1e6e195841f17a9 0x1dd628d85850ee9 0x2f623cec3db0da9))) (q (q (w 0x10c430283331da2 0xc7a3cfc0f30866 0xd1c37247a3802e 0x372420a46e58c32) (w 0xfc4067853902e6 0x2f1400783290a42 0x277220ac51b0dca 0x2c9466443f787ee)) (q (w 0x26d440688a10fea 0x22f4117857d0c4e 0x28c12d80bb10ee 0x14ec18c859504e6) (w 0x93c28d81730a7a 0x10562c184151136 0xa3418087970abd 0x93c30c80b704de))))))) (q (q (q (q (q (q (w 0x9bc14886b28f53 0x85c1524291849e 0x1ace30c81a3156e 0x146c3f483bb0f51) (w 0xfd41f885fd03a6 0xa3413747a9815e 0x146c05b428d849e 0x2de1fa83f10bfa)) (q (w 0x2dc14687a90abd 0x2de28d8619015e 0x181c3c480590fd1 0x186428d824f016e) (w 0x21ea02cc1d303aa 0xa440548ae504d6 0xb2432582c500b2 0x18640e980b70c0e))) (q (q (w 0x194a02cc24f0a36 0x217a05bc377198e 0x237c32d838705c6 0x1ada0e9c627100e) (w 0x214403848711be 0x74c311887910b2 0xd4c1a8850910a6 0x119c32686970aba)) (q (w 0x18dc05b837908c2 0x33c05784150c0e 0x1654139825b0196 0x366429e853b072a) (w 0x6740d181d702e6 0x164127851b0c32 0x181c33f8796810b 0x93c05480af054a)))) (q (q (q (w 0x2142af87e90776 0x9ca042c6190a36 0x3a435940b782e6 0x16404280b703ae) (w 0x146c3724059849e 0x146c5e28059001e 0x5d4534800e80b3 0x202435b4085801e)) (q (w 0xfcc14940b78c46 0xce06880328347 0x385202cc58300b1 0x97a0e9c0ff09aa) (w 0x1c425425f8c32 0xb94642428d9092 0x182c5668347064a 0x25ca148c51b0b02))) (q (q (w 0xe644fd42938d26 0x5d46d3826e858b 0x85c22b42c984ea 0xd1e26d8a7685cb) (w 0xf621c3c14b09bd 0x1a5408743d98942 0xfc62238d7e821f 0xec20a5c14b0c5d)) (q (w 0x186c5ec43b189d2 0xaee34782ba882b 0x6fa1dec4ef0779 0xdd436b41bf828e) (w 0x11862b786da88af 0x1562174c56f05d1 0x15dc35444678ade 0xb5630582d4890f))))) (q (q (q (q (w 0x16a26fc61b0a9d 0x1c42a405b8282 0x393a2acc2dd0a9f 0x11bc24688410292) (w 0x26d41ff85af0176 0x80c29d8319064a 0x168c422851b02da 0x24a4002856907c6)) (q (w 0x153c0038623100e 0x30e2ab85590186 0x1a02101c32d06c9 0x24d22abc60d055a) (w 0xcb429e45598c72 0x160c49b46078b06 0x105a317c6170a36 0x63a162c51b058a))) (q (q (w 0x48c08c832b064e 0x63e068806b0066 0x1cea329c06f0f39 0x334691467f85ea) (w 0x1aa6156892e8d03 0x2244449870b1115 0x1b5e38485588d67 0x1b6e003801b112d)) (q (w 0x1a5425581490a19 0xe0c334450d8886 0x19a61d885108707 0xd9c25a834301ed) (w 0x3740178023005a 0x702016c0a9102a 0x383c2ee814f043a 0x16541bd402f9d32)))) (q (q (q (w 0x16cc0c3822f0f26 0x16cc38140dd8ae6 0x7062b98aea81ef 0x309a1bdc4a51989) (w 0x126423647038952 0x1254652446d81fe 0x233c134449987de 0x1aae19286aa84d3)) (q (w 0x191632680ff0c89 0x9e2384c2a90c65 0x29c3d08a1b02ca 0x36ac6f68e9c814f) (w 0x1e4e12789d28f13 0x2ba23cbc34106d1 0x11cc596479d8e3e 0x2b6c64547a98b2e))) (q (q (w 0x1ebe34989068f57 0x355a3dcc47f1d29 0xd0c10547bb82ce 0x10e42ad868c8417) (w 0x1efe323869c8ab7 0x120c27e83810cb5 0x1f0617986d08cb7 0xc8622c801d0641)) (q (w 0x5e00b801f1685 0x1bc23e1c4c51219 0x1e42378c4e10292 0x1104381479186ee) (w 0x201447c85348e07 0x106c31045358c4a 0xea61d4854c8837 0x194a24ec49d14e9)))))) (q (q (q (q (q (w 0xd34007454d828e 0x18963f18a90869b 0x1d323e6c80b1089 0x138c3c842498492) (w 0x100623f84008e9b 0x23fa3efc0d311d9 0x13143a540d381a6 0x1f8e68e800e8e97)) (q (w 0x2e2236c4d508d9 0x33407d8ba50bf2 0x34c00740b981d6 0x10f41f6894b0172) (w 0x62c0fd87108173 0x34e17d81ff0b7e 0x16fc0c58b9d0e21 0x2c5a0c5c2fb03fe))) (q (q (w 0x904479828303fa 0xbee250895a83f7 0x141210fc5c9043d 0x10f439444d5874a) (w 0xcf426b83c28b7f 0x1726061884a8787 0x111c17d47119092 0x1ca6011800e85f7)) (q (w 0x16fa36dc6db113d 0x9ac09145bf8c36 0x16bc1cc8395095a 0x40400743959a4a) (w 0xe64148812103ae 0x12b44fd8d2502e6 0xffc05d8319190a 0x2f1423f83e311ee)))) (q (q (q (w 0x3212080c5810a36 0x1484194826b058a 0x2a92135c82b0b02 0x1643674291888a) (w 0xa342228cd4858b 0x16041968607004a 0xa322d7c51b058a 0xb142d7800f0522)) (q (w 0x211c28d85810dca 0x112c71180c68523 0x146c02c860b0522 0x31e42382c50b02) (w 0xe72148c4e70745 0x117c65c42c58d2a 0x15fc25a43a38ca2 0x230c1dd83591ac6))) (q (q (w 0x162430587f70abe 0x1e9225ac19d0556 0x6743dd81e704f2 0x9e630186c1020e) (w 0x9e472588fd0f49 0x36cc25a8097033a 0x37f204bc2ab0b12 0x25c42342798332)) (q (w 0x12d66058242812f 0x3a2bfc999001d 0x35f22d7ccc50d02 0x129420885f107de) (w 0xaba2f8c44b01aa 0x1a4c248465184ba 0x1b06170871a8923 0x1b9616e89e31489))))) (q (q (q (q (w 0x1b9637289e710a9 0xd32169c69905a5 0x12c40ef8cbb083e 0xb74015885483bf) (w 0xaa4422884b069b 0x12c460747bb908e 0x11141a182d48fcb 0x11140a282d58b0e)) (q (w 0xfb40ef47e98b0e 0x77e20c861d1c4a 0x180422280f31279 0x21540ae81df0fd2) (w 0xaa442280c705ba 0x33aa0efc7bb108e 0x77c65147bb888a 0xd3612e834c8fd3))) (q (q (w 0xd361a687e91095 0x211412a828d05a5 0x53c05d85bc85a7 0x165c127825b04de) (w 0x213c23f83e30af2 0x95442447eb90aa 0x212c4218c050fd6 0x1fa41a6884505a6)) (q (w 0x211c04b80c703be 0x1b9442640978dca 0x180449e4097812e 0x8540228d04818f) (w 0x25c13b8a9b0d3e 0x8bc1c441df8a36 0xb4e41f896e842b 0xd3600388f710a9)))) (q (q (q (w 0x3a1c4c69519d1 0x195a34fc06300ba 0x10fc20744bf897e 0x109c424465787da) (w 0x8f40bd83688dcb 0x127c3f2417b86ce 0xb6c420877d06cf 0xac4258e2d07da)) (q (w 0x211439388451092 0xae4248255055a 0x187432e89090d51 0x954146885484ab) (w 0x14da12ac02b07f6 0x1e54132849f807a 0xbd439e86bb1a16 0xb6428c45378482))) (q (q (w 0x1ec473688f68a33 0x29ec41682dd1252 0x20da3bec47f07c6 0x10ac0e3814316ae) (w 0x9e425e833306b2 0x29c0ea81990f4e 0x11fc2c486a9055a 0x4143be885707c6)) (q (w 0xfec1468855012e 0x197442582550056 0xac1fd828d10aa 0xfec146885501ca) (w 0x9562ab80a78056 0x37c33c87371a15 0xbd42178435097a 0x10ae27b867884f3)))))))) (q (q (q (q (q (q (w 0x9e221ac5371069 0x11a41bc46a98b62 0xb41d983910242 0x24f42178d5b1b6e) (w 0xb542fd86010cce 0x16243058343088a 0x210439f825507f6 0xac23f88550902)) (q (w 0xb628f80a708de 0x1ca090ca0706f1 0x282c333814f086a 0x48428d82f50b4e) (w 0x1ce20c85cf0332 0x1d3c41a842b0485 0x5f43ca88dd0e7a 0xe841a487251536))) (q (q (w 0x213c64785b100e6 0x1cfc42b82f5005a 0x11f423888551082 0xac2c4847f0902) (w 0x25c12a8845014e 0xe24367402d88de 0x21342c480a70886 0x9fa016c255005a)) (q (w 0x1ce1208281093e 0x16542cb8c83109d 0xd2612a865c8487 0x138c0d182c11941) (w 0x23d41c98c848583 0x2f2416083790b4e 0x29c2c4860b08f2 0x32e2160c7750a36)))) (q (q (q (w 0xffa12cc64b04b2 0x14dc3c788350ece 0x964518855f0b62 0x53c18c8bcf07ea) (w 0x182c2d38a0b190a 0x211420c8589012e 0x146c016802b04aa 0x215c3ba80a70ede)) (q (w 0xe461a488550582 0x2d405984bd0275 0xde441a81a30cf2 0x8642e385b10a6e) (w 0x28c40eb855f042e 0x5bc00783f504b2 0x162413b860b029e 0x146c42284190056))) (q (q (w 0xbd43ba80a70ede 0x2ce04b82c110ae 0xfd412c8a310c5d 0x70c2af40b58eea) (w 0x21320e1ca3103ae 0x33dc67085b1191e 0x20d41ff88410bce 0x1cd439e892905b6)) (q (w 0x192c5f9817d0f2a 0x3c01381c303aa 0x2cc2568319016a 0x1dd416088570722) (w 0x1624305851b0ede 0x954422802b014e 0xd2442a802d012e 0x2ce2218388804f))))) (q (q (q (q (w 0xd0c22286a90479 0x215205ac0970c16 0x70e05383490cc2 0x1e5406f817d10c5) (w 0x270429141d59a16 0x2d41ea819902ba 0x19c3008bdd06d2 0x20dc1a182d5088a)) (q (w 0x70c42b82f5030a 0x211401583fb004e 0x2134016809704aa 0x29c1a488550166) (w 0x2a7c2ac40278b12 0x21142f880e48057 0xb64f3885505ba 0x182c0288ab103bd))) (q (q (w 0x160428d809704ee 0xde4234850a80a3 0x1eb41928351023a 0x286c6198c85067e) (w 0x1440e881a5072a 0x9c04b82770c16 0x14641585810a36 0x142053c2e315f9)) (q (w 0x213433580a7089a 0xb8c42082dd108a 0x124442b405190aa 0x1464268051014f) (w 0x2ce17a82f306d9 0x12f425480a50a15 0x115c679885714f2 0xc5c09e89090b0e)))) (q (q (q (w 0x3aa41e283a70166 0x1d443f8882d042a 0x8bc04b85410c3a 0x9c42185790b2e) (w 0xb8c42082d105c2 0x21340168051109e 0x16ec36b40a590aa 0x15e411782f512ce)) (q (w 0x213c05288df014e 0x210c04b885500a2 0x21340168849004e 0xa041248284805b) (w 0x21344f3802c80a3 0x296225826a805b 0xbcc0bf81ff0e25 0x3bfc1e583c712de))) (q (q (w 0x90c16885df1d1a 0x5cc39e87f5104e 0x1e2c494878d03b2 0x160408087a10f1e) (w 0x294424847f0b62 0x210c11780970caa 0xb464785c5004e 0x29c3be8856814f)) (q (w 0x29442480e5020a 0x195401682dd108a 0x1b92052c84b012e 0x25c42b86990efa) (w 0x29e32a802d09e6 0x5f4139814f19b9 0x170c11e86030a2a 0x1ba205ac33f198e)))))) (q (q (q (w 0x2d41bc410187de 0x241406a89df0202 0x165c2bc822f1092 0xfe205ac2dd108a) (w 0xd3436a878b078a 0x1b408c80bb05fe 0x3fc27387170f42 0x4660a381050c9a)) (q (w 0x18c5c18af5031d 0xf6c0a388fb001e 0x4641bc806f0ca6 0x2a1c41b814703e2) (w 0x41405380b508fe 0xb432a84f30c3a 0xb7442285970af2 0x161c0138843109e))) (q (q (w 0x29642580a501ca 0x1a62053cacd0f0d 0xd0c3dd860116ca 0x9dc30584451a02) (w 0xb42798027012e 0x3aa2052c0a50caa 0x2d62cb85790f52 0x9dc22280c71a01)) (q (w 0xe8c1bc40c7812e 0x19940eb856504a2 0x26942e282af1b32 0x323c23c86470d1e) (w 0x213c42a851b0b02 0xb4013809704ee 0x119814a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(3,16979255381),(5,1040455223477985427),(9,27448000561),(11,4464580478135330742277),(13,139102516093015),(16,628943061603883831368224251945),(19,16711999657),(20,125355601207437),(21,1607854894349066332),(22,16711999584),(23,275402813497906935761110171884649915227604611169206318),(24,1121514519010779269),(25,59244043621148172366184581),(29,1121522216397611177),(39,9076798002144061571207),(40,93694038664121072536961028),(41,1657439569086054441),(44,127008962437301),(45,106390158035982935736524829),(56,77682819084262887344480413),(57,93694924242954495960981525),(58,126455112474729),(59,96717386334426157763788829),(60,1585320401457291293),(61,1396198906136027189),(66,70126147164364877029589126),(67,1022594089789506725320602665047),(68,113260906021007),(69,623991905946860888497117528197),(70,1932095923027591238),(71,1148557008704381150),(75,16711999542),(76,7674638256168252833927),(80,7220844859465535438901297121968156),(81,125906363785385),(82,16711999613),(83,74357498236005668710121607),(85,238716070226083844),(86,609134811717862121814629720211),(88,626466576951970530033482834068),(89,33551454981412405790564396),(90,123324454783581584207126569),(91,572025880273846364),(92,122060220833949),(96,1013430876934627488),(97,123703179010133),(99,1121523315238043798),(100,11437553313092724973609),(105,8620910540316525224013882622099503),(109,1130507972356915350),(110,128456928654698691613351977),(112,1787976884513071108),(113,7674566190327542120583),(114,1278077),(123,4685936921013343674409),(124,139104060465372),(126,842261101785809036),(128,986407079945412756),(129,101167217746067),(131,12819292332),(132,108202919607636519708975187),(133,131407076188334),(134,9371986446865275478185),(135,1139547610292166869),(140,140204444541028),(141,762659319474213650280250245124),(144,1139528917050818717),(147,8228238735114278961292),(162,1148557009912398040),(165,123709823836305),(174,1278005),(177,13134644787616005259300),(188,77380661294731186580938902),(189,70126220915314025257287816),(192,33249297399070480161701920),(194,53332488470545),(197,1052364497245899770231578312751),(200,100616656551988),(201,49187399129987718660769329979488239625),(209,9335160511064878801074),(210,1121523316177625223),(212,9408979014756534509774),(215,4686036001307275018281),(216,572013783833567273),(219,1657385142991585325),(222,1148555360443424943),(223,8191178622027387027601),(224,13577375654783446548521),(229,9408965512753275568303),(230,945894393560854487196821340198),(231,139103053717710),(233,8302021207809422663822),(234,6288121451133903653367543031586869),(237,1657381842846064677),(240,1720444883556917342),(241,140202431127709),(244,1040435979809628329),(246,123709488226454),(248,140203236384913),(251,932333093527847048),(253,6287802010311564384735479185162244),(256,1022569606016082725675769102377),(257,8560320688878397751429),(259,1148541614467727558),(261,77077581330132535361192086),(263,1148554809748234455),(266,1657393389731881001),(271,9408839390520346288263),(272,1040432131183337622),(275,193520556818449),(276,222105577119788),(280,13577290084191100542993),(284,1585320400316006429),(285,1044953874766004359),(286,1071984270166769830),(290,1031448024021442708),(293,9371981942711529709673),(294,7748766889280406320438367570681950),(301,136901480063140),(303,1040435979809603719),(304,117112150016204),(308,6287802019076571733857219320627204),(316,4990007617582793537149608980308021),(317,139103456305349),(323,3992298948328518115674007815528164816398393360),(325,7637731257222756966536),(326,16980295892),(328,9408825870374608806038),(329,9408960997608641716405),(330,74357129229051205103542439),(331,105014636109975),(333,855785096552431766),(337,828761848849604741),(344,1139531116745236676),(345,136351858475049),(348,4686036011203349512284),(349,1148557009911996597),(350,1153060607929024669),(351,4685936917164583174191),(353,76774980719648480066453646),(354,139104932864219),(355,1153058409375260853),(356,1031425481885515910),(357,7748415323678461416582051009650798),(361,63145226128560959319472702295252516908),(363,563001085946871837),(370,131406606483647),(371,13909417055807135875151),(372,32644797613767974040444964),(380,1720444884026351671),(381,123709353992340),(382,123323420545420914420564000),(383,99515802632220),(384,140200551833772),(385,17114325164),(390,1144045709810942134),(400,841897153395224078634550132805),(407,89464347790445215167356933),(413,14631444625),(419,123709488275639),(421,999917878962151559),(422,1531277205459083284),(429,1333122117302272036),(435,76473745542069733964357766),(438,38085258954455229361668140),(439,17531453724441157293981700),(441,224306412503116),(445,1013428677709635717),(449,1711436586065436741),(451,1013423728363749521),(453,27112357917),(454,314473646274736963223181254703),(459,923346236244992154),(461,4058770141607484588068),(462,140754468741339),(463,1139536613564719249),(468,108202919607636519910367311),(469,1108009217821393103),(471,5172640921854877449831331848855574),(472,9445881502405955821775),(475,8560262142083242016902),(476,1035950524204638342),(478,9408807865323961450646),(481,8781663607213365256334),(484,12986944728737727643665),(486,12987070831176427241489),(489,1153045214095073440),(491,123709689569425),(492,1153045214564884685),(500,71939609662750368669941926),(501,9445746397716005167311),(504,123709354033357),(507,9076816019291618295955),(512,12544348973407935283220),(513,13208337187768913027151),(522,968378385771675814),(525,4464580474287509905446),(526,1148557009174143191),(527,118209782145156),(529,4686035996908288835630),(530,26576134190),(531,140754200355029),(536,999917878962077846),(539,140202229817479),(541,1013428127954018461),(551,66524144853024),(553,810733704968315012),(554,14905541235233668825120),(556,1531276106215890964),(557,1148557008301646014),(558,1139547061006106844),(560,31133566403653505653219348),(562,1139541011611467950),(563,130879428305966674848686121),(565,127008694296791),(566,1126023616599310493),(569,1711436585126076507),(570,15053106167432971141196),(571,37782363340203724858834988),(573,11437445226701668032534),(578,999917878962077875),(579,13909417057457275707421),(580,9187586560124268249257),(581,6494042131851214160008),(583,1076479072627450006),(585,37480722248663321169739820),(588,125909182669013),(590,986405427121201300),(596,8302034751047588905117),(598,1121523316177797284),(601,9445881507353825239200),(602,96718751479066451960569888),(605,42540407589477549259031706479166587036),(607,1540284404982276118),(614,140202699579596),(615,4649007398023202455628),(618,12986944729288356257824),(623,59487334344221021694586083048166318178),(632,1026920778988101686),(636,179774043832364),(640,4686036011203483729982),(646,1139547610023649437),(649,8191286718314249896081),(652,4685972943763988234293),(656,127008962683044),(659,10469777441),(664,1032565307846628751912773017653),(665,1148557008704381135),(666,4686017990757257240598),(673,8560226107788530868359),(674,1787975784867209222),(675,1153060607123234868),(676,1531274456545263635),(677,206716307038249),(678,112710479126663),(679,8322211925),(680,126459139006569),(682,140754468757724),(683,136903627546793),(684,1711437685778587740),(685,42374213577181429352227435052864430230),(686,76775866388575340004491462),(688,13208364209366676987945),(691,886463599641382996314285588558),(703,9076770979996205465732),(720,1878069770868924493),(721,15436030057),(726,4612231013362102345748),(727,990910679572783238),(734,2535568626940742411793932958859284),(735,139102651064503),(736,1139547610023633044),(740,123709420413013),(741,1144045712361316558),(745,11474338740137988890665),(748,38387453529391985894866976),(757,1148536114761842854),(759,779215654804922503),(771,1040457423171911813),(786,115465624213968196417077318),(788,1441221702901375008),(791,127008962699430),(792,1148557009912266936),(798,8191322743263783526545),(801,626473226486808366749865853085),(802,631423777459952433325743014045),(807,1148553160883421371),(808,101717040758837),(809,923325895078453383),(811,1121517267924459716),(812,13134545706772720951337),(813,114860939934234693262360653),(814,1474685),(820,633902377437149884406499500192),(822,67102135280663800793243798),(825,8523409190731657134287),(829,15237582618667923202089),(831,38387896273771601955577894),(832,990910679572783251),(834,9445881522749001294014),(836,1153061708313116862),(837,1121500773102297238),(847,9799082121),(848,6383294111765882896529),(849,216055242866692),(850,1121517267790217412),(851,218254266122244),(853,8560320687229130383496),(854,9298203974172413665476),(855,3318039),(856,76170886956420413217358020),(857,76776087731462879719243830),(858,1878069772278399068),(859,1711437685778645084),(860,115465993148861215547187248),(861,3547445),(862,136901614182452),(863,1148554809278431392),(864,224858516963374),(865,3252489),(866,3318025),(867,98966516178965),(868,1657394489109315631),(869,3318031),(870,3547409),(871,2064564),(872,213858904293420),(873,216057927548972),(874,936836693155217543),(876,27112415278),(877,1139537163924217958),(878,59243416400319521383055493),(879,10920940892388331806727),(880,108202919607636518030991401),(881,972894630655205523),(883,9076811514592278274198),(885,855785096552456327),(886,6383294111765882896517),(888,1148541614333493405),(889,3252517),(890,139105066664108),(891,111234163051921929940041825),(892,990910679572979859),(893,1860040527677186103),(894,940937193163787259717503000608),(895,3252519),(896,1135030266232430748),(897,68010268689594547740868765),(900,9187586561773535682741),(901,572025879065829446),(903,3547433),(904,123709421158521),(906,217707194990636),(907,1148555359436914863),(908,222105241501740),(909,224854020571180),(910,139103322218702),(911,213861052039244),(912,4685936921015491158054),(913,5192888661883874720889247201091775),(914,222657145061452),(915,2064437),(916,81923415285894),(917,1153058410315186389),(918,8117540287063797153926),(919,4095641104608263618604),(920,2324537475457372700676),(921,1040453574210543748),(923,3137847),(925,314473646274736963220564008998),(926,3547447),(927,140204713124060),(928,4575053767648745979932),(929,945856316234855744563084771390),(930,3350845),(932,1603350193733673028),(933,38388006895679902000087060),(934,9445881518899636953303),(937,9076816020391130185906),(939,999917328870719671),(940,3547457),(941,1121518367436087494),(942,563016480787832900),(943,3252549),(944,15237582619218283118654),(945,886458763716739102561779728391),(949,67103352950439494349406353),(950,3318087),(952,1657384043480358929),(953,968375087236694163),(955,59152755433121044876227403663395823620),(956,1148538315932745878),(957,1121518367771648213),(958,38388006895679902000275484),(959,115457101809193444918804556),(962,5071152112789361040432389019574406),(964,4645216557236566517705732846297222),(968,9445881518899636977883),(969,7932928714644005372054),(970,1396185707164639270),(971,8560262142083845914759),(972,3449189),(973,1040449725718372535),(974,3320792278522472734724),(975,59487942833848150993293425239011426407),(976,1148517422460141725),(977,1459212463857246217),(978,100615448477828),(981,609138741132487128346504085672),(982,123709890871453),(983,1148554810687791329),(987,89464975227449398050234376),(988,12544348973408069525572),(991,1157565308813115616),(992,1751934893556162604),(993,4686036011202611175479),(994,16912711733),(996,126035128849273411945013316),(997,13208337187768711438383),(998,138001058529332),(999,4612176960270029504558),(1001,33249260523574189116170278),(1003,3449191),(1004,3481959),(1007,117108525670534),(1009,123709487726724),(1017,33249445004553216239992870),(1018,3481969),(1020,1616862093603823717),(1035,1657384043480211504),(1036,9408965508355497320620),(1037,824258248953725061),(1040,1026920778719633462),(1044,1724939137671037008),(1069,12080873597),(1073,70126220933327874010955926),(1081,125355600846953),(1087,3023169),(1109,13577348634285194215472),(1122,4685968444562810036279),(1123,9076653869361651949718),(1124,828761848581169285),(1125,1720444885033271358),(1127,1396172513025081391),(1130,3416421),(1133,3383639),(1134,3383607),(1135,3416445),(1138,1720444884832018494),(1144,1130524467246309524),(1145,1396149973036736534),(1148,3383679),(1149,815239504021577868),(1152,972894631594729605),(1154,14563606612),(1155,1153058410315161825),(1156,14563606624),(1159,115465993148859566548385839),(1162,140754603188444),(1163,33249445004549917436936224),(1164,38388006954232195318513696),(1165,38387896242242555669512224),(1166,140204712927452),(1168,7932847631706153353351),(1170,1148519072331514006),(1171,1148519072331612310),(1172,3416405),(1174,15637348452),(1176,13577299093589848334373),(1178,1711436586065633372),(1180,3514721),(1183,37783433354950489835978772),(1184,1121520016703504534),(1186,990910679573217485),(1188,8560118005444689322021),(1189,122060287959175),(1190,1720444884831944759),(1191,1153058408301502633),(1192,4685968442362444513312),(1193,1153060609606820053),(1196,135802035544212),(1199,1387138925356941332),(1201,7464798320405253554815960462262304),(1202,945882303675396962261567692846),(1204,33249445004553216240173104),(1205,136903694672041),(1206,1855536379099480096),(1207,3320765255823988736044),(1208,7932928714643804070023),(1209,1153058408301519029),(1210,140204444491945),(1213,118210855846020),(1215,9076626847213796114495),(1217,1035925232349929606),(1218,9408695262688423854230),(1219,871579912660238795510364471328),(1221,121510330744989),(1222,130881457555906122228359190),(1223,3416373),(1224,8818584118607547416748),(1225,1139547610023633080),(1228,1108004270019068039),(1229,15301812329),(1231,1531274456545517588),(1232,210560637861920),(1235,138544975421525),(1236,1612415118959484998),(1238,140754468700269),(1239,66524614623264),(1243,9187491976833297457287),(1244,3383655),(1245,1720444883154198590),(1248,139103053660317),(1249,1531270607113969684),(1250,1148554809278390456),(1251,140204712927445),(1252,136901480063109),(1255,15237506058024618049606),(1258,101167352160404),(1259,108211478896886720403791879),(1260,117110136283270),(1261,1396163717401862163),(1263,972894631258988692),(1265,136901613240372),(1266,1396185707164614694),(1268,495453140125728785),(1269,628941247698974383220416757902),(1270,1044961022799683748),(1274,9445881522749001547998),(1276,1031425482020004013),(1278,10920940888539839766533),(1279,9408839379524223475862),(1283,139102919516317),(1284,1139538264443338957),(1286,9335160511064274591891),(1287,886458763938104537795170590758),(1288,1396149973036736550),(1290,38387896215219308503482400),(1292,1396198901773951014),(1293,99516339626118),(1294,136901479678077),(1296,1148557009912283342),(1299,13577299091390355341329),(1300,140204713124063),(1301,828762948898103429),(1303,101167352160420),(1305,1121496924677243028),(1307,15200680126069894455316),(1312,1148538865957093533),(1313,1333121018595975206),(1316,4361173682034490242070852326752391),(1318,1720444882952634419),(1330,1396146124611698710),(1331,1121531562716471480),(1333,62870636653085369849487502),(1334,9224480046622218576019),(1335,7748456756011550802067),(1342,31132127499066211769253910),(1343,9445881521099734106337),(1344,115461677079162465094197310),(1345,1013430876867526816),(1347,486445940870971409),(1348,9224480046622352752787),(1349,1720444882952609847),(1350,13208364209916567248966),(1351,9445872477612233072813),(1353,1603372184301789285),(1354,38387453524886736060530736),(1358,8117346603139205333137),(1361,9076811514592278274246),(1363,74356280539203979342659716),(1364,1121531562515169464),(1365,1121531562515243192),(1373,101167217918085),(1376,4686036011203080994878),(1381,1035944471051493460),(1383,124806919266468),(1385,1022418282630906004),(1386,9408852906269715513494),(1391,9076626847213997645974),(1392,76473819184913246393303190),(1393,13208364209916567396390),(1394,8523251547150365401238),(1395,10920940892388331790341),(1401,139102985871469),(1403,9664077865),(1404,1071978770998018193),(1405,6494006103054195196039),(1407,1108009767241400443),(1408,116558702747783),(1409,1121500773102297223),(1412,1720444885033402430),(1413,138550680191030),(1414,138553901416550),(1415,4612176960270029594628),(1416,238057085599776),(1420,3136320334185749331972),(1428,10921224649951651635236),(1430,224306882363473),(1432,15385147564608570695757),(1435,118209647976595),(1437,37480722248671019093557292),(1438,175928370511889),(1439,9224227818652189425821),(1440,4464580466589988864008),(1441,4464580466589988847624),(1442,136354743525417),(1443,1531277205727518788),(1445,12987079838376621940768),(1448,9445881522747390746814),(1450,130307430523052),(1454,1026918033095172228),(1456,120960709206164),(1457,990910129817165981),(1459,108202698242201285109932073),(1460,108202698242202934377373737),(1461,7969930302377627287687),(1463,15385052987366054699085),(1464,1148536666665402575),(1465,1139529467276443853),(1466,122609976590540),(1467,14967038156),(1469,1612358492500041798),(1473,7674638256169058181253),(1476,8818399452329718177942),(1477,1585320401323008032),(1479,968383331761438748),(1481,126035128849273411945013284),(1482,9408965508355497582782),(1484,1720444884831576111),(1485,1116992224665829524),(1488,127008492937429),(1494,126035128849273411609469005),(1497,563016480653590596),(1499,841829755485587614731245502468),(1500,886471457437845056170932953120),(1501,1396220891536703526),(1503,13134550210374026240036),(1505,210015244501051),(1506,1044961022799421573),(1507,130857387729111),(1513,11275280489),(1517,972895727079120967),(1519,972895723387936791),(1520,45199228300413280565343183557747605510),(1521,1720444884026376251),(1522,623989487689483388551901184148),(1523,1044953874094424145),(1525,1139515171880190109),(1526,15237582619218283315238),(1527,4648863265240792809516),(1528,972895731106373767),(1529,76775866388575340004229286),(1530,1139540462862188716),(1531,972895730703843460),(1532,37783433336941040001228877),(1535,7261652348774667755357265938145318),(1536,999917878961037335),(1537,8560329700476840444040),(1541,1824027674583752780),(1542,1783495277937418316),(1543,1121517267924459668),(1546,1860056473481756734),(1547,1148536114828992690),(1549,1148536114828992693),(1552,13577366645385034596400),(1553,12987070831177568526368),(1555,119861197504711),(1556,118211795656837),(1558,1108004270019068111),(1559,8560262141533486194824),(1560,4464566959640202780692),(1561,609136625549358428175966994566),(1562,1044953874766020741),(1564,226503556464672),(1566,77380661420849021262217422),(1567,77380661434351023514378446),(1568,118211661054084),(1570,8117490718327281189009),(1571,959367887847833757),(1573,5172640921850745383663522934030374),(1575,544988887534764064),(1578,13208337187768711651407),(1579,7674638256168252850309),(1580,1148538315999994054),(1581,4464580493531446640672),(1584,38388006945228844958466096),(1585,9335174032859279851704),(1586,6004048859930054068357312018718756),(1590,1914090321751965744),(1593,1720444883556876350),(1594,33249297399069380650074144),(1596,6003850748717688448635337563045892),(1602,1121526065091354820),(1603,9076770979996407218326),(1607,1121527164602982497),(1608,1153058409308528824),(1612,8265136760400524206236),(1613,125908847091925),(1614,1121531562716487864),(1615,136904567349432),(1621,7969961830873688367239),(1622,9076626847213796245639),(1624,1603340847884836900),(1628,9224493560170953719986),(1629,990910679573217413),(1630,544986138151632964),(1634,990910679572783237),(1635,1148545463832297679),(1636,1071984270166999255),(1638,1031443076219551892),(1641,1153061708313141438),(1645,1062977070777933988),(1646,267426484283635801780595769380),(1650,9076770979996205965462),(1655,1441205211233591313),(1658,1153058410315161816),(1659,1720444884832075831),(1660,1153058409308528856),(1661,136903627808903),(1662,130307430326444),(1664,9187519004480523124904),(1665,9076798001593970114695),(1668,1396185707164614678),(1673,1616862088905768998),(1674,139102651064525),(1675,118761685901447),(1676,1112516666679009444),(1678,15101255815),(1682,16913375373),(1685,1153061706366836926),(1688,1657385142991847465),(1690,38387453493361538668937248),(1691,9187519006129790566568),(1696,9076798003793396162710),(1700,7932955736241568268438),(1702,8523224525002509721750),(1705,25233924197),(1708,7969952820925654245509),(1711,8523395679932774531204),(1716,8523251547150365376678),(1723,1842018980395655174),(1726,15101280465),(1728,16040902799),(1734,1139547611433017528),(1735,140204444491960),(1736,105011481018400),(1739,950360688592978068),(1740,9335097462319832539309),(1741,125908511531156),(1742,111234163051921927255629841),(1745,1720497661725851751),(1746,14093884498193163231319),(1748,1013431976379072662),(1751,25233924137),(1756,1585320400853245984),(1759,2941237),(1765,1616862093402497118),(1767,1837521980522930254),(1772,11363649242107861958661),(1777,140754468577477),(1778,170428262178854),(1781,13134550210374361784388),(1782,8117526774614909689990),(1786,1396163716931960851),(1788,1918587496001439842308),(1797,93702007797182400056147986),(1798,999917878961578119),(1805,38386900045993434027507756),(1806,1148557008301703351),(1811,75264192533139553281425462),(1816,4685936921015491215398),(1817,81073589989720068),(1818,17531416839961858464342022),(1819,1148557009912447198),(1822,14093884489946423287870),(1824,1022632168259496368033604354070),(1825,999917878961954963),(1827,11363649242107862130708),(1833,1918587497101152796676),(1834,1783478785128718412),(1838,11437445230550093045801),(1840,1720444885033345086),(1841,4686036001307274756144),(1843,38387195256937462955900969),(1847,108312298430598),(1853,887277854189723746),(1854,1603338648727339053),(1856,27447959598),(1859,97318457409577),(1860,161082346160172),(1862,1711436585126027349),(1863,135802035544228),(1868,4021845121114304888878),(1869,1531339877957410836),(1871,1531292598890307652),(1873,107598235323386772274356229),(1874,210015244632123),(1876,1657384043480219689),(1877,1711436585126060123),(1878,9076653868811761819798),(1879,1720444885033345118),(1884,1787968085936906244),(1885,30829748429675369062522886),(1887,13909408048608015351885),(1888,572025880273805374),(1892,115465624213968196416880702),(1897,13208422760010325221414),(1898,115465624213968196417077286),(1905,250091091644622525645348741157),(1907,1657381843852976176),(1914,140204712927415),(1919,1711436585126035507),(1920,13577366645383625285680),(1922,69521425837986203972141206),(1935,115461750888668850079776862),(1937,9408695262138332397718),(1940,10773389486384832880644),(1943,6003848288856504240121924827627524),(1945,123324527485173324740878398),(1949,631424986976103888759909777558),(1950,631424986976103888759440015510),(1953,1720444882952634415),(1955,7305658333200229924999),(1957,13429788191944442880044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefc21481470585 0xa3425b85c70782 0x63e22f840906f2 0x1394231842d0275) (w 0x102c1bc855d051a 0x75c25685c70432 0x32e41288267061a 0x11bc0c28837031e)) (q (w 0x33e417a84f30c16 0x9dc157851b1b32 0x160405288551922 0x323c04b802710ae) (w 0x29442a8665005a 0x192432589908277 0x36640168c8f0276 0x25c13b8c91055e))) (q (q (w 0x16040528855004e 0x378c642413b8a36 0x29442a813b0b4e 0x160428d8a088277) (w 0xa320c7c0a510aa 0x9c04b82771a6e 0x70e19480a510aa 0x69414683ef0f11)) (q (w 0xddc2e7855d1a6e 0x160428d82770c16 0xb46478097004e 0x16a409d865f095a) (w 0x29442a81c3190a 0x2fcc2a18c328277 0xde42e383bb076a 0x323c0c781c30276)))) (q (q (q (w 0x182c427851b0b02 0x464013802d04ee 0xf2c7714119812e 0x3a642f285e30a5a) (w 0x1fd44dd894d1516 0x16ec2dc88f911aa 0x25443a787510eaa 0x4ee17a822f062e)) (q (w 0x212a0c7c2cf12dd 0x4ec25e84c51742 0xabc03885790a4e 0x9c01682771086) (w 0x299c08c851f012e 0x1a3c42b860b0b0e 0x6960528855084e 0x18ca052c0a510a9))) (q (q (w 0x9c13b860b055e 0x70e04b825d0b0e 0x4720efc4450519 0x266409689c11436) (w 0x4ec09e8527185a 0x15e4300842f097a 0xa346808343018e 0x70c42b88451086)) (q (w 0x69405281df028a 0x9c01681190b0e 0x9e04b82770c16 0xb6040830b026d) (w 0xb601686a10f41 0x30d204bc0cb01f6 0x1340bd40a59afa 0xb5c2ac404d8086))))) (q (q (q (q (w 0x1442cf8efe818f 0x16e43e740518502 0x46675d89e48197 0x1a4c35f84b30f59) (w 0xec4391411d889a 0x4b626c81a9083a 0x1a0c1ba83b50975 0x31a09bc791187a)) (q (w 0x16cc2b58403071a 0xb8c42a417b8c72 0x183c384885a834b 0x11342c981a510ba) (w 0x5ec42541c390aa 0x20b446f884f1082 0x18e44a6882f0fae 0x1b3c01d8557161a))) (q (q (w 0x70c42a84bd004e 0x211a0bdc97510ae 0x70e30e890912d6 0x141c1b483330d65) (w 0xec02f896b1c4e 0x25d41568593129e 0x5ec4648103001e 0x215416e8845055a)) (q (w 0x2524731417b889a 0xbd42cb87211962 0x7fe757882d11aa 0xab42c984bd10ae) (w 0x211401d884f10a2 0x1cba10bc975004e 0x8662ee85e306fe 0x21540bd82dd042d)))) (q (q (q (w 0x1c4a9884882f7 0x18b42f9860d1096 0x5ec34a8593089a 0x1324462802e82f7) (w 0x5f428b81ff0212 0x15ac201838d15c6 0x1fd441688d50ff2 0x18e42d98cf71062)) (q (w 0xb7442282ad005f 0xccc3ad88471096 0x11344b585930e16 0x5ec0138851109e) (w 0x42401d865c8213 0xf641f583788213 0x215434a84a3073a 0xa32084c17b0212))) (q (q (w 0x5ee34a862d0c1a 0x155c427802f1095 0xb7442282ad0076 0x70c01388510b26) (w 0x4240bd885509e6 0x25d442b8593089a 0xee2528680805f 0x4261fa80eb0865)) (q (w 0x1e5a0bdc6950c59 0xe6a0e1c3791afa 0x56e115859b02b6 0xde461384eb0ed5) (w 0x85e0c3835a83ff 0x2a8a115c2ef0f81 0x184c3c842438c1a 0x126c3c284108493)))))) (q (q (q (q (q (w 0x1f7476442558c92 0xfb41d54259906a 0x134c3c842678c1a 0x2112135c0270c12) (w 0x13bc28942ad9576 0xb062fe8412855f 0x10c216ac94b001d 0xefc17242d781d6)) (q (w 0x24c429642e5847a 0x2634402430d8b36 0x2112192c2f51022 0x354422433f8876) (w 0x9be13788448693 0x21121a8c68b1089 0x2724422425384a6 0x35606a812286b7))) (q (q (w 0xdfe2dd8b990bc1 0x21120b8c1711089 0x9b4422416582ca 0x9c6138884484db) (w 0x2112151c2a31089 0xaa44224389918e 0x9ce13988448553 0x211213ac2751089)) (q (w 0x97406c439191f6 0x346068884481b3 0x2112067c0cf1089 0x5ac42240d781ae) (w 0xa9e153884482d7 0x2112127c24f1089 0x5b4422425184a2 0x5ce0b9884482db)))) (q (q (q (w 0xad20bac1751089 0x9740bb42b584ba 0xe56517884482ef 0x211212dc25b1089) (w 0x28ac422439d93aa 0xe9e51988448747 0x2112163c2c71089 0x2b7c42243b1951e)) (q (w 0xeee56788448767 0x21121e0cad31089 0x2e6c42243d9966e 0xfe6480884487df) (w 0x21121ffcc471089 0x306c42244099606 0x109e5b188448817 0x2112214c9b71089))) (q (q (w 0x30a4422442b93f2 0x10d66f68844885b 0x211221dc9d91089 0x3ab4422444d9d1e) (w 0x117e570884488af 0x1b1a231cae51089 0xbfc422446984ba 0x11e63d0884485ff)) (q (w 0x2112081c1031089 0x256442240a38146 0x2c605888448923 0x211224fcbc51089) (w 0xaec42241e983d2 0x12b64b988448577 0x211212ec25d08a5 0x1be4422407180e2))))) (q (q (q (q (w 0x12ce371884488a7 0x2112149c2931089 0x21442240338066 0x12ee50d8844810b) (w 0x2112164c2c91089 0x1e4c422405980b2 0x138e6cb884489a7 0x2112283c81b1089)) (q (w 0x25c42245138e12 0xb60168844812f 0x376206ac0d51089 0x225a18ec31d1386) (w 0x181a291c899004e 0x16cc2b345378a36 0x23e435c45438a2e 0x155e40687f5100a))) (q (q (w 0x1c1200bc017161d 0x1d6425a42018402 0x1a343df86888abb 0x1294072455f8c22) (w 0xde442a84dd07d6 0x1a4c13582fb0b82 0x9cc2ff8a7e84d7 0xba43f9814f0b62)) (q (w 0x8bc1498847030e 0xbc421859705ba 0x9c428856b0a2e 0x18243498907109e) (w 0xa3c1d788468527 0x13640d481ed01be 0x2154631828d08b6 0x210c427826b0526)))) (q (q (q (w 0xbc304890710a2 0x242442980270d26 0x8bc53e426b89e6 0x148c003889e8527) (w 0x1a44220812c875f 0x3564007412d88b6 0x2eb44b743eb80ba 0x165c46f8e8d08ee)) (q (w 0x137654e847888ef 0x9ca2b2c4411805 0xf643f1458184a2 0x35f423582488b0f) (w 0x3332124c4d90a22 0x11c21d80850c02 0x11e259836106d6 0x1b02042c3c10a79))) (q (q (w 0xa5c34643c185a2 0x331c2e1858b07d2 0x10bc30085fd0862 0x3ca214bc3430c2e) (w 0xfa62cb859f1d12 0x14461f6843d16e1 0xde21f8c3ed07e1 0x32ec12e81ed0f0a)) (q (w 0xfc41f684410be6 0x167e3ae88c08b13 0xde426885891a81 0x3422980a903da) (w 0x1cb2054c3f10882 0x2a468e83ed0882 0x110466287e28153 0x110420880a9019a))))))) (q (q (q (q (q (q (w 0x154415c40a987da 0x22dc45d88af0b2e 0x167c45a43f19172 0x224401587488823) (w 0x7b2015c8931116 0x128424a837901d6 0xc3427c40eb8152 0x1e643fa854305f2)) (q (w 0x208c41289b911f2 0x15ac2ac838d103a 0xbe631c85b30a2e 0x383401183eb00d1) (w 0x333435883630b22 0x22f417c88b10652 0xfb420c888f117e 0x1ca2034c5110742))) (q (q (w 0x333417cc3631c1a 0xbe2186c3ed0652 0x14d420842f9881a 0x144403485510056) (w 0xfb42098319061a 0x1241e185b107e2 0xbe4209832b001e 0x37c2fa861b061a)) (q (w 0x7b426b86730756 0x35f461382670a22 0x11bc1f6844106f2 0x2a425084950946) (w 0x172c5e3402b81d6 0x1a626c86688093 0x3da054c7450fcd 0x344c76940eb85ea)))) (q (q (q (w 0x1f6476940f78bd2 0x1e542d987390e76 0x61c33f426785ea 0xc361c784b885f3) (w 0x1dfa1c6c3d516d5 0xf3472a438f8cb6 0xe321e1c6a70a06 0x2cec2f1438d80ba)) (q (w 0x10b4067800e87d7 0x16cc48c43f19b36 0x2a34210440d898a 0x16d419a88db1372) (w 0x5c41f744118986 0x114e0b882728843 0x31120b9c17304e5 0x1e446be4495895e))) (q (q (w 0x128630480270a12 0x144a251cd7d0a11 0x10471a44b98c1e 0x183434a89068083) (w 0xf7c220850a89a3 0x1eba0a6c4d9029a 0xfcc23644d78c12 0xbdc7a144f98c9a)) (q (w 0x1ac06881228a13 0x14d630d879e8a27 0x1b4c2f287690acd 0x10e22a8cbe30cea) (w 0x162630d83f501da 0xf6508803d11e5 0x9ca2cfc77d0a9d 0x35f454145b98176))))) (q (q (q (q (w 0x1b2417384768b83 0x165c31c82e105a2 0x171e40687f5100e 0x128218ec0c50639) (w 0x9ac08e8693022e 0x30fc64c873e822f 0x1834013868f0e9a 0x9ae6008552823b)) (q (w 0x2dea1b7c2cd06dd 0x2d5433244a19b96 0xab400745538cc6 0x17a612781030b9f) (w 0x2a222f8c2a70dd6 0x14740b2800f08be 0x35340518395055a 0x117e30d824f12e2))) (q (q (w 0x17d62d180591335 0x3afc75282f71c35 0x23e42d98e611d5e 0x181e31c82e1100a) (w 0x48c05a81491099 0x9cc0c880291086 0xf04420846f0692 0x165c24385590d92)) (q (w 0x181c4288059109e 0x203442488df0fea 0x17d43108005100e 0xa642a824f10ae) (w 0x1064014801b0519 0x6841828d488053 0xbfc13940b581ea 0x6cc025814f0323)))) (q (q (q (w 0x52426d817d0272 0x93c17680f3082a 0x16442741a19082 0x19dc42885e50142) (w 0x17d42848bc318e6 0x3d42208d5e860b 0x16405882ff01a2 0x2bcc47240b19082)) (q (w 0x12f405888510382 0x68418b813d060a 0x17d432a81ad045e 0x732058c8410956) (w 0x6862d989b911f2 0x73630e89051551 0x266c2d1810d17a5 0x25bc241884c821b))) (q (q (w 0xb447558849067e 0x165c2e385591082 0xb84425884f018e 0x214446f802900b2) (w 0x16cc2dd880705ba 0x2b042808621075a 0x31e176866b021a 0xe8442687ad0299)) (q (w 0x20dc38d896f165a 0x17742ed82330446 0x28c421410d8e5e 0x31c18488568147) (w 0x20dc57b8a26818f 0xc1623f85ac829b 0x1e44e80071145 0x188c2f386b5100d)))))) (q (q (q (q (q (w 0xd0c103433f997a 0xdd41bb84b68743 0x6042ae87fa86eb 0x12821bbc22f1a62) (w 0x20a433a43398672 0x10243d28350890f 0x7260e48842896f 0x153a0b6c16d1085)) (q (w 0x122442145598f72 0x15762be80048913 0x210a233c9b908cd 0x34413941c5838a) (w 0x345412a8c268b5b 0x3a0212ac34507da 0xe0424945c78c52 0x64e0c98b428703))) (q (q (w 0x10242edc2ff04dd 0x182e184824f0552 0x93c49380ef0bb5 0x74403e81aa8bb7) (w 0xc24276863d0272 0x212425780d48c5b 0x1bc316884b000a 0xa9414882af06f2)) (q (w 0x1d41848615049e 0x262c09340d590a6 0x262c091412789de 0x9404a429180d6) (w 0xa4434e8d2b04e6 0x6c093802d0252 0x3c002806b1092 0x3bc074884b05fe)))) (q (q (q (w 0xa9c03a80d501e6 0xc2430588530bb6 0x5040a188370a4e 0x1d609e824f09e6) (w 0x3c06ac44706f5 0x334a094c0e901de 0xaa434985070f56 0x4a442480c310a6)) (q (w 0xc2430a824f01a2 0x3bc00780f31096 0x3bd442a80e501d2 0xa92094c075109a) (w 0xc2409484571e0a 0x185409e824f09c2 0xea03ac075109a 0x39442a403b888e))) (q (q (w 0x2122148cef50253 0x214c42580c301aa 0x7d421081d6854b 0x205c2d8836d0c9e) (w 0x19ac2cb821505a2 0x18541708843045e 0x3c1528290855f 0xc2412f80f301d2)) (q (w 0xa9603a8027049e 0x6c09382af10a9 0x2034424806b0fea 0x50c3138005106e) (w 0x3c17f884d10e6 0x7a4429884f1096 0x93c184825f01d2 0x1d402c8541004e))))) (q (q (q (q (w 0x49e08282a501e6 0x49c0f4c5271099 0xa440f44127854a 0xa96229800e8523) (w 0x4d433684bb01f6 0xc2412f822109c2 0x1d4093813d049e 0xe4415240fb8522)) (q (w 0xbfc0a1883700da 0x11e409e8105109a 0x3ec184825f0442 0x1d4093824f0522) (w 0x3ee425802900eb 0xa442541278c36 0x4441ee80e28053 0x1141c3813106f2))) (q (q (w 0x17dc2f9846d0532 0x2a9c6d4404580fa 0xf641c481070546 0x49c07d80f309b6) (w 0x50c42640e3849e 0x215434d83b081f7 0x93c00780c71492 0x41c151806d0c3a)) (q (w 0x186c07983d90712 0x3ec41b8075027a 0x38e03a802901c6 0x17bc57d8b5d04b5) (w 0x34417f842b00da 0xd441ce82a1020e 0x4f412788530c1e 0x3ec41b80e3020a)))) (q (q (q (w 0x49e07785e88223 0xf7c62b41118222 0x153a098c00f0102 0x15bc4258cdd0b2e) (w 0x8b442784290a2e 0x96c421842b029e 0x5f4424819b020e 0x2144150834905fe)) (q (w 0x9c3078351073a 0x4141278853106e 0x38e093811101c6 0x41c1518103001d) (w 0x260c53781308443 0xa6c2f885f70356 0x12ec110838908c6 0xa6c02284908263))) (q (q (w 0x2d7413640458712 0x41c21585ef14d6 0x1f40e983d7008a 0x49c07181310012) (w 0x2609e824f0222 0xa41a38b0104dd 0x240f48075049e 0x2c044c98128808b)) (q (w 0x7a40228853073a 0x110439940458012 0x215422f82ad0356 0x134c1d98389018e) (w 0xa430d80f309b6 0x240f48075049e 0xbc0d540e3808a 0x183c12782a10766)))))))) (q (q (q (q (q (q (q (w 0x3a42e7402f804e 0x1140f4824f005e 0x2600480e310a6 0x129c24b81ed06f1) (w 0x4fc41b80f30296 0x7a403a80291082 0x69400482a910a6 0x114c336402f9082)) (q (w 0x12c10982ff001e 0xf6408284db0272 0x116079824f1a92 0xe4c0f980910065) (w 0xde409181710732 0x3fc03682ff001e 0x4d431e804b0106 0x35241ec81050272))) (q (q (w 0x3052019c0f3049e 0x12f431188050622 0x11407d88370066 0xa442b813d018e) (w 0x1d400482a910a6 0x194c0074045805e 0x13ac4e083790a26 0x29aa025ca0707b2)) (q (w 0x16540f58bd300a6 0x210c08f812f08ba 0xd2a029c06d10a6 0x3c535809306be) (w 0x44c1f7817103ce 0x14c4e080830266 0x12c31e803300da 0x20dc311880d0fea)))) (q (q (q (w 0x3cc153813d01f6 0x2154017802907b2 0xaa44298075008a 0x1fd405840338012) (w 0x1d6438788d511f2 0x20444038805101a 0x21540198bd30c42 0x214c42b8029008a)) (q (w 0xa9c42182a900ea 0x2601781050012 0x3a7a014c06d0da9 0x1744280402f8632) (w 0x143c23783110d6e 0x101a019c13d078a 0x11623f89290b72 0x90a025c44b03bd))) (q (q (w 0x1b6c1d740538886 0x24607d883680eb 0xa52049c56b0805 0x184c3a640b18bf2) (w 0x3ee3a5854e81c7 0x922088c4e9052d 0x308c2a741138882 0x1c60388546823f)) (q (w 0x2b2091c43f06cd 0x9c2af40ad815e 0x32e2dd80ca815f 0x156a093c4e70c89) (w 0x51c016412f8c22 0x4c60a384dc805b 0x210a09ac56b0a85 0x59c421413f846e))))) (q (q (q (q (w 0x5960b288428297 0x210a0b3c58f1085 0x161442141718b26 0x74e2c88842834b) (w 0x210a0efc58b1085 0x8d442141e78556 0x19e03388428427 0x210a030c0611085)) (q (w 0x5ac421405f80be 0x886153884282d7 0x210a0cac1951085 0x6644214197832e) (w 0x67e0cf88428333 0x210a0cec19d1085 0x5bc421416982d2 0x196032884282df))) (q (q (w 0x210a0cdc19b1085 0x71c42142358d7a 0x6ae0d681aa838f 0xad20bbc1ad02ed) (w 0x6b43284237835a 0x90e0a785b8835b 0x5da124c16d0a79 0x5de29c853d03de)) (q (w 0x97e30c819d0ac5 0x712148c2e30b3d 0x82c180828f0296 0x1714057414b80ca) (w 0x4ac376420b8616 0x34606881250606 0x10ca095c1bd08f1 0x25ba0dec43906a6)))) (q (q (q (w 0x120c26384f506fe 0x1f6c31242958c72 0xc0b042979066 0x1abc36880e70dde) (w 0x99436c82cd05b2 0x9fc0398281031a 0xe35d873d0482 0x39e0b7832d0115)) (q (w 0xa0c508803f0e61 0x58603e81aa807f 0x99642a801b1091 0x172c1da80a7076d) (w 0x185c5e385830a36 0x31641bc40a78686 0x10b4259800e84ff 0x95c3a98c268533))) (q (q (w 0x6f40078c870a3a 0xcac191841f0f36 0xa961f68bf10c36 0x2e52153c14f04e5) (w 0x2d9c2d885ed1776 0x61c46e89b90dc2 0x103c18683628557 0x31641bc8d150646)) (q (w 0xfda157c51107da 0x94c5f283430a3a 0x25ec21d83f1039e 0xfe41578345086a) (w 0xabe28883ed0c26 0x1444191835504fd 0xd140218c8684ff 0x184c157827f0532)))))) (q (q (q (q (q (w 0x5c411a863284ff 0xa661528298855f 0xb2c25e817d17fd 0x16cc4dc88f9049a) (w 0x31cc5ed8760854b 0x32ac00742b591f2 0xc41d342cb954e 0xbb461c403181ae)) (q (w 0x240798351054a 0xa9625c85690552 0x61c06e87390509 0xbd4554858d046a) (w 0xc360b8863281bb 0xfb45f883f10531 0x391c6df8b7a8533 0xdac1b181710666))) (q (q (w 0xc360f3830c868f 0x1d3a1a5c9a10ce9 0x98457f4351856a 0xccc1a082890942) (w 0x153403e8f4713d6 0x23e478f4289828e 0x18040bb43538e0a 0xa7c10881aa82ef)) (q (w 0x3b612b80ed0ee6 0x3192108c01d1bf1 0x8960ec8151044a 0x95e00f801d12bd) (w 0x59400783010811 0x5c4533430182d6 0x183c225830c86ab 0x15cc0c38266861b)))) (q (q (q (w 0xca40bb86a486bf 0x119c40241778b1a 0x61c507437b9022 0x20144dc88110e7a) (w 0xe1e38e891486ff 0x7ca0b0c08102c1 0xe260b4806d027e 0x5a62d481690a75)) (q (w 0x7ae0f581ef0391 0x3cf20f7c1650729 0x134a1c8c61509da 0xe66110819b01ea) (w 0x221a0f7c22103dd 0x5e21d3c885000a 0x5e6276830901e6 0x102a009c01306e5))) (q (q (w 0x5ac13943af8442 0xa0425d800f047e 0xa061ec80df01e2 0xf1403580610129) (w 0x360407885e1001e 0xc4c3468f3b0b62 0x13b409e861305da 0x256004884680c3)) (q (w 0x26c037807f06f1 0x3a34086407f8132 0x26e1198a268133 0x3cc1c88147106e) (w 0xbb45ca85b1108e 0x13b4313880d0fea 0x3cc0a383908627 0x2cf41dbc847106e))))) (q (q (q (q (w 0xc4c31388110eb2 0x5e442343138c8e 0xc4c42043d78d3a 0x213430e82db07ae) (w 0x373c5db43138b46 0x46c28b87631772 0x124c086411b8482 0x46c12b831d168e)) (q (w 0xb3474087150de6 0x20144dc892905b2 0xb6c420880d0fea 0x233c40382dd0d76) (w 0x36e4408873d0482 0x436311880f1272 0x20dc06f81471e75 0x16c416c809b03f6))) (q (q (w 0x1cc17682ef172a 0x184c20c80bf018a 0x13b416d884110a2 0xf9c29885488237) (w 0x1abc0018e0b0a2e 0x43436c8e810622 0x1c9c46786470236 0x90420c866b10a2)) (q (w 0x201c49488110e7a 0x168c311880d0fea 0x3a6a086c313109a 0x12ac1d5846f08d2) (w 0x1c9c30981a9123a 0x168c31388071252 0x1a740bc410d821a 0x43608688488237)))) (q (q (q (w 0x22e20bcc0051095 0x5e42b8807505ba 0x16a41c4410d821a 0x436086884883f7) (w 0x7ec50381cb08f1 0x72e3238613073e 0x7ee08683af108d 0x181425d83451a05)) (q (w 0x2e5212bc26d04ea 0x159c2d885d51b22 0x12041c58c5b0eda 0x24e45dc844f000a) (w 0x187c40289b9101e 0x20dc0e5884e8627 0x1fd440789391b3a 0x72e323861f101a))) (q (q (w 0x2d1c1a2c3190491 0x316c1d284cf0a2a 0x74c24080790626 0x14335884f1082) (w 0x24e46dc88071252 0xe26276861f101e 0x127c00780f10379 0x180c30282530492)) (q (w 0x7a41c441bd83a6 0x25ea0e5c6470396 0xf8458c84390022 0x91c37d82810ec6) (w 0x36e45dc80a105de 0x2354408873d0c26 0x1f2c4078939100e 0x187c40289b90a2e))))))) (q (q (q (q (q (q (w 0x461ec810509da 0x7cc0fb85ab06f1 0xc0c0b2813f00da 0x4403082811e76) (w 0x1cf43098067028e 0x187c40687f51022 0x281c1ec84ed0c8e 0x7a418988408023)) (q (w 0x145c27688370022 0x203c49c8d9d0396 0x191c30f880d0fea 0xc0a008c1fb021a) (w 0x51c3438c3d0516 0x2134008885480c3 0xc8474f401190a2 0x10941d2875f12de))) (q (q (w 0x36e462782e118b6 0x203c49c8929089e 0x187c403847f05a2 0x1142fd83448143) (w 0x74c0b681bd00c2 0x24442784ed00ce 0x201c30980a103d2 0x1f2c3bb40458c3e)) (q (w 0x235428b8bb3003e 0x187c40289b9100e 0xb440228b9310a2 0x1a74426861f100e) (w 0x434008861d0caa 0xc6c6f5401183f6 0x460088178808b 0x161c25d806501cd)))) (q (q (q (w 0x262073c1d31a3a 0x16842cb82d105c2 0xb8c42080e7109e 0x203446f87f510a2) (w 0x4b442a861f100e 0x178a008c10d0022 0x266746881705a6 0x21242d1801102f1)) (q (w 0x2e4c13183048023 0x201c42a884f0b2e 0xa0c42340e78c4e 0x68c3bc823f01be) (w 0x215439e8a0906f2 0x43631182dd1022 0x2834007816f0a6d 0x5a41bc81d707e6))) (q (q (w 0x67c28d81df1412 0x4320b7c62f0332 0x146c3178cc702fa 0x4361a181df0c22) (w 0x1554333867d0c85 0x18442b1823d0c06 0x190c33341798c8e 0xbb406f812f0c0a)) (q (w 0x5e40be841b14ca 0x1cf432389c106f2 0x281c27686231022 0x5e40f886f682f3) (w 0x13b410582db1082 0x203432389390fea 0x266c31180e7101e 0xd0c0ef8847109a))))) (q (q (q (q (w 0x180c2f540e7821a 0x77c073819d04be 0x2cfa073c0110686 0x139c10583030c0a) (w 0x28244e083791482 0x2154430864702d2 0x146c16e8cc70a9e 0x39c16d801103be)) (q (w 0x39c42580051336 0xfd4026800e81cf 0xd0c1d08ad5014a 0x77c425844108d6) (w 0x39c026c0c30022 0x146c663816e814b 0x4c2073c1df0c22 0x17144e0819f0976))) (q (q (w 0x18446648cc70ac6 0xcfa086c34303be 0x14ec29e85950632 0x3a098c51b02da) (w 0x1dcc1cc8d690296 0x211c1278221033a 0x52e052801103be 0x4861ea83db0241)) (q (w 0x14bc198814f0b59 0x4841b2831904f6 0x19c08686030a2a 0x44073834303be) (w 0x436052880711aa 0x19602f8065001d 0x3674427810d106d 0x1fd4323880f1272)))) (q (q (q (w 0x440738623101a 0x12040338986821b 0x24e418c8841106e 0x1da090c623101e) (w 0x36e4240807909aa 0x4845a380779082 0xd0c0ef810d0a4e 0x201c49488110eb2)) (q (w 0x191c40789391b3a 0x44311880d0fea 0x44073899b0296 0x1b409f809c81cf) (w 0x39c426409d828e 0x69409840e790aa 0x1b441118816821b 0x39f40af86ef0e3e))) (q (q (w 0x165c292801f1d1a 0x266c5988b930f92 0x237c16888d5109e 0x188c403880d0fea) (w 0x2940088121821a 0x39e42680e708fe 0x39c098c54f1095 0x6741848d6881cf)) (q (w 0x39c23f81208297 0x4642680a50022 0x23a052c691070d 0x134008408f89b2) (w 0x79405940119092 0x26c2818ee705de 0x8cc1e78b3d0ee2 0x24e440887590286)))))) (q (q (q (q (q (w 0x188c40687f5101e 0x204109821a809b 0x2062e281990616 0x7441838b891031) (w 0x2e5408580b08167 0x13b4059829b130a 0x8dc423830901e6 0xa3432380110c3a)) (q (w 0x3d2c10c40b18e4e 0x15142a487e108e2 0xdc01f822b0e2a 0xaac177815102aa) (w 0x397423d82170f6e 0x9040c3837b119e 0x2044387873d100a 0x20343fa88071252))) (q (q (w 0x8bc32386550c46 0x2c427688510afa 0x1b1402b403f8022 0x55401b82291b3a) (w 0x11ec10b87b702a2 0x15f401f80751cba 0x24e4387873d045e 0x20343fa8811101e)) (q (w 0x4405886470c46 0x390a01fc727109a 0x174007858906b2 0x584044407580c6) (w 0xe441de813901b6 0xccc155408981e6 0x184c21984310bfa 0x22618480888163)))) (q (q (q (w 0x3872059c12d1121 0xfc059885509b2 0x110405840b385ba 0x1364059847b01be) (w 0x1cf44028575007e 0x2ce008854b1022 0x2142058c0df0161 0x172401f40b38166)) (q (w 0x1a40d4403f8166 0x2fc1b740698d22 0x30c418e8a4305b2 0x24a440886bb0e1e) (w 0x2ce2be8627100e 0x199a06dc0f3108d 0x27041bc89ff08ca 0x249c41d81f1028e))) (q (q (w 0xd0c21c86051b3a 0x203c49c8611140e 0x191c313880d0fea 0x18143ab40e78416) (w 0x39c42e8b8f182e 0x13b416d854101b6 0x4411b857d007e 0x36e30e83d70c3a)) (q (w 0x305c4928605025d 0x8dc27680f30612 0x4401f861d0c8e 0x222408d80db1112) (w 0x5e206dc61d01b6 0x20dc1a1858303e2 0x210442787171b3a 0xfc16d80b309da))))) (q (q (q (q (w 0x20343fa880f1272 0x36c008857d0c4e 0x213416e88550c8e 0x8bc4d685dc8167) (w 0x16c4313880d0fea 0x1a44299841d0e3a 0x442be80b3007e 0x282201fc2dd10aa)) (q (w 0x212a059c51b0b06 0xfe01f80110aba 0x7942d280a905d5 0xadc5ca85b10bba) (w 0x8bc6dc831705da 0x95c0a782168153 0x7a41598851108e 0x15841db40db8012))) (q (q (w 0x2e542d888511082 0x36c18b80a905da 0x1d6411786130c3a 0x20144dc88110e1e) (w 0x24e440687f51b3a 0x442be8627101e 0x2142054c647007e 0x2d1c5f78529042e)) (q (w 0x17340fa896f0926 0x17742ca866706ea 0xb3c1768b950b62 0x316c16f8317074a) (w 0x12040a080790472 0x8bc33580a9020a 0x24a4408870f0eb2 0x1fd44078939100e)))) (q (q (q (w 0x442be8627101a 0x2154276884d0c8e 0x2f463c81b28153 0x2cc42788410a52) (w 0x2d1c22c8379003a 0x270427f84cf08a2 0x17742ca866708de 0x2bc1e385b10b86)) (q (w 0x36e418b82ed12c6 0x8bc05484190cd6 0x24a4408870f0eb2 0x20343fa8d9d100e) (w 0x15f4313880f1272 0xde200ec6470022 0xa8c007854d03e2 0x82c1ec8a0708f2))) (q (q (w 0x240f480910566 0xfc008861d003a 0x215442684ed0152 0x6cc1218458803b) (w 0x2842678bef03fa 0x1a1c2ff8637126a 0x316c17684bd074a 0xb8437e831709fe)) (q (w 0x8bc30984190cd6 0x24e4408870f0eb2 0x237c1688929101e 0x11fc2be8627100e) (w 0x541f480988143 0xdfc10b87b70b6e 0x237c494870f045e 0xb8440687f5100e))))))))) (q (q (q (q (q (q (q (q (w 0x21442be86271022 0x241688311108e 0x195430e869d0142 0x2a601f8011003a) (w 0xfc30e869d0141 0x28600e86550022 0xc1420385d7002d 0x187c403892908fe)) (q (w 0xdc72940178afa 0x11644fe81b9050a 0xdb42ce84cf02fe 0x34c475484fd075a) (w 0x5a01bc22f08fe 0x201c494840107ca 0x5e1e3857d0c4e 0x2b9c02886df1ca5))) (q (q (w 0xc441708037002e 0x19ac117814105a2 0x2044387873d0832 0x1fd440789391252) (w 0x189c40388df101a 0x28200bc47f0afa 0x5a01bc03f012a 0xdc008801d0a82)) (q (w 0x213401f80a90142 0x19343818206802f 0x4aa00ec4d90bfa 0x13e42c383790546) (w 0x22400840378566 0x146423801709b2 0x9413880f30565 0xd8c021800f0046)))) (q (q (q (w 0x35f41bc850b0726 0x4442428ad507ea 0x11041a183a108d6 0xfc008861d00a2) (w 0xda028c01709b2 0x187422084a9003a 0x9dc26c8613007e 0x76008801700a2)) (q (w 0x5c00e812d0251 0xde25d82c8803b 0x3c011802509c5 0x142c1c983630086) (w 0xfd46be83790566 0xe8423581110862 0x9dc00e84410686 0xfc008861d00a2))) (q (q (w 0x5c0a4801709b2 0x2154047812c803b 0x5c00e884105c6 0x762548378802f) (w 0x442ae80171095 0x120c5c540119092 0x107424780a4802f 0x1cf411782868047)) (q (w 0x26e446d88110e1e 0xfe2be8627100a 0x540a183cf0785 0x85c3db803f1bea) (w 0x1cf4117818713ae 0x26e446d88110e1e 0x189c4078939100a 0x3fc01640158afa))))) (q (q (q (q (w 0xcbc5a0403f89ce 0xf22021c27d01c2 0x10c25f87250986 0xb4417982290e2a) (w 0x1d641168cef079a 0x201446d88110e1e 0xb84313880f1272 0x95421740438286)) (q (w 0xfb43098d15099a 0xb7421d4051887a 0x184c0278c3d0582 0x4442a84ed07da) (w 0x38c1bc8323087a 0x144430e80510d3a 0x2e84008802b0022 0x26a027c4ed0022))) (q (q (w 0x1461138cef0ce2 0x131c27b85c71b9d 0xbd401e80aa8113 0x327201ec73d0192) (w 0x23e30d817103ce 0x28659e887f0135 0x34d44a883c70025 0x4c6368754814b)) (q (w 0x4e26384f5096a 0x29616685190149 0x215a054c08f10a5 0x5c422280ab828a) (w 0x4c05240af90a6 0x16cc23e8471059a 0x4e17a802710a2 0x21442d983151529)))) (q (q (q (w 0xbd400984fb09ee 0x2bc4298027108e 0x3a046e740138152 0x169c07c8a08814b) (w 0x237446740a986f2 0x131c25a80a50e9e 0xbd4120847d0bb2 0x19c41b40a58b66)) (q (w 0x9c0528850815f 0x11140a28857108e 0x4c4298569011e 0x31cc0018834814b) (w 0xbd4428856b057e 0x215c04788470482 0x9c05284f70e7e 0x11bc20c801310a6))) (q (q (w 0x4e39f889c8007 0x2966138c2f06f1 0xd9a059c73f10ad 0x214c424843f19f6) (w 0x9545fb40038006 0x10f468a8cbb16ee 0x105205ec89907da 0x3260ce825f0c06)) (q (w 0x11bc43484810179 0x120442040bd8006 0x2b206dc0031092 0x326c056c3790a3a) (w 0x97406c8ce51a2a 0x10fc6078cbb07da 0x183406d80e187da 0x11bc00180bd004e)))))) (q (q (q (q (q (w 0xc8c26686988007 0x195c30681710e56 0x2f6279846f0ef6 0x214c05e847f1091) (w 0xe00188550006 0x183442e80cd0afd 0xfaa05ec3ed088a 0x8bc3aa87f505b2)) (q (w 0xb343878f2e819b 0x36e32c87d105b2 0x3343fa85b51a61 0x2142066c5730eaa) (w 0x3e642980e7804e 0x42e503839f03fd 0x11bc05d8c0f1091 0x399c460411190a6))) (q (q (w 0x2fc445984cd1122 0x303c3ef8c9b0646 0xfb43bd8657087e 0x118208dc89b045e) (w 0x2fc445a88930482 0x1f7c18c873f1936 0xfb432b843f181e 0x2fc405e40138026)) (q (w 0x1f7c21f83ed06be 0xfb421f8c0f1976 0x11bc08d8013020a 0x2f63e280139092) (w 0x11bc306802701c1 0x38416d885e81c3 0xc0888013017a 0x4e07c885305ba)))) (q (q (q (w 0xff406280bf01b5 0x215423780b2817b 0x20dc1e7837681b7 0x3cc222810b0122) (w 0x16cc42784f3108e 0x11f42b980bd06be 0x2f623480db10aa 0x1aec47c89651c8d)) (q (w 0x2a5469887fb0fde 0x1d1c1178c0b165a 0x60c38c871b0da6 0x15cc166815b0fa6) (w 0x137a070c22f0b66 0x26e447c808903c2 0x2843f780cd05da 0x42c41b814d079e))) (q (q (w 0x213c42380f3088a 0x11f407085b30ae6 0x36c1af885508e2 0x111408540bd817a) (w 0x120405e8840819b 0x214c16e80030026 0x111467a400381f2 0x1ec15a40138c1a)) (q (w 0x213203dc2f511ba 0x3b205ec50d0006 0x363068027001a 0x2b205ec0bd0e4d) (w 0x3646728c9b0646 0x10fc6078cbb04ba 0x183401383ed0cae 0x128a06cc849015b))))) (q (q (q (q (w 0xb1434a844309b6 0x36e426846f10aa 0x36406d848d1081 0xe05e800308de) (w 0xfcc37385f308d9 0xe0018852817b 0x121a06cc2130915 0x269c42440db8b66)) (q (w 0x2fb4020829681db 0x4460b886348217 0x19042cd81f90215 0x60469a87b31272) (w 0x16cc281891b122e 0x14544b4410b8ad6 0x9429f853d0b2a 0xcb461a836b0666))) (q (q (w 0x1fbc19989ce804b 0x1ab42f080530a2a 0xcb401283c51afa 0x1702012c4430b1a) (w 0x267c7234053817a 0xde205ec98f1252 0x46e22081ed0dce 0x391a090c46d06f1)) (q (w 0x25fc526412b8482 0x3f40eb412d847e 0x303479940fd81b2 0x15146bb883504b2) (w 0x99c039818d0e7a 0x130459d412f85ea 0x116c09280228273 0xd4418b402380d2)))) (q (q (q (w 0x9e45bb825480d3 0x111430683ed16e6 0x214c42481438b66 0x19c1cf80a482a3) (w 0x177c1c2896e82ab 0x1fd40c58073080a 0x131c46e88f91252 0x1d443aa85e70c7e)) (q (w 0xb341a589510e9e 0x8cc1e78b3d05b2 0x281c0aa8091106e 0xc20c815102ba) (w 0xbd42d98241088a 0xe5a039c85302e2 0xd1c04e80fd1cde 0x4bc2a683db00de))) (q (q (w 0x11403380a5028e 0x1ec05087c7106e 0x5742b58517140e 0x50c0398849109e) (w 0x111420c85b305ea 0x116120885302e2 0x30b409181cf0159 0xfb4222860d1332)) (q (w 0x3e4022885680df 0x211a022c727109a 0x1160228853011e 0x1834022817b0e4d) (w 0x1164298171088a 0x13b421b8109001d 0x5c40a2872680e7 0x1164298045088a))))))) (q (q (q (q (q (q (w 0x962b9822f0049 0x802047c35f10a1 0x61c2cd8a431bca 0x22ec45a80210ba6) (w 0x9dc0d68c9f011e 0x368c29a4021804e 0x2862d989b911f2 0x34c42ee83cb0925)) (q (w 0xbdc05087ef05b2 0x8bc1a582ed05e2 0xbf2052c5b30ae6 0x1f6c3ac89390b8e) (w 0x2b633784df0fba 0x3360f480cd0121 0x16cc2f2863f0159 0x8bc2b9806905da))) (q (q (w 0x39c07980cd014a 0x147c67a86990caa 0x211c27984450c1a 0x18fc19c40a58042) (w 0x151460580e106e2 0x1c5438c88490ed2 0x60c0c4806f0da6 0x56c3e988550b32)) (q (w 0x55c16e82cd0736 0x29407385b3109e 0x1140018419045e 0x34c2037c85710a6) (w 0x1f543f8813518aa 0x29628b85b30ae6 0x107c4a08d1d1881 0x21442d984d1004a)))) (q (q (q (w 0x2f40524025804e 0x1b4c38a87690a8a 0x56c3e981830312 0x2124012884f059a) (w 0x213442385b30056 0x9c001822f10a2 0x106442980450042 0x10c2001c85700de)) (q (w 0xcf42748685051e 0x18c407181ad1442 0x183416e88550d1e 0x1140018027088a) (w 0x132c250400390a6 0x232010c639066a 0x9625082970bce 0x11620883c712d9))) (q (q (w 0x1be0f18d7d0de1 0x2152046c0d903ad 0x932052c171028a 0xde2056c9b911f2) (w 0x38f206cc2b1071a 0x90417a8d090e6e 0x2dec42740e18b66 0x3647a383290666)) (q (w 0x279441b817d0a9a 0x1d6439e87d7167a 0x38f406f8835105e 0x215c2d982f501c2) (w 0x16bc02f88470482 0x12c448280a5061a 0x57442580e70a9e 0x2154001884d10a6))))) (q (q (q (q (w 0x3666628176814b 0x2b43f882890299 0x15432c87c711aa 0xd4c3af81bb0f46) (w 0x60c2ca85990e2a 0x56c3e9839b02fa 0x183c0778157059a 0x16cc3358847109e)) (q (w 0x36428e85af0ae6 0xd7c1178003109a 0x9c0ae89050962 0x3e442684c510a6) (w 0xc425854f014a 0x214c0ae84b10166 0xa3444d40a590aa 0xc425854f014a))) (q (q (w 0x1a5422482bc814b 0x29442a828d10aa 0xe0ae88530006 0x15341bc83d50f2d) (w 0xe16e8002814b 0x2ce1b0823b069d 0x201206cc1dd036d 0x4ca03dc62100f6)) (q (w 0x2c03240e181be 0x11042358d7d0aca 0x12f43a140e383be 0xbd43ca81d502fa) (w 0x201447c88110e7a 0x3e6008800681df 0x154433c85e50751 0x34c2d982f519ee)))) (q (q (q (w 0x52402940d385b2 0x1fa029c44101e6 0x3f65c1800f00ba 0x26ec0658295016d) (w 0x201447c8b091196 0x48e311880d0fea 0x336a097c0111139 0x120c23a413583a6)) (q (w 0x2e00580a68287 0x30447882610241 0x524252844705f6 0x30619d80fc814f) (w 0x3f61b98b2d1e01 0x266a064c3430191 0x110402785a30016 0x345c16b800e8243))) (q (q (w 0x73c1958c2709d6 0x10f45b084130936 0x186c08d415187da 0x48403d411b81e6) (w 0x524254811b108e 0x214426d844102ba 0x212c027885701c6 0xb94431407b8006)) (q (w 0x77c1a1819d0192 0xb6402040c981e6 0x12f476a86250a12 0x19c19d809d0c7a) (w 0x16cc04d8ea5106e 0x281c06488510b46 0x23e43fa82dd10aa 0x188c402880d1372)))))) (q (q (q (q (q (w 0x212c027885704ee 0x1ec426815d0006 0x262c4a283788083 0xfb405c84eb09ca) (w 0xd0c077407b887a 0x104423862303be 0xc425804f10ae 0x2a64e080a88173)) (q (w 0x2e442885a301a5 0x203439e89b911f2 0x9043118811100a 0x13c42b8041108e) (w 0x992020c0031096 0x32616e80b98a9e 0x14a020c0030082 0xb7442a815d0956))) (q (q (w 0x31401e4053909a 0x204435d812b017e 0xc020857d0c42 0x2e220800a818b) (w 0x19ec23d8bdf0dc1 0x213c00588510b66 0x201439e89b9018a 0x211c2be86211022)) (q (w 0x110442b884900a6 0xc020804f0056 0x3244254053909a 0x4b2029c00300a6) (w 0x14c72380bd0112 0x204435d8759100e 0x15ec310880511f2 0xf2044c0030082)))) (q (q (q (w 0x80c007403d817e 0xefc0a6858900ea 0x1242d883b5034e 0xd0c2c18bc70c5e) (w 0x188440687f500a6 0x104001857d009e 0x22405f8e3280eb 0x8dc5a180f30072)) (q (w 0x18741178a4300a2 0x203c49c870f0eb2 0x55c30d880d0fea 0x204435d8849063a) (w 0x1884403892900a6 0xc2be804f10ae 0xb7442a85bf0082 0x89409c4039909e))) (q (q (w 0x7041e583c7015a 0x18741178d31046e 0x2044387880500a6 0x15f4310880d0fea) (w 0x16cc28f82dd0082 0x215c01c807510a2 0x212c0798003009e 0x14668a81508073)) (q (w 0x14e42582dd10aa 0x1aec18e803d0255 0xe442388071252 0x13c42b86211022) (w 0x104001857d1096 0x4ac05d80531092 0x15f431088110d76 0xe442380410006))))) (q (q (q (q (w 0x213c2c180ee807b 0x215c3108343007a 0xc2be884b009e 0x23c01c88470082) (w 0x13c42b8039108e 0x32402080031096 0x4540fb40038006 0x127424a83788073)) (q (w 0x160c3568046807b 0xc28d8329088e 0x1241a487008083 0xc0158d9b1936) (w 0xc9406f82b48057 0x1262d982f5100a 0xc05140538c4e 0x10f468b81ce80eb))) (q (q (w 0xc42a8c9b07e2 0xfc421e8bf08113 0x23e00183ed108e 0x22442a801b1095) (w 0xc11a84888147 0x2f60518852815b 0x8d40b38d190399 0x2fe00183fb02da)) (q (w 0x24b448284b9108d 0x21441fd84c50362 0x28c28f8003004e 0x43c426884b017e) (w 0x2260448855017a 0x215c49689050289 0x28c1fd851f0112 0x2142044c855017a)))) (q (q (q (w 0x214c17a8ec10a42 0x28e001816d0112 0x11a05ec3bb0a75 0x74c24c84471afa) (w 0xbe205fc0030652 0xac42840c58b66 0x1954425857d018a 0xae04486390cd6)) (q (w 0x15f4062804110a1 0x214c01587c3109a 0x28c04486390caa 0x5cc033808c8057) (w 0x20dc1a481470b02 0x1fd417187711082 0x14842d18623101a 0x195409a8d250b2a))) (q (q (w 0x5b44f686030112 0x214c426800303a6 0x51c01e4041817e 0x210442881f10692) (w 0x10c1718015106e 0x215c027884b109a 0x1042be80890056 0x392020c00310a6)) (q (w 0x224037c85700de 0x3b02015c02b0082 0x1d4423404185ea 0xac047884a811b) (w 0x28e3e78ea8811f 0x91205fc02b108d 0x32609480030692 0x8bc1a482a70365)))))))) (q (q (q (q (q (q (w 0x1954791812902fa 0x224063824f011a 0x7d423c408d8006 0xb8400b82d112de) (w 0x93c1a48173012a 0x224311880f1272 0x37c25f81290006 0x36942088857011a)) (q (w 0x16432a88510bea 0x23e446d88110e1e 0xc0448623100a 0x23c01580bf109a) (w 0x22432a80c8802f 0x10f414c4017802e 0x5c429402b8006 0x211c0628850802f))) (q (q (w 0x33341a480e4811b 0x163402386ad0c02 0x5c04486550652 0x5e00b844b0006) (w 0x3a023c8dd1c81 0xc2449380e90812 0x22600182a9049e 0x13ac04182130585)) (q (w 0x51c14080a90182 0x74c4238a0707b2 0x149c03b40838006 0x215c17a808280ef) (w 0x211c00b88530022 0x2142041c8110e7a 0x2154076810d1d82 0x26ec41b80770106)))) (q (q (q (w 0x1d6447c8939167a 0xbd44088805101e 0x212400888570c46 0x5c4258853108e) (w 0x130406540838006 0x2dc560850105a2 0x215c076857d05ea 0x23e00b801110aa)) (q (w 0x248204ac14110cd 0x82410680f100ba 0x30401b83b11d0e 0x149c0488103140e) (w 0x8bc17a89af027a 0x20c04782b310ae 0x13cc00b80110d36 0xb4406540838006))) (q (q (w 0x23e23f86b70a02 0x20e42380831095 0x3da054c5730189 0x16cc05481870ae6) (w 0x20e0418852816f 0x211c42b87c30171 0x20e04180170022 0x2f205fc2910a9d)) (q (w 0x2f6001816d03d6 0x10e2041c08310a5 0x2122062c43306ae 0x37c03440c9802e) (w 0x8d406e8573045e 0x9c64f804b10a2 0x1a600182f50c1a 0x34e17a81870341))))) (q (q (q (q (w 0x153c425806910a9 0x2aa034c0830192 0x1a4055c58d0096 0x212a034c08310aa) (w 0x19ac34c8013017e 0xb8c0c840e989e6 0x10dc0ba849f0c06 0x4c222869900e6)) (q (w 0x163432a84f30c1a 0x2bc0e440ef8006 0x212057c21d0466 0x5b402f835d0976) (w 0x82423c405f8006 0x17c0e480bd038a 0x2b4072800302da 0x163411a88570c12))) (q (q (w 0xba02fc0030106 0x16d44b7853f1252 0xbbc2ca859d0f6a 0x2a1c2828c7505e6) (w 0x11fc17083cf030a 0xcb404b800e805f 0x2941b4836b0772 0x216001833b028e)) (q (w 0x25c49c84bd023d 0x18c0dc800f0e1a 0xc0a3805500ba 0x1f40708292814b) (w 0x49c07f82ff05da 0x29404284e7007e 0x15cc0c3822f028e 0x2f6001884110a2)))) (q (q (q (w 0x53c3de870f042d 0x11fc1e7802f0a0a 0x87a017c573045e 0x1b41bc8e8709de) (w 0x51c36a854d00fe 0x17ec24f406d8676 0x51c04b8061001e 0x1aac1bc40618006)) (q (w 0x1b403084ef0772 0x184273879080c3 0x29405e862b00c3 0x1824420802f106e) (w 0x215c17181870ae6 0x1954074802710a2 0x8bc077884b0b1a 0x1e3c588812680ff))) (q (q (w 0x2ec17f834d00da 0x2f60018841028e 0x2f401f806d006d 0x18244208837014a) (w 0xb8c0c38573005e 0x8bc03f885110ae 0x1634077884b00be 0x1a432a80e9004e)) (q (w 0xbe00180830192 0x212c2a7859f00bd 0x3240418235193e 0x17e001802f0282) (w 0x214406680df01b9 0x12c425860d0156 0xc01388550a9e 0xcb4031808a8097)))))) (q (q (q (q (w 0x10dc00784bb02ea 0x4c22283d90d32 0x2ca009c0030b1a 0x24a427785590632) (w 0x6e40078707012e 0x21402a805d00c6 0x2862034c0030676 0x1f43c781330e7a)) (q (w 0x2ec17f82ed069a 0x139c01f812701fe 0x275c108407d8006 0x236c4dc834d0ab2) (w 0x1c1c382809f1252 0x17403181b9001e 0x156001818700aa 0x184036862b006d))) (q (q (w 0x182403e806900aa 0x4c425859f10ae 0x149c04881870ae6 0x8bc025865510a2) (w 0x9c279858d00be 0x50409e80c90106 0x4e4238003005e 0x9c2017c00304d9)) (q (w 0xc13740378006 0x15600182728097 0xd2202ec00304e9 0xc067405f8006) (w 0x18e00180d680c3 0x57a034c00304a5 0xc127406d8006 0x1fe001825080fb)))) (q (q (w 0xe52041c00302e9 0xc12d40858006 0x27e001839c8117 0xe8a052c00313c5) (w 0xc1ad40ab8006 0x2f600182c68167 0xeca066c0030761 0xc1ec40cf8006)) (w 0x37600187cc81af 0xffa06fc0030e81 0xc20440e18006 0x3be00182ac81d3))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,66527433515093),(3,1144053407936053374),(4,12281348129),(5,1144041314314887383),(6,9187446923794593243177),(8,17114497145),(9,15369420897),(10,37783396438947093193089065),(11,1876181),(13,139102516093015),(14,68010268689595097966444701),(16,4686036001307274960975),(17,9408979014756534517975),(18,38387232159458101148966982),(19,2040039),(20,7674624745370176069767),(21,14430150839),(22,77077212061951150754242612),(23,12349489316),(24,9187446939737511731252),(25,63143522653782156538005112686528569377),(27,101167016476820),(28,66800789206417040102006920),(29,123709353599123),(30,7859240804894974836881),(31,9408825852231861542964),(32,572025880273805367),(33,309521583664748075585204723729),(34,31435871776160389450555424),(35,124825649627337668176429078),(36,113949228460462388095541303),(37,12349489300),(38,4464580496280561049617),(39,17114521721),(40,139102651064468),(41,65289926931165350651027511),(42,11946721428),(44,127008962437172),(45,106390158035982935736524829),(46,12349374612),(47,14295474325),(48,14295408787),(49,14295408773),(50,9799016488),(51,9731907624),(52,1466515),(54,1315075283132653572),(55,123709353345149),(56,9335174022962869411892),(57,1148553159406968964),(58,15369429032),(59,106397278744909415711416375),(60,1585320401457291293),(61,14430150813),(62,1499315),(63,1532083),(64,1148544910317723688),(65,15369281669),(66,12349530276),(67,1022594089789506725320602665047),(68,140204444147844),(69,16711606436),(70,8486321998865751670825),(71,7707630123941009691140472888270910),(72,15033565217),(73,1612345298226176079),(74,1035913683048079393),(75,77077212075463598836686900),(76,517290349103961353490706702832027484667948),(77,1657385142991986705),(78,7674624743720103247912),(79,12349530260),(80,8377170021391884560631857958158439),(81,7464236250589028145325794551775273),(82,16711622710),(83,123709353599124),(84,572024229798010921),(85,101167351963781),(86,1121531562515169320),(87,1044936279625965608),(88,68626567846555880484153560751589892119),(89,16711606405),(90,968374537145409671),(91,69825901027369),(92,8322490455),(94,140754200363191),(95,572010484829167671),(96,8043573137643249221777),(97,123703179010133),(98,9076847545038497530006),(99,105015642398841),(100,1876052),(101,4686036005705858367546),(102,1153060605177241773),(103,1107986675685253270),(104,9408699751442496397364),(105,15237582619218282995753),(106,123709353599109),(107,14429692051),(108,202317522337837),(109,38387896264764402701041726),(110,16845832340),(111,558478242718515228),(112,117110337847453),(113,127008694263848),(114,1278077),(115,2039910),(116,136901949841543),(117,572013784303329321),(118,138552692973661),(119,12349489285),(124,1139528367697019001),(125,4685909891720541372436),(126,1010270297844429296322747154480),(128,986407079945412756),(129,101165607051316),(131,12819292332),(132,1108007568621101203),(133,2576121065840810969179965509402656),(136,1153058408301527080),(137,1153061707440644256),(139,77078208492413293690069112),(140,51510160955242453305135406470371016710),(142,631425893781122042577962041500),(145,314474553374930040515520315436),(151,116556689252436),(152,14362312789),(155,348491517981192895277232465837911055171740),(157,314468205776475773916842106912),(159,97318390079528),(161,1837537373954220110),(165,9408879910273146044456),(177,13134644787616005259300),(178,95118829191208),(181,90718635196456),(182,125905154768936),(184,16712015912),(199,3320765255823183413277),(201,49187399172078286230296520414374207524),(202,100617059360808),(203,96218475716648),(205,100616522227752),(206,127005875298344),(208,15237582619218283053094),(213,1035923583015108649),(215,4686036001307275018281),(216,572013783833567273),(223,8191178622027387027601),(224,13577375654783446548521),(225,70125999554385141145075847),(227,8560118009300832550952),(237,1657381842846064677),(239,15638257704),(241,140202431127709),(244,15033663521),(247,100616924201000),(248,140203236384913),(251,932333093527847048),(263,1148554809748234455),(265,97318524297256),(266,1657393389731881001),(272,101717106917416),(280,13577290084191100542993),(282,136901613223976),(293,9371981942711529709673),(308,6287802019076571733857219320627204),(309,7261652348774667575209982240800791),(319,77077286114673363074121780),(329,3800308532600386093078),(338,616559429491302747128014995504),(340,136901614297140),(343,1121531561641410600),(345,136351858475049),(348,4686036011203349512284),(349,1148557009911996468),(357,4990007617582904154594447344156804),(362,999917878961651844),(371,13909417055807135875151),(372,32644797613767974040444964),(384,77078208303230768560635944),(413,14631444625),(422,1531277205459083284),(426,1121531561441165352),(438,38085258954455229361668140),(441,224306412503116),(448,37480722248666069948809260),(449,1711436586065436741),(455,63478344985927296229833876003705536590),(461,4058770141607484588068),(467,7896161326732369788982),(480,27448549422),(489,1153045214095073440),(518,38388006922706997792661536),(520,15237479035876695269455),(527,118209782145156),(529,4686035996908288835630),(531,990910129816969268),(534,118211795263540),(536,999917878962077846),(539,140202229817479),(541,117107988676660),(550,135802035404852),(554,14905541235233668825120),(569,1711436585126076507),(571,8458074321168365846986829611778092),(572,1148513574035103796),(578,999917878962077875),(583,1076479072627450006),(591,1044961022799028276),(598,1153058408301518900),(603,1121500773101895732),(604,1121523865061089332),(605,86321663098932),(616,1139547610292166871),(617,7932928714642998607924),(619,140204444524769),(632,1026920778988101686),(640,4686036011203483729982),(648,140202162692303),(649,8117288054693976645684),(657,116556286443604),(679,8322211925),(681,1153060609606844588),(683,13909417057456134676528),(686,66526292647977),(707,1013428124195520564),(721,15436030057),(727,990910679572783238),(734,2535568626940742411793932958859284),(771,13909417057456134873175),(788,1441221702901375008),(836,1153061708313116862),(847,9799082121),(849,216055242866692),(865,3252489),(869,3318031),(870,3547409),(872,213858904293420),(878,59243416400319521383055493),(890,139105066664108),(895,3252519),(901,572025879065829446),(903,3547433),(904,123709421158521),(906,217707194990636),(908,222105241501740),(921,1040453574210543748),(926,3547447),(932,1603350193733673028),(940,3547457),(974,3320792278522472734724),(977,1459212463857246217),(997,13208337187768711438383),(999,4612176960270029504558),(1003,3449191),(1017,33249445004553216239992870),(1018,3481969),(1020,1616862093603823717),(1035,1657384043480211504),(1040,1026920778719633462),(1109,13577348634285194215472),(1125,1720444885033271358),(1130,3416421),(1135,3416445),(1148,3383679),(1154,14563606612),(1156,14563606624),(1159,115465993148859566548385839),(1172,3416405),(1180,3514721),(1183,37783433354950489835978772),(1192,4685968442362444513312),(1221,121510330744989),(1225,1139547610023633080),(1229,15301812329),(1236,1612415118959484998),(1239,66524614623264),(1244,3383655),(1245,1720444883154198590),(1250,1148554809278390456),(1251,140204712927445),(1261,1396163717401862163),(1263,972894631258988692),(1268,495453140125728785),(1274,9445881522749001547998),(1283,139102919516317),(1290,38387896215219308503482400),(1294,136901479678077),(1300,140204713124063),(1307,15200680126069894455316),(1334,9224480046622218576019),(1344,115461677079162465094197310),(1347,486445940870971409),(1353,1603372184301789285),(1365,1121531562515243192),(1376,4686036011203080994878),(1381,1035944471051493460),(1393,13208364209916567396390),(1404,1071978770998018193),(1408,116558702747783),(1413,138550680191030),(1414,138553901416550),(1428,10921224649951651635236),(1438,175928370511889),(1442,136354743525417),(1445,12987079838376621940768),(1448,9445881522747390746814),(1460,108202698242202934377373737),(1463,15385052987366054699085),(1466,122609976590540),(1469,1612358492500041798),(1497,563016480653590596),(1503,13134550210374026240036),(1505,210015244501051),(1520,45199228300413280565343183557747605510),(1523,1044953874094424145),(1525,1139515171880190109),(1530,1139540462862188716),(1532,37783433336941040001228877),(1541,1824027674583752780),(1542,1783495277937418316),(1547,1148536114828992690),(1552,13577366645385034596400),(1567,77380661434351023514378446),(1573,5172640921850745383663522934030374),(1581,4464580493531446640672),(1584,38388006945228844958466096),(1585,9335174032859279851704),(1593,1720444883556876350),(1615,136904567349432),(1622,9076626847213796245639),(1624,1603340847884836900),(1655,1441205211233591313),(1659,1720444884832075831),(1662,130307430326444),(1674,139102651064525),(1675,118761685901447),(1678,15101255815),(1690,38387453493361538668937248),(1700,7932955736241568268438),(1705,25233924197),(1716,8523251547150365376678),(1734,1139547611433017528),(1735,140204444491960),(1751,25233924137),(1786,1396163716931960851),(1805,38386900045993434027507756),(1816,4685936921015491215398),(1819,1148557009912447198),(1840,1720444885033345086),(1841,4686036001307274756144),(1853,887277854189723746),(1859,97318457409577),(1873,107598235323386772274356229),(1874,210015244632123),(1876,1657384043480219689),(1884,1787968085936906244),(1919,1711436585126035507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x10b2078c003084d 0xc22640f78006 0x436001847881ff 0x127a081c0030205) (w 0xc15d410f8006 0x46e00184ac822b 0x10ea038c00300e1 0xc02c411f8006)) (q (w 0x48600184d280b3 0xaa2093c0030971 0xc01641298006 0x25e0018096805b) (w 0x144a095c0030975 0xc2c3412d8006 0x4d600182348267 0x12da09cc00302d9))) (q (q (w 0xc0b541418006 0x260018008828b 0x5920a4c0030441 0xc0f7414d8006) (w 0x556001830082a3 0xa920abc003055d 0xc018415b8006 0x576001827e8063)) (q (w 0xfa068c00301a1 0x180c02a40038006 0x4cc0958083021e 0x110c056403f9a3a) (w 0x4c42640838c1a 0x21442d18052821f 0x214a029c10f0882 0x2c08780530106)))) (q (q (q (w 0x214a041c10f0cd6 0x14c42a810f09a2 0x14e087866b0016 0x2c3422083d30039) (w 0x114425e86970016 0x4f40198ea90196 0x237c3fa831705a2 0x201c40684bd0eb2)) (q (w 0x140434b8ac11022 0x19ac30e857d1b5e 0x8bc17a8655021e 0x14c31c80830152) (w 0x219c2c6803e803b 0x2a400e82e3116e 0x43c04180530c72 0x2e087866b0016))) (q (q (w 0x764dc826b008d 0x2c08780170e21 0x4d407f80ac807f 0x4c48488530272) (w 0x2dc2914047807e 0xfc4294053802e 0x4c431c80a901ce 0x2c01f804700a6)) (q (w 0xfe09788988017 0x5c023c01110ad 0x20e005805390a6 0x215a023c04710a5) (w 0x2c43a7400b8016 0x2a611783170526 0x4c42684d70015 0x1d4005c8470106))))) (q (q (q (q (w 0x70406c83808027 0x1fd43148ea51156 0x2014406875911f2 0x8bc004851f1022) (w 0x16cc009800b0ae6 0x20e0948c9e80eb 0x3c05a8beb03ad 0x2142056c07d01ae)) (q (w 0x1642be862100ea 0x14c42980130016 0x1f3c5a5884c80a7 0x8bc2be85570132) (w 0x201c46f892905c2 0x20343fa880f1272 0x20443ac862905a2 0x2c00480c90c46))) (q (q (w 0x110405040998026 0x36bc40280c710a2 0x4c00580590afa 0x5c02380990c72) (w 0x2c041885300a6 0x3ec05d804a80a7 0x212a041c00b00fa 0x181c03a405380a6)) (q (w 0x15cc31380130ae6 0x5c44b8899007e 0x14c009800b00b2 0x153c23f840c802f) (w 0x5c2ae885280b3 0x2132009c0530026 0x4a4041860f1556 0x2402980c90026)))) (q (q (q (w 0x2cc04440178016 0x5c005801310ae 0x4e08380ac8017 0x5e07b843d05a9) (w 0x47c00b8d1716e9 0x14421e8d1500c2 0x21a417188bc802f 0xda028c07b002e)) (q (w 0x48a01bc063028a 0x2152029c2e105a2 0x266c17a8053002e 0x2124028800b108e) (w 0x2124015884d1096 0x2dbc0c740179096 0x84c37a85528057 0x35c060800b027e))) (q (q (w 0x2a02028ca07028e 0x3342a98e870412 0x214400580c10686 0x281c02880d30566) (w 0x23c06b814710aa 0x26ec4cd8077106e 0x19ac34d82f5167a 0x201c46f88110eb2)) (q (w 0x201447c880f1272 0x211c00580170c46 0x41a028c853109a 0x1f4079829f02a2) (w 0x2ca2029c1490c36 0xbb406f8d4902a6 0x18603e822d19de 0x4c014c029001d)))))) (q (q (q (q (q (w 0x18441b8147025a 0xf14427857b01ae 0x140c237847f01da 0x3cc1fd8bc309fe) (w 0x24e440288f90e1e 0x20443ac8629101e 0x2c08280090c46 0x33bc17880608027)) (q (w 0xa2030c0090c52 0x51c09681bf0676 0x35c5038061106e 0x11fc42a884f0af6) (w 0x2c08280f308de 0x1d6005884e8053 0x6fc11781d908a9 0xdcc1e08061106e))) (q (q (w 0x1d42bd8b6f1816 0x12f426380290a0a 0x201c07981050026 0x20443ac86290e1e) (w 0x188c40789391696 0x1e442040138012 0xa6311880f1272 0x120416f802b18b5)) (q (w 0x131c42788410af6 0x18a440380130052 0x24e45a588110eb2 0x2c0048623101e) (w 0x4e028801700a6 0x5e08180ab001d 0x212c42980131099 0x3a4095804a8027)))) (q (q (q (w 0x1f431c8a1505da 0x183422281568053 0x146009884b0057 0x183403e80310595) (w 0x2c040d54031887e 0x3cc090809f019e 0x213c075885080a7 0x1de01380618016)) (q (w 0x15a03cc01300a2 0x6d4751809b0d86 0x1c143e387ef181a 0x5f42cc81a11c62) (w 0x53c09082ed0736 0xbc20f803501d2 0xc442480ab002e 0x15bc2d9807d001a))) (q (q (w 0x2144423822f0a2e 0x9c03c80a5109e 0x5e00580510026 0x211c006803100a5) (w 0x29400b860d004e 0x36009805100ee 0x3ac444844502b5 0x229c4528051045e)) (q (w 0x2c0098027001a 0x2fc424400d9096 0x2401488408027 0x11fc26282e3108e) (w 0x4a404f40179092 0xbe05c88528053 0x11cc1c74031801a 0xb9c46f88f91272))))) (q (q (q (q (w 0x15dc4038805101e 0x165c31c84c51aa6 0xc4006807510a6 0x3ac04a813a8063) (w 0x19c5f340358af2 0x7a441b81711a6a 0x20bc3eb8b7b0666 0x16cc639890513d2)) (q (w 0x187400684c50ad6 0x2c17a807107f6 0x215403a802710a2 0xd403a40518062) (w 0x34262885500e2 0x2c0288031004e 0x38c40be8cac806b 0x18c08f814105da))) (q (q (w 0x214403e860f0052 0x29401384c5108e 0x15ac012402980ea 0xc401a8028804b) (w 0x24140884029801a 0xd609a83fb0c3a 0x1a64018802700c2 0x14633580290caa)) (q (w 0x2234278856918c1 0xd408d8635045e 0x9c26280a5120a 0x14400583fb0c3a) (w 0xa433586550d32 0x32014c00d0062 0x71a009c0290026 0x2fd40ca80358426)))) (q (q (q (w 0x13fc1b2846f19fa 0xccc41e87b300ce 0x944f48087078a 0x22140a880090216) (w 0x131409a81710026 0x15ac0138acb10aa 0x18740988523112a 0xa400684190062)) (q (w 0x36406f40258016 0x1fbc17b82f100b6 0x11404389510f66 0x8bc44281290012) (w 0x2b2c2b580250362 0x106409888950a46 0x1874013800d098a 0x9600580290062))) (q (q (w 0x340098135002d 0x5e01280290062 0x6bc02c80091115 0x2124428800b098a) (w 0x9400b8013004e 0x213400680310052 0x4e02f80a6801b 0x3ba00bc4411095)) (q (w 0xd0c39982b3090a 0x1884024885101c6 0x213c42984db0aee 0x2c00680171096) (w 0xd0c4d44025908e 0x3400b84310666 0x136c005884f1096 0x188440289b901e6))))))) (q (q (q (q (q (q (w 0x212c42788530aee 0x5e0058025001a 0x9c423806102ad 0x5c42584430c1a) (w 0x3d450e4025801a 0x1fe4571817d0542 0x215442788510b66 0x4a40938c630ad2)) (q (w 0x1834221802500fa 0x3400b80271096 0x1bbc03640178016 0x2e400b40258da2) (w 0x17b400081188053 0xe0c5df852b004a 0x386c39e88d511be 0xb8440888070b76))) (q (q (w 0x18842808ac105a2 0x5c2cb85770572 0xbd401480410c72 0xcc051403180ea) (w 0x237c3fa831705a2 0x16ec25e84c90eb2 0x2044403880d0aae 0x36bc11785011582)) (q (w 0x3417a80310afa 0xa432a8697002e 0x2c2a018c66b0c3a 0xc441083a70026) (w 0x195400b8419001a 0x2f82009c00b0052 0xc7c3d180010032 0x232c18785e307a2)))) (q (q (q (w 0x108c3b287830d96 0x58c5df83c10e32 0xb4400680c309e6 0x165c31c890f05c2) (w 0x62bb80170052 0x1fd4000814f0109 0xb9c36688d511f2 0x20444038805101a)) (q (w 0x165c2bb82b90c42 0xa431c814900ea 0x152000c0130012 0x53c424884100be) (w 0x181c38a86ff0326 0x1c3c17182d10c52 0x8bc40882e10eb2 0x24000857d1b5e))) (q (q (w 0x30c009827700fa 0x60148017001a 0x214a009c13510a5 0x3400080131326) (w 0x1e0400f86a28027 0xf444ed87490a5a 0x8cc5fc873d11aa 0x398c06d8835105a)) (q (w 0x3427982f519ee 0x16cc01085970c72 0x5c38583370a2e 0x215403a88470033) (w 0x442940138026 0x39c2b580128003 0x62009c0750002 0x18405240198ad6))))) (q (q (q (q (w 0x18e40464021804e 0x9c010899310aa 0x4c2bc800d0002 0x153c424401380ea) (w 0x644284017802e 0x211c013801700ea 0x2152009c0010026 0x183c094800d1b1a)) (q (w 0x22a006c0130002 0x398441688d51526 0x2b8c0be829d05da 0x1f42d9856b0ff2) (w 0x4c000860f0252 0x2144427800d0b2e 0x60058001004e 0x4425804f10ad))) (q (q (w 0xbc009c853001b 0x661be879c802f 0x76a010c98b01e1 0x7c3ce80250796) (w 0x32c43e5847305a2 0x145c2cb80931766 0x201c46f88d5000a 0x20343fa88051372)) (q (w 0x105a012c56d0c42 0x213422384a51cf6 0x17c00b8517004a 0x1d42b68005007e) (w 0x5c07280010026 0x3e2009c853108e 0x215400684190036 0x37453640178002)))) (q (q (q (w 0xa740cd811f001e 0xdc06388570c2a 0x96000807d0292 0xfc008824b0009) (w 0x147400b800d004a 0x400580130a82 0x442b400590a6 0xa6027884a8027)) (q (w 0x35403281c3001d 0x17c01d810113be 0xbe428884103be 0xcec040809d0219) (w 0x13441b403180ce 0x440f180311336 0xba018c00b10a2 0x2104018884d088e))) (q (q (w 0x21541718011000a 0x3442380110036 0x82017c8530026 0x9400840218a22) (w 0x2c000851d1176 0x6740638d688023 0x52403e80170022 0x22da008c02f000a)) (q (w 0x52400888bf0296 0x4002802f00fa 0x21243048354800b 0x4600281350026) (w 0x5e002802b0261 0x75c00781970069 0x1fc034814d028a 0x3e09a804b00ba)))))) (q (q (q (q (q (w 0x2bc3e583c101f9 0x26e4208863b0fea 0x28dc49f878b029e 0x3c05d834d0b7a) (w 0xf8c543883700ce 0x5c4426884b01da 0x145c4238d8f0056 0xfec01388510ad6)) (q (w 0x4400b85970caa 0x213c00281350026 0x40c0aa400f8016 0x3c00281350116) (w 0x1c34c80bc802f 0x3c002802b02e2 0x53c04540078002 0x15ac02580bb0b7a))) (q (q (w 0x3e2cb83e300fa 0x5c01580e50261 0xfec00284f3000e 0x363c42640078022) (w 0x1c0028013026a 0x1e03e80e0800b 0x17c0a381f10079 0xb8c4288841106e)) (q (w 0x6c42a80150086 0xa4002884d0afa 0x572008c013108e 0x3bfc13440158042) (w 0x237c0a183171bea 0x1fc41e087590e7a 0x61c11782310ff6 0xe42d74017800a)))) (q (q (q (w 0xb404b83410d3e 0xde4277814715f2 0x8602f810113be 0x15e441b8091002d) (w 0x165c174815902a6 0x14005884f045e 0x5c01080e4802f 0x1fcc2d885b50b6e)) (q (w 0x145c0c385790b2e 0x2c002822f109e 0x865148e36802f 0x215401085b11895) (w 0x21440c38517002e 0x213c4298579004e 0x14426884b045e 0x241400a88470016))) (q (q (w 0x22ba008c0130022 0x2d142bc8573004e 0x3200ac00b000a 0x7c00c40178036) (w 0x1d246588c2108e6 0x213c00680930b2e 0x235446f89b90fea 0x36bc4038805101a)) (q (w 0x8bc00a801710aa 0x2152006c0050016 0x8141b64017802e 0xb443fa85dd102e) (w 0xb844d7880d0b2e 0x3400b862300ea 0x241178015109a 0x2600280010022))))) (q (q (q (q (w 0x392006c11510a5 0x21544298129000e 0x440098009001a 0x1bc42a40079092) (w 0x1c0098001138e 0x261fd80079092 0x60048001008d 0x37d40dc8eb916d1)) (q (w 0x1c5439a87070faa 0xba40a9815908ee 0x61c3f985b70b6a 0x1400a85970a2e) (w 0x1411782d1000e 0x1f40948c16801b 0x30fc068848e8023 0x1a3c5a8811d13ea))) (q (q (w 0x5e004860d004e 0xbb434685ff00a9 0x6600280150152 0x1b740fb832706f1) (w 0x24434f806b0006 0x10dc0958019027a 0x53c2d880e50212 0x21542cb82e90fe6)) (q (w 0x145c0c38073002e 0x213c4288015045e 0x14222860d004e 0x4c00084ed0016) (w 0x4c0008011108e 0x2c17188648007 0x743f782148017 0x2c340528005030e)))) (q (q (q (w 0x49434485b10016 0x44c09b85fd018a 0x9c0118855022e 0x110c349860d0c3a) (w 0x83c2b489c509b2 0x2400080130006 0x4c4006884a8007 0x214403a80070006)) (q (w 0x211a002c001004e 0x4c423f80a5001e 0x212c00380010006 0x1403a884d0006) (w 0xe000802710a2 0x400980a51b1d 0x50006 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h44 h56 h58 h59 h64 h76 h79 h100 h120 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3837,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1142 21),(R (R Z2140 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1364 u28 28) u59 59),Z2342,Z3257⟩,⟨Z650,Z1592,(R Z2459 u64 64),Z3505⟩,⟨Z942,(R u37 Z1908 37),Z2675,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1188,(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1391,Z2366,Z3318⟩,⟨(R Z722 u94 94),(R (R Z1735 u33 33) u36 36),Z2547,Z3543⟩,⟨Z979,Z1958,Z2770,Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3918 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1239 57),(R u100 Z2254 100),(R u57 Z3118 57)⟩,⟨⟨Z477,Z4167,Z477,Z477⟩,(R u85 Z1484 85),Z2385,Z3352⟩,⟨(R u32 Z793 32),(R u100 Z1798 100),Z2594,Z3602⟩,⟨Z1037,(R u101 Z2000 101),(R Z2832 u53 53),Z3769⟩⟩,⟨⟨⟨Z179,Z3951,Z179,Z179⟩,(R u30 Z1294 30),(R u101 Z2310 101),(R Z3205 u122 122)⟩,⟨Z528,(R u32 (R u30 Z1515 30) 32),(R u79 Z2418 79),Z3427⟩,⟨(R Z906 u17 17),(R u100 Z1865 100),Z2643,Z3637⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2064,(R (R u56 Z2884 56) u64 64),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),Z2144,(R u121 Z3026 121)⟩,⟨⟨(R Z349 u69 69),Z4056,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1368,Z2346,Z3261⟩,⟨(R u30 Z683 30),(R u79 Z1598 79),Z2482,Z3510⟩,⟨Z946,(R u37 Z1913 37),Z2682,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 Z1195 56),Z2200,Z3095⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1424,Z2370,Z3322⟩,⟨(R u79 Z761 79),(R u100 Z1752 100),Z2560,Z3563⟩,⟨(R Z983 u81 81),(R u37 Z1969 37),Z2797,Z3753⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3929 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1251 57),Z2261,(R u121 Z3137 121)⟩,⟨(R Z481 u12 12),(R u85 Z1493 85),Z2394,Z3385⟩,⟨(R u79 Z807 79),Z1808,Z2610,Z3610⟩,⟨Z1041,Z2020,Z2852,Z3776⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3958,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1322,(R u101 Z2317 101),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u79 Z550 79),(R u30 Z1520 30),Z2425,Z3446⟩,⟨Z922,(R u100 Z1869 100),Z2647,Z3644⟩,⟨(R u85 Z1105 85),(R u57 Z2076 57),(R u57 Z2925 57),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3864,Z35,Z35⟩,(R u85 Z1166 85),(R Z2166 u122 122),(R u121 Z3036 121)⟩,⟨⟨Z385,Z4063,Z385,Z385⟩,Z1375,Z2353,Z3293⟩,⟨Z702,(R u32 (R u30 Z1609 30) 32),Z2486,Z3517⟩,⟨(R Z959 u17 17),(R u101 Z1934 101),(R u100 Z2689 100),Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 Z1201 56),Z2218,(R Z3101 u122 122)⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1443 u76 76) u96 96),Z2374,Z3327⟩,⟨(R u79 Z771 79),(R Z1763 u97 97),(R Z2567 u58 58),Z3570⟩,⟨(R Z1010 u28 28),(R u101 Z1985 101),Z2806,Z3757⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3933 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),Z2276,(R u121 Z3150 121)⟩,⟨Z502,(R u32 (R u30 Z1504 30) 32),Z2409,Z3408⟩,⟨Z894,(R u100 Z1845 100),(R Z2618 u59 59),Z3615⟩,⟨(R u85 Z1060 85),(R Z2033 u36 36),(R u56 Z2862 56),Z3783⟩⟩,⟨⟨⟨Z290,Z4025,Z290,Z290⟩,(R Z1338 u122 122),Z2330,Z3231⟩,⟨(R u79 Z556 79),(R u32 Z1557 32),Z2429,Z3489⟩,⟨Z926,(R u37 Z1879 37),(R u56 Z2652 56),Z3651⟩,⟨(R u85 Z1112 85),(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3871,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1171 85),Z2170,(R u121 Z3040 121)⟩,⟨⟨Z403,Z4121,Z403,Z403⟩,Z1385,Z2359,(R (R Z3314 u96 96) u120 120)⟩,⟨(R Z718 u94 94),Z1712,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3524⟩,⟨Z969,(R u101 Z1939 101),(R u56 Z2765 56),Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3896,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1230 u96 96) u120 120),Z2222,(R u57 Z3106 57)⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R u30 (R u21 Z1452 21) 30),Z2379,Z3337⟩,⟨(R u79 Z775 79),(R (R Z1787 u33 33) u36 36),(R Z2588 u122 122),Z3577⟩,⟨(R Z1014 u28 28),(R u101 Z1995 101),(R u56 Z2814 56),Z3762⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3943,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u121 Z1280 121),(R u37 Z2287 37),(R u30 Z3168 30)⟩,⟨(R Z506 u76 76),(R u32 (R u30 Z1511 30) 32),Z2414,Z3417⟩,⟨Z899,(R u100 Z1853 100),Z2636,Z3619⟩,⟨Z1076,(R u100 Z2048 100),(R u56 Z2878 56),Z3789⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4033,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1352,Z2336,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z642 u5 5) u15 15),Z1566,Z2444,Z3496⟩,⟨(R Z932 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2660 56),Z3666⟩,⟨(R u21 Z1131 21),(R Z2112 u97 97),(R u121 Z2938 121),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1143 21),(R (R Z2141 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z335 79),Z4049,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1365 u28 28) u59 59),Z2343,Z3258⟩,⟨Z651,(R u79 Z1595 79),(R (R Z2460 u44 44) u64 64),Z3506⟩,⟨Z943,(R u37 Z1910 37),(R u100 Z2676 100),Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2193 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4132,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1392,Z2367,Z3319⟩,⟨(R Z723 u94 94),(R u100 Z1749 100),Z2548,Z3557⟩,⟨Z980,(R u37 Z1959 37),Z2771,Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3922 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1242 57),Z2255,(R u57 Z3124 57)⟩,⟨Z478,(R u85 Z1487 85),Z2387,Z3353⟩,⟨(R u32 Z797 32),(R u100 Z1799 100),Z2604,Z3603⟩,⟨Z1038,Z2009,Z2849,Z3773⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3952,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u30 Z1305 30),(R u101 Z2311 101),(R (R Z3206 u94 94) u122 122)⟩,⟨Z532,(R u32 (R u30 Z1516 30) 32),Z2420,Z3428⟩,⟨(R Z908 u17 17),(R u100 Z1866 100),Z2644,Z3639⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),(R (R u56 Z2885 56) u64 64),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),Z2154,(R u121 Z3027 121)⟩,⟨⟨Z370,Z4057,Z370,Z370⟩,Z1369,Z2347,Z3262⟩,⟨(R u30 Z687 30),(R u79 Z1599 79),Z2483,Z3512⟩,⟨Z954,(R u37 Z1914 37),(R u100 Z2683 100),Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u56 (R u32 Z1197 32) 56),Z2201,Z3097⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1429,Z2371,Z3323⟩,⟨(R u79 Z762 79),(R u100 Z1753 100),(R Z2562 u58 58),Z3564⟩,⟨(R Z985 u81 81),(R u37 Z1970 37),Z2799,Z3754⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3930 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1254 57),(R u100 Z2263 100),(R u121 Z3138 121)⟩,⟨Z491,(R Z1496 u94 94),Z2399,Z3388⟩,⟨(R u79 Z812 79),Z1809,Z2613,Z3612⟩,⟨(R u21 Z1044 21),(R u56 Z2025 56),(R (R Z2853 u117 117) u120 120),Z3778⟩⟩,⟨⟨⟨Z284,Z3959,Z284,Z284⟩,Z1328,(R u101 Z2320 101),Z3211⟩,⟨(R u79 Z551 79),(R u30 Z1525 30),(R u79 Z2426 79),Z3449⟩,⟨Z923,(R u100 Z1870 100),(R u56 Z2648 56),Z3645⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R u57 Z2926 57),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1167 85),(R Z2167 u122 122),(R u121 Z3037 121)⟩,⟨⟨Z400,Z4064,Z400,Z400⟩,Z1378,Z2354,Z3296⟩,⟨Z704,(R u32 Z1614 32),Z2487,Z3519⟩,⟨(R Z962 u17 17),(R u101 Z1936 101),(R u100 Z2693 100),Z3718⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,(R u56 (R u32 Z1202 32) 56),Z2219,(R Z3102 u122 122)⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1445 u76 76) u96 96),Z2375,Z3328⟩,⟨(R u79 Z772 79),Z1765,Z2579,Z3572⟩,⟨(R Z1011 u28 28),(R u101 Z1986 101),(R u56 Z2811 56),Z3758⟩⟩,⟨⟨⟨Z139,(R (R Z3937 u12 12) u76 76),Z139,Z139⟩,(R u121 Z1271 121),(R u37 Z2278 37),(R Z3155 u117 117)⟩,⟨Z503,(R u30 Z1506 30),Z2411,Z3410⟩,⟨Z896,(R u100 Z1846 100),(R Z2619 u59 59),Z3616⟩,⟨(R u85 Z1062 85),(R u100 Z2042 100),(R u56 Z2863 56),Z3784⟩⟩,⟨⟨⟨Z291,Z4026,Z291,Z291⟩,(R (R Z1339 u94 94) u122 122),Z2332,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u79 Z557 79),(R u32 Z1558 32),Z2435,Z3491⟩,⟨Z927,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2654 56),Z3661⟩,⟨(R Z1128 u94 94),(R u121 Z2102 121),(R u121 Z2935 121),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3872,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,Z2181,(R u121 Z3041 121)⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,Z1388,Z2361,(R (R Z3315 u96 96) u120 120)⟩,⟨Z719,Z1729,(R u121 Z2516 121),Z3525⟩,⟨Z970,(R u101 Z1940 101),(R u56 Z2766 56),Z3724⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3902,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1233 u96 96) u120 120),Z2250,(R u57 Z3111 57)⟩,⟨⟨Z459,Z4153,Z459,Z459⟩,(R u30 (R u21 Z1456 21) 30),Z2380,Z3339⟩,⟨(R u79 Z776 79),(R (R Z1788 u33 33) u36 36),(R Z2589 u122 122),Z3578⟩,⟨(R Z1015 u28 28),(R u101 Z1996 101),(R u56 Z2815 56),Z3763⟩⟩,⟨⟨⟨Z173,Z3944,Z173,Z173⟩,(R Z1282 u81 81),(R u37 Z2290 37),(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z507 u76 76),(R u32 (R u30 Z1512 30) 32),(R u79 Z2415 79),Z3418⟩,⟨Z901,(R u100 Z1855 100),Z2639,Z3620⟩,⟨(R u21 Z1077 21),(R u100 Z2050 100),(R (R u56 Z2880 56) u64 64),Z3791⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4034,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1355,Z2339,(R Z3237 u59 59)⟩,⟨(R u79 Z645 79),Z1571,Z2450,Z3498⟩,⟨(R Z934 u81 81),Z1905,Z2662,Z3668⟩,⟨(R u21 Z1133 21),Z2117,(R u121 Z2939 121),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1144 21),(R Z2142 u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z343 79),Z4054,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1366 u28 28) u59 59),Z2344,Z3259⟩,⟨Z671,(R u79 Z1596 79),(R (R Z2461 u44 44) u64 64),Z3508⟩,⟨Z944,(R u37 Z1911 37),Z2677,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1193 32),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u1 Z420 1),Z4133,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1393,Z2368,Z3320⟩,⟨(R u79 Z756 79),(R u100 Z1750 100),Z2551,Z3559⟩,⟨Z981,(R u37 Z1960 37),(R Z2778 u53 53),Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3923 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),(R u100 Z2257 100),(R Z3129 u53 53)⟩,⟨Z479,(R u85 Z1488 85),Z2388,Z3357⟩,⟨(R (R Z799 u12 12) u15 15),(R u100 Z1800 100),Z2606,Z3604⟩,⟨Z1039,Z2011,Z2850,Z3774⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3953,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2313 101),(R (R Z3207 u94 94) u122 122)⟩,⟨(R (R Z533 u12 12) u15 15),(R u30 Z1517 30),(R u79 Z2421 79),Z3430⟩,⟨Z920,(R u100 Z1867 100),Z2645,Z3641⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u57 Z2070 57),(R u57 Z2923 57),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1158 85),Z2161,(R u121 Z3028 121)⟩,⟨⟨Z374,Z4058,Z374,Z374⟩,Z1372,Z2348,Z3263⟩,⟨(R u30 Z688 30),(R Z1601 u96 96),Z2484,Z3514⟩,⟨Z956,(R u101 Z1932 101),(R u100 Z2687 100),Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1199 32),Z2205,(R Z3099 u122 122)⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1435,Z2372,Z3325⟩,⟨(R u79 Z763 79),(R u100 Z1754 100),(R Z2563 u58 58),Z3568⟩,⟨Z989,(R u37 Z1972 37),(R (R Z2802 u117 117) u120 120),Z3755⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3931 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1256 u17 17),(R u100 Z2266 100),(R u121 Z3143 121)⟩,⟨Z492,(R u32 (R u30 Z1501 30) 32),(R Z2406 u15 15),Z3399⟩,⟨Z818,Z1811,(R Z2615 u59 59),Z3613⟩,⟨(R u21 Z1050 21),Z2026,(R (R Z2855 u117 117) u120 120),Z3780⟩⟩,⟨⟨⟨Z287,Z3960,Z287,Z287⟩,(R (R Z1336 u94 94) u122 122),Z2325,Z3225⟩,⟨Z554,Z1553,(R u79 Z2427 79),Z3471⟩,⟨Z924,(R u37 Z1873 37),Z2649,Z3647⟩,⟨(R u85 Z1108 85),(R u121 Z2093 121),(R u57 Z2927 57),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1168 85),(R Z2168 u122 122),(R u121 Z3038 121)⟩,⟨⟨Z401,Z4116,Z401,Z401⟩,Z1381,Z2356,Z3302⟩,⟨Z706,(R u32 (R u30 Z1620 30) 32),Z2488,Z3521⟩,⟨Z967,(R u101 Z1937 101),Z2753,Z3719⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z1214,Z2220,(R Z3104 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4147,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1446 u76 76) u96 96),Z2376,Z3331⟩,⟨(R u79 Z773 79),Z1782,Z2580,Z3574⟩,⟨Z1012,(R u101 Z1987 101),(R u56 Z2812 56),Z3759⟩⟩,⟨⟨⟨Z141,(R (R Z3938 u12 12) u76 76),Z141,Z141⟩,(R u121 Z1274 121),(R u37 Z2281 37),Z3158⟩,⟨Z504,(R u30 Z1507 30),(R u79 Z2412 79),Z3412⟩,⟨Z897,(R u100 Z1848 100),(R Z2620 u59 59),Z3617⟩,⟨(R u85 Z1066 85),(R u100 Z2044 100),(R u56 Z2869 56),Z3786⟩⟩,⟨⟨⟨Z293,Z4027,Z293,Z293⟩,(R (R Z1340 u94 94) u122 122),Z2333,(R (R Z3233 u59 59) u64 64)⟩,⟨Z558,(R u32 Z1560 32),Z2437,Z3493⟩,⟨Z929,(R u101 Z1889 101),Z2656,Z3663⟩,⟨Z1129,(R u121 Z2106 121),(R u121 Z2936 121),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2185,Z3052⟩,⟨⟨Z405,Z4123,Z405,Z405⟩,Z1389,Z2362,(R (R Z3316 u96 96) u120 120)⟩,⟨(R Z720 u94 94),Z1732,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3538⟩,⟨Z971,(R u101 Z1941 101),(R u56 Z2767 56),Z3742⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3907,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1234 u96 96) u120 120),(R u100 Z2251 100),(R u57 Z3112 57)⟩,⟨⟨Z466,Z4165,Z466,Z466⟩,(R u21 Z1461 21),Z2382,Z3341⟩,⟨Z777,(R u100 Z1796 100),(R Z2591 u122 122),Z3579⟩,⟨Z1017,(R u101 Z1997 101),Z2823,Z3764⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3945,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1288,(R u101 Z2304 101),Z3186⟩,⟨(R Z509 u76 76),(R u32 (R u30 Z1513 30) 32),Z2416,Z3420⟩,⟨Z903,(R u100 Z1859 100),Z2641,Z3632⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2052,(R (R u56 Z2881 56) u64 64),Z3792⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4041,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1358,Z2340,Z3246⟩,⟨(R u79 Z647 79),(R Z1579 u15 15),(R (R Z2456 u44 44) u64 64),Z3500⟩,⟨Z936,(R u37 Z1906 37),(R u56 Z2665 56),Z3670⟩,⟨(R u21 Z1140 21),Z2135,(R u121 Z2940 121),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3859,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1154,(R (R Z2143 u44 44) u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u79 Z344 79),Z4055,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1367 u59 59),Z2345,Z3260⟩,⟨(R u30 Z681 30),Z1597,Z2469,Z3509⟩,⟨Z945,(R u37 Z1912 37),(R u100 Z2681 100),Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1194,(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z429,Z4134,Z429,Z429⟩,Z1422,Z2369,Z3321⟩,⟨(R u79 Z757 79),(R u100 Z1751 100),Z2557,Z3560⟩,⟨Z982,(R u37 Z1961 37),Z2796,Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3924 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1248 57),(R u100 Z2260 100),(R u121 Z3132 121)⟩,⟨(R Z480 u12 12),(R u85 Z1490 85),Z2390,Z3359⟩,⟨(R u79 Z805 79),(R u100 Z1801 100),Z2607,Z3608⟩,⟨Z1040,(R u56 Z2019 56),Z2851,Z3775⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3954,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1316,(R u101 Z2316 101),(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R Z534 u12 12) u15 15),(R u30 Z1518 30),(R u79 Z2424 79),Z3441⟩,⟨Z921,(R u100 Z1868 100),Z2646,Z3642⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),(R u57 Z2924 57),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3863,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1159 85),(R Z2164 u122 122),(R u121 Z3029 121)⟩,⟨⟨Z376,Z4062,Z376,Z376⟩,Z1373,Z2349,Z3291⟩,⟨(R u30 Z690 30),(R u32 (R u30 Z1608 30) 32),Z2485,Z3515⟩,⟨(R Z957 u17 17),(R u101 Z1933 101),Z2688,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2217,(R Z3100 u122 122)⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1441 u76 76) u96 96),Z2373,Z3326⟩,⟨(R u79 Z764 79),Z1758,(R Z2565 u58 58),Z3569⟩,⟨Z990,(R u37 Z1973 37),(R (R Z2803 u117 117) u120 120),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3932 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1265 121),(R Z2272 u76 76),(R u121 Z3144 121)⟩,⟨Z495,(R u32 (R u30 Z1503 30) 32),(R Z2408 u15 15),Z3403⟩,⟨Z883,(R Z1817 u97 97),(R Z2616 u59 59),Z3614⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u56 Z2031 56),(R (R Z2856 u117 117) u120 120),Z3782⟩⟩,⟨⟨⟨Z288,Z4018,Z288,Z288⟩,(R (R Z1337 u94 94) u122 122),Z2329,Z3227⟩,⟨(R u79 Z555 79),(R u32 Z1554 32),(R u79 Z2428 79),Z3488⟩,⟨Z925,(R u37 Z1875 37),Z2651,Z3649⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R u57 Z2928 57),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3870,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),(R Z2169 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z402,Z4117,Z402,Z402⟩,Z1384,Z2358,(R (R Z3312 u96 96) u120 120)⟩,⟨Z710,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z2490 57),Z3522⟩,⟨Z968,(R u101 Z1938 101),(R u56 Z2764 56),Z3721⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3895 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1220,Z2221,Z3105⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u30 (R u21 Z1449 21) 30),Z2377,Z3333⟩,⟨(R u79 Z774 79),Z1785,Z2586,Z3575⟩,⟨(R Z1013 u28 28),(R u101 Z1988 101),(R u56 Z2813 56),Z3761⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z3939 u12 12) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u121 Z1277 121),(R u37 Z2284 37),Z3166⟩,⟨Z505,(R u30 Z1510 30),Z2413,Z3415⟩,⟨Z898,(R u100 Z1852 100),Z2630,Z3618⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2046,(R u56 Z2875 56),Z3787⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4032,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1341,Z2335,(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z562 u76 76),(R u32 Z1562 32),Z2439,Z3495⟩,⟨(R Z930 u81 81),(R u101 Z1895 101),(R u56 Z2658 56),Z3665⟩,⟨(R u21 Z1130 21),(R u121 Z2109 121),(R u121 Z2937 121),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1187 32),Z2188,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,Z1390,Z2365,Z3317⟩,⟨(R Z721 u94 94),(R (R Z1734 u33 33) u36 36),Z2541,Z3540⟩,⟨Z972,Z1957,(R u56 Z2768 56),Z3745⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2252,(R u57 Z3117 57)⟩,⟨⟨Z469,Z4166,Z469,Z469⟩,(R u21 Z1462 21),Z2383,Z3351⟩,⟨(R u32 Z791 32),(R u100 Z1797 100),(R Z2593 u122 122),Z3599⟩,⟨Z1024,(R u101 Z1998 101),Z2824,Z3765⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3950,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u30 Z1293 30),(R u101 Z2307 101),Z3198⟩,⟨Z512,(R u32 (R u30 Z1514 30) 32),(R u79 Z2417 79),Z3424⟩,⟨(R Z904 u17 17),(R u100 Z1862 100),Z2642,Z3635⟩,⟨(R u21 Z1080 21),(R u100 Z2055 100),(R (R u56 Z2883 56) u64 64),Z3800⟩⟩,⟨⟨⟨Z333,Z4047,Z333,Z333⟩,(R (R Z1363 u28 28) u59 59),Z2341,Z3252⟩,⟨(R u79 Z648 79),(R u79 Z1591 79),(R (R Z2458 u44 44) u64 64),Z3501⟩,⟨Z941,(R u37 Z1907 37),(R Z2671 u36 36),Z3689⟩,⟨(R u21 Z1141 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2941 121),Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
