import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2751906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (lf 1333088032240467976) (lf 101553310987325458780586000) (lf 140754200363192)) (node (node (lf 110512261111943) (lf 126458870415456) (lf 110512261111943) (lf 110512261111943)) (lf 1482805) (lf 16846135515) (lf 3457287)) (node (lf 46732801122309) (lf 1613893) (lf 193520556818512) (lf 3473729)) (node (lf 10478164998020038557708) (lf 128106595131529) (lf 8389501029) (lf 3457381))) (node (node (node (lf 10000343173) (lf 136349911810076) (lf 10000343173) (lf 10000343173)) (lf 2441260) (lf 5839151123) (lf 1711436586065690684)) (node (lf 112710479126669) (lf 103915996881045) (lf 68725987057741) (lf 3424537)) (node (lf 99516339626117) (lf 117111478853765) (lf 59930162520101) (lf 3408201)) (node (lf 88521223381137) (lf 5436448837) (lf 16040911055) (lf 3342703))) (node (node (node (lf 79187223900077411688054791) (lf 123156577386536) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11611185293) (lf 121510330785941) (lf 17249001711)) (node (lf 7674638256168252833928) (lf 136351858458792) (lf 123709890928845) (lf 3227943)) (node (lf 117657945956498) (lf 56630687948871) (lf 1892455) (lf 3490133)) (node (lf 10773132750418941878276) (lf 15906480269) (lf 811059) (lf 3473785))) (node (node (node (lf 22541666164741) (lf 125357748158536) (lf 22541666164741) (lf 22541666164741)) (lf 3288670225) (lf 122609976533143) (lf 3195139)) (node (lf 1220629) (lf 68723570745373) (lf 1576312652513886286) (lf 3391797)) (node (lf 828750302635278484) (lf 1035945575865442438) (lf 9076870068535266164902) (lf 3318163)) (node (lf 6912548903) (lf 16040845519) (lf 16712130775) (lf 85771570872336)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 123709085556937) (lf 2072827)) (node (node (lf 92919001325701) (lf 136354743648356) (lf 92919001325701) (lf 92919001325701)) (lf 1387141674136125476) (lf 14698569883) (lf 3293449)) (node (lf 86321931657363) (lf 55531042054213) (lf 1153045214564942032) (lf 3178821)) (node (lf 121508719730843) (lf 1044945627757707400) (lf 8389500973) (lf 3408231))) (node (node (node (lf 13221601413) (lf 1638472) (lf 13221601413) (lf 13221601413)) (lf 12483674284) (lf 14698602707) (lf 141304224768221)) (node (lf 148439304372239) (lf 846776247694688404) (lf 51132995575837) (lf 3244315)) (node (lf 6641530511650192507012) (lf 125907840311429) (lf 1603340847750594596) (lf 3539273)) (node (lf 88521156264080) (lf 7315497029) (lf 7449976913) (lf 3457393))) (node (node (node (lf 13355786375) (lf 138549740404776) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 120960574963860) (lf 140754267586798)) (node (lf 3422740499) (lf 12550824091) (lf 123709890863261) (lf 3408169)) (node (lf 13745439023113) (lf 12027736550504854511622) (lf 1612349146651181094) (lf 3424599)) (node (lf 125905692598437) (lf 6376005711) (lf 2023651) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 117661971955796) (lf 40133852274697) (lf 40133852274697)) (lf 97318524493969) (lf 1108003719927611542) (lf 3260675)) (node (lf 29139004465171) (lf 139100906021021) (lf 123710025162959) (lf 3522869)) (node (lf 155037179543579) (lf 44535120453641) (lf 128108608659625) (lf 3440993)) (node (lf 96218610196615) (lf 53331750412361) (lf 2039929) (lf 109960827043856)))) (node (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (lf 128104447385737) (lf 1008921229322191048) (lf 2056379)) (node (node (lf 110511187435657) (lf 138555109113976) (lf 110511187435657) (lf 110511187435657)) (lf 1387141674136010772) (lf 68725987057755) (lf 3490067)) (node (lf 117108525670547) (lf 55531042021381) (lf 1153045214430625952) (lf 3342661)) (node (lf 103914654638221) (lf 745549) (lf 139104127590605) (lf 3539303))) (node (node (node (lf 7231862348606289805445) (lf 1867876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 1744981) (lf 139104127525053)) (node (lf 1187857) (lf 3422871575) (lf 105181121531399715726917660) (lf 3522845)) (node (lf 1677910023) (lf 1026937276964839556) (lf 130307766132933) (lf 3260747)) (node (lf 29140078370853) (lf 14832771277) (lf 202317522370608) (lf 3359091))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 1761367) (lf 137455464202462)) (node (lf 12013707411) (lf 4094074909) (lf 139103053717661) (lf 3522857)) (node (lf 153933305774088) (lf 127008023060679) (lf 131407277777095) (lf 3178845)) (node (lf 125906229502117) (lf 7449862223) (lf 2056403) (lf 3391869))) (node (node (node (lf 79791760533807327459983364) (lf 136353669906516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1466419) (lf 6376104027) (lf 3350935)) (node (lf 29139004497941) (lf 139100905906333) (lf 14967038159) (lf 3506487)) (node (lf 102265051635858) (lf 1477220814650114056) (lf 136904835899593) (lf 3539297)) (node (lf 95668787273862) (lf 53331750395977) (lf 3080313) (lf 126453501706256)))) (node (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (lf 8560081976655523119240) (lf 5839167571) (lf 68727732019261)) (node (lf 7379454313395251101828) (lf 99517816152213) (lf 68725718605853) (lf 3277077)) (node (lf 117108525703317) (lf 117111747322053) (lf 15504023779) (lf 3260743)) (node (lf 8117288054694580748428) (lf 1794253) (lf 138554371571884) (lf 3244399))) (node (node (node (lf 4764803079) (lf 98967321215016) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 1531270608053633044) (lf 1139548160517701820)) (node (lf 7674566190327676371080) (lf 136901614280873) (lf 123709890977949) (lf 3260709)) (node (lf 5838659591) (lf 43435608825863) (lf 1062977070778040484) (lf 3375445)) (node (lf 55528088969221) (lf 15906480325) (lf 1007715) (lf 3375481))) (node (node (node (lf 22541666164743) (lf 138550545711156) (lf 22541666164743) (lf 22541666164743)) (lf 3288703017) (lf 1540278906820018198) (lf 141304224751841)) (node (lf 14161207443) (lf 8389107741) (lf 9298167940976811278492) (lf 3260715)) (node (lf 88520954912905) (lf 127007486173319) (lf 9076870068535266394310) (lf 3211615)) (node (lf 1026915284316102788) (lf 16040730831) (lf 1728691) (lf 3506557))) (node (node (node (lf 92918464454791) (lf 126458199326806) (lf 92918464454791) (lf 92918464454791)) (lf 12550840499) (lf 8255168603) (lf 3514795)) (node (lf 46732801155093) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3350935)) (node (lf 51131384569883) (lf 128106595147973) (lf 1117020816129425576) (lf 3342691)) (node (lf 22542605918217) (lf 6510223433) (lf 140754200477928) (lf 1245208))))) (node (node (node (node (node (lf 155655) (lf 117657945423896) (lf 155655) (lf 155655)) (lf 1333091880732508168) (lf 123709085573321) (lf 2056315)) (node (node (lf 84122371432581) (lf 136354475212896) (lf 84122371432581) (lf 84122371432581)) (lf 33538661834789) (lf 14832853147) (lf 3178761)) (node (lf 83417800140907063963435012) (lf 46734412161093) (lf 193520556802128) (lf 3506497)) (node (lf 88521223397525) (lf 1044949476249747652) (lf 7315693645) (lf 3506533))) (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 14430150867) (lf 1711436586065559612)) (node (lf 112710479093893) (lf 846777897163571364) (lf 53332555702301) (lf 3473689)) (node (lf 117108525670533) (lf 125907571875973) (lf 55531981545509) (lf 3424585)) (node (lf 123705863938201) (lf 6241787981) (lf 16040911023) (lf 3375473))) (node (node (node (lf 9597689991) (lf 125355600674856) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 117112149942421) (lf 17248936159)) (node (lf 1204243) (lf 136351858458776) (lf 139103322218709) (lf 3260711)) (node (lf 117657945956486) (lf 56630687883271) (lf 56631493189671) (lf 3539285)) (node (lf 10773348923201055662084) (lf 8707854109071898083468) (lf 679987) (lf 3506553))) (node (node (node (lf 40133852209157) (lf 126457259802696) (lf 40133852209157) (lf 40133852209157)) (lf 401449) (lf 1108007568553951430) (lf 3219847)) (node (lf 15944596496403) (lf 11658900734476825231388) (lf 1576312102422495310) (lf 3424565)) (node (lf 828746454143238280) (lf 1646665) (lf 9076870067985174806694) (lf 3342687)) (node (lf 56627600613383) (lf 16040714383) (lf 2023655) (lf 1179664)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 114912724066449) (lf 16980599003)) (node (node (lf 110511187370117) (lf 138553766936676) (lf 110511187370117) (lf 110511187370117)) (lf 1387141674136125460) (lf 9224371956933029675162) (lf 3326217)) (node (lf 99516071190675) (lf 46734143692805) (lf 1013431976714698912) (lf 3227973)) (node (lf 88521223348365) (lf 1044949476249747592) (lf 68726792429645) (lf 3424615))) (node (node (node (lf 11074183301) (lf 1736788) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 14430134419) (lf 141304224653533)) (node (lf 96216999387271) (lf 846777897163456660) (lf 68725718556701) (lf 3293467)) (node (lf 1237015) (lf 125908377182341) (lf 1603336999258325028) (lf 3162443)) (node (lf 123156108116120) (lf 5167947789) (lf 7449976881) (lf 3482023))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (lf 11879702695) (lf 117112082825364) (lf 140754267586782)) (node (lf 82814444134824463330082835) (lf 1126003273486450842) (lf 139103322218653) (lf 3424553)) (node (lf 153933305790484) (lf 118211393167559) (lf 1612345298024710182) (lf 3473751)) (node (lf 99517145063557) (lf 7449747535) (lf 2023635) (lf 3309947))) (node (node (node (lf 40134926016521) (lf 123159530176596) (lf 40134926016521) (lf 40134926016521)) (lf 97318390276241) (lf 1108007568553853078) (lf 3293443)) (node (lf 46731190509587) (lf 103915996946589) (lf 15101321431) (lf 3359031)) (node (lf 155037179535378) (lf 44535120437257) (lf 136904835915977) (lf 3473761)) (node (lf 127005338443943) (lf 5436465225) (lf 3080313) (lf 117657408552976)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 128105521225897) (lf 941365585509941392) (lf 16846119099)) (node (lf 110512261177481) (lf 103916265447603) (lf 53332555816989) (lf 3178773)) (node (lf 117110136283283) (lf 11953868503918762827780) (lf 1859683) (lf 3162439)) (node (lf 121506840682637) (lf 745551) (lf 139104127590573) (lf 3309933))) (node (node (node (lf 1105927) (lf 1884262) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 51132995510293) (lf 1153060609606910172)) (node (lf 114910844559503) (lf 319511) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 47830433718279) (lf 1630279) (lf 128108474179749) (lf 3293515)) (node (lf 55528357437477) (lf 15906513101) (lf 1657385143260282928) (lf 3391859))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 52232641372183) (lf 17249050873)) (node (lf 14161191059) (lf 8389107765) (lf 139103053652125) (lf 3162411)) (node (lf 101715094462613) (lf 118210990497927) (lf 128108608413863) (lf 3244381)) (node (lf 125905692565637) (lf 6375989263) (lf 2056371) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 138552693194836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 434227) (lf 6241869907) (lf 3416479)) (node (lf 46731190542357) (lf 851282596235411612) (lf 1008928926708973774) (lf 3522871)) (node (lf 119859250954395) (lf 1477224663142154248) (lf 136904835899561) (lf 3162467)) (node (lf 126455515512999) (lf 5436448841) (lf 3080313) (lf 136349106503696)))) (node (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 6107603027) (lf 68727731888189)) (node (lf 7379454317793297612932) (lf 103916265447589) (lf 53332555767885) (lf 3326229)) (node (lf 99516071190661) (lf 125907840344261) (lf 15436906723) (lf 3293511)) (node (lf 8117414157133615939732) (lf 1794255) (lf 1957999) (lf 3260783))) (node (node (node (lf 2617434119) (lf 109962437656616) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 12544200348022960848916) (lf 1153060608667254972)) (node (lf 7674638247921714299016) (lf 136901614280857) (lf 139103053766869) (lf 3309861)) (node (lf 118207768879251) (lf 56630687899719) (lf 1044961022799544484) (lf 3391829)) (node (lf 29140078338053) (lf 13758931085) (lf 1007699) (lf 3408249))) (node (node (node (lf 40133852209159) (lf 116561655005256) (lf 40133852209159) (lf 40133852209159)) (lf 3288703017) (lf 1540282755446259734) (lf 141304157634784)) (node (lf 12013756563) (lf 33538661785629) (lf 1826911) (lf 3309867)) (node (lf 101715631349909) (lf 127008023044231) (lf 9076870068535266394278) (lf 3244383)) (node (lf 1026919682631049348) (lf 14966972615) (lf 1126035161941164210) (lf 3539325))) (node (node (node (lf 110510650499207) (lf 136353804124246) (lf 110510650499207) (lf 110510650499207)) (lf 12148170899) (lf 6376087579) (lf 3547567)) (node (lf 29139004465157) (lf 1135011022027194524) (lf 1585320401457348688) (lf 3375425)) (node (lf 51131384569877) (lf 110514274869385) (lf 1049465172316979368) (lf 3375461)) (node (lf 26940786663433) (lf 53331750363153) (lf 1153058410315186360) (lf 92369177608216))))) (node (node (node (node (node (lf 141838207991812) (lf 123155503644696) (lf 141838207991812) (lf 141838207991812)) (lf 1333091880732491784) (lf 114912858284177) (lf 8389615707)) (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (lf 29140480991253) (lf 16846151899) (lf 3211529)) (node (lf 83418980732527781374738436) (lf 55530505183301) (lf 123709890896033) (lf 3522881)) (node (lf 103914654638235) (lf 936859236700815496) (lf 7315693613) (lf 3539301))) (node (node (node (lf 13221568645) (lf 1376296) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 14698586323) (lf 14020088513050138345532)) (node (lf 918828891648401540) (lf 846777897163571348) (lf 68725987057693) (lf 3490073)) (node (lf 117110136348821) (lf 125908377247941) (lf 59930162274341) (lf 3457353)) (node (lf 123705863938193) (lf 7315529805) (lf 16040714415) (lf 3408241))) (node (node (node (lf 10134560903) (lf 126455112319016) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 121510330671253) (lf 16846282975)) (node (lf 1543675923) (lf 136351858360472) (lf 123709890928797) (lf 3309863)) (node (lf 117657878806662) (lf 12027664488512367419398) (lf 61029808136231) (lf 3359063)) (node (lf 10773348927599370608644) (lf 1695823) (lf 1666398938913718322) (lf 3539321))) (node (node (node (lf 40134925950981) (lf 136352864600136) (lf 40134925950981) (lf 40134925950981)) (lf 3288670225) (lf 999917328870719638) (lf 3227907)) (node (lf 29138736029715) (lf 103916399665309) (lf 123710025195735) (lf 3473717)) (node (lf 828750302635278472) (lf 44535120453701) (lf 136904835916005) (lf 3375457)) (node (lf 6912532487) (lf 8781650092566125265038) (lf 2023639) (lf 92368640737296)))) (node (node (node (node (lf 9798992004) (lf 138548666662936) (lf 9798992004) (lf 9798992004)) (lf 101716168319113) (lf 123709085556881) (lf 16980598971)) (node (node (lf 110512261111941) (lf 136354877866086) (lf 110512261111941) (lf 110512261111941)) (lf 1387137825643986964) (lf 1810525) (lf 3293455)) (node (lf 117108257235091) (lf 55530236715013) (lf 1153045214564941984) (lf 3260741)) (node (lf 103914654638229) (lf 1044949476249731208) (lf 68726792429613) (lf 3457383))) (node (node (node (lf 13221666949) (lf 1753174) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 14698569875) (lf 141304224653501)) (node (lf 113809185431687) (lf 417831) (lf 68725718491165) (lf 3326235)) (node (lf 1677910035) (lf 954875284611965060) (lf 13134568224772871192612) (lf 3195211)) (node (lf 123156108116112) (lf 7315628109) (lf 7315529777) (lf 3506545))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 990909030104334484) (lf 140754267521246)) (node (lf 10134659219) (lf 1548349) (lf 139103053717709) (lf 3457321)) (node (lf 1261021641035644936) (lf 127007486189767) (lf 1612349146650951718) (lf 3490135)) (node (lf 125906229469349) (lf 6375989319) (lf 2023603) (lf 3342715))) (node (node (node (lf 40134926082057) (lf 125358553464916) (lf 40134926082057) (lf 40134926082057)) (lf 97318457409704) (lf 9076798001593970114710) (lf 3318163)) (node (lf 46732801122323) (lf 139100905971885) (lf 15101321423) (lf 3408183)) (node (lf 102814874558611) (lf 1477224663142154308) (lf 136904835915945) (lf 3490145)) (node (lf 127004935774343) (lf 6510223439) (lf 3080313) (lf 123154966773776)))) (node (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 1008921229322190992) (lf 2072701)) (node (lf 110512261243017) (lf 101716973740197) (lf 68725718605909) (lf 3195157)) (node (lf 86321931657349) (lf 11953940561512800755716) (lf 6913040483) (lf 3211591)) (node (lf 121508719763613) (lf 181425459019852) (lf 130307497500845) (lf 3342701))) (node (node (node (lf 1543577607) (lf 2031736) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 1531274456545771588) (lf 1153060609606910140)) (node (lf 97316510998665) (lf 170427658059798) (lf 123709890978005) (lf 3195173)) (node (lf 5838675991) (lf 47834058006599) (lf 130307497435301) (lf 3342667)) (node (lf 29139809902597) (lf 14027432077) (lf 202317522141232) (lf 3424627))) (node (node (node (lf 7305658333200028598407) (lf 126455917625396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 1540282755446358086) (lf 17249050849)) (node (lf 10403111059) (lf 4094009373) (lf 9298167940976811344076) (lf 3195179)) (node (lf 101715631349911) (lf 127007083520135) (lf 127008828350631) (lf 3277149)) (node (lf 125906229436549) (lf 14027448519) (lf 1859795) (lf 3441021))) (node (node (node (lf 79791760605869320014209028) (lf 123159664394326) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 3557187603) (lf 8255152219) (lf 3449251)) (node (lf 29138736029701) (lf 1135011022429913260) (lf 1843297) (lf 3178813)) (node (lf 119859250946194) (lf 1477224663142137864) (lf 128108474212521) (lf 3228003)) (node (lf 126455515504774) (lf 6510223437) (lf 141303956299961) (lf 138548129792016)))) (node (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 5704933395) (lf 68726792364093)) (node (lf 86321394720901) (lf 103916265447573) (lf 68725987057749) (lf 3375385)) (node (lf 117108257235077) (lf 112713432342661) (lf 1876069) (lf 3342663)) (node (lf 8117414155484147122316) (lf 14631420108) (lf 7449927759) (lf 3285391))) (node (node (node (lf 4764917767) (lf 116559507521576) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 1531274456545656852) (lf 17249034479)) (node (lf 7674638256168252850316) (lf 136901614182553) (lf 121510733455517) (lf 3326245)) (node (lf 118207768879239) (lf 47833655336967) (lf 1062975421309026468) (lf 3424597)) (node (lf 55528894341157) (lf 15906611405) (lf 1007667) (lf 3424633))) (node (node (node (lf 40134925950983) (lf 117661166649416) (lf 40134925950983) (lf 40134925950983)) (lf 3288702993) (lf 12617996332616565440534) (lf 3162371)) (node (lf 14161240211) (lf 68723570810925) (lf 53332690034775) (lf 3326251)) (node (lf 6789122479188201341064) (lf 963883583378350214) (lf 8781695141208057757862) (lf 3277151)) (node (lf 1368103) (lf 16040714439) (lf 2040055) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 138552827412566) (lf 92919001325703) (lf 92919001325703)) (lf 12550824083) (lf 14967087323) (lf 3358983)) (node (lf 46731190509573) (lf 499761) (lf 193520556818524) (lf 3408193)) (node (lf 10478020865789331144716) (lf 128107132035271) (lf 1117020816129196200) (lf 3391845)) (node (lf 10920688686960707141640) (lf 5436416017) (lf 140754200477880) (lf 98966247473176))))) (node (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 128104447402149) (lf 123709085573265) (lf 207816020156506)) (node (node (lf 110510650499205) (lf 126459138850916) (lf 110510650499205) (lf 110510650499205)) (lf 33538661720085) (lf 14967070875) (lf 3227913)) (node (lf 83418980840616371454885892) (lf 42336097181701) (lf 141302345474209) (lf 3547567)) (node (lf 86322065875085) (lf 8560226109437932765320) (lf 8389501005) (lf 3359079))) (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 14295916691) (lf 1711436585126035516)) (node (lf 918828892453707908) (lf 828761849185206420) (lf 68725718556749) (lf 3522841)) (node (lf 117110136283269) (lf 117111747289221) (lf 1603340847750594628) (lf 3490121)) (node (lf 123705863905425) (lf 6241755205) (lf 131407076245678) (lf 3441009))) (node (node (node (lf 11208302727) (lf 136350717116456) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 120960574963908) (lf 1153058960071049438)) (node (lf 3422724115) (lf 12685107355) (lf 139103322218701) (lf 3375401)) (node (lf 1253401) (lf 12027736546106405347334) (lf 1612349146651181126) (lf 3408215)) (node (lf 99517413531813) (lf 5436465223) (lf 2056439) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 138551887888456) (lf 22541666230281) (lf 22541666230281)) (lf 401425) (lf 1108007568553951382) (lf 3252619)) (node (lf 46730922074131) (lf 139100906021045) (lf 15101321435) (lf 3506485)) (node (lf 828750302635262088) (lf 40136939708425) (lf 128108608659657) (lf 3408225)) (node (lf 1324114368224616454) (lf 1712209) (lf 16577781975) (lf 98965710602256)))) (node (node (node (node (lf 1089541) (lf 1277980) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 123709085524113) (lf 2056411)) (node (node (lf 92919001391241) (lf 138553901154406) (lf 92919001391241) (lf 92919001391241)) (lf 11363464594523139899412) (lf 53332555817045) (lf 3358995)) (node (lf 99516339626131) (lf 55531042086981) (lf 1153045214564843680) (lf 3293509)) (node (lf 121506840682645) (lf 647245) (lf 13429788191944442740780) (lf 3506535))) (node (node (node (lf 13221798021) (lf 1835104) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 981902380739747986) (lf 141304224522429)) (node (lf 113261375774854) (lf 417815) (lf 105180088500219139439820828) (lf 3391773)) (node (lf 47830433718291) (lf 1026932878649892996) (lf 1603340847750348836) (lf 3244363)) (node (lf 1351717) (lf 14027432133) (lf 202317522370640) (lf 3539313))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 120960574849172) (lf 140753999085790)) (node (lf 10403094675) (lf 4094074925) (lf 121510330736797) (lf 3506473)) (node (lf 153933305790472) (lf 113812943986823) (lf 131407277777123) (lf 3539287)) (node (lf 125905424130181) (lf 7449731143) (lf 2056419) (lf 3375485))) (node (node (node (lf 79790579942186610048679940) (lf 126458065109076) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318457409680) (lf 1794139) (lf 3326211)) (node (lf 15944596496389) (lf 139100905971869) (lf 14967070935) (lf 3473719)) (node (lf 120407060603027) (lf 12101424440460528091144) (lf 128108608430249) (lf 3514795)) (node (lf 127005338427527) (lf 5436465169) (lf 3080313) (lf 125353990062096)))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 1728595) (lf 68727732019293)) (node (lf 6198790635083801870468) (lf 101716973740181) (lf 51133398294557) (lf 3227925)) (node (lf 99516339658901) (lf 11953940565911115702276) (lf 194620404039779) (lf 3227975)) (node (lf 6936696433977169445004) (lf 1695949) (lf 130307430383788) (lf 3211631))) (node (node (node (lf 2617319431) (lf 2064508) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 1531274456545771540) (lf 1153060609606779068)) (node (lf 6493974569610265067656) (lf 101716973658265) (lf 139103322218715) (lf 3227941)) (node (lf 5838659603) (lf 56630151028807) (lf 1062977070778040516) (lf 3244369)) (node (lf 55528894308389) (lf 14832738501) (lf 202317387923504) (lf 3252619))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 1540282755446358038) (lf 17249018081)) (node (lf 12013723795) (lf 8389107757) (lf 8265136760400524181660) (lf 3244331)) (node (lf 101715094462601) (lf 127008023109831) (lf 131407143297191) (lf 3342685)) (node (lf 810742502202318980) (lf 14966989007) (lf 1859763) (lf 3473789))) (node (node (node (lf 84122371432583) (lf 125358687682646) (lf 84122371432583) (lf 84122371432583)) (lf 417811) (lf 6376087635) (lf 3482023)) (node (lf 46730922074117) (lf 1135011022429913244) (lf 53332690051153) (lf 3277117)) (node (lf 1286173) (lf 114912455614661) (lf 136904835670185) (lf 3309923)) (node (lf 1384489) (lf 53331750395921) (lf 141303956185273) (lf 85772107743256)))) (node (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 6107619411) (lf 1711436586065690716)) (node (lf 95118293082253) (lf 101716973625493) (lf 53332555767837) (lf 3408153)) (node (lf 117110136316053) (lf 125908377215173) (lf 59930162520133) (lf 3375433)) (node (lf 8117414157133615890572) (lf 1679437) (lf 201218077802574) (lf 3309935))) (node (node (node (lf 4765048839) (lf 117659019165736) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 121510330785989) (lf 17249034463)) (node (lf 7674638256168252850312) (lf 101716906541208) (lf 139103053766813) (lf 3211559)) (node (lf 83573018345606) (lf 56629748359175) (lf 1062977070777794724) (lf 3473749)) (node (lf 55528894275589) (lf 14832738445) (lf 811091) (lf 3449251))) (node (node (node (lf 40133315338245) (lf 123158724870216) (lf 40133315338245) (lf 40133315338245)) (lf 401453) (lf 118211661586583) (lf 3187075)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 53332690001999) (lf 3375413)) (node (lf 720660063086346376) (lf 1035941177416278150) (lf 9076843046387410583718) (lf 3293535)) (node (lf 2751782919) (lf 13893165199) (lf 16712130791) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 125359358771296) (lf 110511187370119) (lf 110511187370119)) (lf 102266662445202) (lf 14832853203) (lf 3383707)) (node (lf 46732801187861) (lf 21475328048) (lf 1585320401457348688) (lf 3440961)) (node (lf 10478164998020038606860) (lf 114912455614601) (lf 1941613) (lf 3424613)) (node (lf 1333091880732508196) (lf 6510223377) (lf 136905708339384) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1152449c33b08a9 0x1da244ac34109be 0x226635088978f7e 0x226e09081cb0555) (w 0x10d244ec41908ad 0x1cfc44fc61f0b76 0x1e0433a86770faa 0x1604184852f0efe)) (q (w 0x22862b783868cef 0x228e03f808b0019 0x1e94452c7d30ef9 0x19fc3a2845a914f) (w 0x22ae0a788a98d3a 0xa2a052c3bb0149 0x118a456c27301f2 0x1d12457c5e509e2))) (q (q (w 0x22ce38f88b18fba 0x22d62a585c10569 0x1f4245bc7dd0dd5 0x22ee3b388b98fa6) (w 0x22fe27e88bd8c3e 0x230602c80610009 0x165a461c1350295 0xee415481cd038e)) (q (w 0x191a462c5d90886 0x5c2463c5cb0ba2 0x5d20c1c183019e 0x23260cc819f058e) (w 0x115a465c8b10d39 0x44400648cd8b86 0x111c224802d119f 0x18cc2e8844891a3)))) (q (q (q (w 0x2356304863291a7 0x119a46bc419086d 0x83415248d98bca 0x172c23548db8552) (w 0x13a41a5846588ca 0x2376190844a88d7 0x22e43d248df824e 0x238e2d7861f11c3)) (q (w 0xb44472c0f10515 0x1b0a474c5c311cf 0x194c46a46c38f3a 0x23b615c85fe91d7) (w 0x151a477c5c70c65 0x1f4c35748f18a2a 0x23ce08f84488d5f 0xaf447ac5770c01))) (q (q (w 0x1d143ee873891ef 0x23ee3e986fc91f3 0x18da47ec7c90e59 0x1f743b248ff8c12) (w 0x19fc3d885c49203 0xadc15d88468f63 0x182417686369207 0x194c2fc49058caa)) (q (w 0x24262ef856b120f 0x220442f88851106 0x24363df86e29217 0x243e3c687ab0e95) (w 0x1cea488c5bf0a55 0x24563b389138fa6 0x1ffc40385711015 0x24662ba8536922f))))) (q (q (q (q (w 0x246e33a87bd0bdd 0x13ec480c9010e89 0x247e1a8855e923b 0x1c0c490c76f0ed9) (w 0x1b82492c5011247 0x248427f492791f6 0x24ae3b384fe9253 0x1cf2496c35108d1)) (q (w 0x1f4c3b3492f8f7e 0x24ce18c84469263 0x240c41c82bd10ad 0x24d630486349207) (w 0x23fa49bc35308c9 0x47c40b49398caa 0x1734152493b9026 0x24fe18c844e927b))) (q (q (w 0x18e24a0c2730519 0x1e8a4a1c48d0afe 0x16da4a2c7870fba 0x19e43e14947914e) (w 0x1cca4a4c76d0bde 0x8841ca86db0ec2 0x25362f085fc9297 0x324a7c27b0549)) (q (w 0x15dc2ff49518226 0x25561a9800c92a7 0x1b7611086710db9 0x255e37087d30f75) (w 0x256e4a089598bde 0x14aa4aec4230891 0xbbc31b495f8b82 0x45c08c884c92c3)))) (q (q (q (w 0x1344224484d9276 0x12f4267839c9277 0xe241d7838a92c7 0x259e3e986e092cb) (w 0x1d044b4c76f0dcd 0x10e44b6c28d12d7 0x1cfa4b8c27312df 0x10e44b9c7810f56)) (q (w 0x245428149758a56 0x25de1a98468922b 0xc642678111089d 0x25ee49382fe92f3) (w 0x11324bec9150879 0x1d024bfc2a90bb2 0x194c2fd49818ede 0x20ba4c2c5dd1307))) (q (q (w 0x15fc31d49878346 0x262e3df87bc9313 0x1eea4c6c5ed0dfe 0x139449b498f9226) (w 0x26463ee8786926f 0x182c24549938ef6 0x265e2468636932b 0x8824ccc5c30871)) (q (w 0x17742fe499b8db6 0x267e2618938933b 0xe724d0c4cb12c1 0x269623e89a3876e) (w 0x5be216816f0915 0x324d3c98f0bd5 0x20b44d4c13d0276 0xd5c1a6885c9357)))))) (q (q (q (q (q (w 0x26be2408650935b 0x26c633f86eb0569 0xa2c486c90d0fa9 0x129416f86231367) (w 0x258c46849b581e2 0x26e63df87d4936f 0x25424ddc90d0c45 0x25ec1484951824e)) (q (w 0x189a4dec1b704c6 0x8c15449bf8b02 0x13341d882f9071a 0xe740068319089e) (w 0x27062ec8425084e 0x9ec4e1c4810bb5 0xc8418c800d073a 0x25444e0844b0892))) (q (q (w 0xc64091844e9383 0x109c1ce800d099e 0x24fa4e2c9b7084a 0x10941ce89c7899e) (w 0xe341d8844e9393 0x109c1ce88a30632 0x11f44d749cb884a 0x112c2248319073a)) (q (w 0x43400649af9396 0x26be4d789cb823a 0xbfa4e6c09102bd 0x15c1c649cf84c6) (w 0x16043d285b693a3 0xc9c24084d893a7 0x27562258449136e 0x269622589a50891)))) (q (q (q (w 0x108c23389d79396 0x54c4ea89a893b3 0x42400649d58846 0x23ec3e849db822a) (w 0x1b843e986c891f7 0x6dc131828903fe 0x277e13382fe93bb 0x16624f0c11502cd)) (q (w 0xd344d749e38772 0x26be2ab855300a6 0x176a4f2c31f0a75 0x4944e449e78c26) (w 0x88c11389c1136e 0x27062ff82b903e2 0x272633f86fb139d 0x14c1ae8423136d))) (q (q (w 0x27ae15f85fe93d3 0x1d224f6c2d905fd 0xb4417f47498f7e 0x27c63df872293df) (w 0x14041b989f38ed2 0x27de304864693eb 0x19924fcc06b0fbd 0x1436b89fb8f6e)) (q (w 0x14ec121859893fb 0x5b40ce49ff8a6e 0xbb6176822882db 0xbb2500c7bf0d95) (w 0x1da428042ed85ce 0x280e1b687230cea 0xe5400289fb0e5d 0x281600f820093f7))))) (q (q (q (q (w 0x188a45ec8bd09f1 0x188a503c6730fa2 0x282e2818a099176 0xa22506c32b13fd) (w 0x1edc3974a0f84e6 0x284e2dc85289423 0x285639d87d30e41 0x14e250bc5910a6d)) (q (w 0x18342ed4a198b22 0xbc41144a1b84fa 0x9440574a1d85d2 0x28860db852a943f) (w 0x37a337c6710cdd 0x8f44f1467184f6 0x73429c821f0a76 0x3844be4a238572))) (q (q (w 0x289e2df8526944b 0x19cc39d877d086a 0x10d418085369453 0x28b63b384fc9457) (w 0x1d32517c8b10f9d 0x28ce3788a318ede 0x115251ac76509f9 0x253a51bc67f0e8a)) (q (w 0x6dc0ff494f821e 0x1d1433f8a349473 0x6dc33b4a3588aa 0x28f626d8a349477) (w 0x28fe24f80ff086d 0x154c520c5df0bf1 0x24c649886e09487 0x22b2522c8bb0a05)))) (q (q (q (w 0xb4c1454a4785a6 0x24c6498828a9493 0x21da525c41908a9 0xfe42814a4d8b02) (w 0x14dc1698852949f 0x187c311857f0b02 0x294e50484fc94a3 0x2956125820903e1)) (q (w 0x188252bc6110451 0x296616982ff11f6 0x80a104c20904d9 0x19e43678a5b84c6) (w 0x29761fc83730e4e 0x28cc15a4a5f80da 0x29862c486209467 0x1dbc3934a6385a6))) (q (q (w 0xdcc367c6cf14cb 0x19ec3534a678406 0x2962534c1510d4f 0xdca535c2630b02) (w 0x4ac0a74a6d80da 0x29c6184843494df 0x140a539c0f31025 0x24bc3ea4a7587ce)) (q (w 0x188c2dd843694ef 0x19e43ea874114f3 0x29ee37186e70cea 0x3e424e82d3115a) (w 0x199c332800494fb 0x19d439e843694ff 0x188c14587d50b86 0x14dc43b4a8194f6))))))) (q (q (q (q (q (q (w 0x2a02541c57f0b02 0x160430f4a8585a6 0x1cf433a87d5150f 0x2a2e2c085269513) (w 0x1cec3be84350b7e 0xb34311477d8ce6 0x2a3e2c08860951b 0x2a4630f85bd0569)) (q (w 0x214a549c06d06e1 0x2a1254ac84b0612 0x4ac0a54a8581f2 0x2a66070843c952f) (w 0x1b2a54dc3fb0fcd 0x2a762818897912e 0x1bca368c67b0da1 0x27cc1b746f38cf6))) (q (q (w 0x9ec0064a9f8a06 0x8a244dc2a51136 0xfe41b94aa183d6 0xad2552c06d1547) (w 0x19ec3744aa78292 0x2aa63ea861e8dd3 0x2aae188830b10c1 0xdb24fec9fd0441)) (q (w 0xee41964aad8e42 0x14e429d8025155f 0x140a558c1cd1446 0x2a740fe4ab393e6) (w 0x1fa4131806707fe 0x1a454f41fd94be 0x7f441d87e507f2 0x8a4128824b0176)))) (q (q (q (w 0xebc1dd85db0c22 0xcb404d842b04f6 0x6bc0e681d1001a 0x14dc29c8301005e) (w 0x2a7602981dd0666 0x7f428183f91075 0xecc128824b0176 0x18442cc82290782)) (q (w 0x1f44339876703ba 0x9ec2ed86030c3e 0x754006809b0856 0x14c19981af03a2) (w 0x166254fc57f0c2a 0x14ec1dc81f10446 0x14c54e8ab1153e 0x29ec1454a9d8c2a))) (q (q (w 0x3e454fc5bd14f7 0x20e4542ca8505a6 0x297c542884a9563 0x2942558c49d1562) (w 0x25f421b83010b76 0x1d9c33987d10e76 0x5b2528c49d0a06 0x189c114800d059a)) (q (w 0x90c0e783bd0782 0x14dc29d89ff0afe 0x170c553416d8c2a 0x5b4180843506de) (w 0x294407080f31026 0x1bac39d87d10e46 0x1da433f86730cea 0xfe428187650ece))))) (q (q (q (q (w 0x12740298a7d1096 0x7ac19981dd1562 0x177c1998a9d1562 0x1fe42aa855303ba) (w 0x5b624e83510862 0x1fe2528c3f906d9 0x88254ec49d150a 0x16c4fe4aa78dae)) (q (w 0x8dc0a88aab1563 0x16ec20e861f0c46 0x1cec3e886a1086e 0x1d9c3b486730cea) (w 0x12741fc897d0a06 0x2ade3018650956b 0x19d43ea8ab98c3e 0x29dc21b4abb8e7a))) (q (q (w 0x16ec30f4abd8c3e 0x1ce43e78abf886e 0x16f42e18abc9583 0x13f426d8aba957b) (w 0x177c39d86730ece 0xd41f689fa9577 0x1d9c0a8814b0a06 0x187c3e886730d3e)) (q (w 0xc3c2dd841b083a 0x2aec21e84371556 0x2ad44308581093a 0x149a555c3510aae) (w 0x1cbc1ca4ab58b72 0x5b455587f89577 0xbac17282289557 0x226e15c889b1587)))) (q (q (q (w 0x23b2562c8fb0c4d 0x188a476c5530bbe 0x1cec3e884350b76 0x167c2d84ac78ce6) (w 0x187c3e886730f4a 0xfb41fa83950c0a 0x1cbc33086630f2e 0x1ea2331c6650cce)) (q (w 0x1ea63b5872f8f56 0x1942564c5030b6e 0x2b2e27e860309b6 0x19d43e887690c3e) (w 0x80c36486cb0ce6 0x98c56486631182 0x2a8a331c83b151e 0x1b41fc86cb9566))) (q (q (w 0x140c4f9836c959b 0x2b3e1fc830913e7 0x15043318acd1086 0x23b424e81dd0bbe) (w 0x39c1a885570666 0x2a541fc89f28cc7 0x2a7455586631096 0x1fe4199849d02da)) (q (w 0xc241b6416d86a2 0x2aae329888a8cc7 0x290c566c653106d 0x2b4e2ca853895a3) (w 0x2b5637087d30d3d 0x28e256bc8a50e41 0x29941b64ad984c6 0x3cc40a4adb8612)))))) (q (q (q (q (q (w 0x16dc33d87ae95bb 0x5b4568467b8e0a 0x26e011809a82db 0x1c9256fc23f0549) (w 0x2b8635187258f56 0x9fa539c0f914e5 0x2b840a840db81b6 0xfe41ff87e895c7)) (q (w 0x2b9e04e819e95cb 0x2b8e0368ae31545 0x2ba633386651181 0x1a7a575c5930a71) (w 0x126c21a4aed9226 0x197c32e800495df 0x197e37e82fe8cbb 0x176a578c49f086d))) (q (q (w 0x22c436f40d981b2 0x2bd63d586cc95e7 0x127c27e4af78d46 0x28ce519845895f3) (w 0x187c31182371295 0x137c26e83a10b7a 0x10d427e8503056a 0x1ce43b287cf0de2)) (q (w 0x1d143a6867f0cf2 0x106424e813508b2 0x28f651e86508e9b 0x1f443b68acb0c45) (w 0x1bf438186730cf2 0xccc3a6467985fe 0x2bb40a5474d83ba 0x23b44274acb886e)))) (q (q (q (w 0x5b441b874d153a 0x4b44604afb8ff2 0x2a0a57ec14b02a2 0x1f4421e861f0602) (w 0x2bf434f86730e76 0x88436b86670cca 0x1274131867905ae 0x19cc26d8a2c95fb)) (q (w 0x10dc39d8651145b 0x127457e85bb0c06 0x154c2ef8afb107e 0x20dc3a685550aae) (w 0x7c257dc7f902da 0xc0421a489b9136 0x15fc2dd8a2a95fb 0x26fc313862310ee))) (q (q (w 0x2bf2515c7d10e76 0xe941ca8a830836 0x13f428183d31522 0x19f437587690082) (w 0x1a74350867f0cea 0x23040028131029e 0x199c33686650e66 0xb5c11086d70db6)) (q (w 0x127439d87d11456 0x19b6098814e87a7 0x199c33288c1000a 0x273c16b82210dae) (w 0xf4c339869f0dfa 0x206444d81eb107e 0x38407380f701e6 0x1d3454e884f15f6))))) (q (q (q (q (w 0x154c02981dd0666 0x20dc0b687f90aaa 0xf4e3df86a082db 0x199e0a586658dfe) (w 0x19d609580e10295 0x5b233ec5c30569 0x1824324416d8ca6 0x1b5e09a882c8d43)) (q (w 0x154c2ef816d0bf1 0x1b6e56a828c82db 0xad239dc06302a1 0x194c521474d84e6) (w 0x3842468448909f 0x20fc52f885c9137 0x280e1fc8a029183 0x217252fc3e70719))) (q (q (w 0x1b841454a8387f2 0xd344e04a918ce6 0x15542a980530bbe 0x2a7602981f09383) (w 0x209233ec67d08b1 0xcac29d4afb91da 0x2bfe2e9865095fb 0x1bae37587450cf9)) (q (w 0xccc46081351392 0x2bec47687f903ba 0xbe2460c9c1059a 0x23041ab8423136e) (w 0x89c111884f00a6 0x26de13d813e9183 0xedc1ce84810bb6 0x2694224844b08ce)))) (q (q (q (w 0x15542ef83570846 0x324d2c05312a2 0x109c15489c9805e 0x2544224844f0bb2) (w 0x2ea580c8c100a6 0x26c0fe80bf0326 0x136457f82a9035e 0x177c1998b01091a)) (q (w 0x25443fc855703ba 0x2bec27a884f11da 0xe5c460824b04a2 0xd741ed83d50736) (w 0x26e02989c1134a 0xbfc0c9c665029d 0x23b404d81f083fb 0x4d4375409b80a6))) (q (q (w 0x5b404d882a8dd7 0x19cc3e8861e8137 0x23b616986209183 0x8024d2c0f502a1) (w 0x5b441549c1836e 0x14c4e2835c82db 0x2bee2de8622938b 0x1b843e88aff8516)) (q (w 0x2adc4da4b018ce6 0x26d451686e0936b 0x129407882d30516 0x27141a889e88dc3) (w 0x1bac1fc89ac936b 0x19fc33987670a06 0xccc31187cf0fa2 0x19cc24688d08ce7)))))))) (q (q (q (q (q (q (q (w 0x177c32885d10c06 0x5b42ab805303ba 0x26d41ed82d30ff2 0x177c370880f02da) (w 0x5b63fc82730aae 0x52c35289690515 0x213c0b688368ce7 0x116c480850082db)) (q (w 0x1b86570814e8cff 0x2092375c32b089d 0x209a3e8c82900da 0x1dc204dc09b02da) (w 0x1c0c4e7416d94d2 0xa2a427c76d0ede 0x1b9c57f49698b7a 0x248c28149ad8fb2))) (q (q (w 0x26d61fc867e9247 0x27163b787830a5d 0x29724f4c0830171 0x1f743634a2d80d6) (w 0x127c48a8a3e94d3 0xaf430049158832 0xb7c07f8a7a956f 0x2b86211846694f7)) (q (w 0x26b24ecc35713b1 0x3fc57fc7410ede 0x16b417f4b03947e 0x23f43ac4b058c4e) (w 0x106c47ec4e3072a 0x1efc180873d086a 0x2c1404887d5071a 0xfe41ff885d0fd6)))) (q (q (q (w 0x140c1f383c907ea 0x27a239ec49d09fa 0x1d9c39e49e9813a 0xb4c51587d30dfa) (w 0xb1c17a473d893a 0x67c0cc823b1457 0x9f406c4b05817a 0x8241148a5702ba)) (q (w 0x209205ac24b016a 0x2fc04788311476 0x27c2cc8537016a 0x27a4006832d160a) (w 0x10c4140861513b6 0x2540b340b586c6 0x66a104c2bd01b3 0x11f4243880f13b6))) (q (q (w 0x102c1ce860f0ca2 0x92c12882f5017e 0x66e0488223044e 0x10da104c20903e1) (w 0x66c10480e115fe 0x155c02985df069a 0x127414086150136 0x2b4424e8b0315a2)) (q (w 0x2c0c407419b8832 0x127404d819b0342 0x24520cdc41915a2 0x684414880f07f2) (w 0x106424e8b028413 0x2d441442f585a6 0xf7c1ea839700a6 0x135410482f5101e))))) (q (q (q (q (w 0x66c1ae83970736 0x10c430a84f500a6 0x155404d873d093a 0x2b4416985df0aa6) (w 0x1dbc38182fe816b 0xbfa0cdc5030eda 0xffc3f1420984c2 0x12743b6850305eb)) (q (w 0x188c3018a3c87bf 0x2d41ef876f0fb2 0x12742ab833305a6 0x26c568873d0832) (w 0x2d62ef85530aaa 0x2ec0d08a0d014d 0x29743f18057017e 0xd741cb83d5145a))) (q (q (w 0x20a21efc33306c6 0x277441883df135e 0x29540f88223104a 0x14c2ef81dd057a) (w 0x185404d85550aa6 0x20ac1398ad105a6 0x9440f840b5816a 0x177c2ff82bd016a)) (q (w 0x2d604d855300a6 0x2092128c5bb08a9 0xb4c33c83df84c6 0x121e24e85ff057a) (w 0x27644eb89d50ca1 0x14c2ef85ff0846 0x185427a85570aa6 0x15561ab809b15a2)))) (q (q (q (w 0x2d42aa84871055 0x26c2ab85530bbe 0xaec2ff40b595a2 0x155615d8826890f) (w 0x2a1a04dc0b50136 0x26c2ff40b58fb2 0xbea04dc5df0aa6 0x188217bc2f7044a)) (q (w 0x1a8c0a842fb9366 0x154e10186cd0f56 0x113a33cc3b90a71 0x29dc21a473d8602) (w 0x7fa3b6c3090c4e 0x26c41749158da2 0x53a4d7ca430cae 0x1b3636687ab0d46))) (q (q (w 0x199c17f49b38406 0x275632b882e8ccf 0x29ea4ebc4230895 0x1f743bd49d98956) (w 0x1b8c4dc862693b7 0x27a62e085288dc7 0x29dc3114a2d851a 0xb7c07f84ab11ae)) (q (w 0x154e03685529477 0x151a521c06d0405 0x29ee22c8a558b7e 0x157a568c4ab086d) (w 0x2c0e2ef85650a32 0xdd2582c5a30451 0x26e43bf4b07942a 0x2c2e29786211613)))))) (q (q (q (q (q (w 0x118a586c4e908c5 0x10e2587c42909ca 0x1fa2588c3091222 0x1e3a589c06d00ce) (w 0xc0429e4b158ede 0x2c662b885fe962f 0x2c6e2a6890f08b1 0xaaa393cb150e4d)) (q (w 0x2b5c1b84b15835e 0x2c7e120819e963b 0x17fa590c5bf0a95 0x1efc3d34b238ad6) (w 0x15243c585b1164b 0x235c47c84588f17 0x151a593c4190676 0x10242884b298b72))) (q (q (w 0x1dfa263c4c71657 0x25cc293477f8f7e 0x2cbe2bf8634965b 0x1e1a3c6c7ab0f19) (w 0x22c4f0478794d2 0x29a62c0862093c3 0x2cc62cd83330ac5 0x16045854b3383ba)) (q (w 0x27143a04b0b8612 0x1e063d587808e83 0x17fa4e2c48d089d 0xaaa59ac5df0aca) (w 0x2c943914b37822e 0x2c961ba85b70e47 0x38431b85d30549 0x2ce621a8439091a)))) (q (q (q (w 0x6bc2e98b2f0a5d 0x1ef259dc2ab054a 0x1ef62f586231372 0x1ee24dccb2108b1) (w 0x17ac22d8b3d9162 0x2cf422b4b3f8676 0x2d0e20c8b418bd6 0x10da5a2c0e11629)) (q (w 0x21e24c7c5eb131e 0x1d125a3c86f0832 0xc2422c852b13b6 0x157a3a2c5150676) (w 0x47c22549db8092 0x2d2e2eb82a29693 0xdd25a6c5e30abd 0xff41ba4b4f8602))) (q (q (w 0x2d4e2eb82a696a3 0x14425aac4231691 0x19bc0024b578766 0x2d6627584648cdf) (w 0xdd25adc23d0a79 0xcec2a64b5d80d6 0x2d86255862296bf 0x15225b1c22705f1)) (q (w 0x269c5684b658a2a 0x2d9e1aa838a934f 0x236256fcadf054d 0x1c0a24b6989d6) (w 0xb3458a41458012 0x2dae2cd8650962b 0x16da382c7070e09 0x14542a54b6d87fa))))) (q (q (q (q (w 0x2da5b8c33b16df 0x5025b9c0470096 0x11220a0c1430016 0x3fc56841438986) (w 0x2dde012844a96eb 0x8223a0c7410869 0x20dc40787e305b2 0x223c16c881e96f3)) (q (w 0x219c16c881496f7 0xe54508870a96fb 0x161c5bfc3151423 0x171c3274b818b02) (w 0xc24445464d8c9a 0x9040ec464f90ce 0xa40524b83804e 0x287e0258a1e814b))) (q (q (w 0x2c8a06dc2c901b5 0x19ac00242c98bbe 0x198633080048cd7 0x102002c6690009) (w 0x1a3c06540418d02 0x32e34880ca8cd3 0x882340c6d30441 0x1b64110468f8daa)) (q (w 0x1a4639583948443 0xe52369c72d0729 0x1ccc1ca46d58e62 0xe5639a83948db3) (w 0x145a395c7750a2d 0x1ddc28b472d8ef2 0x145e3b985168e63 0x1712399c7b30b89)))) (q (q (q (w 0x1f3430345c58f6a 0x181e3e586068e6b 0x1cca334c7dd0cd1 0x1eac02047338fa6) (w 0x17163df85c48083 0x32a352c76f0d49 0x1c1c35840cb8ede 0x1c1e3e387128d63)) (q (w 0x1a42340c7c70d01 0x1f1c28b46918f8e 0x1a563e486948a2f 0x198235ac7c90d69) (w 0x1f2434746618f92 0x1b4e3e486d28d1f 0x1a5a343c7b70d0d 0x1edc35b46978f6e))) (q (q (w 0x1b063db86c08d6f 0x1c5a385c7b70e15 0x1edc39547138f6e 0x1ae63ce86b88e2f) (w 0x1c32395c79d0f35 0x1e7438c470d8f3a 0x163ce80048e33 0x1b52110c79d0441)) (q (w 0x1d8434446d58f3a 0x1a363b0868c8d13 0x1c3a355c7610d55 0x1d8438d470f8ec2) (w 0x1d7e3b0875e8e37 0x1b62335c7610cd5 0x1be435e46d98ec2 0x1ab637c86ac8d7b))))))) (q (q (q (q (q (q (w 0x1a6a345c6f90d15 0x15cc511469b8df2 0x1d860db8a2c8df3 0xa223b7c98d05fd) (w 0x323b9c1b712be 0x1dde21387758642 0x1de62618449089e 0x3fc2558aff16e9)) (q (w 0xb4416988228f37 0x1eae13a89fc8f3b 0xa443d9c28b036a 0x2b7c01181d88f6b) (w 0x22943b947b7854e 0x2294294477392ce 0xbfc2dc86fd0f7f 0x1f1e0db858114d6))) (q (q (w 0xbfc3e4cb010df9 0x1f2e07f82d10956 0x1ba43bf89e90511 0x160431087db0faa) (w 0x13b41ce47cd836e 0x18da3eec4e70fa7 0x26362cb895f848a 0x113c4f4c3b90ba2)) (q (w 0x130c511c8d30892 0x2b7c17c82a4945b 0xa2a535c5d30c22 0x9cc57fc5ed12ae) (w 0x2e16168876e9647 0x2db6133858116d9 0x14ac11883a91295 0xcec42a4b878a52)))) (q (q (q (w 0x18243254b899096 0x2e3619e8a7e9717 0x2e3e22b845b0842 0x2e4616982d91025) (w 0x324c6c98d0c65 0xee44c64b93884e 0x23543048b95888e 0x1e042944b978986)) (q (w 0x1f3414485b90dca 0xa225ccc581036e 0xc04226497b92f6 0x98c16987c69737) (w 0x1f342de8b988f8f 0x2e6616682fe8f9b 0x6e45cec7090625 0x2e7e29485270d22))) (q (q (w 0x127425083f907da 0x189c2db85b90c0a 0x229445c872f14d2 0x160417f86fd0e02) (w 0x16e430f4ba184c6 0x2e8e45288b90a52 0x2e9620e841b13f5 0x293a5d3c6051295)) (q (w 0xfe41ba4ba9893e 0x2eb624e8a4e9757 0x2ebe24f80f312f9 0x22ee31388bb149d) (w 0xdd25d8caed0879 0xfd45644ab39566 0x6cc4a54bb38b06 0x2bd421b82050836))))) (q (q (q (q (w 0x54434f86a31226 0x2ede1218596976b 0x1ec25dcc0591749 0x18402c8ba5174e) (w 0x98c5608abd176a 0x136c2364abd8b02 0x244c4cc828a9583 0x2a7c5404ba792ce)) (q (w 0x2a7e0f189fc9503 0xe525dac12d14fd 0x18e25ddc3ed07ea 0x28415485970ba6) (w 0x2ef60cf8b83013e 0x2d925dfc0ef02a1 0x250c2db4b6583c2 0xacc10149438a06))) (q (q (w 0x1b44353814f1783 0x10dc0308bb89787 0x2ee624f80f302a2 0x163a5e2c79f0b3d) (w 0x19ba3c9c6d90f26 0x53c07b80e70262 0x39c0a54bc782a2 0x1643374bc9825a)) (q (w 0x2f2e5e48bc700c2 0x17cc5e6caf50f81 0x2f462478434979f 0x1cca5e9c5e51715) (w 0x81410182b10a46 0x13bc1ce4bd5829e 0x16c428f87b097af 0x1944152859b04e2)))) (q (q (q (w 0x136c23c80e1062a 0x123c27e8437086a 0x2f2c5d287111776 0x17341fa83ed07f2) (w 0xc545ea82a500b2 0x10d423c80e101ee 0x123c20d84fd086e 0xb145e587111776)) (q (w 0x1a9c3dc81f7028e 0x1eec48987c50da2 0x1f0439787c31242 0x2f561fa83f90be6) (w 0x2f6607081af0551 0x24843048bd51285 0x17cc3e0872f0f86 0x15c1024bd59056))) (q (q (w 0xb8c11086f697b7 0x2ece24d8bb28def 0xf4c0a88bd90409 0x2f5441a4bd99402) (w 0x2ef412380a497ab 0x49431c819f089a 0x2e0c15440a589a2 0x2e0e2688125033e)) (q (w 0x2965c185d30149 0xc4a002c0050d31 0x2e0e29385290372 0x13445dec1250891) (w 0x108c052880e97bb 0x38c0a540a583ee 0x2ba45534bdf825a 0xbfc16a8ae99786)))))) (q (q (q (q (q (w 0x2f7e3538bdf0e0a 0x2f542f980a50f8a 0x108c5ee81aa814b 0x152a0d5c4f5028e) (w 0x2f8e28a8be183c2 0x2965ea81ab0149 0xe120d5c12b12ed 0x2944164977869e)) (q (w 0x2f961de8636814b 0x24ca5f3c34b115d 0x49c4aa4be9899a 0x122c2248463019e) (w 0x2fa41ce84bb09de 0x1794304842317ce 0x15fc1808b2497d7 0x13440928639089a))) (q (q (w 0x1dc43d78942964b 0xfe4592882117be 0x18245f5886500da 0x49c2244b258846) (w 0x294592887a97bf 0x38c33540a597aa 0x2ee41f68502964b 0x16da5dccbb3093e)) (q (w 0xdd45eac2050a4a 0xbfa5f6c06d07f2 0x1dba5f7c7c50e0a 0x21c25f8c0a5059a) (w 0x2fb44328bb917d6 0x27c439789211112 0x1c0c48983d31402 0xbfc37e86ff0e02)))) (q (q (q (w 0xbbc5f8887b1042 0xdd2052c0a5059a 0xad25dcc06d0612 0x10140604beb83be) (w 0x2fc604e8087073a 0x16ba5f9c3f50a05 0x4c45da4bf587a2 0x2fde036814e976b)) (q (w 0x136c224867508cd 0x108c2818501091a 0x29613180a48ceb 0x2eea5fcc49d0a05) (w 0x187c28186050dba 0x160424e8ba297f7 0x16d41e8850097fb 0x2e7a5ffcbbb072a))) (q (q (w 0x2fea5cfc5b90c0a 0x22e45fe85810366 0x2f245744c01893a 0x1c1441b82ff05ae) (w 0x2ba62f987c50d4e 0x1b745fd849117fd 0xbfc2db82d707ea 0x2ba4439886d0b02)) (q (w 0x22e43e2870504c6 0x1f0439787c31242 0x2ba605285f30f76 0xccc1a888f1111d) (w 0x2ffe07084489793 0x14542a581f90a51 0x4ac44785a9029e 0x119c19983511792))))) (q (q (q (q (w 0x325e4c5e508c6 0x44c093814b0356 0x13f4246844901c2 0x219c33a8bc909b6) (w 0x1a9c4458bed0bca 0x1eec45287c50da2 0x248453287b91322 0x17cc3e0872f0f86)) (q (w 0x14542cf41ab8846 0x1b4c38487971706 0x2e7c30f84910d22 0x16dc2d883ed07ea) (w 0x22e4452858117da 0x1b443e18a650f76 0x17cc3e0872f0f8a 0x2e0e2f286508ceb))) (q (q (w 0x98c0d586751061 0x6ae0528ae90862 0x21f41318c010ce9 0x1f0c49081ab10ee) (w 0x20d405285f30f76 0x6ae2118bbc814b 0x118a33ac01d0a5d 0x1c42574c5e706a2)) (q (w 0x2e7e00e83130cde 0x28a25dec22f0c4d 0x187a5e4c58b061e 0x162c1d08bed956a) (w 0x1600281069803 0x542601c03d0a95 0x1f02602c06101ee 0x17c42948c078f02)))) (q (q (q (w 0xc3c5d24c098a2a 0x151a605c437087a 0x303e1e68c0d87a2 0x1f12601c03b1805) (w 0x17c40a78c118d4e 0x30561d083129827 0x19d260bc5150a4d 0xeb429746758372)) (q (w 0x38c2594c19874e 0x1b5453f875501ce 0x174c31b4c1b9576 0xeb42934c1d8552) (w 0x308660885f2983f 0x300a611c3510ab1 0xbbc4074c258a2a 0x30a6211844c984f))) (q (q (w 0x14ba615c57f0c65 0x8bc3104c2d8b1a 0x14843d84c2f8b1a 0x2ad431046178c2e) (w 0x30c60628004956b 0x30ce41581ab101d 0x30be2c68a13185d 0x802336c0590cd9)) (q (w 0x8c45de4c358036 0x30de32d864a977b 0x30e60dc80610409 0x52a61dc4231259) (w 0x2bdc1024c3d8d4a 0x29943e14af782a2 0x31062f98375187f 0x11325e7cbcf0409))))))))) (q (q (q (q (q (q (q (q (w 0x28a2621c423024a 0x189a622c3a1074a 0x13444074c478a4a 0x112c1db84d89893) (w 0x313613882a49897 0x313e1d083a5113d 0x53a628c2d713f9 0x9644cd4c539132)) (q (w 0x315e211846c98ab 0x54262cc41b0869 0x1e1c10146658cca 0x1a8c39283748f0f) (w 0x3176584852698b7 0x317e2c583a10c3e 0x14545b283cf0a95 0x108c5744c6183c2))) (q (q (w 0x152c38e834495d3 0x1a9c4c88bcb18c2 0x78428a87710eca 0x2f2c353866c9797) (w 0xedc1974bcb8ee2 0x44c631c4490896 0x14409f8c658012 0x1784211846708c6)) (q (w 0x118c028813e98cf 0xc041b84c6988ce 0x31b60d9852e98d7 0x268e22489a30895) (w 0x1e42633c14718cd 0x106c5e84c6f8de6 0x31c63928a9297a3 0x14540f087870a95)))) (q (q (q (w 0x24d632989348f0f 0x1f42639c65317a5 0x16042db47d183ee 0x31cc3d7887318eb) (w 0xfe4131886d1786 0x2ee45e1872898ef 0x222a63cc3f904c6 0x2f0c6398771175a)) (q (w 0x319c63b8c7904c6 0x2eb641487d1014a 0x98c2808bc30ee1 0x2eb426d83f918cf) (w 0x13f23e8c7d11052 0xfdc2814bad893a 0x31e625284fc98ef 0x11b263dc5d3054d))) (q (q (w 0x140263ec12b0666 0x1df263fc1511132 0x2294293477d893a 0x320e1a5839c9903) (w 0x112c1db84bd0739 0x108c0928c3317ce 0x2f8a619c80f0862 0xd4451488330f12)) (q (w 0xe341c583010666 0x18145ec8aa8990b 0x21c006894b04f6 0xfb4642805700f6) (w 0x12745d98ac907ce 0xb3416b8c331056 0x194c41b85811742 0x2e82554c83104c6))))) (q (q (q (q (w 0x1f8c5548acd05b2 0x2fb2554c5f71062 0x15825ecc8a51172 0x2fb61a88ae90c86) (w 0x2aa60528aa90fa1 0xe32642c42311bd 0x2ae2643c40b063a 0x1e2c3c4859b1172)) (q (w 0x160428a81e10a96 0x181430f4ab9893a 0x297e1808a5e9913 0x1624562cac505fd) (w 0xb645624c8b85ae 0x1192646c581094a 0x1ec1c54c8f86a2 0x7c2649c3531923))) (q (q (w 0x32562af855904a6 0x25a643c087190d 0x259420a4097808a 0x1e1c4194c978716) (w 0xccc03382611062 0x25c64b4c9986a2 0x51c5f38c9908d2 0x2c42f081f709ea)) (q (w 0x25e2fb8c850846 0x2c61c580250705 0x2b2264cc3310705 0x9841ff8581093a) (w 0x194c41888371056 0x2aa405287d1012e 0x12745e584fc812f 0x20dc64688309553)))) (q (q (q (w 0x326e619865304c6 0x29264ec1130895 0x171264dc7d11936 0x181407087d5189a) (w 0x23f455e8bfb0836 0x2f2c5d9859d09fa 0x160464582cd0f16 0x78428a849d1742)) (q (w 0x20cc41b882b04c6 0x17fc2b583631062 0x326c3e885e1012e 0x30ca04bc0a50ca6) (w 0xe7255ec263191a 0x18245f4898d0976 0x20dc55e88309767 0x2af62118be71766))) (q (q (w 0xe125d9cbe51269 0x2aa44194be5808a 0x2aa641b88311056 0x20dc4158ab91065) (w 0x118c199883104c6 0x17841b18aa909b6 0x17e43e880a50ad6 0x1f4404b8abd0bc2)) (q (w 0x136c3254ab9814a 0x2ae42e883631552 0x2af42f085f90ad6 0x2aa605287d1012e) (w 0xa4c2778bb30739 0x17f45f385db17a6 0x24d2149c6090bc2 0x127c6134ab98b2e)))))) (q (q (q (q (q (w 0x2f2c1ce84fd1766 0xe125e5c8330c12 0x2fee043831d0816 0x20ac41883631795) (w 0x10a45e984db09e2 0x17e42b5851b0526 0x1f4455e8aa90bc2 0x2cba04bc097014a)) (q (w 0x10ac00640a5859a 0x25e04b882c8527 0x1a823e8c5dd120d 0x127433b49078b36) (w 0xdb41e685009553 0xb5c3b74abd87d2 0x2f2e4a484fc965f 0x53a4a4c9490a05))) (q (q (w 0xcdc6064c2786d2 0xc142c58526981b 0x313619984629867 0x1402646c3b9065d) (w 0x260421a4c0f981e 0x149c2dd8c9b8f06 0x317e1d0858b18be 0x2ed464fc1e50569)) (q (w 0x32864cd8aa70cd6 0x303c1e583c70a8d 0x328e1848828981f 0xbfa652c1af054d) (w 0x1dba653c2d704ba 0x15fc313425d84ba 0x32ae27784629953 0x17ba656c2350381)))) (q (q (q (w 0x3dc21e4caf8f76 0x16ec3de4cb18622 0x15644d7855a9967 0xf741af49af8bba) (w 0xe7265bc551196b 0x32ee2608cb9896a 0x76265ec9210f85 0xfec2804cbf863e)) (q (w 0x330e08b82a49983 0x17f2662c4030a1d 0x195c4ce4cc78cb2 0x263e20c898e933b) (w 0x3326045811b02cd 0x2632665c4c3089d 0x160455a4ccd8a62 0x334665b8646999f))) (q (q (w 0xd7a669c30906e1 0x11c4ed4cd58092 0x335e252884893b7 0x189a66cc2d3199d) (w 0x3176169858118ba 0x336e27e890108ad 0x33762f58cbd0a01 0x15442d34cdf87f2)) (q (w 0xffc2db4ce187ba 0x339603f800c99c7 0x11a423383db06bd 0x151a673c5e10856) (w 0x140a674c59d066e 0x33b62da8ceb8f52 0x33be017853303b1 0x59a584cb090c4d))))) (q (q (q (q (w 0x32fa678c161008a 0x2d4c29d4cbf8642 0x1974384831499e7 0x2916522862699eb) (w 0xa9c67bcadf03b1 0x2c86590889299f3 0x1d0267dc5df0bf5 0x26c2ad47418612)) (q (w 0x146429b409b8ab2 0x108c2344cfd8aca 0x159428c809a99ff 0x4cc3374d018bbe) (w 0xe545c78d03825e 0x14545454d059576 0x3426487854a9a0f 0x111a685c3510705))) (q (q (w 0x17745c54d0d8846 0x29d653a83869a1f 0x25d2688cadf19dd 0x111a689c5150612) (w 0x264453d4d15863e 0xf9c2da4a7b9162 0x3466261863a9a2f 0x14a268dcb2d0871)) (q (w 0x107c66d4d1d8a2a 0x348624884dd1a3f 0x22ee25085871175 0x2ef616b8bbd05fd) (w 0x11de2388477086d 0x17ba691c13508b1 0x349e6918d25967a 0x176a694cc070bd5)))) (q (q (q (w 0x9cc1454d2b8a32 0x30f661e86e69a5b 0x34be223802d0891 0x1a8a698c24505f1) (w 0x2ec40a54c7198e2 0x34ce48984349763 0x272269ac6a70295 0x272615582a504f6)) (q (w 0x10f269bc0f10295 0x113a69cc0f3093e 0x149a69dc1230642 0x1162603c5ed180e) (w 0xd342ac4d259a4a 0xaaa69ec5e30b42 0x232269fc2b7039a 0x179c61140a38146))) (q (q (w 0x17bc61f83709a83 0x350e276864c987f 0x34ce2f78d330f75 0x11a26a2c0ff0515) (w 0x90c0eb4d478bce 0x352e04a81629a93 0x1132496c5e71259 0xc7c2254d4d8a6a)) (q (w 0x35461a883889a9f 0x32626a9c4d10c71 0xaf44a94c998162 0x355648a878492a7) (w 0x1e126abc6591341 0xf6c2344d598dd2 0x17842334d5b88ce 0x357e64087469abb))))))) (q (q (q (q (q (q (w 0x343a6b0c4cd12b9 0x15ac5204d638ca6 0x11241db844a9acb 0x312e62584489acf) (w 0x35a637287810a55 0x293c3b388b9137d 0x22ba6b5c2d3137f 0x13c46ae4d6d86ae)) (q (w 0x244c3b38a4e9adf 0xd442b589649ae3 0x35d62cd85469ae7 0x29026bbc7050f09) (w 0x13042274d798aca 0x35f62ee85f89af7 0x1442334d7f8cae 0xee42cb4d8188c6))) (q (q (w 0x17842118d809b07 0xf5c214839c9b0b 0xe2c4b2846908ca 0x361e023804f0bc2) (w 0x75a6c4c04f08d1 0x22cc6914d8b8b2a 0x363e0368d8d86e2 0x17e26c8c56b0bf1)) (q (w 0x234c66585cb0a62 0x364e034814e9997 0xa2a6cac5dd0c95 0x7cc02a4d9781c2) (w 0x36662118be883e7 0x11226cdc1191275 0x2d326cec4890906 0x367e1aa851903da)))) (q (q (q (w 0x36862e385d11b01 0x142a6d1c1850c6d 0xc7c2274da58812 0xe726d4c11f1b4f) (w 0x112249bc46b126e 0x91c2cc4dab884e 0x36be131876e9b5b 0x14ea6d8c4271a9d)) (q (w 0x13944ca4db38a32 0x4ac02b815e932b 0x139c307848a9b6b 0xf5c1ec864c9b6f) (w 0x111c2e886329b73 0xe126ddc3af0766 0xb5c5304dbd8116 0x36fe16c89ce94c3))) (q (q (w 0x370613383fd0b69 0x36026e1c2450b31 0x15b42ff4dc58852 0x372613185b49b8f) (w 0x24b26e5c2d30c4d 0x361c2af4dcd8856 0x15ac1a885e1192a 0x1eda6e7c5191b0f)) (q (w 0xc7c1c147b7812a 0x374e0d7853e9ba3 0xe126eac34d0715 0x4f4232807f07ae) (w 0x37661af84629baf 0x34ca6edc1ed0435 0x47c4ae4ddd893a 0x378618f8d0c9bbf))))) (q (q (q (q (w 0x14da6f1c42908cd 0x35262ea853b1a92 0x5926f2c10d1b61 0xb4c3b74de780fe) (w 0x17f26f5c2631bd3 0x12346154ded8ca6 0xa143994c2b8a4e 0x37c626184469bdf)) (q (w 0x130c6f9c65511a9 0x37de08f82a69beb 0x2fbe2f9826717dd 0x37e60e6810b054d) (w 0x1ba6fdc09502c9 0x1edc0b14dfd8d12 0x37fe12081d68f6f 0xad2700c0870709))) (q (q (w 0xd6c14948cd919a 0xa4e2f3846508ce 0x380e26480a10331 0x381615a80c513f9) (w 0x381e0e682790545 0x1562692c4191a49 0x11c41ca4e098bc6 0x179c61d4e0b875a)) (q (w 0x383601781d69877 0xdb2603c581180d 0x161c1f9861f074e 0x3b4080866e9c1f) (w 0x384e24e8ac69c23 0x385621381130ce1 0x265625b84291329 0x100c70bc4090739)))) (q (q (q (w 0x34414b827e9c33 0x38763d5828a9c37 0x32ae2f284291955 0x24ca70fc4331a59) (w 0x2fac0e149338982 0x2a9c33586b70272 0x8d43134e219336 0x9541f185a69c47)) (q (w 0xb7471182889c4b 0x1162711c8b912ce 0x1bcc45882b5007e 0x389e09c87c50f72) (w 0x14a2714c3c7068d 0x1b643034e2b8b02 0x3086610814a9c5b 0x294a3a2c4190e89))) (q (q (w 0xc242954e2f85b2 0x17bc60881509c63 0x38ce26d84569823 0xa9a71ac57f0a51) (w 0x7445754e378bb2 0x38ee0fb82c49c73 0x18e271ec4231a9d 0x1dbc246857f059a)) (q (w 0xffc71fc5030b6e 0x14646114e4184ce 0x4ac1998ac09847 0x177432b85fa9583) (w 0x1efe3df86c89c87 0x37da722c2bb0bf9 0x140a723c5ff0b9a 0xd9427c4e4987f6)))))) (q (q (q (q (q (w 0x39361ee835c9c97 0xecc1c64e4f8ab6 0x394e1d985369ca3 0x39561e082470b2d) (w 0xe0a72bc49b17e5 0x3966180833307ce 0xa2239ec0e10e79 0x2540af4e5b92b2)) (q (w 0x397e1eb85109cbb 0x2a02730c3a30965 0x3732731c2d3093a 0x108c0a14dcd8276) (w 0x399e17e89429ccb 0x35726d6c3c11b59 0x17746f64d5d8846 0x26e2ef809a9bdb))) (q (q (w 0x36ea6b7c4231add 0x177c6954dbb8762 0x380e0d28e029cd3 0x391a6fcc2b71bf1) (w 0x18245354e478576 0x39ae2538bc894d7 0x2eca673c00b19cd 0x19545cb4bb38c12)) (q (w 0x2fb62f38bec972f 0x30ba3cdc2df0f35 0x97c6454c2f845a 0x317e2538c5e9917) (w 0x158261bc5e3186d 0x37e22aec55d0b92 0x109c632456184f6 0x2ece3298bb298cb)))) (q (q (q (w 0x3002622c3a31889 0x129c6274c018746 0x37e60db895a989f 0x39b6247849b0729) (w 0x2c92510c5151441 0x17446a64b2581de 0x134431b863b183a 0x11326a6c12505de)) (q (w 0x18ec2e882431b06 0x4941778961183a 0x27e43ff4c1d89a2 0x37bc21c49f99626) (w 0x39be72a819e9bdf 0xa340628c0313f9 0x9cc37986e9056a 0x8bc1444e7183c2))) (q (q (w 0x1b443748e7103fe 0x19aa738c1e104e6 0xad400e8c03018a 0x229445b828d0a56) (w 0x9cc36486c712ce 0x39ce0f081b70a2a 0x1ba473880130519 0x16ac2944e7184e6)) (q (w 0x7fc738ce710f0a 0x7844cd8e730402 0x39ce5b281b70a2a 0x8040ff8e7116c9) (w 0x2a9a738c51503c2 0x6fc1464e758b0a 0xc2458384349cef 0x19544fb4b078832))))) (q (q (q (q (w 0x10dc4b582909cf3 0x18cc31a848d059a 0x182c25f89608c6b 0x39ee1dc863a92d7) (w 0x17345a48d111bed 0xaec08f85fd0b96 0x22dc45888cc9a23 0x39f64658d22919b)) (q (w 0x39b273fc40f0a21 0x3a0e21c8e819c22 0x4bc22c4e8594e2 0x3a2619d8e878842) (w 0x22726b4cd690519 0xcba465c14b1196 0x151a299c02f0a66 0x3a3628a8e8b8676))) (q (q (w 0x11541b684171735 0x1f0c53287b91162 0x3a3e09a814c9737 0x115a661c2b71985) (w 0xecc2cb4e91825e 0x3a563ac84e09d27 0xcec22c4e978da6 0x3a6e2c185269d33)) (q (w 0x112274ec5bf060a 0x10a42364e9f92a2 0x9dc15a4ea18bca 0x746284ea3826e) (w 0x244c21b84350c46 0x1a4c0814ea59172 0xadc0b04ea78cba 0x292c1e483729d53)))) (q (q (q (w 0x8b40e24eab866a 0x4ec08581609d5b 0x47c67b8df69d5f 0x3ac62d1855c99ef) (w 0x1906320863d0bb5 0x3472509ca1314d1 0x2c142b14b099612 0x397c2864b058bc6)) (q (w 0x3ace32989f69cbf 0x4d409b81391d4d 0x1794275846c9d6b 0x1ba445287609d6f) (w 0x3e42f887c50f76 0x16d411887929d73 0xb5c3114ebb8b5e 0x11402484649d7b))) (q (q (w 0x179c1a88b0e9d7f 0x38061908e009d83 0xe72761c71d068d 0x18ca203c40d080e) (w 0x13f2762c98d0b26 0x1eea763c5010746 0x15cc4434a299452 0x4ac22b4ec98ada)) (q (w 0x19ac36281e69d97 0x3b3e36a87549d9b 0x159c6114ed19cc2 0x3b4e32e86829847) (w 0x19ac35d4ed580e6 0xfe42da4ed78386 0x302c23a8e2c9db3 0x232a605c9130e66)))))))) (q (q (q (q (q (q (q (w 0x315417f4e2d826a 0xfa419a836c9db7 0x3b7e1fc8b7e9dbb 0x264415a85c10a91) (w 0x3b863e287b90de6 0xa3273dc3b71cf5 0x162c4a54ee3836e 0x3e407888169dcb)) (q (w 0x28ec2de89d89dcf 0x91c122819e9477 0x2c7658e85269dd3 0x3afe09e8ebf02bd) (w 0x3bae3488751095d 0xa24145801b1dad 0xcf4708872c9ddb 0x89c1794eef8676))) (q (q (w 0xd6c2af4ef18446 0x3a9a779c5e703da 0x137455d4ef5818a 0xb446a24ef789be) (w 0x3be618189fa9a8b 0x3bee190811d089d 0x81277ec0e11281 0x14c2ac4eff836e)) (q (w 0x1c4c1a34f018ab6 0x24543e24f039576 0x2f3410149158bda 0x3340b34bcd8be2) (w 0xffc4a44f0582ca 0x3c260d78b169e0f 0x3762785c5e11631 0x3c362f08d850846)))) (q (q (q (w 0x80a787c5891295 0x35542944f1183c2 0x3c4e48788929aab 0x192278ac33b06d9) (w 0x4d44664f178bc6 0x3c6e03382029e33 0x3b0a5a7c06d169d 0x170c6914ec38cde)) (q (w 0x383429b4f1d856a 0x4dc22b4e0d8a72 0x4ec08681629e3f 0xb4067800c9e43) (w 0x3c8e1e489fa819f 0x3a9c24b84a91575 0x108c6974f2594fe 0x6c0e04f278986))) (q (q (w 0x8cc11b85289e53 0x3cb6048838a9e57 0x2c82797c3091441 0x3b4c0384b218676) (w 0xd0c09c89b89da7 0x3cc635b8aa69373 0x125430f4f338382 0x3cde60a8f358c0a)) (q (w 0x81279cc5cd0545 0x33540af4f3b80da 0x14c6c44cd588d2 0x22c44c88b209b13) (w 0x1e8636e87a09643 0xbfa79ecef709f1 0x264c7394f3f850e 0x1f3416e81b71a3a))))) (q (q (q (q (w 0x247452549938b02 0x3d0608f82a49ce7 0x17fa7a1c5dd090d 0x1e042934f458bba) (w 0x3d2619784469e8f 0x3d2e44985bf1d15 0x2e9a7a6c4190869 0x2b5c1b64f4f81f2)) (q (w 0x36527a8c52715af 0x160c4a54f5389e6 0x199417f4f558b0a 0x29de53b8a708ccb) (w 0x293a7abc1b70511 0x6dc715416d82da 0xc2421c4e2b8a2a 0x3d6e0318bb49eb3))) (q (q (w 0x3d47aec0e51941 0x3d865da8aa69ebf 0x149a7b1c12d0295 0x30c2656c52b195a) (w 0x1c4418b4f65803a 0x137427e4f678cde 0x3dae612866a9ed3 0xc247b6c49518b1)) (q (w 0x3dc654f854a9edf 0x3dce0d982590409 0x3dd609780e70299 0x3dde0dc83110a55) (w 0x3de60f1834316dd 0xfc41ba83a70a05 0x3df603683749ef7 0x29fa7bfc40f0a15)))) (q (q (q (w 0x16da7c0caa703be 0x11c430f4f8384c6 0x12445dd4f858c0a 0x3d427c3c4fd0a02) (w 0x8c42d74f89860a 0x2a9a7c6c5b51f17 0x126c28146878d0e 0x3e4601c8a7e9f1f)) (q (w 0x4d401c80371e39 0x3e4e34786be9e3b 0x16ba7cac3a30b6d 0x3e4c0f34f978b02) (w 0x3e6632d86469f27 0x1baa7cdcc251a49 0xb4c4e746eb8246 0x3aa608b8ea89f3b))) (q (q (w 0x3a8a2a4c5b90a91 0x13744a54f9f83c2 0x31de2508c769f43 0x26e27d1c13914fd) (w 0xc2c21e49b983ca 0x244618489109f4b 0x3e9e6a285c3147d 0x29fa7d4c6e91226)) (q (w 0x6cc4cd4fab8202 0x3ebe01f82029f5b 0x16d27d8c3470072 0x3bd27d9c3d10792) (w 0x2d0c22a8fb5807a 0x17c43dc88b10832 0x4c0dc82049f6f 0x2d8616c8b609f73)))))) (q (q (q (q (q (w 0x2e2a7ddc1390cdd 0x33d421a4fbd8caa 0x19bc1a184589f7f 0x11c462c4fc19a06) (w 0x3f0e3888395062a 0xd0c10180351a49 0x17c43e286d103c6 0xc3c60f84349f8b)) (q (w 0x3f1e23a87b0983f 0x12c27cdc3431f35 0x12c236ac6d50eaa 0x115468184770eae) (w 0xe9c3dc88b108b2 0x244c20c84370872 0xe4c2584fc98f76 0x116402c8fae9f97))) (q (q (w 0x53a7d7cd030cde 0x3f3e0998fcd80b2 0x3f4624a86050f79 0xcf462284711835) (w 0x244c20c8bb914e2 0x3dc3e18a650f76 0x123c55d4fd3879a 0x115476384fd078e)) (q (w 0xd1a7eac4190a02 0x1c7638e83951ede 0xbbc7b7c4cb1271 0x3f66337871c9faf) (w 0x3f6e0f08ea313f5 0xc241888f1d1e06 0x10e47478477074e 0x1f1435386f3086e)))) (q (q (q (w 0x348c1e687bb1226 0x22c409a889d0832 0x30227eec5f10f72 0x29fc73a8aa70366) (w 0x3f7e3dc89911ef2 0x2ee47e98c451fb1 0x29943dd89131d86 0x39c07b83cd0f86)) (q (w 0x3dc0738fdf0cda 0x348c3e286a71fba 0x22c409a889d0832 0x311641285f10f72) (w 0x1a427e9c0670409 0x12c47e48751079a 0x10dc21c83a708ee 0x3f263dd89130832))) (q (q (w 0x137c6108d031cd9 0x1eec4898419086e 0xfc1004fdd8be2 0x4cc02c84591fbf) (w 0x3f8e09a8b429fc3 0x8127f2c1351841 0xea421a4fe784c6 0x19bc7568fe09fd3)) (q (w 0x13827d7c6bd1f5e 0x1d8c7f0c459079a 0x3dc07381351f5e 0x1b443dc88b11fca) (w 0xa0462285f10f8a 0x39b47f184710832 0x3f9407b80e71f5e 0xa0462287c50da2))))) (q (q (q (q (w 0x22c409a8459079a 0x3f8c20c85f10f72 0x3fb617789389fd7 0x8127f7c6070f61) (w 0x1ec41388c55194a 0xcec19e872d0cd6 0xe4423c8fc300da 0x51c2f482c509c2)) (q (w 0x3f8c22c83cd01c2 0x39c09a8faf0ec6 0x1ee44588fe501ee 0xa0462287c50da2) (w 0x10642f887bb1226 0x1b41d08314858b 0x1a9c162814f0a06 0x3ebc38887c31242))) (q (q (w 0x3f9407b80e7026a 0x1f1436887b91162 0x3fac21a8281188a 0x10642f887bb1226) (w 0x8047568202858b 0x5c1b38cf4988b 0x5c1b38b7e994b 0x3fae22c814d079a)) (q (w 0x1a9c7ee801702a1 0x244c20c84390f8a 0x20927eec5f10f76 0x11dc7f542c5858a) (w 0x10dc21c83a7113a 0x198474a4ff18832 0x25227f9c3cd1d2b 0xe5473684350742)))) (q (q (q (w 0x3fde54f8ad89feb 0x3ae40db861d0521 0x3fe607c88269d73 0x6dc14882d11f91) (w 0x209c2f887c50dd2 0x22c409a8fea9f93 0x1a9c3dc8fc91fd7 0x10e41d384770f8a)) (q (w 0x1eec4898419086e 0x3ae44134fc98be2 0x106421b87c50dd2 0x1eec4898fe31f92) (w 0x3faa75cc2c50be2 0x10dc21c83a708ee 0x1f143538eb90832 0x17c43dc87bb1226))) (q (q (w 0xb147fc4eb99fc6 0x1f143538c051d72 0xc3c57742c58be2 0x3f261e385009d73) (w 0xe5453f8d031f99 0x17c43e286a71dee 0x39c07b84dd09be 0x106475c8fe31fba)) (q (w 0x3ae62f887bb1226 0x39c75c8faf1fe9 0x1b4420c8fdd01ee 0x22c43dd89130f8a) (w 0x137426f85f10f72 0x3f7275cc2c51fc6 0xb147f18eb901f2 0x197275cc825058b))))))) (q (q (q (q (q (q (w 0x3f5c4064faf826e 0x3f363fe88050fee 0x14547ebc2af0f61 0x115401e81371d86) (w 0x10641c984751162 0xc442f887b91686 0x145460543938612 0x19bc38980c9068e)) (q (w 0x10dc1d383951576 0x10e41848311007a 0x10642f887bb1226 0x1f043978dc88193) (w 0x3241e783c70be2 0x244c21b84390726 0x22c422a8b430f76 0x32620c85f10f72))) (q (q (w 0x3e5a605c3cf1b91 0x19bc1ca83c7079e 0xe9c3e0872f026e 0x1ee44588455007a) (w 0xc445a184190be2 0x10e421b80c90726 0x10642f887bb1226 0x5c00f8fe68193)) (q (w 0x1ec41588c448727 0xf409b8cf48563 0x11d41584f97874e 0x19ac1ca872d0d76) (w 0xd9c19d81370cde 0xe9c20c8f97066a 0x1b445a18393007a 0x1ee445884550f8a)))) (q (q (q (w 0x33d2158c4190be2 0x329419d81e1140a 0xc2c19a89fa940b 0x10dc1588438994b) (w 0x10642f887bb1226 0x6cc48a40c98192 0x29fc7ea42b1954e 0xe9c1c98b7e922b)) (q (w 0x12a44fd4393891e 0x30d27cbc0fd092e 0x6c1024c358026 0x3fae1318fe78026) (w 0x17c43e286d11f6e 0x3fee0d387e29feb 0x2a9c0d983410e59 0x181c0ff87b11f2e))) (q (q (w 0x125c20c82af0566 0x19ac53f866f0956 0xabe01e80c501fa 0x1064458845504c6) (w 0x17c43dc87c50da2 0x32475c8ff51686 0xf1c1e785ae9ffb 0x400618183949fff)) (q (w 0x400e0d882cf0521 0x40163378fd90e59 0x1a4438683350629 0xe9c25887510eaa) (w 0xcec36c87308e1b 0xd0428b5007866a 0x401c18a8b7f0e12 0xe9c386861b0f62))))) (q (q (q (q (w 0x401c36c8fee8a2f 0x125455d4fef866a 0xe3c7e55007894e 0x32943988fc69f97) (w 0x10dc21c81b7074e 0xcec20c82731282 0x1ec423a8734a013 0x10640db8eef08eb)) (q (w 0xe9c67a4eef84e6 0x3812805c4370872 0x3f2c7df500d83c2 0x6d44a04fbf871e) (w 0x4024805500f8202 0x403c33584191bf2 0x10d41b38bc0a013 0x1b4420c8eef04c6))) (q (q (w 0x244c804900f0cde 0x4e43e286e90f76 0x2f062f887b9026e 0xa24777c2cf154d) (w 0xe52809c2732023 0x3f4480386271fd2 0x22e480982871782 0x403c53f866f0832)) (q (w 0x1ba43dd89132012 0x1ee409b81390f8a 0x10d25e0c3350be2 0x1d5c7df4fe9a002) (w 0x6c48064fbf8cde 0x3fc7df8ec304e6 0x8bc4fe50018832 0x78480081ff0512)))) (q (q (q (w 0x10641398fbf1d86 0x6dc809422f81fe 0x8be53f8913045e 0x189a7dfc2d31db5) (w 0x19ac7df50018752 0x403c8048bc1045e 0x1bcc3828139026e 0x244c3e286e90da2)) (q (w 0x8be2f887b90f76 0x33d41c8816b02fd 0x1ee420c82af086a 0x244c3e286b10da2) (w 0x29fc35485f10f76 0x31120bfc139026e 0x3e5c21a83670566 0x3edc19a866b0d76))) (q (q (w 0x22c422a822f0192 0x1f1436887bb1226 0x17c43dc81370272 0x1aa620c8eb91686) (w 0x2a9c1d5823302fd 0x10d41598cf503fe 0x1b443dc8419055e 0x17c43dd89130f8a)) (q (w 0x115409c813714fe 0x10642f887b91162 0x1aa41318b431f6e 0x22c422a822f0192) (w 0x2d0c20c85f10f72 0xacc158417f9d72 0x4dc09c817f14fe 0x96c553417f9686)))))) (q (q (q (q (q (w 0x2d0c09b813914fe 0x3ae47fa417f82fe 0x8bc064817f01fa 0x2d0c3dc88b108aa) (w 0x3fba0bfc4190be2 0x13e42478e1f0506 0xd9c1b28303040a 0x8be20c88b108aa)) (q (w 0x1b441178e830869 0x1eec48987c50dd2 0x2d0c01e87c31242 0x1ee44588455066a) (w 0x10d2117c4190be2 0x9d47f742839c96 0x10e4157c419194a 0x123c24d8e6d1c22))) (q (q (w 0x8ba158c3350832 0x1274141422f84c6 0x24843dd8913045e 0x1ee445884550f86) (w 0xe4a117c4190be2 0x24843e286d11f92 0x1ee445884550f86 0xa0e11784190be2)) (q (w 0x29fc3e189211fa9 0x115401e80c50202 0x10642f887b91162 0x40448a43659686) (w 0xa0c1b284388727 0x17c43dd89130832 0x33d41d084f88507 0x10dc21a80c50202)))) (q (q (q (w 0x244c3e189210506 0x22c422a803d0f76 0x2d0c20c85f10f72 0x8be7fe817f045e) (w 0x10d422a801d1f69 0x1eec3dc89131162 0xa0e20c85eb1686 0x8be0bf822f1795)) (q (w 0xa4418882370f55 0x6dc21c8761051a 0x11545a1803d06ca 0x1f1437487b91162) (w 0x1eec489817f114a 0xd9611784190be2 0x127c7db82631f71 0x324117817f1d72))) (q (q (w 0x17c43e286d106ca 0x3245e5817e8193 0x5fe19e82ae8193 0x8be181833d1949) (w 0x802157c0391fbd 0xabc22c803b006a 0x1b541d68f94855f 0x14f40138dfe86cb)) (q (w 0x3ecc2388364804f 0xeae265850c86cb 0x1aa60d882db0521 0x1c343a88faf08b1) (w 0x32a258c3a70962 0x5e471080cb826e 0xa2c80786f30f86 0x244c20c843704e6))))) (q (q (q (q (w 0x1ba44a081b10f76 0x1162386c5f10f8a 0x29fc0bf87ab826e 0x12c426f8ef716fe) (w 0x10e423b83a70e1a 0x22c43dd8913086e 0x1ee43e286e9201e 0x10642f882731c4e)) (q (w 0x1ec423c873482ff 0x404c0d8900d0e5a 0x29fc70887b90de6 0x9cc713817f01da) (w 0x1f14374900f0832 0x1cd43d8417f8be2 0x9cc4c8854d0e5a 0x5fe0bf80c88963))) (q (q (w 0x25040768a7f2025 0x403c713817f036e 0x1f14374841904e6 0xf446e4417f8be2) (w 0x24564a5870d8792 0xc542a681f906e5 0x1ee44c887110e5a 0x1ec20fcc7c314ca)) (q (w 0xea448a4bc188f2 0x1eec45c8fd10c4e 0x24562f887c10e5e 0x37fe19e805d06e1) (w 0xf241e8866f03f1 0x1ec422c894b026e 0x129c0d8861b0a2e 0x250423b828b093a)))) (q (q (q (w 0x2dd445884370872 0x1ba480787bb1226 0x9cc71387b90f8a 0x15320fcc4190be2) (w 0x1c147df451783c2 0x389c0fc80ed0cd6 0x1ba4807841904e6 0x5fc06485f10f8a)) (q (w 0x3b416e89fc83f3 0x7e40db89410512 0x5fc139900f1c4e 0x10642f887c50dd2) (w 0xc5438786ba82ff 0xd401d8373188a 0x41e683c908b2 0x311401d845883f3))) (q (q (w 0x2dfc35d833d00ba 0xee00081f90db2 0x38fa0fcc2cd1285 0x12a41b24b7584c6) (w 0x38fe0758f9686cb 0x3a5a725c3a10a05 0x3a0e3e0872f0e1a 0x19bc00f80170401)) (q (w 0x11dc7414f959d46 0x106421b8439074e 0x3a0e2f887bb1226 0x77c7cbc0391889) (w 0x77c7cb84589f5f 0x3e5e35a86610272 0xd1a7dac17f104d 0x3e543838fb783c2)))))))))) (q (q (q (q (q (w 0xc5435e87091f5e 0x31127d7c3911f86 0x1cb435987b1055a 0x3ee600e866f0cba) (w 0x26847dc80eb101d 0x1f1436886090caa 0x1ee44588e99067a 0x20bc1b384190be2)) (q (w 0x1b4437984531f5e 0x17c43dd89130f8a 0x3f5a7d7c479003a 0x8d40ff4fb98e5a) (w 0xdac131900d0b6e 0x7842a58c450b82 0x1b443798fb9003a 0x1f0439789910f8a))) (q (q (w 0x1974359817f0cde 0x22c422c8139018a 0x7420c85f10f72 0x1164062813919ea) (w 0x10641c884791f5e 0x1ee4458817f0192 0xd1a622c01d0be2 0x11640f08e970606)) (q (w 0x1c6400181371d46 0x13843ac875d1f2e 0x5fc0648419188a 0x22c43e286d10de6) (w 0x1c3400e85f10f72 0x3a0c2f887c10e5e 0x3a5a622cfb50192 0x1cbc238826306ca)))) (q (q (q (w 0x1eec48984350f82 0x311438684190be2 0x3242f887c10e5e 0x167c2d74365906e) (w 0x3a8c61a81028e1b 0x19bc7258394986b 0x1ae40e24c45803a 0x8d40e24cf58d32)) (q (w 0x3ebe1a384589d07 0xabc7e286b91d59 0x10640818ea70d32 0x1b440fb82c502fe) (w 0x17c43dc88b10f8a 0x1ae624e898e8d33 0xec1178a051e05 0x7dc0bf80c90832))) (q (q (w 0x1ee445887c50da2 0x28162f887c314ca 0x1c1416c8bbd1229 0x22e424e80c90f8a) (w 0x37740fb85f10f76 0x3e7c34c49158832 0x1a662f887c50de6 0xb5c1028e830c4d)) (q (w 0x252c35b8c5506ce 0x137c77b86d916fe 0x3ad422c8e4b09ba 0x12746ee801d122a) (w 0x1b440bf80c90832 0x22c43dd88b90f8a 0x17c43e189210f72 0x33d4081436783ee))))) (q (q (q (w 0x3e0a48ac003055e 0x7fa67ac3a10752 0x1acc62a8e830566 0xf3432e866b08b2) (w 0x1d642de84e11c4e 0x3e5c7e886230c4e 0x3ac07e84ab05b2 0x1b440bf80c90832)) (q (w 0x22c43dd88b90f8a 0xd9c0fb85f10f72 0x1c5c5e084e098ab 0x31c1108aa70eba) (w 0x11641e689151d4e 0x3a5a110c8b11d6a 0xb5c7e886270752 0xd9c3e286d10442))) (q (w 0x11641e686991172 0x244c21a801d1d6a 0xb1462a817f0f76 0x10642f887b91162) (w 0x110c1f70192 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(19,71335072983970160288530573),(29,31243255223071548610189195197296340346151557734407),(32,128450951049373550557331463),(75,8412530502476195242009),(77,9187550532977523703905),(81,544759511306622050728527675525),(82,1153060609605869629),(88,1044949476249747589),(90,1927609368179417180),(100,6198650996004206845993),(101,129660504256460463429287955),(103,108312298430598),(108,7416419872882147139732),(109,12081062043),(160,14362542231),(161,1139534415078768788),(162,14362534021),(182,3579082721599223398408),(183,9224371956933029240979),(191,6198650992155781668905),(193,102265387180181),(201,176473294159880),(205,436899746759016496),(213,990910129817165981),(249,569512266319569475458969960583),(252,911230263721344424228688470064),(254,270242367599198216),(260,175925887311889),(272,309521583517151604999404724245),(279,27204041057644087159070738),(296,1540298698834763846),(302,66524480380945),(321,2454404322577741740229152429244437),(329,1040453574142902404),(343,103374078441400680801665031),(344,4605566688120648570852475566605526404696547334),(354,6198650992155781570585),(356,136904701452472),(374,139100905971886),(378,9664471121),(379,138551150149788),(381,37783433354932895502188564),(434,415985334364858304453367472169),(435,309521583517174122997541576725),(457,58492968638809527867293521660566716422),(458,224306412503116),(469,9445872500154972766365),(489,3449113),(495,1376305),(515,123709689569425),(562,122060220711062),(565,1013428127551529110),(570,124836643976874845388030002),(571,1531276106215890964),(579,1121531562716209305),(600,68629670812556950712759904235833172006),(611,9445872500153832251552),(651,1612349146650951721),(665,1049450876786745509),(676,1612356293946564646),(681,2693440830086247030804),(682,136901614051380),(686,1071984270166769830),(688,1031423831812808851),(738,1896082519909613618),(771,222109671317594),(779,1022576255403432186992226877477),(794,5192923331761277002917761473871892),(800,1157556511042060466),(806,17181819102),(807,9298185943824139460677),(814,213856219611140),(815,27917778992),(816,216055242866692),(817,12101519022650443767878),(818,270242367599181832),(819,270242367599198228),(820,124824616366432827151122451),(821,222652312633348),(822,153934379556871),(823,224851335888900),(824,7748447747163028619411),(825,2213848007114865426452),(826,13134568224769045602309),(827,4612140932572992053284),(828,8560320698774472663204),(829,176478864670768),(830,12618969110135271899158),(831,3579091736498750930966),(832,3186732),(835,2170924),(836,3318025),(837,3350793),(838,3318031),(839,3219500),(840,213861052039244),(842,3219733),(843,3252501),(845,3350805),(848,140754468913390),(850,3514649),(851,3547417),(852,11363433064927097757716),(853,3318043),(854,3350811),(855,3416349),(856,3547421),(858,3219749),(859,3252517),(860,4612231007314452848660),(862,3350821),(864,3252519),(865,3285287),(869,3579082725450735730696),(870,163279154626568),(871,2695465),(872,3547433),(873,216060075294796),(874,37480242601799905253621788),(875,14361501719),(876,222657145061452),(877,1265540635704983572),(878,3350572),(880,180871340670984),(881,1391681011582730300),(884,3547445),(885,1031445275242373253),(889,3547447),(891,558479892388610076),(892,76171514145718916993065096),(898,3547457),(899,3187015),(901,3252549),(902,13578452015094321250382),(903,3318085),(905,3252551),(908,3285319),(909,3318087),(910,67797524113811792242408695652181139462),(913,3023177),(914,3481929),(915,2941257),(917,3285359),(918,224307217989731),(919,3481969),(920,222108194734179),(921,1878068121400131634),(922,224308694573146),(925,1261048029516038149),(926,120960573808661),(928,32644723786275777512284196),(930,31133566489239492302766102),(932,3449175),(934,170427859386390),(943,3318111),(944,107605761626495690282967060),(950,309517654545131344502293340220),(951,8120664112),(953,15385039458423552778281),(954,959377234770149510),(955,959382732597141638),(956,9335065928324669931654),(958,15385147562959034818628),(959,3449189),(960,3481957),(963,3800484181232660586504),(965,4058770141607283261478),(966,3481959),(969,37480722248671019093557292),(973,562996688168853533),(974,138548934582325),(976,3006508),(980,3023201),(981,1540278906820018195),(984,1860053722890649650),(985,762589200042641521514769448966),(986,93089501958330263856644102),(987,564561413225786108994502443156),(990,563017031751532604),(991,1337628469735735332),(995,68726255165481),(996,11843372695856515293204),(997,562996686222655517),(998,563005482785480745),(1000,16980582632),(1001,123710025187532),(1006,15101321420),(1062,689132662241525788),(1063,23689920553),(1097,12618036868861838114889),(1098,12618036870511105556559),(1099,2892073),(1100,2892057),(1101,117112081981461),(1102,1540282755446382614),(1103,114860497212369227316109380),(1104,69823140833611887920095368),(1105,110511187443849),(1106,3416421),(1107,3023205),(1108,1265563178176659478),(1109,3468379737509561810952),(1110,1387155418501259289),(1111,118211594543302),(1112,3383639),(1113,2810185),(1114,13209264929290070573078),(1115,3383607),(1116,3416445),(1117,563003284903239740),(1118,37783433354953239219109968),(1119,4612235516962065334364),(1120,1878069772278399068),(1121,153937466564628),(1122,71636714075510014758789289),(1123,140753462083795),(1124,66498963579883003948712076),(1125,3468379745755899019284),(1126,1860038328989302806),(1127,959353042293014660),(1128,990909030104014982),(1129,9445872506202152935572),(1130,140754468831452),(1131,1531274456680013844),(1132,122060220809366),(1133,6936791021115222950025),(1134,959382182840926341),(1135,959382182841196677),(1136,3121521),(1137,4612235518062315143248),(1138,11363464594523139842073),(1139,1387137825643929625),(1140,1387154318519672857),(1141,139104932954332),(1142,1711436586065690677),(1143,1153060609405583580),(1144,1612349146651205702),(1145,990909030104211609),(1146,1153058407294894249),(1147,1153058407294771353),(1148,2810197),(1149,3121473),(1150,427891448395448396),(1151,140754468700348),(1152,2892119),(1153,833250051756556328),(1154,1139534415548293293),(1155,140754468913263),(1156,139104932913353),(1157,8264699857353216622664),(1158,3121461),(1159,2941271),(1160,13134536690778379984932),(1161,3416405),(1163,8596867351469420511256),(1164,8707894651363880632489),(1165,3448953),(1166,1544788004811014224),(1167,74357498236005668642955430),(1168,3514721),(1169,176478126571600),(1170,176478126587984),(1171,2629941),(1172,1932097572764876880),(1173,1873550777609060432),(1174,1040449725517078678),(1175,3449173),(1176,1589803657367797780),(1177,1013427028241260745),(1178,139104932954300),(1179,8302003219252859027591),(1180,139103322210492),(1181,1139527817807241364),(1182,1112492474403037332),(1183,990909029768831124),(1184,169328347742228),(1185,911230263721344474257608540208),(1186,3023207),(1187,196270073970736),(1188,66526963794000),(1189,49483258363948),(1190,140754200223928),(1191,846777897163399315),(1192,117110136283270),(1193,1121531560635736217),(1194,968384434159108228),(1195,3088693),(1196,2531449),(1197,66524010545172),(1198,120960709206164),(1199,9445872513899875238061),(1200,9445872513898734067869),(1201,121510330744989),(1202,1044947826982305928),(1203,3416373),(1204,1387176309222187028),(1205,1153060607526084765),(1206,1535756613347213332),(1207,25692699239112873404039188),(1208,3136315825087020564500),(1209,2924885),(1210,30528992889958886600376340),(1211,7674777890300112208007),(1212,959379434061930643),(1213,270245118056202276),(1214,3579082728199984545812),(1215,66498779274588898083504276),(1216,3514709),(1217,1139547611433074872),(1218,139104932921528),(1219,88521223381088),(1220,1153060607593250925),(1221,3449209),(1222,9445872513899271258316),(1223,544986138285875220),(1224,3383655),(1225,563006585048571945),(1226,1139534415481462938),(1227,1153060609606516829),(1228,1531270607113969684),(1229,3309612),(1230,16711950520),(1231,139103322153148),(1232,9445872513899069612189),(1233,981901830849675412),(1234,1261037034399662085),(1235,4612231000717047078932),(1236,118207768879236),(1237,84122774044758),(1238,15790975927630359339028),(1239,1121527164670107874),(1240,227052506890262),(1241,1771072099553237975048),(1242,3579091736498281168918),(1243,815249949046530182),(1244,1612476689999912967),(1245,1391681012522254396),(1246,454896551270359060),(1247,4612140935322240884796),(1248,10920927384338228887560),(1249,9076816019291618558130),(1250,117111142907997),(1251,959379434061930644),(1252,7268863942938726662278),(1253,117108257235078),(1254,7416311777694326096017),(1255,21475328041),(1256,1044949476249731081),(1257,1873566171241513008),(1258,17249017952),(1259,118211795779732),(1260,562996686222671901),(1261,9076843046387410083975),(1262,3726512548007385571366),(1263,21475328017),(1264,7416419867934143488133),(1265,138554371514540),(1266,8560320698775009566884),(1267,9076816018191502762162),(1268,77380587575316034992365765),(1269,9187586561771119640728),(1270,175930249445405),(1271,175925417607197),(1272,3449161),(1273,3579082725450735730756),(1274,3579091732649990471688),(1275,1153060609338491102),(1276,900803498021822473),(1277,3320765255821304053764),(1278,24190463819780),(1279,9298203974172413624516),(1280,3449129),(1281,436900845800964164),(1282,164713282765313819352722303107292008357906),(1283,1878069772278267964),(1284,1589839396126556220),(1285,4612235510914415722556),(1286,76170886956420413016080517),(1287,169328817643556),(1288,178676679950412),(1289,114861087508179586625536036),(1290,2793801),(1291,9335097462319832735940),(1292,9335097462319832735908),(1293,9335160511064274591891),(1294,139100905914525),(1295,13825794191),(1296,13134545706772720951337),(1297,9445872501804106424468),(1298,5497566633712541106244),(1299,1603340847750471748),(1300,13909331475868269846596),(1301,1135011022027194523),(1302,9445872501804441968788),(1303,3121495),(1304,3514711),(1305,3210102802481169088534),(1306,3579091739247999860806),(1307,1860038328989663302),(1308,10920927384338698674214),(1309,562997787881807901),(1310,619044377361683515976782069830),(1311,12544222866021097578525),(1312,140754200363239),(1313,10920801280799883444249),(1314,4612172460519632535612),(1315,1387177410411536409),(1316,1387177408264028180),(1317,1540282755446382662),(1318,1026938371174146134),(1319,193520556802121),(1320,1477234008990990404),(1321,4612235510914550038588),(1322,1612349146651058246),(1323,16845750444),(1324,563017030878797872),(1325,162730472685576),(1326,3578997151558109806600),(1327,1044945623596015685),(1328,208915598884909),(1329,1711436586065240109),(1330,3514697),(1331,24181209932205710035435528),(1332,1711436586065633340),(1333,1130504673687732372),(1334,12101424440460527869977),(1335,153941761531912),(1336,12544240884268099321929),(1337,810733700538114069),(1338,871579912770928300139842642012),(1339,14056873898312282554441),(1340,114860497212360430753120276),(1341,15237506057473788264470),(1342,563003285439946777),(1343,218254266122244),(1344,4612100396326377136148),(1345,963880277930328145),(1346,563000536660877337),(1347,1711436586065633372),(1348,1535796200598184028),(1349,1603350193599430724),(1350,1711471770639220828),(1351,1026930674592751688),(1352,1878034033519509524),(1353,12101392913613734617113),(1354,8412616116498780954676),(1355,153941761531924),(1356,1531305793096949828),(1357,6641476438213530296372),(1358,109413085282471),(1359,3800227460110377697284),(1360,1040433780048076967),(1361,1477234008990990344),(1362,12101501001654193168409),(1363,3244076),(1364,4612140935321771122724),(1365,1157562008733712484),(1366,1873541430350757956),(1367,1067469673342738564),(1368,2693422806890302218244),(1369,3579082725450735714312),(1370,114861087508179586625601596),(1371,1153058409375146137),(1372,9335174022962265686188),(1373,217709342736460),(1374,12987985061900918005828),(1375,114860497212369227316109332),(1376,9076766473640080891927),(1377,103915996954781),(1378,563009333223718960),(1379,15385147558010427047996),(1380,486442092244631600),(1381,3394583760612538630164),(1382,17249017980),(1383,3726679202636424093766),(1384,12544348966810663755796),(1385,8560320698774472466596),(1386,2531609),(1387,1607829052335898692),(1388,1333121018595975206),(1389,15827761325539773194310),(1390,7379400237759766667285),(1391,828761849185280148),(1392,1108007568553975958),(1393,3578997151558109700116),(1394,109960827248721),(1395,66497856775238581375606917),(1396,1040453574143418569),(1397,9335097462319832473764),(1398,2793753),(1399,12544222866021097775172),(1400,12544222866021097381908),(1401,2810165),(1402,3481897),(1403,1771072098453726330888),(1404,1585320401457291293),(1405,1711436584052031539),(1406,8560320698775009263749),(1407,544968543817842708),(1408,15385147558008749203476),(1409,1121523316177813670),(1410,8523413684433733386406),(1411,30528771538038851413549064),(1412,37782916823603376103587876),(1413,37783433323421443348201508),(1414,9076811512392852299974),(1415,1108009218089869510),(1416,107606942186582415551791124),(1417,900799093062967305),(1418,828761847171096613),(1419,1062975421308764229),(1420,1121531562515046584),(1421,33249260460539738727956502),(1422,32644723813290777401393160),(1423,66497856833789775383339156),(1424,15237474527328594370598),(1425,66524480446484),(1426,1823973793681547270),(1427,31133234447846165530722324),(1428,1612356293946564678),(1429,9445746396615486808224),(1430,1535786853340037188),(1431,68727597301805),(1432,9076838540034976899143),(1433,9076838540031285583911),(1434,136904701681848),(1435,6936804533563037032601),(1436,6896653167013176954001666823831620),(1437,7221171720671603680784827072421956),(1438,3088727),(1439,4464575988282216226838),(1440,544987237797478422),(1441,544987237797502998),(1442,846777897162416149),(1443,1035945576267300947),(1444,959382182505652377),(1445,1022420481855627428),(1446,1044962122311188646),(1447,12101951365465422241817),(1448,1477220814515478536),(1449,1022418282630906004),(1450,968391031027835033),(1451,9445800442560800989344),(1452,123709488152726),(1453,8449626707038779580580),(1454,12101424440460393652241),(1455,13208364209365737611302),(1456,1711436586065502237),(1457,1135011021691650204),(1458,1612349146651205673),(1459,8560329696077853819015),(1460,123709488251030),(1461,137455464071279),(1462,1657393389127671825),(1463,1612345298226036774),(1464,13208332683068834390054),(1465,6494006103054195196039),(1466,911230263721344437423969009705),(1467,959382179284066437),(1468,1441290429693820969),(1469,1135033560404377661),(1470,1135017067729715261),(1471,30226466255621554296102916),(1472,37782953658532082641051652),(1473,137454927200471),(1474,66524010643485),(1475,107598124629407132618727460),(1476,8486403092793753395252),(1477,140754468913374),(1478,14647106647829904506884),(1479,119998505593084561550655492),(1480,98966516506685),(1481,117112149426308),(1482,633901773896644841369205645522),(1483,1139536065151541458),(1484,21476384816),(1485,7647013178574725871260090027810886),(1486,14315051745353585434628),(1487,25390246441303524251942918),(1488,563005485268566057),(1489,15385147566807594008612),(1490,3136320334185749331972),(1491,15384967400829514850324),(1492,1585320400853213213),(1493,1477234008990973960),(1494,1585335794821480533),(1495,3579051200253008257049),(1496,3394583752915957235732),(1497,139104932700348),(1498,218254736023556),(1499,130307430383781),(1500,99135643833552435346219033),(1501,224306882363473),(1502,1711543788650594349),(1503,1261023840260128773),(1505,1950085029682159624),(1506,222108798730318),(1507,1842126184926879752),(1508,15385147562958699274317),(1509,66526963810396),(1510,544961945942671368),(1511,544961945942654984),(1512,1531277205727518788),(1513,140754468716759),(1514,911213333151293993680575471624),(1515,122609976590540),(1516,15385147566807594008644),(1517,1333140809469730852),(1518,1139527817807437981),(1519,990909030104211589),(1520,1612345298024710185),(1521,1612345298226036777),(1522,7674750867053080666247),(1523,118211594543305),(1524,1139527817807634633),(1525,1396143375027191815),(1526,77682044239939851425226918),(1527,8120664081),(1528,539803519761609985081052635269),(1529,193520556802125),(1530,1657384042876239951),(1531,1261048030589820950),(1532,1585335794821406800),(1533,923348437818286213),(1534,15385147562959034818596),(1535,120960574963733),(1536,14021128846212858519629),(1537,1612345298024325127),(1538,1261054627659587589),(1539,563016480653590596),(1540,544994935452770340),(1541,1657368648639635497),(1542,13208332681420103868489),(1543,13209454080476299665487),(1544,66522131365896),(1545,66522131382280),(1546,11953868506667541897220),(1547,1603340847884836932),(1548,1603336998922854436),(1549,2515249074903823188992562502352900),(1550,9445872501803636400285),(1551,107606942186589563183054925),(1552,66522131382292),(1553,9076870067985376272585),(1554,1612345298225651719),(1555,10330541512984105263126),(1556,990910129817288852),(1557,881490688558824548731148017732),(1558,13134644785964523036708),(1559,14021128846212858257453),(1560,25389360799404313821626372),(1561,13134644785966536564809),(1562,51513589113277368710220594044226174997),(1563,9298285049411402465502),(1564,10920927381589449711621),(1565,1040449725718405270),(1566,169876224393236),(1567,544975691784421384),(1568,544979540276445192),(1569,8117535783463230546077),(1570,7139648368661623969391207115800582),(1571,114852565004322343515291685),(1572,139103053717532),(1573,76170591758968490734878868),(1574,1108007568553951303),(1575,14021056788617746849869),(1576,562983489733967876),(1577,194065480204296),(1578,309521583517129085898803355669),(1579,9076798001594171441302),(1580,1531274456948449348),(1581,1265555480655724552),(1582,4612140935871996657717),(1583,4612140935871527002189),(1584,1612345298226110505),(1585,8412674679794329354372),(1586,1026937826452086931),(1587,3579091732647842619400),(1588,9076798001593969737874),(1589,1477288984572379144),(1590,13134568224770857738281),(1591,2941239),(1592,10367398970685036765209),(1593,139104932839639),(1594,1657393389127729200),(1595,1585335794821341201),(1596,1585335794821480477),(1597,1130504673687797908),(1598,9076798001593969074199),(1599,3579091732646768836616),(1600,1878060425020194884),(1601,981902929958609095),(1602,968391031363379333),(1603,1044947826981871749),(1604,1711436585126035547),(1605,8389361709),(1606,1067478469435760772),(1607,1040453574143320214),(1608,8560226109437932347527),(1609,8560257638483815964807),(1610,74357498236005667501834374),(1611,70125962606845551457730696),(1612,70126110207823587592184006),(1613,1607835650211070020),(1614,959382182505652371),(1615,1396172512689307655),(1616,93695551274617117509566468),(1617,109957941469253),(1618,1825632291587963895034968969199622),(1619,175930249420817),(1620,1711498158918041660),(1621,14698602694),(1622,881501563282706316697627066372),(1623,3407993),(1624,12544240884268098854917),(1625,563016480049487932),(1626,1076486768202145926),(1627,1076488417469587590),(1628,1013431426489106636),(1629,123709890928846),(1630,3088737),(1631,7859218307238809895077),(1632,1585320401457192977),(1633,6936791021115223023769),(1634,9445746397715132653728),(1635,1139547611433017528),(1636,7416419879479216906373),(1637,5192923331458787924176897119510676),(1638,633901773896644844117984641221),(1639,14021128846212858413116),(1640,633900867054688160109261545606),(1641,12101519022649973981192),(1642,40878426356972696075192227474720342164),(1643,9297915671219567656989),(1644,14021128846212858413109),(1645,3579091739247999860758),(1646,66526963810384),(1647,66526963810377),(1648,131407277514926),(1649,1657384043010195473),(1650,905307647540011140),(1651,9187514494832574906515),(1652,1612345298024783945),(1653,202866405638224),(1654,495449291499372592),(1655,1049447026616762533),(1656,828750302635262087),(1657,70126147029240945290018964),(1658,202315307458601),(1659,564565040003244952883033219204),(1660,68915560935102388437680260),(1661,1153058409375654072),(1662,1121526065091354820),(1663,1108003720128938134),(1664,1121527164602982497),(1665,1842020078028251140),(1666,6936816844380297962602180143947780),(1667,1603350193733673028),(1668,1544791303614152742),(1669,8560329699926614810820),(1670,120960709206212),(1671,140754468937950),(1672,77380439983340797851664537),(1673,31133566480230643780583444),(1674,1031445275242807497),(1675,202324166164528),(1676,9445872506202488479932),(1677,32644723813297375276466196),(1678,1603340847884836900),(1679,3579091739248268337174),(1680,563003285842878486),(1681,1540278906820018201),(1682,544983389372465174),(1683,544983389171138585),(1684,2924665),(1685,9224480049372071608498),(1686,169328817643540),(1687,120960574963845),(1688,1135037410910355612),(1689,544986138151632964),(1690,238045945315348),(1691,1261037034668236822),(1692,12544222866020157857817),(1693,990909029500035205),(1694,1044962122311262409),(1695,8449455562006065258644),(1696,8781695141208057897161),(1697,140753462108367),(1698,1387155418031472669),(1699,1040449725517054102),(1700,70126147096801536703266948),(1701,7416419872881677353108),(1702,9445872502353392214173),(1703,1031441426750709908),(1704,8560329699926145007752),(1705,9335178530960543547549),(1706,32644723813277031559643172),(1707,9335178538108174377117),(1708,2924853),(1709,1108003719927685270),(1710,1121518367436087446),(1711,1544794052594778180),(1712,1139528917520588948),(1713,16980582622),(1714,140754200355017),(1715,117112082899092),(1716,30528992813381748808515604),(1717,4612140935322240884789),(1718,127008023134415),(1719,1121514519011123350),(1720,187473242849353),(1721,9187518998432538239112),(1722,1612420065151172678),(1723,2924865),(1724,140754200355045),(1725,1013427027905642644),(1726,17181909224),(1727,16712007905),(1728,1108007568553951367),(1729,130307430326444),(1730,1121518367436087431),(1731,9187519004480523280552),(1732,1108003719927357575),(1733,71637304344289428509073540),(1734,26297162171447533184950280),(1735,26297162171447533185081369),(1736,1153058410315178185),(1737,1261048029516054545),(1738,140754267611358),(1739,1387190602873348146),(1740,1139528917520589001),(1741,1139527817807241369),(1742,120410818699412),(1743,8560329707622726180999),(1744,138003609215111),(1745,77380587633858428141805723),(1746,8302034753246612496544),(1747,1031445275242733716),(1748,8449599694788474871961),(1749,120960574455955),(1750,16913375373),(1751,8120664105),(1752,1031441426146295955),(1753,1044962122512498852),(1754,720660062951104521),(1755,1013430877135978650),(1756,17181581519),(1757,1153060607123661005),(1758,7674750867053080682629),(1759,175930249388061),(1760,202317522083857),(1761,138554371571901),(1762,1108007568822427783),(1763,1121531562649125033),(1764,202317522141225),(1765,1711436585126035509),(1766,1040449724912705683),(1767,9187519006129790722216),(1768,8560320691627848442054),(1769,1062977070777794597),(1770,8560329696078257004680),(1771,64987400661665223802036359),(1772,609136020754357694537387278470),(1773,70126220762165797121491079),(1775,990910129817165977),(1776,1031445275377049801),(1777,1108007568822427798),(1778,1031441426146336915),(1779,7416419867933875028103),(1780,68727597342768),(1781,68727597342761),(1782,16980582584),(1783,8458606640825314068308624958464037),(1784,1139534415078768836),(1785,139104060448988),(1786,139104060448981),(1787,7859141737249454194841),(1788,544991083806138388),(1789,7416419872882147139734),(1790,122405215083602288457072644),(1791,12101455965657785245703),(1792,7859249834636969386117),(1793,8301958157414907936913),(1794,93693595892720407729455108),(1795,8449455565305607004329),(1796,1071984270166999238),(1797,1837528577726980174),(1798,71335183677961894102401192),(1799,114860054490519153861533766),(1800,1842018980395655174),(1801,15385147560759206117436),(1802,959366236768223379),(1803,1013429776953229513),(1804,123709689569481),(1805,102266997989525),(1806,93089501958330262447243268),(1807,11363613230904304435253),(1808,767553050712384809165394165764),(1809,15385147558008279416877),(1810,16040902799),(1811,1697904893777821703),(1812,12027736547755672788998),(1813,13134644787066249322537),(1814,423386199433093140),(1815,4612235510914550038557),(1816,13134536697925339783204),(1817,1540353673946349590),(1818,1603411766250586148),(1819,950360688592978068),(1820,9335097462319832539309),(1821,136351858229289),(1822,1031442526463664276),(1823,3431477246561202905094),(1824,111234163051921928396480529),(1825,136904768757944),(1826,1153058410314768537),(1827,9187523500931043066009),(1828,1585320401322975249),(1829,1585320401323008069),(1830,1076477972109123718),(1831,4990047236500344315685013342699654),(1832,8744801638765309755528),(1833,8560320698774741164228),(1834,15906668685),(1835,193520556744781),(1836,1044945619904946245),(1837,544968543817842724),(1838,7416352313939464470676),(1839,1153045214430617760),(1840,105181121517887267174752284),(1841,563003285439946772),(1842,1139534415213011092),(1843,911230263721344474257608540221),(1844,9224493560170953719986),(1845,1878069770868924493),(1846,1837521980522930254),(1847,71637267518359673010102420),(1848,108209781791927237704228900),(1849,29319919527919615061131334),(1850,26576003173),(1851,11363649242107861958661),(1852,1139545961628704990),(1853,1153060606586691772),(1854,1265559329550417945),(1855,9445746396615218036881),(1856,29319882602901320300142598),(1857,10773389486384832880644),(1858,56494238584414953737772551930726752262),(1859,1540278906014343187),(1860,12618036865012607426579),(1861,13208364209366475923529),(1862,13208364209366677250121),(1863,1261055726097432584),(1864,12617996332616565071891),(1865,130307430424748),(1866,29017724957491953632591876),(1867,432397797070323788),(1868,12618036865013211799574),(1869,1603336999258398788),(1870,1603336998251765833),(1871,990909030104211590),(1872,999919528229519510),(1873,170430141087763),(1874,1032479776197290038313175105542),(1875,15717068780756244143063044),(1876,6678482550991350866070),(1877,103375259033023050030850056),(1879,7932928713543084351635),(1880,1044962120431952038),(1881,1139547611433124062),(1882,3209967671400791711748),(1883,1013428127752831126),(1884,756671263690891289),(1885,911161349673182041492402323532),(1886,1711436586065559597),(1887,8191322730618124664967),(1888,1040455223679312073),(1889,30830486416546749686530052),(1890,9445872513898734256301),(1891,193520556818509),(1892,1121524411662123108),(1893,1540314091997552722),(1894,3763315956463528099844),(1895,191870819483724),(1896,307037240588872628475169177628),(1897,21761550277852453192908804),(1898,21762140573662811898560516),(1899,30224768984008543076139012),(1900,1657385142522028080),(1901,222122824138793),(1902,12101501009351378804804),(1903,247617327628980477460902092804),(1904,1697917539570728982),(1905,11363649242107862130708),(1906,4612176966318148927532),(1907,954848886466486293),(1908,8744747577974843482260),(1909,29017651170518961356374044),(1910,6247229764068414440926157362839558),(1911,26575609909),(1912,103915929854108),(1913,8560329705974398263431),(1914,15717068780757343856017412),(1915,1783478785128718412),(1916,222854899623056136557652131844),(1917,990909029500002437),(1918,169334790332452),(1919,10920927384338698674184),(1920,9076870068535266394247),(1921,30830929165428868883472390),(1922,828750302635253896),(1923,66526963793937),(1924,1062975421307985957),(1925,1121522215726686392),(1926,75264118773201901591314632),(1927,563009882845462604),(1928,1333122117772058632),(1929,13245226167367962869833),(1930,12101528030949210136644),(1931,140754267521255),(1932,1860038328989302809),(1933,10920688686960707051537),(1934,12618969110132251762695),(1935,1540282755446358035),(1936,7933059319581075726472),(1937,28715308994614063085436932),(1938,1886474566522255916040699057848324),(1939,1139534415213011077),(1940,10773132750418941878293),(1941,1603336999258267693),(1942,8560226109437932413073),(1943,107598198429891477224464425),(1944,2400300),(1945,234211372563734532),(1946,1711436585126027349),(1947,7708117872316008457067274237943812),(1948,1112492474403037348),(1949,10920801280799883427865),(1950,119696643086575927049191500),(1951,1441181021038223381),(1952,7859159753297432559769),(1953,136904768397465),(1954,16712007864),(1955,1914089222039158852),(1956,68916889244808478203641988),(1957,108211478923908318638039113),(1958,1531274456680013892),(1959,15384967400829514850329),(1960,32644723813294625893433412),(1961,77380476948892589106053326),(1962,59930162446414),(1963,11363649245956354228265),(1964,12544240880419607224340),(1965,1787969185918410761),(1966,767553956152370923124220403716),(1967,93695551288131216201687061),(1968,24190933721092),(1969,153933305774099),(1970,25389988096791959916683270),(1971,30226244885681618611650564),(1972,1585320401323122775),(1973,122416947568664268477972484),(1974,1531292598890307652),(1975,139103321948317),(1976,886396201584064468142017101828),(1977,1333121018059104264),(1978,10330568541175852195848),(1979,13134536697925339521029),(1980,13208332683068834127879),(1981,12987985061900783788040),(1982,12101424440460393652249),(1983,8302034753246343725201),(1984,198180926210064388),(1985,202317387923497),(1986,1711436585126060123),(1987,1837662170403053662),(1988,32644723813294626161893446),(1989,1657385141380980781),(1990,202317522141229),(1991,1585320400853270605),(1992,1787968085936906244),(1993,459391353932275718),(1994,1012728654807325541368062066694),(1996,76171551124786456274141406),(1997,108203325431501441643225095),(1998,175930249486377),(2000,3579096240098244132908),(2001,1787976882365546500),(2002,12544200348022356475909),(2003,12545173132139743846429),(2004,15976758422209103831069),(2005,14647097629632178044934),(2006,222108127141925),(2007,6937391252185303855909118815682566),(2008,807226369888206533188024401961),(2009,202316515500080),(2011,98530332314965985013850118),(2013,1842020077893992452),(2014,139104731537630),(2016,1012738319093439253095324467204),(2019,15237452008780970213426),(2021,12839492374438441771036),(2022,5608368697541545656344),(2023,1261055727171215367),(2024,563016479982395452),(2025,10920688686960572833809),(2028,462804790268966318773661319349645105741828),(2029,6287802019984151645880814139392004),(2030,36573585139582631248338964),(2032,866661394199545996824520835094),(2033,544987237797503001),(2034,66526292156436),(2035,1333091880732368901),(2036,1010261834146143828061303980105),(2037,162730472546309),(2038,1139534415548293277),(2039,68623910548802346643911798863635734578),(2040,6937425968304082457275573987360788),(2041,29017724957488105341894660),(2043,732891636823281217303117709316),(2044,98961750958101),(2045,123705863905296),(2047,202317387915335),(2048,14020088496555383365692),(2049,1387137825308483604),(2050,462804790268961367013504177828545509244932),(2051,1783494178157273166),(2053,6896266878942124277306173086023684),(2056,1783594780786573348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751906,get4 s2751906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6622c83cd1d2d 0x22c40bf84191d6a 0x31541b385f10f72 0x129c0fb80c908e2) (w 0x1f143688feb0442 0xb5c4cd42218be2 0x1c1433583679db6 0x1b443e18a650076)) (q (w 0x116409b817f0f8a 0x11dc21c8e97079a 0x88421b84a70d72 0x22c406487bb1226) (w 0x10640fb85f10f72 0x5c15982008e2f 0xf3422c8717003e 0x22c43e286d11d2e))) (q (q (w 0x1ae423b84390f72 0x244c20c8437094e 0x32411085f10f76 0xec622420183ee) (w 0x10dc21a83a101d6 0x5fc20c849f0a06 0x1eec48987c50da2 0x248453287b91162)) (q (w 0x137426f85f10f86 0x7dc10083650192 0x28140638fee8443 0x1ee4458845916fe) (w 0x10d4110801d1d6a 0x1eec4898419086e 0xd9406484dd09be 0x7dc100817f0be2)))) (q (q (q (w 0x244c20c843519ea 0x17c43e0872f0f76 0x7842cf8eba8d73 0x3e5238bc6d90f3e) (w 0x1c5c61a84390076 0x13dc24d8e6d0d36 0x137c26e82210d72 0x2994397820106ca)) (q (w 0x1bcc36889131162 0x1eec3dc87c30f82 0x32420c85f10f8a 0xee0fb82c502fe) (w 0x2e8c100cb150c4d 0xd961e6894a8443 0xabc77a86b988b2 0x3f4431385250b1a))) (q (q (w 0x7dc162817f0192 0x39ac45c87c50da2 0x10d418887b91162 0x10642f587bb1226) (w 0x31c75347178076 0x149428f82af0f62 0x245645884791f0a 0x1ae2502c2d70db9)) (q (w 0x1a0434946b9818a 0x1ae45d1c103162b 0x1c5c18882d7122a 0xb1420c898f086a) (w 0x1f14368817f0192 0x1eec73588b91226 0x17c43dc88b10076 0x160429746b983ee))))) (q (q (q (q (w 0x252c0d98c2c8e2f 0x7841e68f030612 0xc09b8ea308b2 0x22943e286f30832) (w 0x1ee445887bb1cd6 0x324238803b0bda 0x1634553491583ee 0xb843124bc194fe)) (q (w 0x2f0429489fd0b72 0x22943e286d1055e 0x1ee445887bb1172 0x3f416c8c470bda) (w 0x10dc21a86b901d6 0x1eec45c89130832 0x2f02312c03b0bda 0x1f143688525055e))) (q (q (w 0x1ae62f687b91162 0x14a42dc8c510c41 0x22943e286d1055e 0x1ee445887bb1172) (w 0x4e434c4bc18bda 0x1ae45e081b313fa 0x1eec73584190622 0xec2f687b91162)) (q (w 0x7dc0648471093a 0xea34cc625122a 0xb5c5d146b98b02 0x10e435c8ab50cea) (w 0x189425589150d32 0x7dc0bf82c50832 0x1eec45c88a51226 0x3eba0bfc03b0bda)))) (q (q (q (w 0xb1600181371fb6 0xb1453f8fad055d 0x137477b86d90e26 0x1f1436886f309be) (w 0xabe2f687b91162 0x3f6a162ce3f0871 0x31847bc8c1f1eee 0x1f1437984190a2a)) (q (w 0x26443dd88a51226 0x189601d85ed0f72 0x18e41e08ee90b2d 0xc3c1574675833e) (w 0x106453884350622 0x1eec489803b0192 0x3722157c1f70be2 0x126c36c879f0b3e))) (q (q (w 0x137431282af09ee 0x1f0439780c909be 0x165a157c1f70be2 0x241428486330812) (w 0x20da312c6550c12 0xabc417417f82fe 0xbbc3048674855f 0x1a664d0880e8ceb)) (q (w 0x2d9435cc59b0c99 0x178c5c5491589b6 0x195448a883316cb 0x1ee44c880c909b6) (w 0x17c4157803b02fe 0x3ae43fd403b83ee 0x8cc0e040c98076 0x22e42c08bfd0c4e)))))) (q (q (q (q (q (w 0x88645c822082ff 0x1eea157c2870c4d 0x8862c085eb0442 0x5fa48ac2731c4d) (w 0x22e42c08bfd055e 0x3a5c1e48bf482ff 0xdb2157c5811f0a 0x38425e0c3cd0792)) (q (w 0x395c76f4bf5922a 0x17ac3e189211292 0x30b67118eec983f 0x16e423c8c0d1d2d) (w 0xe3c1c884e0986b 0x31461878ef6988f 0x1fe262ac5cd1715 0x10645fa4cf59ff2))) (q (q (w 0x37765de899a97eb 0x2092753c09d0061 0xe422c4ead8076 0x39c681814f0cde) (w 0x377441b4eb98832 0x1eec45c87c50e0a 0x137426f86d90bd6 0x7342ba8cf29dbf)) (q (w 0x3b7a679c88b10ce 0x10d43e189211c96 0x10642f587bb1226 0x3b7e2de82889c97) (w 0x252475c83a10729 0x1ee445887c50d4e 0x1eec4898435003a 0x3de64c784190bd6)))) (q (q (q (w 0x3e561e68d230ff1 0x1ee44588e4b1d2e 0x3a927cbc4190bd6 0x39c0a784191e3a) (w 0x188c16c8eb50ff2 0x1f1435386f30502 0x743dc88b11172 0x17ac3dd8913086a)) (q (w 0x3e5c23c898f0832 0x1fa27cbc8371d4b 0x19ac6ee4f9f811e 0x116406281391f5b) (w 0x22e43e28705079a 0x10d400e87b91162 0x10642f587bb1226 0x1b743964faf931e))) (q (q (w 0x3a8c399851f0a86 0x3ad422c8ba3018e 0x3e147e88ebd05b2 0x392c7d78e9708f2) (w 0x22e43e286f30502 0x10d400e87b91162 0x10642f587bb1226 0x3e5c41b8147131e)) (q (w 0x13843af8ddc8a3f 0xe3e1c8838f1172 0xc3c18080e119e6 0x106448984350606) (w 0x2e8c1c788489747 0x1c14725803b0a3e 0x263c2f587bb0f8a 0x1ee44588f949747))))) (q (q (q (q (w 0x3ab2679c4190bd6 0x3a965d18ea5056e 0x3af615485d70a75 0x1c14725838f1d49) (w 0xe3e2f587bb0f8a 0x3fca6d9c5691b65 0x14ec28c888f0686 0x222c43381cd0aea)) (q (w 0x147c1c8830f0606 0xadc40680e71a46 0x745d1838f1092 0x244c45884350602) (w 0x17ac4c787bb0f72 0xe3e725803b0832 0x388c14485251dd9 0x24541398dcb05a6))) (q (q (w 0x22e43e286e901da 0x1eec4898435086e 0xec41383918832 0x12c228fc38f0bd6) (w 0x3974327851d0566 0xf341e884590256 0x212445884191d2e 0x12c63b18c470076)) (q (w 0x114c15a854303cd 0x3bb4116876e9747 0x266a752c2730512 0x14747528f95859e) (w 0x11640958e5d0c9e 0x12c423c87331746 0x208c33581a30d8a 0x2fd448a8273101a)))) (q (q (q (w 0x221407c80ff01da 0xec28f884910b2 0x1f1437486f31c96 0x7407087b91162) (w 0x1eec4898437086a 0xe3e20c838f0bd6 0x2142258c2d91021 0x188a28fc80501f2)) (q (w 0x39d42944e4b9dbe 0x29fc13882a7035e 0x106428a8f9b0e66 0x1ee44c887bb114a) (w 0x19545b24e758be2 0x137c26e8f7896cb 0xaa410783889ef3 0x39d4399827111b6))) (q (q (w 0x17c43dd84190a2a 0xe2413888da841f 0x2204761856f1c4e 0xbbc107885f0666) (w 0x32420c885f1036 0x1a62107c3330be2 0x11e410786998caa 0x182469183cd1d2e)) (q (w 0x29c43dc88b1071e 0x39c07980e11962 0x10d41878301086e 0x10642f887bb1226) (w 0x3af2107c7f91ef2 0x217c0e682ef0aea 0x39e246dc87f1036 0x16bc29d859b0b92))))))) (q (q (q (q (q (q (w 0x205440e8575039a 0xea446d86551342 0x136c74b822f0742 0x10dc07087c10e5e) (w 0x1eec48984350602 0xe3c30484190be2 0x1cc413887329963 0xcf419d82a90cd6)) (q (w 0x206c46d81cd05de 0x182423c869910fe 0x348c65884191a46 0x1ee44588f79071e) (w 0x39c079801d01c2 0x244c21a8301086e 0x1a6620c85f10f76 0x22c434c83cd1a45))) (q (q (w 0x83c3fc85f10f72 0x1cca064c0c90832 0x31c22c8ba30c0e 0x31e0818eb50006) (w 0x3cac3b7822d170d 0x311471385c11296 0x185401d80c701d6 0x1f143798281071e)) (q (w 0x24843dc88b1114a 0x1b644c7801d0f86 0x1b0434b84dd09be 0x244c21a830f1dee) (w 0x51c20c85eb0f76 0x137c60f41038192 0x244c21a801d09ba 0x263c20c85eb0f76)))) (q (q (q (w 0x181e19e8458841f 0x34fa081c103041d 0x14141c2420f85de 0x20a4312809501b2) (w 0x38428e882f056e 0x1edc41445058666 0x4ac417865518aa 0x147420c850508b2)) (q (w 0x3842f887b91162 0x40c1c784db056e 0x3241848ead0602 0x14542954103931e) (w 0x10640818d328a0b 0x189662a82a68207 0x18b429e4699839a 0x73469f869916a6))) (q (q (w 0x136c7568831056e 0x10dc21a830101c2 0x40c2f887bb1226 0x326064838f0832) (w 0x29cc3fb80ff0ff9 0x244c67a84368207 0x106406485f10f76 0x1b045fa80c68d33)) (q (w 0x3bdc36c83950d2e 0x1f1437987bb0832 0x137426f87b91162 0x1a5c18788308d2f) (w 0x7430a803b02ee 0x1eec4898437086a 0x1a640a384190be2 0xccc4504731871e))))) (q (q (q (q (w 0x3e6c1f3845910aa 0x31144a480950272 0x2fd40758839152a 0xec18783950d2e) (w 0x2644458838f0c2a 0xc043e189210f72 0x244c21b8435003a 0x106406485f10f76)) (q (w 0x137426f8699028e 0x214c7d3881c8d2f 0x1f1437487310d2e 0x3242f887bb1226) (w 0x147400e8c1e8d2f 0x10d426f84dd0d2e 0x17c43dd8913086e 0x68c1d546978832))) (q (q (w 0x1cc642883ab8caa 0x2a9a1d5c3ab1081 0x40423dbcfb304be 0x3a5c23c87330a46) (w 0x1cbc37482730f6e 0x1d8c6238a7f0f82 0x10d400e891517ea 0x1eec489843701da)) (q (w 0x1a5c2f887c50832 0x32426d87311062 0xe3e34b838f0d32 0xe3c41380ff101d) (w 0x17c43dd8913086e 0x209a1c7c4190192 0x4e430340c98192 0x1a5e4c3880e8c0f)))) (q (q (q (w 0x1ba401d8eef1d49 0x17c448a87c514fe 0x147406480ed0832 0x10dc21a801d071e) (w 0x10642f887bb1226 0x203c0d087e28193 0x23fa34cc3ff071f 0xeac4084731943a)) (q (w 0x1fe407b8eb88757 0x1ee445887c50d4e 0x32426f8e6d0bd6 0x68472087e28f6f) (w 0x236e40788a18c12 0x261e33a8d3f1049 0x203c07088db05de 0x123401d87b7106e))) (q (q (w 0x1f0c490849f093a 0x3242f587c10e5e 0x236e7ee880c8f6f 0xbbc4a1825f0db9) (w 0x236c3048fdd0fee 0x248427b849f093a 0x17ac3e0872f0f86 0x236e06484df1cda)) (q (w 0xbbc08b88a1130d 0x1edc46d8837101e 0x127c24e848d0076 0x1f0439787c31242) (w 0x349a3dbc0c90bd6 0x33cc74b48db8832 0x3242538471130f 0x3f042cf498f906e)))))) (q (q (q (q (q (w 0x10e439580f701ce 0xe9c3ae87630b5e 0x244c458872f0746 0x1ee43e086d509c2) (w 0x15fc2f583cd0f76 0xbbc7e6863911b6 0x11c4246841902ee 0x182430a87b70192)) (q (w 0x203c25489868e57 0x263c06484710e56 0xadc06c472b8f6e 0x19d246dc84910ce) (w 0x236c1d5880f041e 0x384063801306ea 0x244c4588a650872 0x1eec3dc87c30de6))) (q (q (w 0x1a5436185f10f8a 0xe9c3ac875d0ebe 0x3a5c27084a70746 0x123426d803b0832) (w 0x1a5c0a380c908e2 0x20a2063c72b0f6e 0x3640ae80571d56 0x1a5c08b8ead056e)) (q (w 0x1ee44588d250256 0xf342f587c314ca 0x1cac3db80c7101e 0x20cc159854c818f) (w 0x22c44c885e308b2 0x19542f887b91716 0xf444178419106e 0x12ac2548e97079a)))) (q (q (q (w 0x32423884db018e 0x7346d940c78f6e 0x83e35b900681b3 0x11c424e84a71d2d) (w 0x31e06388268757 0x20ba2a6c6550e61 0x32a34ac0c9093a 0x10e400f8a7f02d2)) (q (w 0x24541398bf5051a 0x1f1437487c30832 0x1ab635687bb1226 0x2aea361c28119e9) (w 0x137c736849b0d5a 0x324238849f0bd6 0x384421c472b818e 0x3a5c27083a70ec6))) (q (q (w 0x1ab43a9473188e2 0x11c43988fcb0eae 0x1eec4898419122a 0x1f143748d450d5b) (w 0x1a5439585ed04e6 0x70a34ac0c70192 0x97c776472b8d66 0xabe16982af1f66)) (q (w 0xaba30bc6171569 0x3a5c1e68459026e 0x324238803b094e 0x106448a869509ea) (w 0x22e43e286e904e6 0x1cbc3dc88b10f76 0x1ab406385ed0f82 0x17b434a84f50192))))) (q (q (q (q (w 0x148c0e142af818e 0x197439a86b30f62 0x5e416d80cb0cde 0x25041458439003e) (w 0x244c15780ff0956 0x1eec3dc87c30dd2 0x17b448a82730f8a 0x11c401d8419018e)) (q (w 0xc2415840c78192 0x31c7f187f88193 0x19bc291847482f3 0xb6e00f900b055f) (w 0xac419a80c91d09 0x256a064c49d0832 0x1ee4139843905b6 0xac62f687bb1226))) (q (q (w 0x10e41468e77055d 0x209c4508ea8855f 0x2f2c24e8837104a 0x1f0c49087c10e5e) (w 0x31c5a1812b0bd6 0x127c407803b02f2 0xac216dc0c71796 0x1f0c49081370726)) (q (w 0x1eec48980c9093a 0x22c422a8b43007a 0xb6c20c85eb0f72 0x18da064c0c71796) (w 0x48400642b185da 0x3f47d6410f821e 0x244c20c8437018a 0x1f1438287bb1172)))) (q (q (q (w 0x51c21b82830bd6 0x115401e87bb1226 0x10642f587b91162 0x158400642839686) (w 0x1f404780890fde 0xb6c5a8882885b7 0x10cc77a801b0e2e 0x352c255803d028e)) (q (w 0xb6e095815d00ae 0xb6c21c8ca51051 0xf409584191a96 0xb6e09b8495094e) (w 0x3ab416d8117101d 0x209216dc4ab0d2e 0x244c01d82db056e 0x1f0c53287bb114a))) (q (q (w 0x17ac3dc88b108aa 0x209c1418b430832 0x2d4c2b4853a8507 0x20a4538883085b7) (w 0x73416d88328727 0x106441483930676 0xc0441282b71a96 0x10dc21a845501c2)) (q (w 0x1eec3dc89131162 0x10645a1812b0be2 0x209c06381790076 0xcd465282c485b7) (w 0x203c41484a9092e 0x268415b84191a96 0x8ba162c6550c12 0x11d64078829092e)))))))) (q (q (q (q (q (q (q (w 0xe241c285751d25 0x10e41808475012a 0x18cc4d082c501c2 0x20dc3048655120a) (w 0x22c422a8333104a 0x4ac09b81391226 0x17c45a187bb0f72 0xa0c01d8419105e)) (q (w 0x123406380c902f2 0x402a141c82705b6 0x7c11786210a4a 0xa4421c85bd04ea) (w 0x8be7e884190516 0xb1616781bd0511 0xbfa16dc0c9105d 0x185c7768475845a))) (q (q (w 0x9cc1c882891c3e 0x1064169822f01da 0x1ba438287b90076 0x22e445289130f8a) (w 0x8be01e85f10f76 0x24e42af81eb1439 0x178c26585690a32 0x185e162899a8723)) (q (w 0x9cc41983911062 0x1ba441b88290676 0x40433583330f8a 0x209472e80ed007a) (w 0x384095803b045e 0x1ee445884550d2e 0x2d0c16d84190be2 0x32414180ff018e)))) (q (q (q (w 0xa0c07f880f02f2 0x7c1678ed68193 0x4dc4a0828b055e 0x32421b843904e6) (w 0x22c422a803d045e 0x1eec3dc86e91226 0xa0c2f88b430f8a 0xee063803b0832)) (q (w 0x32063c1e71d45 0x19bc7f440c9819a 0x5e607e80eb1c7e 0x8be0f4807d0429) (w 0x19ba141c30b1df1 0x3fc2157c0e701ee 0xdc216dc4390612 0x22c419e8459006a))) (q (q (w 0xe463e18a650f72 0x38407f869702b9 0x1ab611a82888d2b 0x3b40808a7f200d) (w 0x3b0a398c439086a 0xe8c1b647359ffe 0x15b4727855e8eaf 0x1d8e4878e988ebb)) (q (w 0x1ede28a8d5f1d31 0x36b401848a18b02 0x193c29548db8a7e 0x3cc40749879116) (w 0x2012539c7f9131f 0xe125a1c81b01e6 0x2daa18ec409063a 0x195c47a4b5189b6))))) (q (q (q (q (w 0x2e1e32988fe91eb 0x2baa5d1c56d19f5 0xec41a4bf58392 0x348c6138502983f) (w 0x34246914c27826a 0x30d661a8a4a988b 0x5e2623cd7114e1 0xbbc59b4c558c0e)) (q (w 0x32962c98228966f 0x1172575caeb0451 0x2d2c575445d8666 0x87c12582ed1c0e) (w 0x4dc1414aeb8436 0x29de53b86229963 0x3d1a544ca8914e1 0x29c4544873f0b72))) (q (q (w 0x33ce2558a898b02 0x3b92684c99d183d 0x29dc3b686050b1a 0x349608b82ab059a) (w 0x349e2b685a3135d 0x22c44c88c350f61 0xcec2938c358ef6 0x129c69388810a2a)) (q (w 0xc2420c85810eda 0x34943908edc9abf 0xc246af849d1c26 0x2b0c1668b530832) (w 0x45c15382710556 0x2202692cc1f1052 0x1ec411485151a4e 0xa9413885d704f2)))) (q (q (q (w 0x872703cb0b059a 0x15b40f5808f04d2 0x357c5b6851b0fda 0x8a210ec51d1586) (w 0xa942eb82791abe 0x381c2de861b043a 0x1c5c3bd88a50f4a 0xc2408b84190cee)) (q (w 0x6bc0e388291552 0x8766848c1f1a4a 0x186e1848cf31035 0xc2424e84191511) (w 0x186e20c861b1513 0x8ec1ff8f9f043d 0x349c2cd822911c6 0x1454431856d0136))) (q (q (w 0xb3431387cf0f62 0xe544dc866e99e7 0xfb44a54d25912a 0x166c11485af0456) (w 0x218c2b6809b1a4e 0xc3c67986051a4a 0x2b4421a80fd01d6 0x22c44c8892f0e5e)) (q (w 0x189c3e787d50fae 0xa9c166827104f2 0x127c20c82ab16a6 0x189a679c51d151e) (w 0x26043ec8d5f96fa 0x381e40a80e115a2 0x31e41f6825f1f41 0x26c2cd88e30b62)))))) (q (q (q (q (q (w 0xc3c43185130ada 0x1dfc21a8d1d0a52 0x106454387d5125e 0x2ff43d28767093e) (w 0x1e043eb8d5e9c3f 0x6bc70f85b90a52 0x127c5478e0719e6 0x87430d881510be)) (q (w 0x342428e8c1f0832 0x22403e800c843b 0x3a6400d8eb48c37 0x229445884390a56) (w 0xdb4390871f1226 0x33ce20c85150676 0xaac5a98d271585 0x8a413c8cc29abf))) (q (q (w 0xccc56b4cc39586 0x7ac2898eb1130e 0x6bc0e38cc31a4e 0x33cc447856d1abe) (w 0x219c0bb811707f2 0x261e442851d0c9e 0x208c56bc49f188d 0x8744338885130e)) (q (w 0x87660f84191a12 0x261e29d89e30a71 0x342643f8cc38ae6 0x28f2556ce131559) (w 0x6440b3424f849e 0x8bc00680890062 0xcec5568301049e 0x10646af83f9110e)))) (q (q (q (w 0x9ec24e85d3059a 0xaac56182a70b9a 0xbac6848cc3022e 0x64608b82ab16a6) (w 0x6460c881cd1061 0x34fc5a982eb130d 0x6444308573039a 0x87460f8117133a)) (q (w 0x14e413c8d308323 0x15cc69f8b53054e 0x3154568422f839a 0x137426f89131162) (w 0x140c51a87670eca 0x5e2127c4ab0832 0x22e456886230c0a 0x1d9c19a833d1226))) (q (q (w 0x21fc1fc8503049e 0x218440e84ab133a 0x1064155822f059a 0x12ac6b88ad0845f) (w 0x1064430881d10fe 0x261c2b98f42930f 0x64411780e1133a 0x38ba117cc1f043a)) (q (w 0x244c0bc84dd0c0a 0x93c3b38335067a 0x261c43f83f90a06 0x218440e84ab133a) (w 0x10640c8822f039a 0x1be20bcc21d183e 0x186c2b984870b92 0x8740bc888b0ac2))))) (q (q (q (q (w 0x17744a94179983e 0x5e660f81790323 0x1dea10ecad7103d 0x365429384db146e) (w 0x123432986330afe 0x16a4293422f8832 0x1e04127ce8d06da 0x1ce439f89910e4a)) (q (w 0x145419d822f14e2 0x20a420c8309043a 0x174c59b856d105e 0x8be15385cd198e) (w 0x7ac10d807d0eb9 0x173411789828df3 0xcec127422f854e 0x15b424349878a2a))) (q (q (w 0x87610e8880946f 0x26443928781130e 0xc2421c87390e7e 0x28dc07088290832) (w 0x8bc4ce85dd166e 0xdb426e8cb0845f 0xcec44988951d32 0x221a4c3c4190c0e)) (q (w 0x27c44c38ec90df2 0x140c3b287691162 0x331c43f849f07f2 0x2d4c15382ed0b9a) (w 0x207443084510556 0x1c143d746f9966e 0x3b246ed8886946f 0x22c44f88986947b)))) (q (q (q (w 0xfe428187650ed2 0x20744ce887f093e 0x3403e8a3d166e 0x218437c810b0236) (w 0x25cc59c422f845e 0x87417786531676 0x3c9210ec3090832 0xdc45388bc10026)) (q (w 0x22c453289811496 0x4dc09c877b0f06 0xcec68987450a56 0x1be618484190a2a) (w 0x5e40a38c1f043a 0x2ecc55c421d835e 0x28f664d852a92e7 0x8bc663821d1051))) (q (q (w 0x260a10ecc1f02f2 0x307c0bc821d0ada 0x25ca10ecc1f0bba 0x8bc0e3821d0542) (w 0x8764188c1f02f2 0x158430d81cd15d5 0x5e460f821d0ae6 0x30d20bccc1f0322)) (q (w 0x16043b68527094e 0x9c441985150676 0x106415582a7059a 0x202210ec30909ea) (w 0x1a9c3c08d071186 0x38421c87430e7e 0x8761848419043a 0x2294392878d049d))))))) (q (q (q (q (q (q (w 0xcec74c87470e96 0x203444781350a2a 0x20a420c8309043a 0x8be2b68e42843b) (w 0x5e460f8831043a 0x93e4878e8c843b 0xa861fc85811ea1 0x202440285150676)) (q (w 0x186e24e8c468ac3 0x4d42c087b71102 0x158618484190ac2 0x223c1fc8baf19e5) (w 0xc242b08885101a 0x291462f894a8ac3 0x137c07082ab059a 0x336c6458acb1a42))) (q (q (w 0x4d45478515093a 0x1ffc433886310be 0x293a3dbc4190ac2 0x4d4480ce991202) (w 0x21fc4038ec9093a 0x15b43db88611116 0x307c20c821d0bfe 0x1e04667421d82f2)) (q (w 0x10e44c087d90e7e 0x177410e47b78612 0x1be4404421d983e 0x243e15783948df3) (w 0x10e415783350e39 0x22c44c086071a46 0x19dc3bd8783094e 0x1be409a87450e2e)))) (q (q (q (w 0x307c11783090832 0x8bc447467782f2 0x19dc40681350e8a 0x8740d78179183e) (w 0x1be601f8ec28cef 0xe54803830f1479 0x39c07b82af14fe 0x1c741d584368e3b)) (q (w 0x22744dc83411f0a 0x26444c087d71a46 0x1dec3c187811162 0x15b443185151a3a) (w 0x219c09a8a8f1c86 0x307c20c86770ffe 0x20c410e81af02f2 0x17fc2b685608cef))) (q (q (w 0x5e433b8c1f0bba 0x22544dc871c8ac3 0x1e245658d210a2a 0x15b45fe88630e8e) (w 0x4d424e85dd0bfe 0x15843ff886710be 0x8740d78c1f0832 0x3b2210ec1790cee)) (q (w 0x4d42ee85ff1202 0x222c43f8807093a 0x106433b821d10c2 0x371a0bcc179183e) (w 0x37b460f421d8bbe 0x9144f1417982f2 0x14e40168aae8ac3 0x1734153802d8a76))))) (q (q (q (q (w 0x7342ff86778b92 0x307c21881790ae6 0x1c762e7865082f3 0xabc480cf1d029d) (w 0x2eec37986a71162 0x189c52287db0f9e 0x25ce09a8d21093a 0x137c1f683410cfd)) (q (w 0x5e42bb8f449307 0x12745654179983e 0x28f62c38f0e93c7 0xff40b381a70fcd) (w 0x346c7a8805701c2 0x21545c48515163a 0x2a54429884b0832 0x215c4288581045e))) (q (q (w 0x261a117c8530076 0x215c2b6885507f2 0x166c76c47e78076 0x95c12581f50136) (w 0x2152556c21b043e 0x2ab40ee81ed16e2 0x2a6c5834aad8436 0x2ab254dc057011e)) (q (w 0xec42b8aa9035e 0x1c943f3872f1322 0x29c439c88b10e7e 0x1ff424e8a9b0832) (w 0x144c54547e782f2 0x29c439f87810fce 0x10643fe822f093a 0x5e454a88531096)))) (q (q (q (w 0x15b44508854845f 0x12e4264839c8fcf 0x1f9c72188509143 0x214c54a822f026a) (w 0xec42b88591096 0x309a3f3c41902f2 0x244c35388b10ece 0x127453887430e72)) (q (w 0x1064429822f0fce 0x8be0bc884b10b2 0x34042cd8a3d0b5d 0x261c27c885509ba) (w 0x1c9439787671dba 0x1ce439f89131162 0xec42b8419086a 0x140a3f3c3f9093a))) (q (q (w 0x106474c88b10eca 0x3bdc7394a8b893a 0x2a2c09b813914fe 0x127442588551712) (w 0x15fc67585ae90ab 0x21546808cfd0b36 0x1f9c18083030616 0x2674428849d07f2)) (q (w 0x215c117884b10b2 0x10d2117c03b02f2 0x16e405a47e7965a 0x2d621a87e71302) (w 0x64442b48558b02 0x64611781790076 0x8bc01d88f510ad 0x127442a48f582f2)))))) (q (q (q (q (q (w 0x106447a885110b2 0x1d1c4804a8b82f2 0x29fc0bf86ed0d3e 0x2a2c1878ef70d6e) (w 0x336c4f180e701ee 0x214424e81f70832 0x6443fe813511ea 0x3c0a0bfc17910b2)) (q (w 0x348c72b8f1d1a4a 0x22c44c88767029e 0x1ce448986f30d4e 0x2a2e09a84190e86) (w 0x25cc54ac2fd1591 0x10d45bf8b810742 0x39c07b84df1516 0x5fc4f18d2119b6))) (q (q (w 0x4d447a8851093a 0x8bc1b181910ffa 0x5fe0bc841910b2 0x5fc01d8ded10ad) (w 0x30ac21a417982f2 0x2784782800c82ff 0x8be78e814c8323 0xec0bc82b91069)) (q (w 0x16dc1e585b082f3 0x29c447c86068ffb 0xc3c05a48598832 0x316c0a740b58b16) (w 0x23e619689fe91eb 0x39e20bcc179104d 0x8a24b9c5a10bc6 0xc243f349e184f2)))) (q (q (q (w 0x1d1c4898dee8fcf 0xc2420c8e990e8a 0xa1429547458a2a 0x244c45287330872) (w 0x38440df89709517 0x129c803839514fe 0x3b48024971892a 0x10e42938fff067a)) (q (w 0x24bc3bf872f08b2 0x1f3c3ea87d71162 0x2c2c5348745037e 0x16043b684a70612) (w 0xcf47ec47458832 0x1e9474c84591ffe 0x1e0c45288b11302 0x149c07681010ef6))) (q (q (w 0x129c3a285b91a36 0x160420c83090eda 0x22747ff83aa8e8b 0x1b94458872f08b2) (w 0x1cd254dc28b0dbe 0x145401f80ed0202 0x1cbc15a828b08b2 0x1bcc37488b10f62)) (q (w 0x29a43ed87cf0fae 0x1cd613985810832 0x1164554cfff1295 0x22c43d28aad858a) (w 0x1e143bd88a50dd2 0x106462e8527094e 0x18142dc82730b02 0x2abe16987450e6a))))) (q (q (q (q (w 0x1ba4458872f1559 0x10643ed87cf0fae 0x3ffc74b4aad84e6 0x22c43978459113a) (w 0x10cc14586df0dca 0x2abc1878aad1b96 0x10643a287350c0a 0x1cd6139858105a6)) (q (w 0x1e0c1f5833515b5 0xc243b6852712e2 0x2ab62c082d30832 0x2a6a557cd350fb5) (w 0x106455788ed0b7a 0x5e454280f905a6 0x2abe02d814c9537 0xd8254dc1351535))) (q (q (w 0x2ae61c4838d07aa 0x2c6a568c657183d 0xfac2d48731006e 0x188c219836d06e2) (w 0x244c19d82d311da 0x1d2c39287471172 0xa0a56dc4191d32 0x33a43984aeb99d2)) (q (w 0x16e40f289130f1a 0x2b6c51987470e96 0x9cc20c833b1d32 0x7943c68aea8e63) (w 0x28cc3a585b90c0a 0xcec74c8adb0e62 0x1cc607682730832 0xa2256dc9671859)))) (q (q (q (w 0x1bcc3748e231c42 0x9cc169874f0e8e 0x1d1c3748c2c95d7 0x26047f84b078e9e) (w 0x1b7c37388b10d4a 0x7c5d34b0b915a 0x3e409a8b0a9637 0x2c762e4853a9617)) (q (w 0x38443908edd0729 0x29dc42c8e130c0a 0x106424e80b50612 0xa242928dca90b3) (w 0xb4c4b388b91c26 0x349253bc273093a 0x40407684191ed2 0xad41e686f8965b))) (q (q (w 0x1be620c8459113a 0x3bdc5258e2909f1 0x2cee568865a9673 0x1be239ac73510fd) (w 0x29fc1a186f984e6 0x227421b8ef701da 0x1bcc458892f08b2 0xc443ed87cf0faa)) (q (w 0x16043a288551b96 0x5e4169849d016a 0x1cd409588310832 0x2e060bc8ad10256) (w 0x1ccc14485210c41 0x2152290c9671172 0x1c843314b898612 0x14841f58335184f))))))))) (q (q (q (q (q (q (q (q (w 0xc243b685b912e2 0x9cc1698419155a 0x37ec42f45218b02 0x4e44ec86970a42) (w 0x21fc39a8273026e 0x352c1c9452182f2 0x1f54497843701c2 0x5e420c85811b96)) (q (w 0x1484418849d057a 0x2cec56882bd1702 0x1cd6568882e8727 0x3cf21d5c3cd0755) (w 0x4e47088a7f1776 0x1ec43028d250df2 0x1f3c37482890a46 0x160442a8dcb0fb6))) (q (q (w 0x1e24076810110b2 0x2a0437687470ece 0x5e4169827314ee 0x201c20c849d016a) (w 0x5e41c9873514fa 0x93e12788928727 0x20da3b6cedd1295 0x22cc1b643938726)) (q (w 0x92e12581f48f63 0x2b6c5838721130d 0x20cc1fc87310272 0x3b413981f71052) (w 0x5e424e82d31502 0x1bb40ee82b48e63 0x181c1998adb1606 0xb4c28e8aeb08b2)))) (q (q (q (w 0x161c77b47cf84e6 0x1d9c3d284f90b5e 0x1f3c09c8adb14fe 0x34042cd882907f2) (w 0x2a0407681010e62 0x10642ee895304e6 0x5e4169851d03ee 0x1cd453e87f9093a)) (q (w 0x20dc1c98b3b02f2 0x1cd64868dca8727 0x67a3e7c2570b69 0x12544a548559b5a) (w 0x15cc2ff4859894e 0xfe448e88929167 0x24be1ff8502923b 0x198453f87151671))) (q (q (w 0x1e2459686f90272 0x2d437687470ece 0x404076841914ee 0x2d6169849d1502) (w 0x1a603482670cc9 0x10da332c4e70739 0x2604691889d0756 0xeae36f86e71162)) (q (w 0x1fe460f82bd1339 0x1a5602b86948df3 0xb4c58585811535 0x10641d5497182f2) (w 0x25c437c43ab826a 0x2a2405a46f9906e 0x23dc05a880492e3 0x4ac29040b586c6))))) (q (q (q (q (w 0x201442f82bd0e8a 0x25c428e817905a6 0x307c1c980b502f2 0x15cc55b40b582f2) (w 0x17ea290c87f100a 0x15cc6be47458ae6 0x1cc42904971900e 0x14861c98c1f016a)) (q (w 0xe4c29088f70ff1 0xaf45d14521983e 0x307c05a852112e2 0xeac45640b58726) (w 0x5e416980b501f2 0x1d7205ac8370df2 0xd044fd43938bbe 0x7944fe43ab8686))) (q (q (w 0x1be61ff85b48a43 0x79a398c5751b3d 0x70a3aec2b50d7e 0x1ad434249879e62) (w 0x7941a18a328d6b 0x27ee1338ce293b3 0xa422a6c4cb0a99 0x3e47164a9b802a)) (q (w 0x2d43298c1e955b 0x1b561f986d4956f 0x5fa568c56d0bf1 0x244c4528a8b0c06) (w 0xe5c1cc8f5282ff 0x287431b4a8b931a 0x2b46568880895b7 0x3a3426d859b1d65)))) (q (q (q (w 0x5fc3a387891496 0x177420c85150612 0x2e8c419417f8676 0x2adc2ee8ad1057a) (w 0x1d144184ad1983e 0x5fc4b885dd057a 0x307c0bc80b515a2 0x23dc414417f956e)) (q (w 0x16bc3d485008e8b 0x5fc3a287f88f53 0x343a0bfcab7183e 0x5e40bf8aad09b6) (w 0x2d655b8c1f016a 0x27620bcc9911ce1 0xc244b7417f8272 0x25b421b4745836e))) (q (q (w 0x25b61fd8b5c91ef 0x1e143bd86d102f1 0x5e628a81b70a52 0x5e23bdc06b1545) (w 0xf845c549718afe 0x32524ecc6090c92 0x1cbc76c4aad9c9a 0x2b462e08974956f)) (q (w 0x1d160db83090e8a 0x1cfc37487810ec1 0x1aa43da4aeb8e86 0x2c2e23e839c960f) (w 0x17e2596c6e90521 0x8fc0eb4b398ae2 0xc8c0ea853a9677 0x2e8e027855e9703)))))) (q (q (q (q (q (w 0x36ca615c5a30ab5 0x39c2616c323039e 0x6dc3778af50f1a 0x8a45508c2a8ddf) (w 0xc6c50b4aa18bc6 0x13ee26e84fa942f 0x1b942bf87811a39 0x18d60db82910c6a)) (q (w 0x6d43798ea31c41 0x10dc47b87430362 0x30ae0f082730832 0x30d670682390a71) (w 0x311e2e082751ee1 0x15fc24681b70e81 0x1d0630489350c6e 0x24d262ac5a10739))) (q (q (w 0x38d449a4c5b8afe 0x1e040db88f70b82 0x381239fc4370e7e 0x17744ec48f78b0a) (w 0x317e25f84d3073a 0x26f264dc2cd1a59 0x2cb2658c8ff059a 0x10dc39f8743059a)) (q (w 0x1824545473f836e 0x197a62fcc5f08a2 0x25c4319465f8ee6 0x15fc57549718c12) (w 0x6dc14882cd126a 0x27ba575c7430dd2 0x1c14575881d04c6 0x123465849ef8e86)))) (q (q (q (w 0x2bae20c89ef086e 0x2bac43f8a3f1039 0x27be62f841913de 0x7840bc817f11ed) (w 0x359440f82730dde 0x40447bc815103a 0x106462f89ef01fe 0x177c6c8882893df)) (q (w 0xb3431a8832947f 0x132c20c86091272 0x18d64f78831147e 0x20ca575c5a70d41) (w 0x1b9457a8ad903c2 0x123447f82cd0522 0x28fc20c81b70e7e 0x3bc41cb8aea8e7f))) (q (q (w 0x30ac2468939131a 0x1cfc44386090bba 0x18d64f78635147e 0x1cfe3198b571319) (w 0x36443ff86090346 0x263247fc4cb0bbe 0x202430481a3098e 0x245a51fc4cb10c6)) (q (w 0x15ec26381a312e2 0x28fc3048d7f131a 0x132c31a80f911fe 0x3fc08088f713de) (w 0x131e41284190c6a 0x30405c824d04d9 0x23de3688ad88c6b 0x3292263c653098d))))) (q (q (q (q (w 0x15c46be460d8c1a 0x194c263882911ff 0x16442698632898f 0x27be2b887d092e3) (w 0x18da51fc0910fc5 0x358c4ec8bb31616 0x177430482ff059a 0x2d5e26d8d629617)) (q (w 0x31fa263c4c7104d 0x265c46b4c2b80da 0x1e9437489131936 0x24a437349978f5e) (w 0x24d43198c9b091a 0x18244cb85b70afe 0x2ab2494c3f904c6 0x224c4194935800e))) (q (q (w 0x3a0427c49979162 0x1c843b38dff1dba 0xc243a082cd0ee6 0x317e41883f90832) (w 0x10cc6ff8edd1d01 0x1eb44f8892109f2 0x34042cd8dc90f4e 0x1ec23d6c3f918be)) (q (w 0x247419d88930866 0x1eb441983f90832 0x252a3d6cb571252 0x1eb441247b18b3a) (w 0x24a61d9898c8f5b 0x35e420c87451061 0x28742d186a08e8b 0x177c20c887f0e82)))) (q (q (q (w 0x1fe40d1851098bf 0x132c319898d0766 0x317e07c860918be 0x81444e86971b69) (w 0xb343b986c90e8e 0x20740db83090e82 0x38420c8c5f0206 0x1eb43a28d7901fe)) (q (w 0x18ea3a0cb5704c6 0x183650e86370c1a 0x1b45218f75153d 0x400c36886a704c6) (w 0x10e4185874f0dd2 0xcec22a87471226 0x78c101463b8832 0xb343da874580ba))) (q (q (w 0x400c46b848d0c6e 0x1d1c36886e91226 0x2d5c22a47b58e9e 0x220419d87b518bf) (w 0x35fa64dc4190c12 0x18ec4194ca58af6 0xcec3da84548c77 0x98c20c863b1012)) (q (w 0x19945c5463b8c12 0x132c2ee81a31cbe 0x18ea3dac60912e2 0x326c65287b516ae) (w 0x311a31dc36304c6 0x1e348018d450616 0x1d1c3a586e9174e 0xcec62f82d10e9e))))))) (q (q (q (q (q (q (w 0x2e9e20c881b1102 0x1774575c9d915d5 0x235c4cb8738988f 0x311c7788939091a) (w 0x18ec5ab8ba70832 0x33d43da8ca48c77 0x203c31d8363105e 0x1eb43a0863b01fe)) (q (w 0x24a4319463b904a 0x1d061fc8c2a8e73 0x5a23d6c2731a89 0x229c7c1447b88f6) (w 0x209c329863a8f6b 0x1b3c5d544c7898e 0x1b3e0098fe70c77 0x20d2453c4cb0c19))) (q (q (w 0x2841e148d7898e 0x164418d84d30816 0x249649282fe9253 0x2b9a4cbc1b10511) (w 0x114c3334ae7822a 0xfe41318ae31856 0x30ae2d088c6974f 0x10be06e8489085d)) (q (w 0xe72244c05d0405 0x311e27684e712e2 0x308a62fc4ef1d41 0x9dc0654c238bce) (w 0x31e00180c68197 0x253a64dc1b71ce1 0x90c6c1494f85de 0x18e42ec844d0a6a)))) (q (q (q (w 0xaac26882a50ba6 0x1802652c2ef024a 0x172c22383b9199a 0x17f42e384c30c66) (w 0x353460e4cb18cb2 0x32e21080ca983b 0x359257bc06d15ed 0x136c5c54cc38cb2)) (q (w 0x333e15d899c998f 0x140a671c06d1d1d 0xaec6f64ceb893e 0x17746638e2c99e7) (w 0x131c67987f90ca6 0x33d64ce882e998f 0x331a684c56b1051 0x245c6bf4cc7816a))) (q (q (w 0x264457a8c9a9a1f 0x307e6638c1e9937 0x167a637cc6f0a95 0x6d414647a18f42) (w 0x344e3158538998f 0x28ca662c4ed1989 0x311609a8c450b82 0x336a68dc1350ff1)) (q (w 0x123420c813516ae 0x1fe4329860912c2 0x33cc46b8c1f14e6 0x18ec102496191ae) (w 0x25864b088348c77 0xe72692c08302bd 0x25ac5d98d2793b2 0x194c2ee8b4305de))))) (q (q (q (q (w 0x25844418c1f19e6 0x16844d748d791ae 0x1ffa4b0c5190aca 0x355c539496b95ba) (w 0x307c2638ccf0c12 0x3fc40f44c791ae 0x235e7788aea81ff 0x2402263c4c71069)) (q (w 0x1bfc45b88b107a6 0x2d42634add8df6 0x2024079881e816b 0x2d601d80b4898f) (w 0x52a5a1c3550019 0x30f41464c1f81f2 0x52a61ec275025e 0x11cc22a48a99152))) (q (q (w 0x33ce38d86d91c52 0x216a698c6590bf1 0x24e257bc1b715ee 0xccc6354b999732) (w 0x12ec266839c98d7 0x34fe5ab85009a6b 0x352e08884271275 0x113a44cc8990295)) (q (w 0xcac57e802b8056 0x355e0368c109a9b 0x2356304895f11a9 0x27924afc3cd1d85) (w 0x16da6afc5190ace 0x2bf26b8c235045a 0x266a6bec519039e 0x3a7455d4d9185aa)))) (q (q (q (w 0x365622b8b8f083e 0xe326cfc3af065d 0x8cc7c94db3881e 0xad47478d2d1e3a) (w 0x1bcc35386e91162 0x256c2f787c50f72 0x20d26dac13504e6 0x177c6984dc78ada)) (q (w 0xdba6e3cdc7106a 0x79c281833d074e 0x2a9c4a586c107e2 0xa421b7c4dd09be) (w 0x2e3a23ac2cf08ea 0x79c0008f1d06de 0x11d409a8aa70d82 0x9cc09a82b50a82))) (q (q (w 0x1c0c3b8836f905e 0x259c45b88b10e4a 0x1a7435186a50d4e 0x371c0fb88c30d3e) (w 0x3f9441a4ddb9fca 0x38a438c87549bdf 0x107c474803f0966 0x116c27e8ec70a02)) (q (w 0x20bc6b184db08ae 0x1dc415a8dc71bde 0x1a9c4b388b71162 0x1854461869f0d3a) (w 0x3f9409a8541016a 0x1f4238ccddb04e6 0x3f9438c88570ada 0x98c57b886c8e33)))))) (q (q (q (q (q (w 0x32c467d883d0aca 0x7e23aac6591986 0x98c5d383f90c12 0x22c434f896706de) (w 0x1c0c351872f0e4a 0x22dc35387710d4a 0x7e609a814b0d3a 0x7e42ef8d090bfd)) (q (w 0xafc41a8755105e 0x7e605a8fe50e32 0x1a9432987031615 0x215c09a82630296) (w 0x1c640fc88391fca 0xfc22d41f98ff2 0xafa1b7c139056a 0x134456d47198ada))) (q (q (w 0x113c4f488d28eab 0xbfa41cc4d11276 0x3cfc10249e987be 0x2bde192839c95b7) (w 0xc5a585c0391d85 0x6c47104ba78e12 0x35e45164cfb836e 0x1c0c56d4d098cb2)) (q (w 0x53c35186a515ea 0xd543bb4dc784c6 0x15ac1c5838d0892 0x109c4ed800c8eef) (w 0x112422780250baa 0x1dde2ef856b0eee 0xbfc0a7825f1561 0x18dc38286a7059a)))) (q (q (q (w 0x182426186550f8a 0x2ac6410881b0bde 0x33ea6edc5a31e2d 0x168c2a64cfb84e6) (w 0x15362f186550d42 0xad40a7806d1d99 0x1bcc35388b10c0e 0x24ec3e287b9082e)) (q (w 0x2ac42a688830bd6 0x3d407880e10a82 0x9cc09a81f901ca 0x28b22a6c0b51056) (w 0x1954558c4c31b4e 0x20e26f7c81b102a 0xe7241cc4d11b4e 0x20e44144dfb82de))) (q (q (w 0x15346f7882f0caa 0x20ac0fc80e101e2 0x382c386454d816a 0x19bc22b8a4f0f2e) (w 0x3b741c881490cc2 0x113c20b83011756 0x3d407083f91276 0x1ee445884d101ca)) (q (w 0x1cbc3e1892114ca 0x203a1c8c5ef0f82 0x15041c8470d81e2 0x20d40fc854d0e1a) (w 0x1c360368dc68723 0x115c22c84df1615 0x24ee78e8ed49073 0x19bc1668bbb1285))))) (q (q (q (q (w 0x24ec13180590ede 0x53c41c841f1c82 0x22c43e286a70de6 0x1cbc3e189210f72) (w 0x150409a85ef0f82 0x153430480e501ea 0x20ac41a839103f2 0x1b4456d4391816a)) (q (w 0x114c280454d8e0a 0x15343948771154a 0x1b41fc82630e1a 0xe5c1cc84f28e1b) (w 0x34042d187549277 0x24ec4c686090ca6 0x203c2688b8b105e 0x114468486090ca6))) (q (q (w 0x177c0fc80f101c2 0x7e605a882b0722 0xe462f58cbd149d 0xbca552c1f9104d) (w 0x107c22b4adb858e 0x197434981049617 0x32f62108f1e8d27 0xd1a367c01d0d9d)) (q (w 0x1c1c5a0845909be 0x3b4c3418421018a 0x7fc102803700e2 0x1b4472082631fce) (w 0x24843dc88b10f8a 0x17bc3e0872f0f86 0x1374251894a8d07 0x1dbc281822d09be)))) (q (q (q (w 0x9cc168828919be 0x1f0c49087c50dd2 0x1fe2383c3f90bde 0x98c4924aa5954a) (w 0x24ec5c54b4187f2 0x99c3f2493b931a 0xf641ce4dc784c6 0x4e45f54def875e)) (q (w 0x1dcc39e829097d7 0x37fe2e88bfe8e7b 0x2c5a703c32f1be1 0x7641544b178afe) (w 0x387e2e585cd11be 0x2e7a300cd110c01 0x111a5cfc29104ea 0x38a625d8d11884a))) (q (q (w 0x34b20e1c0190385 0x19ca716c14b15aa 0x19ce139813501e2 0x17c2717c1e11641) (w 0x10942ed4e359dc2 0x34bc64684469c7f 0x2947ab4e438c66 0x390a052c27302f2)) (q (w 0xdca721c5c70b96 0x16fc63746e18dc2 0x1802519ca33056a 0x170c51946018576) (w 0x17442234c45988a 0x35666ac829098df 0x38b25b8c1e116e1 0x3c743354e2d826a)))))))) (q (q (q (q (q (q (w 0x53c4cd80e501ea 0x9cc09a82c51842 0x1f1437486a70de6 0x39362f887b91162) (w 0x381e2618d2f1c0d 0x288a622c1351889 0x3112727c4c3023e 0x366c56d4e6d83c2)) (q (w 0x24e42128db711e6 0xcec6224adb8986 0x36e42844db783c2 0x9bc10a4db989da) (w 0x3bc40ed88d703da 0x172c00681a702b6 0x46408e810d02b2 0x24e45118b970a22))) (q (q (w 0x130c304873911aa 0x38cc5c541599c9e 0x38422685cb082e 0x1f1437481351a5a) (w 0x29ea0edc7b91162 0x9be09a87b90d72 0x4a2226c4030a11 0x36dc43248d5819a)) (q (w 0x1b6e36d8ce29c67 0x130c0ad86090e7d 0x381a39fca2d1962 0x17446f84e078ba2) (w 0x346431b8c8d1be3 0x130c646c29d024e 0x1ce46dd8e069ce3 0x171c6984e738986)))) (q (q (q (w 0x130c66581429ceb 0x18dc2988df09997 0x18dc73a84c31a32 0x2fa44c645318986) (w 0x24e40c688d69a33 0x3840a64df18986 0x25ce27689729ceb 0x9bc45884db08b5)) (q (w 0x3b6a137c1350f72 0x128c2814e819b22 0x1dba746c3f11d0b 0x109c6724e939b22) (w 0x3a8677d844902be 0x27a2077c0ef1835 0xfd44a54ea58e0a 0x3aae65e86929d53))) (q (q (w 0x18da136c23b04d9 0xdc7694c6f98de 0x3ac620b8eca9d5b 0xe7271ac1e11c69) (w 0x266a759c385069e 0x3a1275ac2ff04be 0x3b3c2594eb987ea 0x3a8275ecc190967)) (q (w 0x1dca750c4491d62 0x2e7e0db8f57173e 0x39be2688e6f1aa5 0x3eea758c0611a05) (w 0x1845df4ec9997a 0x16741a088f0977f 0x3b3e16a894a9d97 0x14042498daf07da))))) (q (q (q (q (w 0x209476dcec709fa 0x3b762f787c31242 0x19d4770cea11029 0x1a0a33ac84d104e) (w 0x2b640db87610a8a 0x22943e286e90da2 0x1cbc13185b10f76 0x3b82341c5ef0f82)) (q (w 0x33cc5e24ee19cde 0x1a0c37b81b31812 0x18e401e857f0b62 0x107c166845508ae) (w 0x18542468ed11b5e 0x1cbc3dc88b1016a 0xfe413185ef0f82 0x15fc07087608d07))) (q (q (w 0x2e7c16686391dc2 0x2b640db8205006e 0x19d413188a5016a 0xe3c6248609016a) (w 0x1b443dd83f907fe 0x1ee445887c50dd2 0x209476e8cdd0bde 0x17bc3e189211d8e)) (q (w 0x1f0c4908b748ceb 0x18242f787c10e5e 0x2e7e7678dae8ec3 0x137c412876107ea) (w 0x140a3b0c67509ba 0x137c05a86150966 0x248433a876109ba 0x3e0a66ec5ef0f86)))) (q (q (q (w 0x1cbc66e8cf38b06 0x337641285ef0f82 0x205470f8b6b0b61 0x39bc11585851026) (w 0xb347ca884d05c6 0xfe41ff8daf071e 0x1a4436c86f504c6 0x137c26d80b50c2a)) (q (w 0x18243e0872f09ba 0x337441285ef0ec2 0x19d666e83f50cea 0x17bc3e189211db5) (w 0x204e21084588ec3 0x137466ec4df1295 0x3ae43b08daf05aa 0x17bc3e18921104a))) (q (q (w 0x3b0c60a8c168ec3 0x15fc01e812f0e22 0x18e422a84571a06 0x1a0c166841f1872) (w 0x337c6d7848d0966 0x2d430a84fd0a02 0x1eec45287c50da2 0x1ee445887c31242)) (q (w 0x20943b082630bde 0xfb428046838c12 0x33ce1fa8cf29c3f 0x248470f8ec70d05) (w 0x31b2341c5ef0f86 0x3e5460a82e30b0a 0x1a4436c870b0dea 0xfe426e84df1dee)))))) (q (q (q (q (w 0x36bc28187f91872 0x12cc13187c50da2 0x22943e189210cea 0x20942f784df0f76) (w 0x2d434184dd0ec2 0x1f043978cf30c2a 0xbfa171c8250bde 0x39ba33ac2d504b2)) (q (w 0x20c2341c1190342 0x19418b42e385c6 0x1bd61fc8aa306da 0x1bd460ac33b0b3d) (w 0x1a4436987090f2e 0xe3237ac3f91d76 0x299437a4c6d8ace 0x17cc3e0872f0f86))) (q (q (w 0x6bc5ed83868deb 0x2f6e18f8d5f0ace 0x15f2679c119089d 0x6bc29e853f0a32) (w 0x16dc10283010afe 0xd8c132806b16ba 0x387e08c8ea096bb 0x102c750c4050739)) (q (w 0x3b6e2ea853c9d9f 0x2d430a86f51049 0x248474682e30a3a 0x137426f85f30f86) (w 0x124c27e46f599be 0x1bd44144edd89ba 0x3b8667283848deb 0x345420b84550666)))) (q (w 0x140424683e71df6 0x24843dc88b109fa 0x3b966f2831f0f86 0x137c75c8b9f1049) (w 0xb8c76e86f51dca 0x1bd62f987c31242 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,25389360799403214108672004),(19,71335072983970160288530573),(21,990909029164556421),(22,70126147164364328548991125),(29,8120885333),(32,128450951049373550557331463),(52,328795759824764945),(75,8412530502476195242009),(77,9187550532977523703905),(81,544759511306622050728527675525),(82,762648444787428043440544718889),(88,1044949476249747589),(90,16979255381),(99,11438305440071300743187),(100,83023128215684),(101,1932092070642745363),(103,108312298430598),(108,1040457421158785193),(109,12081062043),(119,2515249074903823188994761794166790),(127,8486204891529061244949),(129,810733705034899477),(135,99516339626118),(160,14362542231),(161,1139534415078768788),(162,14362534021),(172,77380587534781988608483481),(182,3579082721599223398408),(183,9224371956933029240979),(188,486445391383273513),(191,463918595878305799),(193,102265387180181),(200,60755311558116503454810246),(201,176473294159880),(205,436899746759016496),(213,990910129817165981),(225,10773348923201055662093),(237,62645062224686853995897390675622535193),(249,569512266319569475458969960583),(252,76473081297118850762317849),(254,270242367599198216),(256,940890047122979238019804659749),(260,175925887311889),(263,1319623416538112078),(270,136904701313193),(272,55617266090229097342738524),(279,846844688952788749982342742023),(293,126455716831366),(295,33249260523596731722121289),(296,1540298698834763846),(302,66524480380945),(310,103915728519336),(311,13909998009712296640537),(321,27203967239142594794635270),(329,1040453574142902404),(336,37782658546666145734770756),(343,1842018978516606982),(344,9445872513898734067886),(354,1387164214124494893),(356,136904701452472),(365,56831393532343114407287293854401871892),(369,76472970765281994583318615),(374,139100905971886),(378,9664471121),(379,138551150149788),(381,37783433354932895502188564),(398,8301958181607116439685),(434,427891447724302380),(435,222122824671273),(439,12618969113984703545351),(455,88520953921552),(456,66526963793993),(457,616563963369094323334083297414),(458,224306412503116),(469,31133160660864922755940356),(489,3449113),(495,1376305),(515,123709689569425),(535,117661972979867),(550,9445746397716005118153),(558,12618469214426065682454),(562,122060220711062),(565,1013428127551529110),(570,1441321209106374676),(571,1531276106215890964),(573,155037515087899),(579,1121531562716209305),(580,10920801280799883444231),(600,756690507694317608),(601,37480131907821365579317276),(611,8486204919017993052181),(637,12986944727639021772880),(642,1603338098971279396),(651,1612349146650951721),(655,8264952076524132671509),(656,463894953492365316),(664,77380587629359780612186300),(665,1049450876786745509),(676,1612356293946564646),(678,15975119085003753037832),(681,2693440830086247030804),(682,136901614051380),(686,1071984270166769830),(688,138554371514557),(738,1896082519909613618),(768,9445854479156642119833),(771,1540278906820042759),(774,9445872502353861918877),(779,1819623581026787378),(781,4612140935321771196489),(786,77380587507737848708366484),(794,62870489056614781230874760),(797,29319144656560684773179400),(800,1157556511042060466),(806,17181819102),(807,9298185943824139460677),(814,213856219611140),(815,3726548580652896616489),(816,216055242866692),(817,12101519022650443767878),(818,123710025089228),(819,270242367599198228),(820,124824616366432827151122451),(821,222652312633348),(822,153934379556871),(823,224851335888900),(824,7748447747163028619411),(825,391846156487073817),(826,175924880678941),(827,611612505554079163135789801636),(828,8560320698774472663204),(829,176478864670768),(830,12618969110135271899158),(831,3579091736498750930966),(832,3186732),(833,626473226154803001119191802001),(835,2170924),(836,3318025),(837,3350793),(838,3318031),(839,3219500),(840,213861052039244),(841,25388475337673277540712452),(842,455608181404075815138704400393),(843,88520954478620),(844,725163659156398108),(845,3350805),(848,140754468913390),(850,3514649),(851,3547417),(852,11363433064927097757716),(853,3318043),(854,11363685274753373192237),(855,3416349),(856,3547421),(858,2400521),(859,3252517),(860,17181687919),(862,3350821),(864,3252519),(865,83568588398613),(869,3579082725450735730696),(870,163279154626568),(871,3578997139463481761797),(872,3547433),(873,216060075294796),(874,307038147393944825487071715356),(875,14361501719),(876,222657145061452),(877,215423631687444209151871492116),(878,3350572),(880,2951807853050911178760),(881,1391681011582730300),(884,3547445),(885,1031445275242373253),(887,1400676115739484201),(889,3547447),(890,626462041377092024138870743069),(891,558479892388610076),(892,1657385142521823249),(898,3547457),(899,4464548962835221618717),(901,3252549),(902,29319661187915495556456469),(903,3318085),(905,3252551),(907,1603350193599184932),(908,9187528014426543653016),(909,3318087),(910,135255903985886),(913,3023177),(914,3481929),(915,2941257),(917,14315123785353289572356),(918,224307217989731),(919,3481969),(920,1040457421494231175),(921,1878068121400131634),(922,1391681011582730293),(924,9445872513899271258321),(925,1261048029516038149),(926,8458527442285725207711897794977828),(927,77380587629359230856372377),(928,3579091728799551922196),(930,10920936402533069692935),(932,3449175),(934,170427859386390),(938,9445872513898264248477),(939,12101482989454908506180),(942,118486167762954011510226950),(943,3318111),(944,756671264361996317),(945,13245226163519336554518),(950,812117985543140903312953999404),(951,8120664112),(953,15385039458423552778281),(954,959377234770149510),(955,75264155657681749908463764),(956,9335065928324669931654),(957,12101501001654193168401),(958,15385147562959034818628),(959,3449189),(960,3481957),(963,3800484181232660586504),(965,4058770141607283261478),(966,3481959),(969,37480722248671019093557292),(973,562996688168853533),(974,138548934582325),(976,61029741084716),(980,495455339148984400),(981,1540278906820018195),(982,169330495365149),(984,499956189527375916),(985,762589200042641521514769448966),(986,196270073970729),(987,37782658488111104241664020),(990,563017031751532604),(991,1337628469735735332),(995,68726255165481),(996,11843372695856515293204),(997,562996686222655517),(998,563005482785480745),(999,202322018680912),(1000,16980582632),(1001,123710025187532),(1006,15101321420),(1011,32644723813301223768604745),(1022,202317387915312),(1033,1540278906014318611),(1052,56826565865771390820551685318968942596),(1062,689132662241525788),(1063,23689920553),(1066,76171071383307859187179668),(1068,563001086416896044),(1097,12618036868861838114889),(1098,12618036870511105556559),(1099,2892073),(1100,194065480204308),(1101,117112081981461),(1102,1540282755446382614),(1103,114860497212369227316109380),(1104,123709890871453),(1105,110511187443849),(1106,3416421),(1107,9445872502354197463197),(1108,3468379737509561810964),(1109,3468379737509561810952),(1110,1387155418501259289),(1111,118211594543302),(1112,3383639),(1113,1121531562514907305),(1114,13209264929290070573078),(1115,3383607),(1116,3416445),(1117,563003284903239740),(1118,37783433354953239219109968),(1119,4612235516962065334364),(1120,1878069772278399068),(1121,153937466564628),(1122,71636714075510014758789289),(1123,140753462083795),(1124,66498963579883003948712076),(1125,3468379745755899019284),(1126,1860038328989302806),(1127,959353042293014660),(1128,990909030104014982),(1129,9445872506202152935572),(1130,6641530511650326749316),(1131,77380587615849529069699228),(1132,122060220809366),(1133,623991905946860888497117528197),(1134,959382182840926341),(1135,959382182841196677),(1136,3121521),(1137,4612235518062315143248),(1138,11363464594523139842073),(1139,1387137825643929625),(1140,1387154318519672857),(1141,139104932954332),(1142,1711436586065690677),(1143,1153060609405583580),(1144,1612349146651205702),(1145,990909030104211609),(1146,2951807851951399550984),(1147,1950114167545733158),(1148,623991905946996022877976330372),(1149,3121473),(1150,427891448395448396),(1151,140754200338633),(1152,103374595819432220456828935),(1153,833250051756556328),(1154,1139534415548293293),(1155,140754468913263),(1156,139104932913353),(1157,8264699857353216622664),(1158,3121461),(1159,27203967239144241109311494),(1160,13134536690778379984932),(1161,3416405),(1162,1697904893777846279),(1163,8596867351469420511256),(1164,8707894651363880632489),(1165,3448953),(1166,31133418946815949248544841),(1167,74357498236005668642955430),(1168,3514721),(1169,176478126571600),(1170,436900846270644272),(1171,2629941),(1172,9335083938325132976273),(1173,1873550777609060432),(1174,1040449725517078678),(1175,193520556802065),(1176,1589803657367797780),(1177,1013427028241260745),(1178,4990064567963310287404148496597125),(1179,8302003219252859027591),(1180,139103322210492),(1181,633901773896685373766120472790),(1182,1112492474403037332),(1183,990909029768831124),(1184,169328347742228),(1185,911230263721344474257608540208),(1186,3023207),(1187,196270073970736),(1188,66526963794000),(1189,49483258363948),(1190,140754200223928),(1191,1139511872942481555),(1192,117110136283270),(1193,1121531560635736217),(1194,968384434159108228),(1195,3088693),(1196,2531449),(1197,66524010545172),(1198,120960709206164),(1199,30831113605845255811284996),(1200,136904701681871),(1201,121510330744989),(1202,1044947826982305928),(1203,3416373),(1204,1387176309222187028),(1205,7379400274594278998037),(1206,12101501001654058950673),(1207,25692699239112873404039188),(1208,9445872513899338244253),(1209,139103724904655),(1210,30528992889958886600376340),(1211,7674777890300112208007),(1212,959379434061930643),(1213,270245118056202276),(1214,3579082728199984545812),(1215,66498779274588898083504276),(1216,3514709),(1217,463924093772226582),(1218,139104932921528),(1219,450384154677518340),(1220,1153060607593250925),(1221,3449209),(1222,9445872513899271258316),(1223,85767611424789),(1224,3383655),(1225,563006585048571945),(1226,1139534415481462938),(1227,11363464594523139973161),(1228,1531270607113969684),(1229,3309612),(1230,16711950520),(1231,139103322153148),(1232,9445872513899069612189),(1233,981901830849675412),(1234,1261037034399662085),(1235,4612231000717047078932),(1236,118207768879236),(1237,84122774044758),(1238,15790975927630359339028),(1239,1121527164670107874),(1240,227052506890262),(1241,1771072099553237975048),(1242,3579091736498281168918),(1243,815249949046530182),(1244,1612476689999912967),(1245,1391681012522254396),(1246,454896551270359060),(1247,4612140935322240884796),(1248,10920927384338228887560),(1249,9076816019291618558130),(1250,117111142907997),(1251,959379434061930644),(1252,7268863942938726662278),(1253,117108257235078),(1254,7416311777694326096017),(1255,21475328041),(1256,1044949476249731081),(1257,1873566171241513008),(1258,17249017952),(1259,118211795779732),(1260,140754468913359),(1261,9076843046387410083975),(1262,3726512548007385571366),(1263,21475328017),(1264,99517816225964),(1265,37782510914158511343714324),(1266,8560320698775009566884),(1267,9076816018191502762162),(1268,21476212796),(1269,9187586561771119640728),(1270,175930249445405),(1271,139104932896969),(1272,3449161),(1273,3579082725450735730756),(1274,3579091732649990471688),(1275,1153060609338491102),(1276,900803498021822473),(1277,202317388062737),(1278,24190463819780),(1279,9298203974172413624516),(1280,3449129),(1281,436900845800964164),(1282,27448549437),(1283,1878069772278267964),(1284,1589839396126556220),(1285,4612235510914415722556),(1286,76170886956420413016080517),(1287,169328817643556),(1288,178676679950412),(1289,114861087508179586625536036),(1290,2793801),(1291,9335097462319832735945),(1292,9335097462319832735908),(1293,9335160511064274591891),(1294,139100905914525),(1295,13825794191),(1296,13134545706772720951337),(1297,9445872501804106424468),(1298,5497566633712541106244),(1299,1603340847750471748),(1300,13909331475868269846596),(1301,1135011022027194523),(1302,9445872501804441968788),(1303,3121495),(1304,3514711),(1305,3800421130838011592726),(1306,3579091739247999860806),(1307,3023169),(1308,10920927384338698674214),(1309,562997787881807901),(1310,68726792339534),(1311,110511187370000),(1312,140754200363239),(1313,10920801280799883444249),(1314,4612172460519632535612),(1315,1387177410411536409),(1316,1387177408264028180),(1317,1540282755446382662),(1318,1026938371174146134),(1319,193520556802121),(1320,1477234008990990404),(1321,4612235510914550038588),(1322,1612349146651058246),(1323,16845750444),(1324,563017030878797872),(1325,162730472685576),(1326,3578997151558109806600),(1327,1044945623596015685),(1328,208915598884909),(1329,1711436586065240109),(1330,3514697),(1331,24181209932205710035435528),(1332,1711436586065633340),(1333,1130504673687732372),(1334,12101424440460527869977),(1335,153941761531912),(1336,12544240884268099321929),(1337,85772108210197),(1338,871579912770928300139842642012),(1339,15385147562959034818613),(1340,114860497212360430753120276),(1341,15237506057473788264470),(1342,563003285439946777),(1343,218254266122244),(1344,4612100396326377136148),(1345,963880277930328145),(1346,563000536660877337),(1347,1711436586065633372),(1348,4612140935321905438793),(1349,633901773896698884565002584278),(1350,1711471770639220828),(1351,1026930674592751688),(1352,1878034033519509524),(1353,12101392913613734617113),(1354,486442092244631613),(1355,153941761531924),(1356,1531305793096949828),(1357,11363464594521126412293),(1358,109413085282471),(1359,3800227460110377697284),(1360,8560329705972452130985),(1361,1477234008990990344),(1362,1139537711398584407),(1363,3244076),(1364,13577290076493110108204),(1365,1157562008733712484),(1366,4990064567963310287404148496597126),(1367,10330505457795518857223),(1368,9445872500154369122452),(1369,3579082725450735714312),(1370,114861087508179586625601596),(1371,1914090321282146352),(1372,70126184003803232857030790),(1373,217709342736460),(1374,12987985061900918005828),(1375,114860497212369227316109332),(1376,9076766473640080891927),(1377,103915996954781),(1378,563009333223718960),(1379,15385147558010427047996),(1380,486442092244631600),(1381,3394583760612538630164),(1382,17249017980),(1383,3726679202636424093766),(1384,30528513261094473547677716),(1385,8560320698774472466596),(1386,2531609),(1387,3726679198787932069917),(1388,1333121018595975206),(1389,9335065931624010317977),(1390,1445703310819639303),(1391,828761849185280148),(1392,1108007568553975958),(1393,3578997151558109700116),(1394,109960827248721),(1395,66497856775238581711151237),(1396,1040453574143418569),(1397,1153060609338425518),(1398,2793753),(1399,12544222866021097775172),(1400,12544222866021097381908),(1401,2810165),(1402,3481897),(1403,1031444175731146949),(1404,1585320401457291293),(1405,1711436584052031539),(1406,8560320698775009263749),(1407,544968543817842708),(1408,15385147558008749203476),(1409,1121523316177813670),(1410,8523413684433733386406),(1411,93089501958328613783896070),(1412,37782916823603376103587876),(1413,1540282755714834454),(1414,9076811512392852299974),(1415,1108009218089869510),(1416,107606942186582415551791124),(1417,900799093062967305),(1418,2269228),(1419,1031448570488528965),(1420,1121531562515046584),(1421,126033652911562739270451205),(1422,1112516666678870180),(1423,66497856833789775383339156),(1424,15237474527328594370598),(1425,66524480446484),(1426,1823973793681547270),(1427,31133234447846165530722324),(1428,1612356293946564678),(1429,9445746396615486808224),(1430,1950091627557322772),(1431,68727597301805),(1432,9076838540034976899143),(1433,9076838540031285583911),(1434,136904701681848),(1435,9334881263145278742681),(1436,1153058410315161801),(1437,851279296895164548),(1438,3088727),(1439,4464575988282216226838),(1440,436900845800882217),(1441,1040442028197036164),(1442,846777897162416149),(1443,1035945576267300947),(1444,959382182505652377),(1445,1022420481855627428),(1446,1044962122311188646),(1447,12101951365465422241817),(1448,137455463161951),(1449,1022418282630906004),(1450,968391031027835033),(1451,16980582495),(1452,123709488152726),(1453,8449626707038779580580),(1454,61151141169391593008600843702168264721),(1455,13208364209365737611302),(1456,1711436586065502237),(1457,1135011021691650204),(1458,139103724904670),(1459,8560329696077853819015),(1460,123709488251030),(1461,137455464071279),(1462,1657393389127671825),(1463,1612345298226036774),(1464,13208332683068834390057),(1465,6494006103054195196039),(1466,911230263721344437423969009705),(1467,959382179284066437),(1468,1441290429693820969),(1469,1135033560404377661),(1470,1135017067729715261),(1471,30226466255621554296102916),(1472,8560320698774204096645),(1473,137454927200471),(1474,66524010643485),(1475,139104932823228),(1476,4612140932572992127049),(1477,140754468913374),(1478,14647106647829904506884),(1479,119998505593084561550655492),(1480,98966516506685),(1481,117112149426308),(1482,633901773896644841369205645522),(1483,1139536065151541458),(1484,1441290984080769072),(1485,7647013178574725871260090027810886),(1486,14315051745353585434628),(1488,563005485268566057),(1489,74357498236005667501695111),(1490,3136320334185749331972),(1491,14315123807345938309124),(1492,1585320400853213213),(1493,1477234008990973960),(1494,1585335794821480533),(1495,3579051200253008257049),(1496,3394583752915957235732),(1497,139104932700348),(1498,218254736023556),(1499,130307430383781),(1500,99135643833552435346219033),(1501,224306882363473),(1502,1711543788650594349),(1503,1261030437598470149),(1504,1477232909882040388),(1505,1950085029682159624),(1506,222108798730318),(1507,1842126184926879752),(1508,15385147562958699274317),(1509,66526963810396),(1510,544961945942671368),(1511,544961945942654984),(1512,1531277205727518788),(1513,140754468716759),(1514,911213333151293993680575471624),(1515,122609976590540),(1516,15385147566807594008644),(1517,6004165240197906713947546996572201),(1518,1139527817807437981),(1519,990909030104211589),(1520,1612345298024710185),(1521,1612345298226036777),(1522,7674750867053080666247),(1523,118211594543305),(1524,1139527817807634633),(1525,1396163716596441095),(1526,77682044239939851425226918),(1527,8120664081),(1528,539803519761609985081052635269),(1529,193520556802125),(1530,9335097462319832473769),(1531,1261048030589820950),(1532,1585335794821406800),(1533,923348437818286213),(1534,15385147562959034818596),(1535,120960574963733),(1536,14021128846212858519629),(1537,1612345298024325127),(1538,1261054627659587589),(1539,563016480653590596),(1540,544994935452770340),(1541,1657368648639635497),(1542,13208332681420103868489),(1543,13209454080476299665487),(1544,66522131365896),(1545,66522131382280),(1546,13503516609348020805703),(1547,1603340847884836932),(1548,1603336998922854436),(1549,2515249074903823188992562502352900),(1550,1153060607123431581),(1551,1261054628464893974),(1552,66522131382292),(1553,1071983720276877513),(1554,1612345298225651719),(1555,15348145979623324852294),(1556,990910129817288852),(1557,1153048513099751631),(1558,1040457421494231173),(1559,14021128846212858257453),(1560,25389360799404313821626372),(1561,13134644785966536564809),(1562,71335183677961894102442152),(1563,9298285049411402465502),(1564,10920927381589449711621),(1565,1040449725718405270),(1566,3209972179398599802899),(1567,544975691784421384),(1568,544979540276445192),(1569,8117535783463230546077),(1570,463918595072901145),(1571,77380587633863380239638685),(1572,139103053717532),(1573,76170591758968490734878868),(1574,1108007568553951303),(1575,14021056788617746849869),(1576,119687382821052574121762885),(1577,194065480204296),(1578,131407143452876),(1579,9076798001594171441302),(1580,1531274456948449348),(1581,139104932561005),(1582,4612140935871996657717),(1583,120410953269398),(1584,1612345298226110505),(1585,8412674679794329354372),(1586,1026937826452086931),(1587,3579091732647842619400),(1588,9076798001593969737874),(1589,1477290092405530632),(1590,8523427200731180466312),(1591,9445872497405590012092),(1592,10367398970685036765209),(1593,139104932839639),(1594,1657393389127729200),(1595,1585335794821341201),(1596,1585335794821480477),(1597,1130504673687797908),(1598,9076798001593969074199),(1599,3579091732646768836616),(1600,1878060425020194884),(1601,981902929958609095),(1602,968391031363379333),(1603,1044947826981871749),(1604,1711436585126035547),(1605,8389361709),(1606,42540427879315699914552581945036284053),(1607,1040453574143320214),(1608,8560226109437932347527),(1609,8560257638483815964807),(1610,74357498236005667501834374),(1611,70125962606845551457730696),(1612,70126110207823587592184006),(1613,15681592505930850148393),(1614,959382182505652371),(1615,1396172512689307655),(1616,93695551274617117509566468),(1617,109957941469253),(1618,1139527816062607517),(1619,175930249420817),(1620,1711498158918041660),(1621,14698602694),(1622,881501563282706316697627066372),(1623,3407993),(1624,1139547610023633080),(1625,563016480049487932),(1626,1076486768202145926),(1627,1076488417469587590),(1628,1013431426489106636),(1629,123709890928846),(1630,188022797295635),(1631,7859218307238809895077),(1632,1585320401457192977),(1633,1139547610426384585),(1634,1153045213558153376),(1635,11363433067675876753413),(1636,7416419879479216906373),(1637,77380587629359780612186260),(1638,633901773896644844117984641221),(1639,136904298635417),(1640,633900867054688160109261545606),(1641,12101519022649973981192),(1642,40878426356972696075192227474720342164),(1643,9297915671219567656989),(1644,14021128846212858413109),(1645,3579091739247999860758),(1646,3579096241748115554348),(1647,66526963810377),(1648,131407277514926),(1649,10330568534579856220180),(1650,905307647540011140),(1651,9187514494832574906515),(1652,1612345298024783945),(1653,1585320400853270557),(1654,495449291499372592),(1655,1049447026616762533),(1656,828750302635262087),(1657,990909029164490905),(1658,16711614560),(1659,564565040003244952883033219204),(1660,68915560935102388437680260),(1661,93694960992315909223890948),(1662,1121526065091354820),(1663,1108003720128938134),(1664,1121527164602982497),(1665,1842020078028251140),(1666,6936816844380297962602180143947780),(1667,1603350193733673028),(1668,9335174024612942618772),(1669,8560329699926614810820),(1670,120960709206212),(1671,75263933990456956193144856),(1672,120960977641668),(1673,77682819007702244307738788),(1674,1031445275242807497),(1675,202324166164528),(1676,633901773896604304574043013321),(1677,10201260055),(1678,1603340847884836900),(1679,3579091739248268337174),(1680,563003285842878486),(1681,1540278906820018201),(1682,5903647236803349586053),(1683,1153060609338327244),(1684,2924665),(1685,9224480049372071608498),(1686,169328817643540),(1687,120960574963845),(1688,1139547611433074913),(1689,544986138151632964),(1690,139103053717710),(1691,1261037034668236822),(1692,12544222866020157857817),(1693,990909029500035205),(1694,1044962122311262409),(1695,1585406173766230096),(1696,8781695141208057897161),(1697,140753462108367),(1698,1387155418031472669),(1699,1040449725517054102),(1700,70126147096801536703266948),(1701,139102516387987),(1702,8560320698775479427205),(1703,1031441426750709908),(1704,8560329699926145007752),(1705,9335178530960543547549),(1706,32644723813277031559643172),(1707,544975689837912084),(1708,1607818055877165076),(1709,1108003719927685270),(1710,1121518367436087446),(1711,1040457422299799716),(1712,1139528917520588948),(1713,16980582622),(1714,140754200355017),(1715,117112082899092),(1716,30528992813381748808515604),(1717,4612140935322240884789),(1718,127008023134415),(1719,1121514519011123350),(1720,202315508588581),(1721,9187518998432538239112),(1722,1612420065151172678),(1723,2924865),(1724,140754200355045),(1725,1013427027905642644),(1726,8560329707623531487365),(1727,16712007905),(1728,1108007568553951367),(1729,130307430326444),(1730,1121518367436087431),(1731,9187519004480523280552),(1732,1108003719927357575),(1733,71637304344289428509073540),(1734,26297162171447533184950280),(1735,26297162171447533185081369),(1736,27112480797),(1737,1261048029516054545),(1738,7221384600415711196044549949669380),(1739,1387190602873348146),(1740,1139528917520589001),(1741,1139527817807241369),(1742,120410818699412),(1743,1026935627428962436),(1744,138003609215111),(1745,77380587633858428141805723),(1746,8302034753246612496544),(1747,1031445275242733716),(1748,8449599694788474871961),(1749,120960574455955),(1750,16913375373),(1751,8120664105),(1752,1031441426146295955),(1753,8560302670631463428232),(1754,36573769570975876607320084),(1755,463918595274252313),(1756,140752589652175),(1757,1153060607123661005),(1758,7674750867053080682629),(1759,175930249388061),(1760,202317522083857),(1761,138554371571901),(1762,1108007568822427783),(1763,11275468849),(1764,202317522141225),(1765,1711436585126035509),(1766,1040449724912705683),(1767,9187519006129790722216),(1768,8560320691627848442054),(1769,1062977070777794597),(1770,8560329696078257004680),(1771,64987400661665223802036359),(1772,609136020754357694537387278470),(1773,140754267463855),(1774,1819663178142818396),(1775,990910129817165977),(1776,1031445275377049801),(1777,1108007568822427798),(1778,1031441426146336915),(1779,7416419867933875028103),(1780,68727597342768),(1781,68727597342761),(1782,16980582584),(1783,131406270963909),(1784,5192923330552130452950222151884949),(1785,139104060448988),(1786,139104060448981),(1787,7859141737249454194841),(1788,544991083806138388),(1789,75566055071188231870718099),(1790,122405215083602288457072644),(1791,138003474980885),(1792,7859249834636969386117),(1793,8301958157414907936913),(1794,93693595892720407729455108),(1795,76473819383094721889534152),(1796,1071984270166999238),(1797,1837528577726980174),(1798,71335183677961894102401192),(1799,114860054490519153861533766),(1800,1842018980395655174),(1801,15385147560759206117436),(1802,959366236768223379),(1803,1013429776953229513),(1804,123709689569481),(1805,102266997989525),(1806,93089501958330262447243268),(1807,6937128842448873058569812657815639),(1808,767553050712384809165394165764),(1809,15385147558008279416877),(1810,16040902799),(1811,1697904893777821703),(1812,139102919499972),(1813,13134644787066249322537),(1814,391846156487041044),(1815,15237474527328594370601),(1816,13134536697925339783204),(1817,74960780054225078624526361),(1818,544996034963906582),(1819,950360688592978068),(1820,9335097462319832539309),(1821,136351858229289),(1822,1031442526463664276),(1823,9224480046622621474994),(1824,111234163051921928396480529),(1825,77380587620352031266087112),(1826,1153058410314768537),(1827,9187523500931043066009),(1828,1585320401322975249),(1829,114859316620739711664037924),(1830,544991086087938073),(1831,77380587534781988608581785),(1832,8744801638765309755528),(1833,8560320698774741164228),(1834,15906668685),(1835,193520556744781),(1836,1044945619904946245),(1837,544968543817842724),(1838,7416352313939464470676),(1839,1153045214430617760),(1840,105181121517887267174752284),(1841,563003285439946772),(1842,1139534415213011092),(1843,911230263721344474257608540221),(1844,9224493560170953719986),(1845,1878069770868924493),(1846,463918595072925721),(1847,626473226154803001119393161364),(1848,5192923325111779743193311751872661),(1849,77380587534781988608811208),(1850,1261089810957910024),(1851,11363649242107861958661),(1852,1139545961628704990),(1853,1153060606586691772),(1854,1265559329550417945),(1855,9445746396615218036881),(1856,222122823983133),(1857,10773389486384832880644),(1858,1585320400517701661),(1859,1540278906014343187),(1860,12618036865012607426579),(1861,13208364209366475923529),(1862,1585320400316342301),(1863,1261055726097432584),(1864,12617996332616565071891),(1865,222109469376541),(1866,29017724957491953632591876),(1867,432397797070323788),(1868,12618036865013211799574),(1869,1603336999258398788),(1870,1603336998251765833),(1871,990909030104211590),(1872,981899631423725713),(1873,170430141087763),(1874,29059514428),(1875,59243416400319521383055493),(1876,436898647314645036),(1877,6936816843473492692218193844944900),(1878,21762103707197362225094660),(1879,7932928713543084351635),(1880,15089828488003660734473),(1881,65894131933376791251583111),(1882,27114602556),(1883,1013428127752831126),(1884,193520556679197),(1885,911161349673182041492402323532),(1886,7220844858558545890270644265058332),(1887,8191322730618124664967),(1888,1040455223679312073),(1889,30830486416546749686530052),(1890,9445872513898734256301),(1891,193520556818509),(1892,15090976935049859096580),(1893,1612345298226176079),(1894,3763315956463528099844),(1895,119860794826897),(1896,307037240588872628475169177628),(1897,21761550277852453192908804),(1898,21762140573662811898560516),(1899,30224768984008543076139012),(1900,1657385142522028080),(1901,1062975420302393508),(1902,1585320401255981085),(1903,1387176309222187044),(1904,62871559102898836952203396),(1905,11363649242107862130708),(1907,954848886466486293),(1908,8744747577974843482260),(1909,29017651170518961356374044),(1910,6247229764068414440926157362839558),(1912,103915929854108),(1913,8560329705974398263431),(1915,1783478785128718412),(1917,990909029500002437),(1918,169334790332452),(1919,10920927384338698674184),(1920,9076870068535266394247),(1921,30830929165428868883472390),(1923,66526963793937),(1924,1062975421307985957),(1925,1121522215726686392),(1926,75264118773201901591314632),(1928,1333122117772058632),(1929,13245226167367962869833),(1930,12101528030949210136644),(1931,140754267521255),(1932,1860038328989302809),(1933,10920688686960707051537),(1934,12618969110132251762695),(1936,7933059319581075726472),(1937,28715308994614063085436932),(1939,1139534415213011077),(1940,10773132750418941878293),(1941,1603336999258267693),(1942,8560226109437932413073),(1943,107598198429891477224464425),(1944,2400300),(1945,234211372563734532),(1946,1711436585126027349),(1947,7708117872316008457067274237943812),(1948,1112492474403037348),(1949,10920801280799883427865),(1952,7859159753297432559769),(1954,16712007864),(1956,68916889244808478203641988),(1957,108211478923908318638039113),(1958,1531274456680013892),(1959,15384967400829514850329),(1960,32644723813294625893433412),(1962,59930162446414),(1963,11363649245956354228265),(1964,12544240880419607224340),(1965,1787969185918410761),(1966,767553956152370923124220403716),(1967,93695551288131216201687061),(1968,24190933721092),(1969,153933305774099),(1970,25389988096791959916683270),(1971,30226244885681618611650564),(1973,122416947568664268477972484),(1974,1531292598890307652),(1975,139103321948317),(1977,1333121018059104264),(1979,13134536697925339521029),(1981,12987985061900783788040),(1982,12101424440460393652249),(1983,8302034753246343725201),(1984,198180926210064388),(1985,202317387923497),(1986,1711436585126060123),(1987,1837662170403053662),(1988,32644723813294626161893446),(1989,1657385141380980781),(1990,202317522141229),(1991,1585320400853270605),(1992,1787968085936906244),(1993,459391353932275718),(1994,27112480821),(1996,76171551124786456274141406),(1998,175930249486377),(2000,3579096240098244132908),(2001,1787976882365546500),(2002,12544200348022356475909),(2004,15976758422209103831069),(2005,14647097629632178044934),(2008,807226369888206533188024401961),(2009,202316515500080),(2011,98530332314965985013850118),(2014,139104731537630),(2016,1012738319093439253095324467204),(2019,15237452008780970213426),(2023,1261055727171215367),(2025,10920688686960572833809),(2032,866661394199545996824520835094),(2034,66526292156436),(2035,1333091880732368901),(2038,1139534415548293277),(2043,732891636823281217303117709316),(2045,123705863905296),(2047,202317387915335),(2048,14020088496555383365692),(2049,1387137825308483604),(2051,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20925cfccdf1051 0x140c25983ad1f06 0x20a405a861507f2 0x24845cf84df09ba) (w 0x17cc3e0872f0f86 0x4644074b9f8dea 0x2e7c624831f089e 0x252a37ac2e30dea)) (q (w 0x1b647498b9f84be 0x8cc34380709893 0x151410181ff002a 0xccc3ff8bdb1012) (w 0x15fc01e85b1026a 0x107c31c845708aa 0x98c6d78ed1059a 0xffc1f68609104a))) (q (q (w 0x3b1c24683e719be 0x2d430a84fd0a02 0x22c43e286d105c6 0x1cbc3e189210f72) (w 0x1d8437a85f30f82 0x16c40f0859e80e3 0x8cc11b879f03fe 0x250c1fa894b0db2)) (q (w 0x98c6d782cd0c12 0x1c426f84dd104a 0x1f0c49087c50da2 0x1c62f987c10e5e) (w 0x140427e84931775 0x20a470f880e85c7 0x364475a46878d32 0xfb437ac6d90d33)))) (q (q (q (w 0x1a1c76385011dba 0x22c43e2870519be 0x13f424685010f72 0x1a1e2f987c31242) (w 0x2c8a3b0c3351b29 0xe325edc2d101f6 0x364618f80950aea 0x36442058e291d41)) (q (w 0x365640a87e1063e 0x3ad270fc1371f45 0x3a7416689151bfa 0x46473781bf1ef6) (w 0x203c1c78ebd0966 0xfe43838e410a06 0x2d430a88310c12 0x137c0a3807103ee))) (q (q (w 0x1f14382868709ba 0x248453287bb114a 0x17cc3e0872f0f86 0x203c74686f48e0f) (w 0x37f641382b7194a 0x1c143e189210e0e 0x137c26e85f30f8a 0xc5a383c0710d0e)) (q (w 0x39be1b9836d002e 0x1c2c3cb8ebb182a 0x137426f8ef70da6 0x15a45a64c1587f2) (w 0xad441981dd0a32 0xdb419984530676 0x30541fc8503074e 0x1cbc05a86150a3a))))) (q (q (q (q (w 0x1f0c53289210f82 0x9cc2f687c50de6 0x114e03886870e0e 0x1f0c38289211bf9) (w 0x1c422985f30f8a 0x114e34384dd09be 0x1c1e737870b1ded 0x29944a4836d074e)) (q (w 0x204a5a6c5eb0f86 0xc1477b8a7f1c3e 0xcec4dc836d061a 0x29943dc89911162) (w 0x10843d5430d8f86 0x5c03786850cc2 0xcec4dc836d06e6 0x204e2ea8a168f57))) (q (q (w 0xb4425186d91d69 0x16bc2e58b6a982b 0x12cc40785831b36 0x2d430a8949182a) (w 0x182426e84df09b6 0x1f0439787c50e0a 0x2dae34388310be6 0xb341688683101d)) (q (w 0xfd43f186d91d6a 0x137426f8b6b1c82 0x24843e287050c12 0x17cc3e0872f0f86) (w 0x4646d346838d0e 0x390460a848d1b2a 0x1a0c6c883e71292 0x137426f80711052)))) (q (q (q (w 0x1c1430484530d0e 0x1cbc3e189210f8a 0x3ad2229c5f30f82 0x2dae36c86839f2a) (w 0x203c60aceb90de9 0x1c441382b7194a 0x1c1434384dd09be 0x17cc3e189210f8a)) (q (w 0x4d469b445388a6 0x3d4072866e8d0f 0x14041b4845a9a6f 0x306a6cace8d1dee) (w 0x3b1c22d83c70926 0x3a1260dc50109fa 0x1cc60d8ef707ee 0x29fc33086851b2a))) (q (q (w 0x113a039c01301c6 0x4942688bdd118a 0x8b44dc89fc87ef 0x2c8c144880901d2) (w 0x2e145ed82d10d0e 0x22c43e286e90d4e 0x9cc2f987b91322 0xcec1868b4c8d0f)) (q (w 0x2d3622987f8861b 0x13f422b841f1cc1 0x24843dc88b10a02 0xfe41864b858f86) (w 0xc347208ed4861b 0x3b3432e8751170a 0xad407a80e51e3a 0x2d3409a814b029e)))))) (q (q (q (q (q (w 0x1c40fb80b50c2a 0x1f1435386f30c12 0x1f0c49087b91162 0x9cc2f987c10e5e) (w 0x114c1408aa50d0e 0x1ee44588072861b 0x354a039c7c31242 0x209c40782ef07ee)) (q (w 0x52c0a78f1d00e6 0x7dc30a8b4d026a 0x1a9c379860900e2 0x17cc3dc88b10f8a) (w 0x1c6c3624071861a 0x6bc180897e80e7 0x18e42bf8c090a4e 0x15d44f2430d8a2a))) (q (q (w 0xecc1d7853687ef 0x23142ed44538822 0x178c55082e704f2 0x204c5f445278c12) (w 0x38a41c483d5073a 0x1a1e18f80951b22 0xa4413a81331dad 0x3c4145814b08ea)) (q (w 0x1ba4353870505a2 0x54213ac5ef0f8a 0xb4407882751536 0x17bc3e286e90d4e) (w 0x20245b8880684eb 0x2a4a3a8c7ff0ff6 0x1c441748138676 0x25fe1318b98918b)))) (q (q (q (w 0x27966dc8adb0739 0x1f1438284c312fd 0x7c7b3497f8be6 0x290c10283f303c6) (w 0x4746a441e394da 0x172c6f885109527 0x2e5c5118e4f0e72 0x288e26186090caa)) (q (w 0x25fe412897f1189 0x2a6e1c680490705 0x327a550c0f11841 0x266c553866b1c3e) (w 0x1fe451188c495b7 0x2d3600e83709447 0x2e16099834308b5 0x1a625cbc4211d21))) (q (q (w 0xc325ccc14b164a 0xc3626882ef024a 0x2f6e09a89b91731 0x3934428830d1036) (w 0x22943e286a70e0a 0x1ee44c888b10f76 0xc3603886090be6 0x9dc74b84790e65)) (q (w 0x1c2432e8421197a 0xcec1cf801f0626 0x9bc4c68d1d182e 0x2d46fa86550afe) (w 0x14543dd88a500e2 0x3b2c45889b90986 0x18242f987b91322 0x3dfa137ca23061a))))) (q (q (q (q (w 0x76c2f9430d834a 0x130c49c82cd0caa 0x20720edc07110fe 0x76c4298c1d17b6) (w 0x24e412285970772 0x21fc2618df50caa 0x1a9c382807104de 0x1ee44c888b10f8a)) (q (w 0x27920edca230be6 0x164c2c884c30caa 0x76c462826f9bea 0xf4474a44798ff2) (w 0x2cfc53d80f5083e 0x4d47f289b91a46 0x22c4744833b1322 0x197603885f30f72))) (q (q (w 0x3f940708da71051 0x11e4462865d0986 0x18c1b8465d83b6 0x3a5c3ac8661060e) (w 0x116c20f83d109c2 0x4d44dc8d2314f6 0x22c4744833b1322 0x29943dc8071060f)) (q (w 0x2052038c5f30f86 0x230a428c84b1fda 0x2f6c4288da701c2 0x22c43e286a70e0a) (w 0x1c42f987b91322 0x76c32e88c50986 0x19540ac407188f2 0x1c6038883282b3)))) (q (q (q (w 0x3f4a0edc9011731 0x3cac37b447984ca 0x1d863b0845a8cbb 0x14440d38dc70edd) (w 0x195449c82cd0e72 0x1c455284c30c12 0x5644624851918a 0x5664288071154a)) (q (w 0x214631c8bb70551 0x1cee592873b0cd5 0xbb2429c3b90c71 0x24e430486551bb6) (w 0x56446284c300e2 0x2406195853c82b3 0x564038826f1549 0x24060ea890084df))) (q (q (w 0x149a137c26f1189 0x73429c80d917ea 0x25fc13785690a32 0x292038c07102b2) (w 0x2dc43c886e90c12 0x2224423888d10ae 0x2963e8807110ca 0x2dc40f088f70f21)) (q (w 0x211c446885701b3 0x29432988651112 0x1ed468e40a580e2 0x2962bd80a482b3) (w 0x2b8a137cdb710bd 0x15ec69845278e1a 0x19aa386c6591c86 0x1c143798e811d46))))))) (q (q (q (q (q (q (w 0x1e1c3c8806500ba 0xcec13181e116e2 0x1c441088471112 0x248469f4787983a) (w 0x20143a883f90f1e 0x19fa3a8c0a50c02 0x21041fc813516ae 0x1e1c3a88e6d0676)) (q (w 0x3e0a3a8c33b014a 0x1e8c0ff836d0a4a 0x1e3c4c886d114ca 0xcec0f08b710f22) (w 0x222442383f904c6 0x1d4432980711106 0x1e1e38186f48ea3 0x137c26e86a5060a))) (q (q (w 0x4d4633814f11ea 0x207c404806d07f2 0x22340528c1d0c02 0x2114443888100e2) (w 0x1d4444686530ea2 0x1a745cc475180e2 0x358c26d88cd0df6 0x78409a8e6d0686)) (q (w 0x307430088150ffe 0x218c0388865014a 0x219432987511076 0x202a300c0710ea2) (w 0x211c4468e4f1c66 0x1d46052860100e2 0x1d446588e711459 0x180432a8601014a)))) (q (q (q (w 0x18060388834814b 0xfe41318bd51755 0x1d46397872515ea 0x349a3c7c6091275) (w 0x11443c784bb099a 0x1e3e05286010bbe 0xb4417f89271ead 0x1804329878e8f6b)) (q (w 0x354c1dc88508f1f 0x2f7422785d10bb2 0x2116268812505de 0x15c428c38f02cd) (w 0xdb45998ed890af 0x1b2439087a51472 0x1cfc55248c587f2 0x19646588d091ce2))) (q (q (w 0x296300878f014a 0x118a300c3090ef9 0x15bc2af473f89d6 0x170c4ba478f86a2) (w 0x23360db83091ad2 0x23b247bc42308c5 0x126434949278afe 0x24e653f8abb200e)) (q (w 0x259c4cd86fd0ce9 0x33ec5f582890cd6 0x24ee07480fb04e6 0x17dc4bacd7f105d) (w 0x113c549844692ff 0x209449d882c93cb 0x312c23e839b1e1a 0x175428c831f0892))))) (q (q (q (q (w 0x3842bf85390a7e 0xa241458627035e 0x1bf445b89671172 0x13d43ce82ff0df6) (w 0x24ee15e880f04e6 0x24ea511c4a5101d 0x20dc15e8a2307be 0x24ee4bf85f70aaa)) (q (w 0x208c511c2630f69 0x20c251cc8491116 0x28e44128a938f8e 0x155415e82731276) (w 0x98c3e5882a9277 0x155415e880f104a 0x26fa49dc8371276 0x6f43d84a39894a))) (q (q (w 0x2ede2c085b09667 0x3d47c08bb50569 0x15625eac27301ca 0xb6a54ec55b153a) (w 0x106435289811462 0x6d4185896e85b7 0x2f6e2e489fe9463 0x354163818502e1)) (q (w 0x16ca5f4c63717bb 0x23fc39c4bf5946e 0x182c1cc898c91ff 0x18dc1668bee931b) (w 0x58a5f7c4b70c16 0x14ec0c182f30536 0x18dc39c8ec5058e 0x17241bb837d06fe)))) (q (q (q (w 0x26545f4846708ca 0x142430583990852 0xbce25b850d0346 0x15fc1bbc67b05fd) (w 0x2fbc5e987ea86ff 0x2d425b8509081e 0x1194005835e8cf7 0x18dc1638bdd02e2)) (q (w 0x2f4e6948c1682e3 0x182c2868da31329 0x2d44164bdd896e 0x179c5f48de297df) (w 0x2fbc4ca817182e2 0xe6c33d8413034a 0x1434284860b0732 0xe6c0b8467b896e))) (q (q (w 0x265425b850d0c16 0x5c605a882d17ba 0x265431b81850351 0x5c420788ff10f6) (w 0x12dc284850d0c16 0x21ea0b8c67b016a 0x142430588ff05e6 0x12dc0b8867b016a)) (q (w 0xe6c0b881a70826 0x12dc284850d0732 0x122c163818282e3 0x12dc30584250286) (w 0x143430586371056 0xdca0b8c171096e 0x1a9c532814f18fa 0x118a0c1c7c50f86)))))) (q (q (q (q (q (w 0xc2460b41858696 0x14e41208e0c858f 0x61627481848483 0x1cfa179c3d50739) (w 0x1c09f44b78bca 0x1cfe0368c528cf7 0x3dc0a880170879 0x1d9c48987710d4e)) (q (w 0x16841ab8e0891ff 0x16242c08eec932b 0x53c009814a97bb 0x7941a18c4497d3) (w 0x305e5de8aa68687 0x306e2f284eb1f79 0x1562629c6090c71 0x34262ef85190aca))) (q (q (w 0x28fe0b38a3f1051 0x359a4cbc2dd132d 0x12441ca4d278bb2 0xd400b8ba49a63) (w 0x52c0a8843d086e 0xdc01c854a9a7f 0x118a612cc25029e 0x2ad26cac5cd0bb2)) (q (w 0x246e48d87d51a52 0x163a5aec3fd16b9 0xa922c7c6dd0f2a 0xa0416682d9109a) (w 0x34a62b2853a8f2b 0x188c6cdc6051479 0xcec4da4da3894a 0x149e19d8526936b)))) (q (q (q (w 0x6bc2de89270a7d 0x249e16982910516 0x259c45888e91d31 0x3c40a5869f0d3a) (w 0x2d4038886a91d3 0x376e1698e5a9b73 0x2f5a6f8c097107d 0x1a3c38a4dfd89e2)) (q (w 0x30344494345868a 0x107c2388454981b 0x1d5e1d387569c13 0x38a6227848d0c4d) (w 0x38a2719c3250b31 0xdb2714c3010a4a 0x359c1974e4d866e 0x396e0708b229c9f))) (q (q (w 0xb026d2c4c91b49 0x3eaa72ec1611cba 0x107421b4e6181da 0x313626d8c4c9ce3) (w 0x24aa595c4c11655 0x24ae1fc849d0c02 0x3a161818587113d 0xc4a748c13f08d9)) (q (w 0xc4e25086dd0e22 0x2afa749c4911911 0x17bc3dd89131172 0x1b7c64d86e4957f) (w 0x2bce5798d229937 0x2b8274ac4c5089d 0x23845db4ebb89d6 0x290a470c26314d2))))) (q (q (q (q (w 0x160448d4ebd83c2 0x12ac65989a69237 0x3b162198626934f 0x6aa3c7c5e70f1d) (w 0x17842314ec7898a 0x3b5e24a86229da3 0x3a1276ec5870c3d 0x3dc3354e85894e)) (q (w 0x13ac7684ee581ce 0x3bbe2b58c949da3 0x27fa4e2c0e11389 0x13142234ef58ae2) (w 0xb740de8ede9df3 0x3cac7994f0594c6 0x3bba787c01f1e1b 0xae410e4eef8bbe))) (q (q (w 0x3c962b989fe9e3f 0x1a8a799cb571369 0x3d6279ec14f0ea2 0x2bb620c8ce315da) (w 0x309a11fc23f163d 0x2d6a300c3f90c02 0x4d44da4b1f8472 0x2d6e2de87bc936b)) (q (w 0x3e1422a4aff95fe 0xfe427d4c27883e 0x13a62748d809e7f 0x11627a1c4e51b01) (w 0x3d940a84f478b76 0x183c71f4f53829e 0x10d450a8f149c7f 0x19540b84a158832)))) (q (q (q (w 0x394e72989fe82e3 0x16e43f34f658706 0xedc42947e78b76 0x47422548538b9e) (w 0x187e3f3861e9ecf 0x385a3f3c0e50cc1 0x143472f851109ce 0x2bcc4564e178cae)) (q (w 0x23ec4e74af38832 0x3da616c88fb8c4e 0xaac6b385330895 0x392e45c8e4a8a67) (w 0x259c45c8afb1ead 0x392e4b38e4a95f7 0x30f27abc5b90c45 0x28b261ec0e5036e))) (q (q (w 0x33342fc4ccb9996 0x234c2e585d10772 0x3e22469c449089e 0x244421a4ccd8b06) (w 0x2d22488c913114a 0x1cec34c4e4f9c9e 0x1b341024f71825a 0x137c19a88aa9eeb)) (q (w 0x3dfe25085029ef3 0x14546aa4f8987e2 0x1c044e74f9783c2 0x1d327cdcaf505b2) (w 0x9cc36d4f9f83c2 0xae017802a8db7 0x53a017c31f1a91 0x352609a8a0f15aa)))))))) (q (q (q (q (q (q (q (w 0x283a017c02f1a9d 0x98c0ff4fa3835e 0x78419d8a329f4f 0x137c1f4867e9f57) (w 0x3eb63748a0e8cff 0xa247d7c5bd14d1 0x1e143c086e90fae 0x2bda7dac5811a3a)) (q (w 0xa4c234847d07b6 0x118a7dcc5e70846 0x3eee2f3855907c2 0x60a7dfc4db19bd) (w 0x2e8c64a4fc380da 0x1b436689c09747 0x27060368c128d9b 0x2c362f383571619))) (q (q (w 0x1dba7e2ccbb0055 0x304a7e4c2370462 0x5d27e5c05b0262 0x109c64e4fcd8906) (w 0x3c0e1e68f02993b 0xb8617085890c4d 0x16d42c38ef70801 0x1e7c39b859f0b62)) (q (w 0xf347d8871b0e26 0x3a8c22c81e103f6 0x4d40028b970842 0x376a0fdc06100b2) (w 0x28ac0cf440184e6 0xe8418b41998332 0x1b561f586d4862f 0x34a239bc4e51bc5)))) (q (q (q (w 0x3ebc147479f8a32 0x1e143c086e90fae 0x3d9a147c5811a3a 0x12f42244a2b8642) (w 0x353c2ea853a972f 0x3a52694c31f0ae2 0x44c2244e958232 0x3ea43b34f67884e)) (q (w 0x31b41b04fa98ee2 0x2212636c0070116 0x2e4a7d8cded133a 0x33c40b38449004a) (w 0x2e4e0d184c51d2a 0x33c624e8c4f1291 0x3f461cb839b09b1 0x14026e8c5711ba1))) (q (q (w 0x21342244fd38e7e 0x3f56218848d094a 0x3bd26bdc3251af5 0x172c2e48933063e) (w 0xe6426480a29faf 0x132608a815e8147 0xb1a12ac255015d 0x30aa163c7d50efe)) (q (w 0x16842ae477f8cae 0x1e942dc8c809857 0x238e2c085af11c6 0x3f662c88dfd1ac5) (w 0x4a23c1c9210f05 0x12ac7b44129800e 0x1c8e3918f829fb7 0x17446d08cb71da1))))) (q (q (q (q (w 0x282650484f8996f 0x1efe0dc87bf1871 0x17442fc8ce108c5 0x3c6a61cc5dd0c96) (w 0x96c2db4ce184ca 0x119c24285da84b7 0x176a768c0cd01a2 0x112c2408fb901ae)) (q (w 0x179c2118ed10892 0x226428140d78a32 0x32ac6e2835e9133 0x9561f182549da3) (w 0xf8e031805b14fd 0x22ba78dccab0739 0xf641ea8fb9918e 0x3f7e2f088f69fbb))) (q (q (w 0x1b47e78f531ef9 0x3f8e44a894a9ea7 0x3bd27f2c5811f05 0x3bd66a7831f0baa) (w 0xe6c1ea8fdf09a9 0x1c2c73744d58762 0x300e6018c9e9fd3 0x176a616cc2d0019)) (q (w 0x37f43284c9f81b6 0xccc2a34feb8bca 0x2bbe1818aee9fdb 0x3bce28c85691de5) (w 0x2dda6a3c35b1a8d 0x136c4fa4b77823a 0x27d623484670666 0x233a786cf0d0c4d)))) (q (q (q (w 0x3246ae4fef8246 0x2c09440c99b0a 0x111c067848a8253 0x3fc6307864a819f) (w 0x108c69780c912b9 0x3fd60d2850a9fe7 0x2ad645288b91569 0x68c00481150145)) (q (w 0xa41dd832c9ff3 0x16045138f589ffb 0x289e45289130612 0x401642482bd1019) (w 0x8342af837b0f3d 0x177c28c85710416 0x1f9e07a87e6a013 0x269407a801512b5))) (q (q (w 0x9e01383c2a017 0x39fe0d284c51cfd 0x279a4e1c42d1385 0x91415449e7885a) (w 0x32806c1d10a72 0x754006500f95fa 0x1b461f500fa01e 0x64e0c989ce987f)) (q (w 0x29c31a501180da 0x23d603688f4814f 0xe72809c4cd0c71 0x200a71fc5a11c7e) (w 0x20fa80ac801016a 0x296a80bc83d016a 0x2bdc29b4a5b93f2 0x21c405a887aa033)))))) (q (q (q (q (q (w 0x407605d81aca037 0xf041dd83b5004d 0x12f409443b5877e 0x4a6212844b088e) (w 0x2bdc80c8d8b0f3d 0x33f26c5c5650a32 0x17ca1e0c3c10776 0x75a514c3091452)) (q (w 0xe944a5501f98da 0x19f21d2cbbd0c4e 0x1f143798039006e 0x79a33ec7b91162) (w 0x3aea039c34700e6 0x79c15a4ebb8bca 0x71679881c483cf 0x180c2dc8d750ca1))) (q (q (w 0x35f62b48d7c9aeb 0x5c2810c5e1090d 0x684573417189ce 0x14c632c853095cf) (w 0x332a7a1c4291e85 0x13b43bf4ccb8cb2 0x3f762788fdc8eff 0x3eea051c0090145)) (q (w 0x13c47dc4fbb86ae 0x13561eb84d49f73 0x390a039c03f00e5 0x47c72745f58bea) (w 0x19fe19a867e9c87 0x202a488c3091221 0x356c66a4d0f9a1e 0x28c60808a3099ab)))) (q (q (q (w 0x2d7217bc8d705ed 0x93405748d783ee 0x30b2126c0c10172 0x15fc6e947318e62) (w 0xc042198dcb1c96 0x6625aec2d31172 0x1eea616cdad1dd2 0x88c5b14ac7958e)) (q (w 0x1814238862296c7 0x21dc05a886c9ba7 0x3ba61f88f8e9c9f 0x16c33782af1ec5) (w 0x336a5e3cbc700c6 0x8b42944f8f826a 0x14b62c0852c8a53 0x14ea472c2df11c9))) (q (q (w 0x247a811c5670646 0x247e2f385190ace 0x34a443a826f1101 0xcac09389d70f3e) (w 0xef44ff426f83aa 0x212a694c519089e 0x13ac6c0484b999e 0x4446d54ccf8bca)) (q (w 0x348c1b284569b57 0x115a1b2c1351162 0x3c0e09a8d231e06 0x3f3c4618ee506cd) (w 0x5321b3c6a70e0a 0x21ba812c06101ee 0x16ba813c0b500e2 0x10241af50298b1e))))) (q (q (q (q (w 0xe5c2848da108c6 0x3b72204c5d10b8e 0x1cfc5274edd874e 0xdcc18b83708e7f) (w 0x40ae7228826862f 0x5d2391c7231771 0x22c2644175844a 0x2ee603389b28993)) (q (w 0x2c42377c6ef0569 0x25ba588c913114a 0x264445a496f95a2 0x22d63e287b90de6) (w 0x320a568c1e10be2 0x12d468a502d9b4a 0xd433e502f884a 0x1de03b800c8cfb))) (q (q (w 0x33da818cef705c5 0xb2459a8e430bb2 0x109425a88f299ef 0x106c20e828291e7) (w 0x379a141c43d086e 0x24845d44de7827a 0x2da25d4c5eb0f86 0xd12819c13b0856)) (q (w 0x4b461043458072 0x6bc5845035964a 0x160415282a7059a 0x3d641d68ba49613) (w 0x2e927acc309087a 0x3dde2df8c331eee 0x54281bcee51335 0x2b12758c14b1d62)))) (q (q (q (w 0x163612c82d70b1a 0x13741ca8bbb1efd 0x59a562cf8709be 0x2d442da4f7f8232) (w 0x1cbc3e1892109f2 0x379c0c84b518f82 0x2c3e1af8b0e8323 0x2f127c3c26713d9)) (q (w 0x1a445ce4bc58db2 0x40e64d48292973b 0x342a648c3551921 0x15ac6bf4d0b8ad6) (w 0x252c3878f36a077 0x273a79bc3a11336 0x3a4c5dd4d779aee 0x3cdc7c1503d8b02))) (q (q (w 0xfcc4a38c329e6f 0x300462049478b02 0x4d456e4c41860a 0x40fe193844e95bb) (w 0x6bc5818c6b0f3d 0x28041018f3b03ba 0x14fa635c06d13e2 0x25941c1820d0766)) (q (w 0x17dc66850418636 0x39c1f18c1699a3 0x1a9c45c814b029e 0x293c3b887670e0a) (w 0x108c0648c62a087 0xb1e163861ea08b 0x22e48218bb5182d 0x1dc43b388ff0e0a))))))) (q (q (q (q (q (q (w 0x15542ff5047949e 0x410e24e9042a093 0x140a51cc2d91471 0x213e16c84a5109e) (w 0x66e16c84a50335 0x17042e1876317c1 0xecc80f47639f56 0x33f44ff8f650486)) (q (w 0x12747a64f658f3e 0x1d9c2dd8a069e9b 0x327e2178c9e940f 0x166c6e48c6b0f4d) (w 0x31ae13183f91a02 0x27ce1f4833713e5 0x28d626e841f1469 0x155e23685570ca1))) (q (q (w 0x14027d5c6090cb5 0x454692501f87d2 0x197628a865c9a4b 0xb641d2c3a50a05) (w 0x2cf474c504b894a 0x31f42a54b3d8bd6 0x170c20b85bf056a 0x11dc00e83148a97)) (q (w 0x1b743858bbb18b2 0x13f42818c8b182e 0x7c5e74c599cae 0x162412d4c7d802e) (w 0x7d602381f484b7 0x3fd2557c131155d 0x9dc0f34ff5898a 0x413e07589fca09b)))) (q (q (q (w 0x3282828c3cd0a8d 0x13a41ce5053825a 0xd6c58244e99e86 0x415e2f18ff0a0ab) (w 0x261a82cc49f10e5 0x2564456505b8036 0xdb459885b4a0bb 0x40fe260903e9663)) (q (w 0x209a82fc13d1a8d 0x13bc7f84a6b94d6 0x9cc64d8ee2a0c3 0x237609188dc9937) (w 0x326a377c1e10ddd 0x9cc3774ee381f2 0x3bf60d78efc8ddf 0x2552831d00b1769))) (q (q (w 0x419630784ef02de 0x3b82833c01b1d55 0xad26e6cdcd06a2 0x57a290c2730a42) (w 0x378a264c4c919ca 0x24fa672c5e509de 0x3b8608f893f8982 0x33247578de70019)) (q (w 0xe840988f229993 0x54420e841b002e 0x34e457c814b0a06 0x1a9c24f80f315e2) (w 0x24843dd89130f8a 0x140a578c5ef0f86 0x27244eb4d398792 0xb7c2528b5a9bcf))))) (q (q (q (q (w 0x255e2f7895711ca 0x2d6e40c803b102d 0x3abe43c803b10dd 0x205a791cc7d153d) (w 0x11b2834c49d094a 0x409c43c446d9906 0x1e7c7198538a04f 0x38ce0eb85650a32)) (q (w 0xc7c14f8d2919f9 0x34a659a85651abe 0x41ae1ad8ba31a8d 0xcb429c81d51c19) (w 0xd741cb89ff0b32 0x156c2ac822303de 0xbfa54ec519153a 0x279c1ce4bf597ea))) (q (q (w 0xcac1de8cfc93cf 0x159428c8d4d141a 0xa2c0728eec941b 0x183c2168e689a9b) (w 0x38362cc8e0ca0db 0x41be4248c6b10cd 0x2062194c3290739 0x3f6e41f88691fb6)) (q (w 0x296437e85bd1521 0x41c613189cf1523 0x39a2839c5bd11d9 0x118a23fc61308fe) (w 0x2e2419984db082e 0x180624e86011256 0xc043b385131901 0x190c2238501135e)))) (q (q (q (w 0x29047f9842309b6 0x2a5e3538a968c27 0x1a8c3d389f11ea5 0xfe451c87511f06) (w 0xa040368581012e 0x34ec6d5800c9903 0x1dd63ba83889cd3 0x3d4e2d083571f71)) (q (w 0x1ca27dcc40d0a21 0x25b6035896d0a9a 0x22fe30284dd117d 0xbea83ac281057d) (w 0xbee16985c30b76 0x2072839d0730515 0x259c39e50778f8e 0x123457d473d836e))) (q (q (w 0x2aea39ec2d30e7a 0x3940a483e30cfe 0x41e63378ac495f7 0x204262dc2cd18b5) (w 0x3134370507b9472 0x1b44fa812b1fa6 0xe3a626c3f913eb 0x25c4134fd380d6)) (q (w 0x27d621189f4a0fb 0x25ba83fc7c710f9 0x66a466c8cd0b7e 0x20744b7c26307f2) (w 0x12947b4508190c2 0x420c6408814a107 0x28e43fb50858b02 0x420684090850ffe)))))) (q (q (q (q (q (w 0x160445288b91425 0x24b62ea892c9427 0x1e041ba805d1eed 0x23327bbc3090e4a) (w 0xe72466c309036e 0x34ba25fc4bf09a6 0x29f483e508792c6 0x422e09581e6a113)) (q (w 0x22c4352822f1e05 0x1b9c2538495116e 0x3e44568a850dbe 0x20dc1698419026a) (w 0xcf4487422f816a 0x1b43918d8d07d6 0x2e2424a84a70b02 0x1c8e05a88370832))) (q (q (w 0x252a456c263176d 0x9cc5244c4f989e 0xb4c17d87b69493 0x412a17dc0f90b02) (w 0x44c15447b79ba6 0x49c15f4d8d84f6 0x288a825cefb089e 0x19ac341508d84e6)) (q (w 0x57c69280768d07 0x2c2e26e8b0a80ef 0x40425ecc58117b1 0x421c6314d2585b2) (w 0x421e36e8ac4a023 0x1bec14482ff045a 0x1bc445b89671242 0x188a847c2d30dda)))) (q (q (q (w 0x3d1c36e88ed1c16 0x8b426f88b91162 0x7f4455869f0d3a 0xdc01f814f1a92) (w 0xb4c84782b51d9a 0x3d40728273026a 0x7e42a081f7106e 0x20da01bc1470502)) (q (w 0x29240a3828103f2 0xdc0a5869f12ce 0x3c7c4134037826a 0x99c49241f9806e) (w 0x4e419e845a9157 0x29162c38a44924b 0x282624886051411 0xe242ae8def0715))) (q (q (w 0x382e15e87f89a93 0x266c09c801b0cd5 0x3a8c144828b058a 0x9cc37986e9056a) (w 0x382e705821ca11f 0x140a848ca631295 0x2433d50939f52 0x35e464682be8cf7)) (q (w 0x330c2618ccb1962 0x2ad437e4c8d8cb2 0x3da43fb5095939e 0x35fa84bc48d098a) (w 0xafc59a50998aca 0x166c30188e0a137 0x350a470c64d0c96 0x2944154d438b42))))) (q (q (q (q (w 0x20dc661909d816a 0x20c4412882d0f8e 0x23844124cc389d6 0x358c41b82d31062) (w 0x35e472288271986 0x21aa470c5df0cae 0x20ba661c0a5016a 0x23863fc8e0b11c2)) (q (w 0x427e2c083091569 0x42862618e730a21 0x417e086905f0019 0x428e211895d1a5e) (w 0x3d926f3cde7104d 0x14642ef856b090e 0x4296112827e9ecb 0x2bc208901d02cd))) (q (q (w 0x2d8c13680070052 0xedc6b6901116ee 0x108c08f853319ee 0x238427a8e0b2146) (w 0x30d2014d021166a 0x9b631a80c10b2a 0x104641486011055 0x187c1e88f770fad)) (q (w 0xc24495861b11c6 0x14ce1fc849d0b02 0x165671f83991b15 0x77415481af1aa9) (w 0x16842ae85d70a26 0x2e5a30dc34d1a7a 0x38a4509461f884a 0x18d645c8581156a)))) (q (q (q (w 0x9023ebc23d1869 0x14642ef84871b5a 0x429471f42418aca 0x1e7c1968e471c66) (w 0x159428c8e0b0bbe 0x238e00588e11a02 0x74413f8e3f11f1 0x146430a85df044a)) (q (w 0x2c4708d010aca 0x24ac24381d69257 0x185470585df11c6 0x278432048e38aca) (w 0x19e43cf492b8b46 0x27864ed8b668cf3 0x9cc3798beb13f9 0x325c0d08b7296cf))) (q (q (w 0x177c4ed83551606 0x27a25b9c5650a32 0x14e40d78e4b0dfa 0x3a943ed8dcb0afe) (w 0x2dcc0068dfb091a 0xc6c1918e0d0fae 0x190c31e82d31eca 0x121c49d882712c2)) (q (w 0x177c6b282c90482 0x1fe430a84f51c16 0x238468085650a32 0x14e44b38fa28483) (w 0x16cc17f857f0dfa 0x3a943d78dc715ca 0x10643cd880e8b67 0x16cc13681a11056))))))))) (q (q (q (q (q (q (q (q (w 0x382c4138d8b05a6 0xf041cc8d010b36 0x238427a839708a6 0x238c24385190aca) (w 0x904556800713b6 0x14643fc8e0b0bbe 0x20c44708d010aca 0x17647ea4241905a)) (q (w 0x22e41008bfc84db 0x2092100c49d0b02 0x9b456443c18f8e 0x14cc1fc882b0f2a) (w 0x209441482631742 0xf0441382bb0592 0x16043fc8e0b11c2 0x127441542418482))) (q (q (w 0x166c76c882884db 0x1c046808dcf0e5e 0xb4c3e389cf1062 0x2094131824111c2) (w 0xa45aa43c19c16 0xb2459a88310822 0x177c1e088270576 0x1fe4120861511c2)) (q (w 0x9064968d868053 0x32ac2778dc519a1 0x2740d0824c8593 0x351402b87f51046) (w 0x1ba44f88aa30ef6 0x21cc3d787a70666 0x1c50685b5192a 0x40e41fc826304e6)))) (q (q (q (w 0x219c2299005104e 0x40843e8859b0c86 0x373c4b08b351af2 0x20c428c85651a02) (w 0x238427a8e0b0bbe 0x1f4441b43c18052 0x114e2b280290823 0x3594299c0a510d9)) (q (w 0x222c43b8aab016a 0xa470583c108a6 0x9e423f839c8783 0xbb415882291766) (w 0x26142d182bf1c72 0x34044b086090ca6 0x201c40685190aca 0xa44708e0b0782))) (q (q (w 0x114e05a85328783 0x26223fc029106d 0x68401185d91a8e 0x2cdc0b08163054a) (w 0x2c1204cc2bb05de 0xbc4174853383de 0xe742ea8bb3143a 0xba6672835b1a8e)) (q (w 0x8c31d8fd302cd 0x26459b89a9035e 0x11fc70588e10576 0x134c464409982ee) (w 0xe74050813b0577 0x194c0af82c91ea6 0xe3c3e88ded0c12 0x18ec4b680570fc6))))) (q (q (q (q (w 0x26441381b7119a 0x177c412882b1052 0x11fc1e08e0b11c2 0x26670583df02ee) (w 0xbc641d83091079 0xf7e28084710965 0xf0404c8ca31055 0x12ce329902a8133)) (q (w 0x153c35044d38bbe 0x2ecc1668773118a 0x194c1648f53073a 0xc243e88ded0c12) (w 0x134c1398a23102e 0x238423f85df04c6 0x422a269c3c10132 0x19ac23486f30d8a))) (q (q (w 0xccc01c80fd0ee2 0x140c2e18417083a 0x2b5c567897d1566 0x20f440882f1093e) (w 0x177c2a083f909a6 0x238404c83c11c16 0x177c3da84b289a7 0x20ec131847f0782)) (q (w 0x134c04c88151c16 0x26413984b28133 0xe7204cc47f0bbe 0x428c6b084bb1ada) (w 0x26623f80990846 0x42408a82e90019 0x194c7a98ded02a6 0x2054466881685d3)))) (q (q (q (w 0x40ac13987b505d2 0xf042ef82630ca6 0x12ce04c80e108fe 0x240c4088fa919d5) (w 0x382c2f48ded05d2 0x20ec41e83f911c2 0x26423f8e0b0966 0x47482f42e991c2)) (q (w 0x26604c82e90846 0x11fc1e0851d2139 0x26604c882d1c16 0x1fe2174c4d11031) (w 0x102c1c640998132 0x20dc48480988783 0x39645fc40298052 0x22c43b884351a46))) (q (q (w 0x1a7c34e86a71226 0x2fe204cc419093a 0x244c3b2843514be 0x15c41c87471162) (w 0x3dc0738099029e 0x150424e84191596 0xa409a856b06c6 0x12844588f028133)) (q (w 0x273c47d84210df6 0x2b1416b85890cde 0x18409a8d21210e 0x7ec0a5405980b2) (w 0x1b44458872f13da 0x1dac38286f30d4e 0x19c02c87710eca 0x421a02cc263026a)))))) (q (q (q (q (q (w 0x1a9c16b81fb8ee2 0x20f402c814f0326 0xa42a081350132 0x16641383631e3e) (w 0x8a43cf829b0595 0x34c1ce900d0636 0x168c31e906d085e 0x9ec28c856b0c82)) (q (w 0x2e040068eef07ba 0x25f204cc56b0a32 0xf9c1808c8b206e 0xd544ed89e10712) (w 0x146468080990066 0x21a441f8097093a 0x359478f802900b2 0x20dc2ef856b0bfe))) (q (q (w 0x2c202cc8271212 0x1644ea40999c32 0x35cc1ce40599aca 0x53c02b8be71956) (w 0x20f45d687710d4e 0x242401480971092 0x9040958dcf08a2 0x361c2ea846309b6)) (q (w 0x25d42ef83511e3e 0x166413856b00b2 0x1c043978bb71061 0xb3441b8dc705fe) (w 0x26bc011859b0552 0x133464383b1071a 0x3bbc807834d073a 0x17642b58f1f001a)))) (q (q (q (w 0x110421384250baa 0x276c1c440b1887e 0x10fc058819386aa 0x2c62ef856b0baa) (w 0x50214dc9510895 0x3da2217c029028e 0x12ce40d847f8b02 0xe74241842f1c29)) (q (w 0xd5414d8319001a 0x2c446f834d06a2 0x120e25988368537 0x12ce24684bb097a) (w 0x17a47e886151215 0x12cc1ce83630a82 0x3c7c420831f10fe 0x23ea269cc9d0632))) (q (q (w 0x98c2c0861b059a 0x3c7c420856b0226 0x327418f887f106e 0xe7424684d309a2) (w 0x210418f887f0966 0x134e64e83191e3e 0x3c7c01480971049 0x21222d9cc9d063e)) (q (w 0x114421744b18962 0x36341118cbe885f 0x312c2ae818903e2 0x36741ce86530b42) (w 0x134c2d9842f0ce2 0x2c64e81130632 0x2c42b58d651e3e 0xf5c32841898536))))) (q (q (q (q (w 0x11c111c38b03e3 0x34f42d085cf0aba 0x20c44568836885f 0x134e3b5872f104a) (w 0x140c1f38c9105e9 0x1204328859b09a6 0x194c6b3839d08fa 0x15ac6b2848d085e)) (q (w 0x1ec20a42f58bbe 0x12061c183890762 0x10bc240844505e9 0x3c7c329800d1a52) (w 0xa6c05888df1aca 0x40ec0c4856b0bbe 0x2fb217ac82700b2 0x34a404b883f1b12))) (q (q (w 0x3c7c0148653001a 0x237c2ef856b1aca 0x111638e8558885f 0xec41ce83d707b2) (w 0xe72269c56b0bbe 0xe2c18c80471856 0x134e2b584d30706 0x12ec2598d2910fd)) (q (w 0xbd4420800d09a6 0x2c446f829b0312 0x40ec02c88271e3e 0xb642c090948163) (w 0x21fc40d890b1082 0x1124180831f024a 0x15042f484251a22 0x35220c4cf1f06c6)))) (q (q (q (w 0x315214dc045009e 0x15742ea84470632 0x15ac0c485df0abe 0x37bc1eb844485eb) (w 0xe2c4b28389073a 0x177c2b582f5008e 0x175446f40478312 0x3c7c0238eef001a)) (q (w 0xc8482540479ece 0x341aa80468313 0x15ac2ff81891ece 0x2072023cf1f0bbe) (w 0x137460a88231fca 0x1dc4280865309be 0x1a94353872f0e06 0x384092814b0d46))) (q (q (w 0x156217ac029026a 0x113c2ea84251bde 0xbd404b44458892 0x194c66b42f58052) (w 0x230c35387710a06 0x108c21744b38052 0xbd440884b3107e 0x38414f81251abe)) (q (w 0x359478f83e7088a 0x15ac2ef8f670bfe 0x20fc1ff84b285eb 0x20da217c7e51022) (w 0x98c0fe880f05b2 0x10bc04b81350ca6 0x4941208f1f0052 0x1ddc02b804501c2))))))) (q (q (q (q (q (q (w 0xbd46e88c910716 0x11c2b58d651e3e 0x17fc0c48f67001a 0x2d0c78f85df0ad6) (w 0x40ec0588f670312 0x177c2b585ff00b2 0x21d2023c8271e3e 0x166420885f1b1e)) (q (w 0xf7402c8cd10135 0x38dc1ae830107b6 0x105c2ea8423089e 0x2f7c093802b0ba2) (w 0xa42ef8333001a 0x1922058cf671e3e 0xc9c2fb839d0b42 0x10942278e37192a))) (q (q (w 0x49c01585d10baa 0x2c478f85df17be 0x3492015cf67001a 0x21d441b881b026a) (w 0x4202058c84110be 0x41ec4214189828e 0x23d20c4c1891076 0x21240fec86707f2)) (q (w 0x4d46f842418312 0x19142b142418482 0xbd62ef8fdf1b12 0x2ecc17a82410161) (w 0x494180832f0bb6 0x318c2238297053a 0x1c2188f1f0052 0x177c2fe85650056)))) (q (q (q (w 0xbac17285328163 0x5d467742419586 0xeec120819d0552 0x3d9c092844f065e) (w 0x1b43a84175800e 0x52c44588670d46 0x62604b81350312 0x210c4088a391091)) (q (w 0x42040fe419d9076 0x4d4070844f0602 0x51c0ce80970312 0x2946f841898862) (w 0x20bc0ba81898312 0x2c42ec84250846 0x15940158f1f0052 0x362432185628163))) (q (q (w 0x7f62ef84231fbe 0x62678f81890051 0x176467c42418aca 0x349441b42eb98c6) (w 0x21d440d8cc3026a 0xa4120884110be 0x494120cf1f0aca 0x2c42fb81fd05d6)) (q (w 0x159401580071e3e 0x20bc04b819c8163 0x17dc12084511bda 0x318c0928f1f0052) (w 0xac00380b10baa 0x177c32441fd8aca 0x2c42e7854f03fa 0x157c0ee89b28163))))) (q (q (q (q (w 0x206c0928c630baa 0x1b400382631a4a 0x330c09a883710be 0x3c7c014884110ea) (w 0x7f605885df0056 0x212433f8d211295 0x296a120c1351076 0x2c4c0a786a315ea)) (q (w 0x8e411580bb0482 0x12c56182a903b2 0x276c1cf81dd03de 0x175419783bb0abe) (w 0x318c22784450bb2 0x29409a8189024a 0xa40a381fd1be2 0x177c01580071e3e))) (q (q (w 0x190c2ae404b8162 0x108c7ef8d8903fb 0x290401585df0096 0xa5c320404b8162) (w 0x177c2ff8a410892 0xa7c3cf42978a32 0xc9471f42eb889e 0x342414b85d905d6)) (q (w 0x2c42ff804b0a32 0x2bdc175404b8bbe 0x2c4c12040b1966a 0x8e411580bb029e) (w 0x8e609a82a903b2 0x62411c85a31585 0x12402685df0ab6 0xebc1cf85d500a6)))) (q (q (q (w 0x1764221839d0776 0x1d3c35380a5000e 0xc0402c8df11a46 0xd6c1ac84250162) (w 0x105c02583330056 0x231a02cc0291e3e 0x1642a885f709e6 0x1c78f844319f2)) (q (w 0x109405885d906b6 0x166015804b06b2 0x217c43a8e7d19c5 0x38409281891082) (w 0x10940588059089e 0xccc78f8029082e 0xac025835b06b2 0x21d46388ce280b3))) (q (q (w 0xa40c4884110be 0x12c1ad83331e3e 0x38422383010056 0x2c602c8449024a) (w 0x14642b282970ab5 0x12c02980590162 0x4264015c5df0056 0x16620681a88097)) (q (w 0xe5c3bf8d2f1e91 0x4112058c04b0056 0x13ac416418989d6 0x1c144f688188473) (w 0x16dc22787af024a 0x411428483e71b3e 0x98c11c9045149a 0x20fc01586570096)))))) (q (q (q (q (q (w 0xac02581891e3e 0x175422e81748473 0x4946318d27082e 0x1c1445889ed101e) (w 0x5d609a87af0f46 0x49463185d11e2d 0x6e46718b9c8483 0x2ad450983d301c2)) (q (w 0x1bf437f84990c6a 0x203c16c89ed1ed2 0x3e0c2cd83cb0482 0xe7c2188581115a) (w 0x136c27387dd02ea 0x1620bac83104c6 0x3444227839d024a 0x51c284850d1b3e))) (q (q (w 0x2c432b804b0052 0x5d441240598056 0x12c6bf86571e3e 0x3401488370472) (w 0x323402c802b1ece 0xac78f8029028e 0x109481f839c8097 0x2c40258bdf024e)) (q (w 0xae41380470056 0x143c1f280ad0351 0xe7432b8d428097 0x21d202cc4c1096a) (w 0x11fc7d840b19be2 0x1cfa0bac87f1036 0x5d411cc097026a 0x1642468b350052)))) (q (q (q (w 0x21020bac8270056 0x37b40ba819d833a 0x11c01580591e3e 0x219a0bac827166a) (w 0x20ec04b9085014a 0x2cd40ba885f10c2 0x1642188f1f0052 0x5d641380470056)) (q (w 0x218441d908510cd 0x120c43f424190be 0x67401482410472 0xe742118d6c833b) (w 0x29425d84cd0162 0x1642468431033a 0x26ba0cecf1f0052 0x41ac006827b0c82))) (q (q (w 0x8e678f85df0846 0x3dd441b81af1a25 0x8e443a81351a4a 0x206c137806d04c6) (w 0x1464014805910be 0x8e60ce8d790aca 0x14e421f82951a55 0x177c314862b19fa)) (q (w 0x4062120c5650a32 0x24ac71f8425077a 0x9be28c81d1052a 0x31ac83790831029) (w 0x9bc29c857f0052 0x9042b285190bbe 0x3f4478f82391a02 0x6746bc824100b2))))) (q (q (q (q (w 0xac0ba8f1f104a 0x2bda0bac827008e 0x14642b289ff12c2 0x20a46408830833b) (w 0xa44178837104a 0x133c78f819d0862 0x1640ba84d1097a 0xae02388270056)) (q (w 0x20f442186011091 0x16622880971076 0x5d643f80971085 0x15942288097105d) (w 0xbbc5d940978052 0x3d4c1648811073a 0x37b43298609175e 0x20f4178805907f2))) (q (q (w 0x5d404b88411076 0xac02385df08a2 0x15944138f1f0052 0x405c5448836812f) (w 0x210441d883d1086 0x20dc24e873e82eb 0x21b20cec135016a 0x4d4036819d1e7a)) (q (w 0xb5c1b381fa833b 0x216c05a88371742 0x1c8a0fdc19d10c2 0x21fc11ccaed0612) (w 0x5d40fd886b10be 0x3c7c01480970162 0x15940158047104e 0xa411c8830812f)))) (q (q (q (w 0x20a4015882b0aca 0x168c61c4175808e 0x8e632b84eb0c9a 0x20b2120c1a51f71) (w 0x209404b81750472 0x199204bc8271e3e 0x5d672f850d0482 0x146454e893511f1)) (q (w 0x9be24e90468483 0x405c41b8d7f1082 0xa56014883b107a 0x20dc09a9043105d) (w 0x31ac0ce42978052 0xa54014829710d6 0x3c7c023802b012e 0x31ac43a419d904e))) (q (q (w 0xa54014819d0162 0x3c7c023802b012e 0xe7c66e40b1904e 0x9046908cdb1916) (w 0x7ec24e81350832 0x2c442f885d10b6 0xa5401485df106e 0x3c7c023802b012e)) (q (w 0x35fc04b87d1104e 0x2e8c23240b1812e 0x117c4db8640833b 0x14644d78029028e) (w 0xca43cf41fb86b6 0x7ec672829303aa 0x25844d78643033a 0x146478f8a410bbe)))))))) (q (q (q (q (q (q (q (w 0x67402c89d4833b 0xa401580470bbe 0x209c04b8a411e3e 0xae04b87d10162) (w 0x11e2b285190cf1 0x289c38b82cd1689 0x16618488a5213e 0x137424886051179)) (q (w 0x13742498d1e812f 0x67648982828163 0x18c4d28ad51ced 0x90674e8ba483f7) (w 0x17f20fdc0f503f5 0x51c2ef8a410e32 0x194c01582810052 0xe2c1ec8f1a8507))) (q (q (w 0x373c61190412012 0xa4e59a856b06a2 0x21a214ac0f91761 0x1b5c14a886b006e) (w 0x10b464f848b091a 0x3c941ce8301063e 0x34f414982830bbe 0x14644d786430c7a)) (q (w 0x35e415f87310ad6 0x51c59a802b0502 0x394467e42938052 0xafc80482930636) (w 0xac1408029028e 0x279a149cb350ad6 0xdc416427d84fa 0xac64a8cab105e)))) (q (q (q (w 0x2c2b585df0052 0x160437188e4852b 0x21dc40c82979722 0x206a164c28110fa) (w 0x7e441b887f052e 0x122c30f848d0592 0x190432180db01a2 0x51c15f89af0c7a)) (q (w 0xa401582730502 0x10b42ef85ff0506 0xbae088861e852f 0xcc414a8351052d) (w 0x246b2856b0526 0x386c4e14009873a 0x177c2ff84470896 0x21d214ac42d0ad6))) (q (q (w 0x21a214bc86b045e 0x20dc01b82f194fa 0xbd6141802b0052 0x15ac3c7820b1aa1) (w 0xbd617a8296864f 0x51c2a082bf064e 0xd8c01582810052 0xe7413e8009052a)) (q (w 0x262b585df0bfe 0xac014854105e9 0x9f41a88caa84fb 0xa0415f839d06c6) (w 0x15ac2ef85ff0056 0x20ba14ac029028e 0x9cc17ac2c903f2 0x123414180290056))))) (q (q (q (q (w 0xc84212844711ba 0xd441aa800d073a 0xa0415f80090526 0x15ac2ef85ff0056) (w 0xc9e14a8029028e 0x157c0f6820b0ee9 0x2415f8295064e 0xac1408029028e)) (q (w 0x34f42b585df0bfe 0xd8c13e40098ad6 0xa56178887484fb 0xa0c41b80290056) (w 0xa5c0fc82be85e3 0xac14081470a82 0x15ac2ef85ff0052 0x3c6a178c36305e2))) (q (q (w 0xd442318c9907ae 0xa4c2b585df05e2 0xafa193c0090baa 0xf5c2ae838b0416) (w 0xac140814707c2 0x118c2b585ff0052 0xd4478d85df06a2 0x12f417a432f8baa)) (q (w 0xa40158273091a 0x14b443b42f58506 0x7e4296887e86b3 0xa34372878106b2) (w 0x6bc17a844901c2 0x15464b80b30432 0xafc0f680810716 0x17fc28985d504e6)))) (q (q (q (w 0xa4c197856b0bbe 0x51c094830106aa 0xa041ce83270052 0x2392059c0090056) (w 0x21fc40d85810e6a 0x2ca094c2c903f2 0xcbc01481470282 0x9cc09440b38012)) (q (w 0x4a614180290056 0x4a401b84a51031 0x34bc00682eb105e 0xa40a382bf05ea) (w 0x177c2ff802b0502 0x17542b5839d0166 0xa4c0048327065e 0x157410582228167))) (q (q (w 0xa040a382bf0b42 0x17fc2e780290056 0x2cc1a6856b0bbe 0x2614188370012) (w 0x342a059c283106d 0x88e18c8d0d0762 0xafe3c7820b1ae5 0x109c6b380d10c81)) (q (w 0x26c6b2808d001a 0xafc13e83190326 0x177c2b58009043a 0x99c2c08bf481a3) (w 0x102c01b87eb05a6 0xc64068838d07ce 0x26c2cd82bf04fa 0x242b580290056)))))) (q (q (q (q (q (w 0x4a204dc21d0166 0x346223848d099e 0x2414983190446 0x82c0fe41298166) (w 0x64e1a88d7308c6 0x177c2ea812905e2 0x359410e80090ad6 0x26c01b88768253)) (q (w 0xa410e8129057e 0xde00482930056 0x252a04dc0930781 0xfbc4b388b91e0a) (w 0x29645fa86fd0c0a 0xb4c2c0826713be 0x166c4d741298056 0xc6404d87ed0252))) (q (q (w 0xd8c0158541052e 0x2cc004839f0ad6 0xa401b829310fe 0xdc15f821c806f) (w 0x64c00440378012 0x177c2ff8d650baa 0x34204dc0370ad6 0x175404d82f10632)) (q (w 0x2cc0048293006e 0xac14089ea8013 0x177c01481470012 0x115a004d03b0ad6) (w 0x29f4014403792be 0x343204dc0b30056 0x2bdc1ce9019077a 0x35f47dd800d01ae)))) (q (q (q (w 0x3bcc2b285190846 0x51c84d809b1056 0x346014802b0502 0x1f34309856d1049) (w 0xb4c2c08d6b091a 0x20c441483f90056 0x34441580b30012 0x8e4417409b8136)) (q (w 0x34b204dc82d0136 0x26c2059c621121a 0x53c370869d007e 0x266a068c13100b6) (w 0x1bb44b388b91e0a 0x30f416e8f8081af 0x7ec09a87cd0d9a 0xb4c015412984e6))) (q (q (w 0x1afc06b81e68327 0x52c02d87e70cd6 0x9cc0fd80d7829e 0x16ec302836483fb) (w 0x2ad47828a69060a 0x1a7c34e89671172 0x3940fe420b8b02 0x4a409a820b0296)) (q (w 0x82e7c982b483fb 0x3940a5869d116e 0x424210ec2730006 0x3447a38e9d07d6) (w 0x3e14766833d0c0e 0x22dc45882b50ec2 0x1a7c34e88a51172 0x9cc0fd8581026a))))) (q (q (q (q (w 0xb7410e80d70252 0x15040fd812903fa 0xa404d813504e6 0x15b46bf40d18056) (w 0x217c0fc809a81af 0x34406b80290012 0x4a43e3883a8253 0x346004802b01a2)) (q (w 0xa0401481472135 0xf742ca41298056 0x38cc112827f1606 0xac1408283000e) (w 0x242b28aad0016 0x177c28c809b08a2 0x21840fb812883f7 0x217a0fec0d10012))) (q (q (w 0x7f441d80d703f2 0x7f6014809b0012 0x7e604d81f90051 0x52c52784a115f5) (w 0x1bc43528921029e 0x34040fd81dd056a 0x29f40fc8843107a 0x4d401582731a42)) (q (w 0xa404d81fd01a2 0x4a6094884283f3 0x259c69682dd0d1d 0x1afc3f3814b0d3e) (w 0x7741c9803303ce 0xac1398541056a 0x26c09a84510012 0x14e2004c5190052)))) (q (q (q (w 0x8ac0d780470b32 0x3940c98eed141e 0x1a940a7814b00b6 0x2437686f112ce) (w 0x7f409a828304e6 0x4a42b680290136 0x2628c802b01a2 0x4a400480d710fd)) (q (w 0x19a2004c0d103f2 0x33ec5c7842108f6 0x2f5435586db036a 0x22dc4588aa71336) (w 0x23944cb8273026a 0x53c34f869d12ce 0x9cc0fe800900da 0xac014809b026a))) (q (q (w 0xa63488ba68013 0x261418009106d 0xae16e86ad0c41 0x195c70b8cc51141) (w 0x35fc2bb8828808f 0x192c65b864c8137 0x34627586570bba 0xa2a06bc2b9104d)) (q (w 0x259c45c8ab51d8a 0x16dc1d187b08253 0x345468c41938b62 0x7e6180892683cf) (w 0x4a20fdc51518b9 0x4a62c088b91f5e 0xba0fec1e11f4d 0x228c2438ab9000e))))))) (q (w 0x15c4004844b0b96 0x34ea017cde5063e 0x33c224421d89a2 0x612111c60b0976) (w 0xc2c5e10846 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,25389360799403214108672004),(4,2040039),(19,4787215711312213236697871265726632),(20,30226466282644251840389124),(21,114859316620756203868667949),(22,70126147164364328548991125),(23,616563358463458155200527933588),(27,56826565841011078508630176460699648004),(29,8120885333),(32,128450951049373550557331463),(35,1121520015763570845),(37,42540123635743097766670349646739734663),(44,126037305911864475387600969),(52,328795759824764945),(56,139102516093015),(57,3763487111394867085351),(59,48362825751357528080531601),(75,4612172460519565484112),(76,8560302679977648242821),(77,136904298537032),(81,8301958159064376705157),(82,9335079439123485098071),(83,4219246329085584953432720050028676),(88,436899197472710678),(89,4612235516959581970452),(90,16979255381),(99,11438305440071300743187),(100,9187478466036428349572),(101,1932092070642745363),(103,619037123143232547231437594758),(104,1121524415421145288),(107,136901614182452),(108,3800484190580187242537),(109,12081062043),(119,2515249074903823188994761794166790),(127,8486204891529061244949),(129,810733705034899477),(135,99516339626118),(148,15385147562958229307445),(160,14362542231),(161,1139534415078768788),(162,14362534021),(172,3984960646213588557860),(182,3579082721599223398408),(183,9224371956933029240979),(184,16980386011),(186,9445746396612466548881),(188,486445391383273513),(191,463918595878305799),(193,7647077554179324191286885519400968),(194,9187491976835310936265),(196,75264044999736405635170436),(200,64987179224154252283945096),(201,111225160365187700286160940),(204,623988277361513036796581281932),(205,563003285104361501),(206,126033911278583508199702534),(213,990910129817165981),(225,10773348923201055662093),(226,450388552992464900),(237,846847712375011659791265374230),(241,29964084215785844580677611863533480975802145325064),(243,77380587633858431631900873),(248,1126035162746462415),(249,569512266319569475458969960583),(250,126455515504777),(252,940927525705319978609794261012),(253,4612149944720518840373),(254,162734633459748),(256,1032497610030097378361870131285),(260,175925887311889),(261,93695514381128971097128966),(263,1319623416538112078),(270,1139527817203261573),(272,55617266090229097342738524),(273,9335052420825128517766),(279,3763527650938406215705),(287,8117346605888185802900),(288,881443836484456359300385783812),(293,126455716831366),(294,62871743399174749788635270),(295,33249260523596731722121289),(296,1540298698834763846),(298,16040190086),(301,1657393387718156329),(302,66524480380945),(310,116556621946973),(311,563003285440110617),(314,36573695783999581769146393),(327,37782732347132897147518996),(330,67707742059714627722715161),(333,70126220915305778919956615),(336,37782658546666145734770756),(343,1842018978516606982),(344,9445872513898734067886),(349,626463553899457148871869874316),(354,1387164214124494893),(355,37782916823603376103792713),(365,129660504269983906628026388),(368,1711436584051908637),(369,1837662168523980829),(372,9335047914476721061916),(374,139100905971886),(377,119860794851527),(379,9445840977704145813660),(381,4612140928723895885849),(387,124833692403246359770636313),(390,8302034753246343700625),(393,309514329703943463147992875012),(395,812186592452325402544458235908),(398,8301958181607116439685),(404,1031444175261311109),(417,56630687506439),(418,3173191301036161466377),(435,15975443365620353409049),(439,12618969113984703545351),(443,59378997100592),(447,130297497092144),(455,88520953921552),(456,66526963793993),(458,224306412503116),(466,7708187255893969360901993266790460),(469,31133160660864922755940356),(474,8449626711986783191181),(489,3449113),(495,7139715218935013361936429298057244),(497,1787969185918369801),(507,8449626716386238996644),(512,68727597342756),(515,123709689569425),(516,633901168695811224612172914893),(520,16712007804),(550,9445746397716005118153),(553,9335079431974511476823),(562,122060220711062),(565,1013428127551529110),(566,609133602755144512689227243670),(570,1441321209106374676),(571,1531276106215890964),(572,1333088032106160145),(575,563005484932866077),(576,574471886228703599404045074567),(580,10920801280799883444231),(600,1134999475543580712),(603,123709488251078),(607,139103053660317),(611,8486204919017993052181),(612,60754426100887967289737362),(618,76171514123198172359172303),(628,9076811512392852275335),(637,12986944727639021772880),(642,1603338098971279396),(651,1612349146650951721),(655,8264952076524132671509),(656,93695551288127916190351364),(659,31133418915280304214450201),(660,13134568224772871036973),(664,9335174023513430991036),(676,1612356293946564646),(677,886458768956150412175601197094),(678,15975119085003753037832),(681,2693440830086247030804),(682,136901614051380),(683,619044377103992116526489854102),(688,138554371514557),(710,563005484932898857),(711,558506283889164332),(738,1896082519909613618),(762,626472924624391943853216170169),(768,74356870569256874620395593),(774,9445872502353861918877),(779,1819623581026787378),(783,120410818715796),(786,77380587507737848708366484),(794,15385543905566645854268),(806,17181819102),(807,9298185943824139460677),(814,107598973202158567568080924),(815,3726548580652896616489),(816,216055242866692),(817,12101519022650443767878),(819,270242367599198228),(821,222652312633348),(822,153934379556871),(823,224851335888900),(825,391846156487073817),(826,175924880678941),(827,611612505554079163135789801636),(829,10201784453),(830,207263780380679),(831,436896997912944662),(832,3186732),(833,1441181019024703492),(835,76473118411316922678583449),(836,3318025),(837,3350793),(838,3318031),(840,213861052039244),(841,25388475337673277540712452),(842,455608181404075815138704400393),(843,88520954478620),(844,27114602525),(845,3350805),(850,3514649),(851,3547417),(852,11363433064927097757716),(853,3318043),(855,3416349),(856,3547421),(858,2400521),(859,3252517),(860,17181687919),(862,3350821),(864,3252519),(865,83568588398613),(869,3579082725450735730696),(871,3578997139463481761797),(872,3547433),(873,216060075294796),(874,37480242601799905454923804),(876,222657145061452),(878,3350572),(880,2951807853050911178760),(884,3547445),(885,1031445275242373253),(887,463926290513469462),(889,3547447),(890,1441201364016922653),(891,558479892388610076),(892,1657385142521823249),(898,3547457),(899,54500376308330998775789920149679185990),(901,3252549),(902,5132066193385084093205220173611176),(903,3318085),(905,3252551),(907,1603350193599184932),(909,3318087),(914,3481929),(915,2941257),(917,14315123785353289572356),(918,224307217989731),(919,3481969),(921,1878068121400131634),(923,1108009218089869462),(924,9445872513899271258321),(925,122414069741441198682423302),(926,15385543892920651128873),(928,3579091728799551922196),(930,10920936402533069692935),(932,3449175),(934,170427859386390),(938,9445872513898264248477),(939,1477231810236194886),(942,118486167762954011510226950),(943,3318111),(944,881516674855433495610571014148),(945,3800421132488621236246),(950,812117985543140903312953999404),(951,8120664112),(956,9335065928324669931654),(958,15385147562959034818628),(961,2924897),(963,1927590123772936221),(965,4058770141607283261478),(966,3481959),(969,37480722248671019093557292),(974,138548934582325),(976,61029741084716),(980,495455339148984400),(981,59489890207579233004888689873069998096),(982,169330495365149),(984,499956189527375916),(985,762589200042641521514769448966),(987,7708187255893969360903641728778269),(990,563017031751532604),(991,32644723813277031559536645),(995,68726255165481),(996,11843372695856515293204),(997,562996686222655517),(998,563005482785480745),(999,202322018680912),(1000,16980582632),(1001,123710025187532),(1006,15101321420),(1011,1769943792292634630),(1022,202317387915312),(1033,99135717629532080812924953),(1058,1139536064345972893),(1061,9187491968584946090036),(1062,689132662241525788),(1063,563003285104304157),(1064,6789090951241090170896),(1065,1139535514053419196),(1066,76171071383307859187179668),(1067,6789090951233842315273),(1068,563001086416896044),(1097,12618036868861838114889),(1098,12618036870511105556559),(1099,2892073),(1100,3579082725447514112020),(1101,117112081981461),(1102,1540282755446382614),(1103,114860497212369227316109380),(1104,123709890871453),(1105,110511187443849),(1106,3416421),(1107,9445872502354197463197),(1108,3468379737509561810964),(1109,436900846270644241),(1110,1657393389731881001),(1111,118211594543302),(1112,3383639),(1113,1121531562514907305),(1114,1697913689065439254),(1115,3383607),(1116,3416445),(1117,563003284903239740),(1119,4612172460519632625751),(1120,1878069772278399068),(1121,153937466564628),(1123,140753462083795),(1125,3468379745755899019284),(1127,959353042293014660),(1128,990909030104014982),(1129,9445872513348978516116),(1130,6641530511650326749316),(1131,911223011752837792160704438289),(1132,122060220809366),(1133,623991905946860888497117528197),(1135,959382182841196677),(1139,1387137825643929625),(1140,31133049917337438513209366),(1141,139104932954332),(1142,1711436586065690677),(1143,1153060609405583580),(1144,1612349146651205702),(1145,1013430326977274009),(1147,1108007568553976006),(1149,563009333223718953),(1150,427891448395448396),(1151,1589821251701121029),(1152,8707894651364685815941),(1154,1139534415548293293),(1155,140754468913263),(1159,27203967239144241109311494),(1160,15385039471619370197028),(1161,3416405),(1162,1697904893777846279),(1163,8596867351469420511256),(1164,8707894651363880632489),(1165,563016480653344828),(1166,31133418946815949248544841),(1167,1040457422434017446),(1168,3514721),(1169,176478126571600),(1170,1540282755446284295),(1172,9335083938325132976273),(1175,193520556802065),(1176,1589803657367797780),(1177,1013427028241260745),(1179,8302003219252859027591),(1180,2535531480880623379406947543465988),(1181,9482761497894420971673),(1182,1112492474403037332),(1183,1013427027905683604),(1184,169328347742228),(1185,911230263721344474257608540208),(1186,3023207),(1187,4612140935870990065712),(1188,66526963794000),(1189,49483258363948),(1190,140754200223928),(1191,1139511872942481555),(1192,117110136283270),(1193,1121531560635736217),(1194,968384434159108228),(1195,4612231007312170688537),(1196,2531449),(1197,66524010545172),(1198,120960709206164),(1201,121510330744989),(1202,1044947826982305928),(1203,3416373),(1204,1387176309222187028),(1205,7379400274594278998037),(1207,563003284634542109),(1208,9445872513899338244253),(1209,139103724904655),(1211,7674777890300112208007),(1212,959379434061930643),(1213,270245118056202276),(1214,3579082728199984545812),(1215,141303955791968),(1216,3514709),(1217,463924093772226582),(1218,139104932921528),(1219,450384154677518340),(1220,1153060607593250925),(1221,3449209),(1222,1153060608130384091),(1223,85767611424789),(1224,3383655),(1225,563006585048571945),(1226,1044962122311327951),(1227,11363757328498919055401),(1228,1531270607113969684),(1229,3309612),(1230,16711950520),(1231,139103322153148),(1232,9445872513899069612189),(1233,981901830849675412),(1235,4612231000715570683924),(1236,118207768879236),(1237,84122774044758),(1238,15790975927630359339028),(1241,1771072099553237975048),(1242,3800466180030908145689),(1244,1612476689999912967),(1245,1391681012522254396),(1246,454896551270359060),(1247,4612140935322240884796),(1248,544975689837912086),(1249,9076816019291618295955),(1250,117111142457365),(1251,959379434061930644),(1252,7268863942938726662278),(1253,117108257235078),(1254,7416311777694326096017),(1255,21475328041),(1256,1044949476249731081),(1257,1873566171241513008),(1259,118211795779732),(1260,140754468913359),(1262,3726512548007385571366),(1263,21475328017),(1265,37782510914158511343714324),(1266,574473397349116151990498689177),(1270,175930249445405),(1271,139104932896969),(1272,3449161),(1273,3800466178930859647044),(1274,609131486949961250117997895705),(1275,1153060609338491102),(1276,900803498021822473),(1277,202317388062737),(1278,24190463819780),(1279,9298203974172413624516),(1280,3449129),(1281,436900845800964164),(1282,27448549437),(1283,1589839394113216572),(1284,4612122919274396909628),(1285,4612235510914415722556),(1287,169328817643556),(1288,178676679950412),(1289,1878069770868719652),(1290,31133234447846166000902212),(1291,9335097462319832735945),(1292,9335097462319832735908),(1293,9335160511064274591891),(1294,139100905914525),(1295,13825794191),(1296,13134545706772720951337),(1297,454892702778335261),(1298,5497566633712541106244),(1299,15385147562958229413908),(1300,4464598510128979419209),(1301,959382182840967301),(1302,9445872501804441968788),(1303,3121495),(1304,25692699261630871540932613),(1305,3800421130838011592726),(1306,436899747497435206),(1307,3023169),(1308,563005485268672541),(1309,562997787881807901),(1310,68726792339534),(1311,6789122479188066500624),(1313,10920801280799883444249),(1314,4612122918174147059772),(1315,1387177410411536409),(1316,169333179719700),(1317,1540282755446382662),(1319,193520556802121),(1320,1477234008990990404),(1321,4612235510914550038588),(1322,1612349146651058246),(1323,16845750444),(1326,3578997151558109806600),(1328,208915598884909),(1329,1711436586065240109),(1330,3514697),(1331,24181209932205710035435528),(1332,1711436586065633340),(1333,1130504672009945140),(1334,12101424440460527869977),(1335,153941761531912),(1336,12544240884268099321929),(1337,85772108210197),(1338,871579912770928300139842642012),(1339,15385147562959034818613),(1340,114860497212360430753120276),(1341,15237506057473788264470),(1342,563003285439946777),(1343,218254266122244),(1344,4612100396326377136148),(1345,963880277930328145),(1346,563000536660877337),(1347,1711436586065633372),(1348,4612140935321905438793),(1349,633901773896698884565002584278),(1350,1711471770639220828),(1351,1026930674592751688),(1352,97020909196514167320084500),(1353,125352714608681),(1354,486442092244631613),(1355,238054401056788),(1356,1531305793096949828),(1357,1044949476249731207),(1359,3800227460110377697284),(1360,544964693916327958),(1362,1139537711398584407),(1363,3244076),(1364,13577290076493110108204),(1367,1261048029516038151),(1368,9445872500154369122452),(1370,15385147566807593812028),(1371,1914090321282146352),(1372,70126184003803232857030790),(1373,217709342736460),(1374,12987985061900918005828),(1375,4612231013362102345748),(1376,9076766473640080891927),(1377,103915996954781),(1378,1837662170403053655),(1379,13909408032113662918716),(1380,486442092244631600),(1381,3394583760612538630164),(1382,17249017980),(1383,3726679202636424093766),(1384,544992184458616854),(1385,8560320698774472466596),(1388,1333121018595975206),(1389,93695551441253603532226564),(1390,176477454934023),(1391,828761849185280148),(1392,1108007568553975958),(1393,3578997151558109700116),(1395,8117414155484079988869),(1396,1040453574143418569),(1397,1153060609338425518),(1399,12544222866021097775177),(1400,544988886930268185),(1401,3210116313280722411545),(1402,3481897),(1403,1031444175731146949),(1404,1585320401457291293),(1406,8560320698775009263749),(1407,4612231004563861577748),(1408,15385147558008749203476),(1410,8523413684433733386406),(1411,93089501958328613783896070),(1412,455616644918064994844874154076),(1413,1540284404982276118),(1414,1040455223410835663),(1415,609136020865056176126933139590),(1416,15385039467770273890324),(1418,2269228),(1419,1031448570488528965),(1420,1121531562515046584),(1421,126033652911562739270451205),(1422,1112516666678870180),(1423,1031448572636569773),(1424,15237474527328594370598),(1425,66524480446484),(1426,1823973793681547270),(1427,31133234447846165530722324),(1428,1612356293946564678),(1429,9445746392767196111008),(1430,1950091627557322772),(1431,68727597301805),(1432,61151141045592451034639982396751511600),(1433,33551491978498189254107173),(1435,9334881263145278742681),(1436,1153058410315161801),(1437,851279296895164548),(1438,4464575984433589985302),(1439,4464575988282216226838),(1440,436900845800882217),(1443,1035945576267300947),(1444,959382182505652377),(1445,1022420481855627428),(1446,12101392913610580230149),(1447,12101951365465422241817),(1448,113950482978654495313625136),(1449,1022418282630906004),(1450,968391031027835033),(1451,16980582495),(1452,123709488152726),(1453,963886878959804444),(1454,1032512118910716580204273639445),(1455,13208364209365737611302),(1456,1711436586065502237),(1457,138551150108828),(1458,139103724904670),(1459,130869429945467405881982980),(1460,123709488251030),(1461,1441201364016922677),(1462,1657393389127671825),(1463,1612345298226036774),(1464,13208332683068834390057),(1466,911230263721344437423969009705),(1468,1441290429693820969),(1469,1135033560404377661),(1470,1135017067729715261),(1471,30226466255621554296102916),(1473,137454927200471),(1474,12618036868861837647879),(1475,139104932823228),(1476,4612140932572992127049),(1477,140754468913374),(1478,14647106647829904506884),(1481,8301994201055535243412),(1482,633901773896644841369205645522),(1484,11807177231014373277702),(1485,7647013178574725871260090027810886),(1486,27203930345656096844718084),(1487,49483258363953),(1492,544988886930628637),(1493,1477234008990973960),(1494,1585335794821480533),(1497,139104932700348),(1498,218254736023556),(1500,1771072099553237975057),(1501,224306882363473),(1502,1711543788650594349),(1503,1261030437598470149),(1504,1477232909882040388),(1505,1950085029682159624),(1506,499955639771578444),(1507,1842126184927272985),(1508,15385147562958699274317),(1509,66526963810396),(1510,544961945942671368),(1511,544961945942654984),(1512,1531277205727518788),(1513,544994935452770372),(1515,122609976590540),(1516,1878069770868981828),(1517,9298271529816292950212),(1518,6247291675879978268150239059918854),(1520,1612345298024710185),(1521,1612345298226036777),(1522,7674750867053080666247),(1523,118211594543305),(1524,153933305790469),(1527,16980295765),(1528,539803519761609985081052635269),(1529,193520556802125),(1531,1261048030589820950),(1532,1585335794821406800),(1533,923348437818286213),(1534,15385147562959034818596),(1535,120960574963733),(1536,14021128846212858519629),(1537,13209264929291949719559),(1538,1261054627659587589),(1539,563016480653590596),(1540,544994935452770340),(1541,1657368648639635497),(1542,886468435086380007404119646281),(1543,13209454080476299665487),(1544,66522131365896),(1545,66522131382280),(1547,1783634381123854428),(1548,1603336998922854436),(1549,16980386007),(1550,1153060607123431581),(1551,1261054628464893974),(1552,66522131382292),(1553,1071983720276877513),(1554,108209191496116882018344967),(1555,114860570999345522087223366),(1556,990910129817288852),(1558,76171071383303461140668564),(1559,14021128846212858257453),(1560,25389360799404313821626372),(1561,13134644785966536564809),(1563,9298285049411402465502),(1565,1040449725718405270),(1567,4464440867097980248089),(1568,940942028867065720432688177160),(1569,8117535783463230546077),(1570,463918595072901145),(1571,77380587633863380239638685),(1572,544985038170193949),(1573,76170591758968490734878868),(1574,74356870952060642312658969),(1575,940937193163647641531716321324),(1576,119687382821052574121762885),(1577,139104060407996),(1579,9076798001594171441302),(1580,63145470049859934742684253783763624008),(1581,139104931913789),(1583,120410953269398),(1584,1612345298226110505),(1585,8412674679794329354372),(1586,1026937826452086931),(1587,3579091732647842619400),(1588,9076798001593969737874),(1590,4645201700444790253693602452676741),(1591,9445872497405590012092),(1593,139104932839639),(1594,1657393389127729200),(1595,1585335794821341201),(1596,1585335794821480477),(1597,1130504673687797908),(1598,544973491284549637),(1599,3579091732646768836616),(1601,981902929958609095),(1602,968391031363379333),(1604,1711436585126035547),(1605,8389361709),(1607,1040453574143320214),(1609,8560257638483815964807),(1613,463926290513469460),(1614,117111143178387),(1616,93695551274617117509566468),(1618,1139527816062607517),(1619,175930249420817),(1620,1711498158918041660),(1621,14698602694),(1622,881501563282706316697627066372),(1623,3407993),(1624,1139547610023633080),(1625,563016480049487932),(1626,1076486768202145926),(1628,1013431426489106636),(1629,123709890928846),(1630,188022797295635),(1632,1585320401457192977),(1635,11363433067675876753413),(1636,7933005276387426435225),(1637,1139547610023633044),(1638,3726683699638444826694),(1639,123709488251015),(1641,12101519022649973981192),(1642,4990042279903893536822650238845076),(1644,14021128846212858413109),(1646,3579096241748115554348),(1647,66526963810377),(1648,1333088032240377873),(1650,14698602646),(1651,9187514494832574906515),(1652,1612345298024783945),(1654,495449291499372592),(1656,114860497212376374477234253),(1657,990909029164490905),(1658,16711614560),(1661,93694960992315909223890948),(1663,1108003720128938134),(1665,1842020078028251140),(1666,6936816844380297962602180143947780),(1667,1603350193733673028),(1670,120960709206212),(1671,8301719446290067685400),(1674,1031445275242807497),(1675,202324166164528),(1677,10201260055),(1678,1603340847884836900),(1680,563003285842878486),(1681,1540278906820018201),(1683,117111747141780),(1685,9224480049372071608498),(1686,169328817643540),(1687,120960574963845),(1688,15053106167432971141196),(1689,544986138151632964),(1690,139103053717710),(1691,1842001386330562566),(1692,1585320401524457551),(1693,990909029500035205),(1694,1044962122311262409),(1695,841883854916015369390571855892),(1696,8781695141208057897161),(1701,139102516387987),(1702,6247229764068414440926157362896902),(1703,1031441426750709908),(1705,9335178530960543547549),(1707,544975689837912084),(1708,1607818055877165076),(1709,1108003719927685270),(1710,1121518367436087446),(1713,16980582622),(1715,117112082899092),(1716,30528992813381748808515604),(1718,127008023134415),(1719,1121514519011123350),(1720,202315508588581),(1722,13208976764338418016326),(1723,23958356009),(1725,1031448024021835924),(1727,16712007905),(1728,1108007568553951367),(1729,130307430326444),(1730,1121518367436087431),(1732,1108003719927357575),(1734,959370086870974611),(1736,8449568166842304110745),(1737,1261048029516054545),(1738,122060220711091),(1739,1387190602873348146),(1740,1139528917520589001),(1741,68727732019278),(1743,1026935627428962436),(1744,138003609215111),(1745,114852565040353889917304861),(1746,8302034745000006516893),(1747,1031445275242733716),(1748,8449599694788474871961),(1749,120960574529683),(1750,16913375373),(1751,8120664105),(1752,1031441426146295955),(1753,8560302670631463428232),(1754,36573769570975876607320084),(1755,463918595274252313),(1756,1139533859148005463),(1757,1153060607123661005),(1758,7674750867053080682629),(1759,175930249388061),(1760,202317522083857),(1761,138554371571901),(1762,1108007568822427783),(1764,202317522141225),(1765,1711436585126035509),(1766,69823399119555766512722052),(1769,1711436584253612092),(1770,8560329696078257004680),(1771,64987400661665223802036359),(1772,609136020754357694537387278470),(1773,563016477431971876),(1774,1819663178142818396),(1775,990910129817165977),(1776,1031445275377049801),(1777,1108007568822427798),(1778,1031441426146336915),(1779,64987621964039613358063668),(1780,68727597342768),(1781,68727597342761),(1782,16980582584),(1785,139104060448988),(1786,139104060448981),(1787,7859141737249454194841),(1788,544991083806138388),(1789,75566055071188231870718099),(1790,14967038156),(1791,138003474980885),(1792,7859249834636969386117),(1793,8301958157414907936913),(1794,93693595892720407729455108),(1795,76473819383094721889534152),(1796,1540282205959020614),(1799,114860054490519153861533766),(1800,1842018980395655174),(1801,15385147560759206117436),(1802,959366236768223379),(1804,123709689569481),(1806,93089501958330262447243268),(1807,218258896773124),(1808,767553050712384809165394165764),(1809,15385147558008279416877),(1810,16040902799),(1811,1697904893777821703),(1813,13134644787066249322537),(1814,391846156487041044),(1815,15237474527328594370601),(1816,13134536697925339783204),(1818,544996034963906582),(1819,950360688592978068),(1821,136351858229289),(1822,1031442526463664276),(1824,111234163051921928396480529),(1825,68916630976875148285780100),(1826,1153058410314768537),(1828,1585320401322975249),(1829,15385147558008749203492),(1830,12101528027100852330564),(1831,1139536064413335652),(1833,9298203974172413665476),(1834,15906668685),(1835,193520556744781),(1837,81921736933429),(1838,74960817217960544197329044),(1839,1153045214430617760),(1840,1787975784867209222),(1841,563003285439946772),(1842,1139534415213011092),(1843,911230263721344474257608540221),(1844,990909029500035206),(1845,1878069770868924493),(1846,463918595072925721),(1847,812186592452325406393152118854),(1848,1531274456545263635),(1849,77380587534781988608811208),(1850,1261089810957910024),(1851,11363649242107861958661),(1852,1139545961628704990),(1853,1153060606586691772),(1855,9445746392766927315089),(1856,222122823983133),(1857,10773389486384832880644),(1858,14021056788617746817097),(1859,1540278906014343187),(1860,12618036865012607426579),(1861,13208364209366475923529),(1862,1585320400316342301),(1863,1261055726097432584),(1864,609133602644441523648273203334),(1865,1711436585126076507),(1866,1013427027301343385),(1867,432397797070323788),(1868,12618036865013211799574),(1869,1603336999258398788),(1870,1603336998251765833),(1871,990909030104211590),(1872,981899631423725713),(1873,170430141087763),(1875,59243416400319521383055493),(1876,436898647314645036),(1877,6936816843473492692218193844944900),(1878,21762103707197362225094660),(1879,1035945576267456614),(1880,15090697708021584437268),(1881,65894131933376791251583111),(1882,27114602556),(1883,1013428127752831126),(1884,193520556679197),(1885,123709488275606),(1886,10920936402533069692953),(1887,8191322730618124664967),(1888,1040455223679312073),(1889,30830486416546749686530052),(1891,1013428127954018461),(1892,15090976935049859096580),(1893,1612345298226176079),(1894,3763315956463528099844),(1895,119860794826897),(1896,74357424408493128867758280),(1897,21761550277852453192908804),(1898,21762140573662811898560516),(1899,14020088513048997437500),(1900,1657385142522028080),(1901,1062975420302393508),(1902,1711436586065436741),(1903,1387176309222187044),(1904,8301994212603360354457),(1905,3800484189479333339161),(1906,1824004580007124998),(1907,954848886466486293),(1908,1585320400853246025),(1909,29017651170518961356374044),(1910,6247229764068414440926157362839558),(1912,103915929854108),(1914,76171514145711771711250580),(1915,1783478785128718412),(1916,1013427028241186973),(1917,990909029500002437),(1918,169335864860725),(1919,10920927384338698674184),(1920,9076870068535266394247),(1922,14020912673430744506413),(1923,66526963793937),(1924,1062975421307985957),(1925,1121522215726686392),(1926,517288350901207519254610989310844216844292),(1927,881443836964008645474793095205),(1928,1333122117772058632),(1929,13245226167367962869833),(1930,12101528030949210136644),(1932,1860038328989302809),(1933,118211326083270),(1934,12618969110132251762695),(1936,7933059319581075726472),(1937,299612621892783982372876247058),(1939,1139534415213011077),(1940,10773132750418941878293),(1941,1603336999258267693),(1942,8560226109437932413073),(1943,107598198429891477224464425),(1944,2400300),(1945,76473745033098096429047830),(1946,1711436585126027349),(1947,63145794036035301474137884272252755972),(1948,1112492474403037348),(1949,10920801280799883427865),(1951,12986944727639021772873),(1952,7859159753297432559769),(1953,1108009218089869447),(1954,16712007864),(1955,1540298698364862486),(1957,108211478923908318638039113),(1958,12544348973408069525572),(1959,15384967400829514850329),(1960,32644723813294625893433412),(1962,59930162446414),(1963,1711436584522055740),(1964,6896289166698645400124815182970884),(1965,1787969185918410761),(1966,767553956152370923124220403716),(1967,93695551288131216201687061),(1968,24190933721092),(1969,153933305774099),(1971,120960574726291),(1972,563009333223563293),(1973,122416947568664268477972484),(1974,1531292598890307652),(1975,139103321948317),(1976,96724396074630328719958022),(1977,1333121018059104264),(1978,1771072098453726347272),(1980,29319661214948087363190792),(1981,12987985061900783788040),(1982,12101424440460393652249),(1983,7859141725703172726920),(1984,198180926210064388),(1985,202317387923497),(1986,1711436585126060123),(1987,175930249289745),(1988,1585335794821341257),(1989,1657385141380980781),(1990,202317522141229),(1991,3579091739247999860761),(1992,1787968085936906244),(1993,459391353932275718),(1994,27112480821),(1995,3984960646211441074212),(1996,76171551124786456274141406),(1997,163285865668637),(1998,175930249486377),(1999,1396172512890789910),(2000,3579096240098244132908),(2002,12544200348022356475909),(2005,141304090525920),(2006,238048294379556),(2008,136901546704992),(2009,202316515500080),(2010,4612149944718371233828),(2011,98530332314965985013850118),(2014,139104731537630),(2015,122603667464265),(2016,1012738319093439253095324467204),(2017,7647077554179324191286885519532057),(2018,1013427027972497541),(2019,15237452008780970213426),(2020,8121065517),(2021,66525352632327),(2022,121508518387858),(2023,1261055727171215367),(2024,1135030266232430748),(2027,76171514226785362506326217),(2028,1139547610829070551),(2029,64685353525560421391368278),(2030,140751918473423),(2031,1121518367436087494),(2032,866661394199545996824520835094),(2033,846782120290128906832625369132),(2035,1333091880732368901),(2036,983023526799527498958405967942),(2037,137454927143116),(2038,1612398075388420194),(2039,117108525670534),(2040,140753998954715),(2041,1121518367771648213),(2042,8302034749398522765457),(2043,732891636823281217303117709316),(2044,1013422626637553797),(2045,123705863905296),(2046,116561655931021),(2047,202317387915335),(2048,14020088496555383365692),(2049,1387137825308483604),(2050,9298280511169976664088),(2051,1783494178157273166),(2053,1261074419674193925),(2055,70126147164364877029589126),(2057,9335178530960543686844),(2058,1139528367697231896),(2060,71335183677961896652873934),(2061,1139547059529613432),(2062,554660008236449403129098764424),(2063,1585320401457242185),(2064,1121523864993964185),(2065,8523427210626784854149),(2066,10330559509787341668357),(2067,1139537163924217958),(2068,111225750692527104003244076),(2069,1153058410314539060),(2070,557140121105158536195325821085),(2071,1031448024424554697),(2072,123325045007318954772365341),(2073,123709487784083),(2074,14942407651204245118982),(2075,382830159260196870),(2076,1040453574142926980),(2078,15054254600731650433105),(2079,1013427027905249413),(2084,1121531562715979828),(2086,93702598165038255956975622),(2087,3136144666858556014596),(2088,13208364209366475989071),(2089,93695551274617117509607428),(2090,69823804979442337566736519),(2091,140752992321755),(2092,9298113844446847803421),(2093,450384154677518357),(2094,544982288182976537),(2096,140753998930135),(2097,14647975868945058177047),(2098,66499000721093323551645828),(2099,6936816843473492732752789715984390),(2100,954848891298914397),(2104,4612172440176049856532),(2105,114859316620748507757060116),(2106,101716101103669),(2107,8412417927876459175964),(2108,106390084249002788580802564),(2110,8412152194057900466201),(2111,9298122839000980299817),(2113,563009333559107613),(2116,68913383840948738905677849),(2118,55528894308381),(2119,15975335279227618893862),(2121,3579082728199984422941),(2123,557139818688952423236862550040),(2127,15385147562958229413948),(2128,77380587534781988608737440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751906 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8962ee84e71fe1 0x8e62c085871cdd 0x9f618881bf1ad1 0x343213fc4bb1319) (w 0x27da141cd3515ee 0x179427888af07ba 0x3bb42c58aba8527 0x3a407d8e2714fe)) (q (w 0x34b431385bb0c0a 0x9cc16f8e230f7a 0x1eec45c87c50dd2 0xfb426f84f8852f) (w 0x1ef41e382508573 0x1ee445882df052e 0xafe08c89c684a3 0x112a05bc255016d))) (q (q (w 0x3d40a642c98ba2 0x2c944cd42eb80c6 0xbd61a58dd685e3 0xc9e6088f5b1841) (w 0x2792197cdd309c1 0x3b1c413433d863e 0x4960928826869b 0x209a1acc6571c89)) (q (w 0x124451a435d9612 0xe4e26f901e86cb 0x11d424885c31fc5 0x2c0445887030516) (w 0x1a7c34e86a512ce 0x5fc73043af85a6 0x45e08b88268777 0x2c021e0c2d31501)))) (q (q (q (w 0xf2e34f83af0942 0x3b421edc3f51489 0x209a1f0c39b09de 0xebc0a8427b84f6) (w 0xf9623a894a875f 0xfbe302849114a5 0x11d2206c11d207d 0x8b476f442781e2)) (q (w 0xb3c7e482ff11da 0x4b4008866a885b 0x52c0a881810262 0x1c1435386b11d6a) (w 0x1d0c3ed8a788023 0x34c0668b68885f 0x4616c801081a7 0x209a0e3c1c7104d))) (q (q (w 0xa9c41342a38546 0xa961528826854f 0x209a08fc11f104d 0xaac41342a98552) (w 0x48609088268557 0x209a085c10b104d 0x46c41341138226 0xa7614e88268237)) (q (w 0x209a093c127104d 0xadc413429f853e 0x72e0e58826856f 0x209a14cc299104d) (w 0xb94413427984f2 0xb9e173882685cb 0x209a0e6c1cd104d 0x75441341d183a2))))) (q (q (q (q (w 0xb0e14082c283ab 0x75a160c2810581 0xbbc41341d78502 0x1116482882685df) (w 0x36a22ecac3104d 0x2d2441340db8502 0x11ee5aa882688bf 0x209a241cadf104d)) (q (w 0x2d2c41342ed85da 0x12ce5a98826890f 0x209a25dcc43104d 0x237c41344d398ca) (w 0x14b64d0882689e7 0x209a0d5c1ab104d 0x272441345339b52 0x15666fb88268a9f))) (q (q (w 0x209a2aece15104d 0x377c4134563990a 0x15ae74f88268acb 0x209a2b6cc1d104d) (w 0x3ce4413459592a2 0x173e1408ef08b67 0x147a110c221104d 0xa04081451f8502)) (q (w 0x177e49e88268207 0x209a303c677104d 0x2cdc413460b8c4a 0x186e65288268c27) (w 0xbda312c94f104d 0x240441342f78502 0xac615888268c53 0x2352315c2811549)))) (q (q (q (w 0x2114413463b8502 0x19161408e5c8c83 0x209a332d021104d 0x390c41346699e82) (w 0x19de7b388268ce3 0x2cea0ccc2810331 0x327441346798502 0x1a7680788268d1f)) (q (w 0x9a1dac2810769 0x43c41340278502 0x1a7e1408c2c821f 0x209a350c8f3104d) (w 0x38dc41346ad98f6 0x1b1666488268d7f 0x209a366cd8d104d 0x80441346d79dc2))) (q (q (w 0x16602c88268403 0x209a140c2810679 0x266473b433d86b2 0x2443743598622) (w 0x146481146db90e2 0x40458d82908dc7 0x1bc63e286e90f76 0x1f1436885e911ad)) (q (w 0x1f0439787c314ca 0x45475347198bd6 0x1c8e07a8cc68e3b 0x178c3288fab0c99) (w 0x129414b85ee8e63 0x137c12884f8852f 0x17bc3e18921052e 0x246c4034251894a)))))) (q (q (q (q (q (w 0x11342c09096852f 0x332c1ce880d09da 0x26c3fd8225127e 0x195c59c880706c6) (w 0x216447d47358bba 0x19242e982a9059a 0x6bc0d9859b0b3a 0x98c0f08f970f16)) (q (w 0x26c3fd85810f8e 0x24404851506c6 0x2ce440387351002 0x4052324c5dd0cae) (w 0x1cd432488371836 0x2fbc41546499016 0x21e239fcccb0e6b 0x20da3a8c6db016a))) (q (q (w 0x1cfe41b8c1b0e7e 0x19545588c1b2035 0x3239fc73f1122 0xe140d4807b1c02) (w 0xe74287864707ba 0x36c470c85d10b96 0x369c26287dd205e 0x191e49f831f1a9e)) (q (w 0x18a402b80a70fe5 0x392c102847903a2 0x1bfc29e8a01035e 0x98c4e7857f0dfa) (w 0x191c2838f6905b2 0x20844ff8575108e 0x123426285d51c32 0xc7c6d38d4f1dea)))) (q (q (q (w 0x1cfc30a8649205e 0x1bf44ef40a7927e 0x184413c85da83a3 0x2b42d281f288f3) (w 0x5cc2ae800d0096 0x10fc1bc838108f2 0x113426281a90642 0x12e27684030a1e)) (q (w 0x38041c2807b0019 0x112c34788c707ba 0x50483a81a90096 0x17f41b1809b0012) (w 0x143c0c285dd0bf2 0x13b422684c50806 0x195c49f8225073a 0x273a025c0090a36))) (q (q (w 0x12c41a41858f92 0xb7c0c2404b814e 0x21dc2c08fda814f 0x20ac07988ca83e7) (w 0x2b2a190c135101e 0x12344158419131e 0x4d419084db0a12 0x38641b1809b03e6)) (q (w 0x1cfc0258657044a 0x27b440741f38c92 0xb6440e432184c6 0x1bf445c8a870c46) (w 0x13ac284848d0642 0x209432b82251c32 0x7cc275864b0c06 0x195c1b1809b0bba))))) (q (q (q (q (w 0x1efc79b41f38e7e 0x160428a8d0718c2 0x1c043d78ca71062 0x1b4445288b91322) (w 0x80c36486c715ea 0x20cc3f181e100ce 0x69441282630012 0xd8c04d81f3008e)) (q (w 0x252a0f9c73f0c92 0x22e479a88591792 0x2a444ef43218b02 0xaa21bcc2d304ce) (w 0x353a172c27905ca 0x1242ca869d0baa 0xe063478383071a 0x32201c5e518ad))) (q (q (w 0x3c9c0a180cd1b02 0x3aec27585e50846 0xd446de8dcc8287 0x17442d08650887f) (w 0x11361a885e708c6 0x11e67c084890cd5 0x16042c48f311d05 0xb740de8fb48913)) (q (w 0xf6e25083da8a0f 0x2f9a2aecd3b119d 0x19e429e45a58846 0x111c22785d5023a) (w 0x259c45c90728bcf 0x192621189328c8f 0xe7233ccbe519fd 0x34bc31d846b019e)))) (q (q (q (w 0x33e32484230b8e 0x4fc39b8c8308d1 0x108c274c5e509d2 0x33c6f1469d8c92) (w 0x334235839d09ca 0x1a74324800b0cee 0x3409e89368017 0x3363248efb021a)) (q (w 0x334005811109d1 0x108c22486490846 0x12d42d2839c8017 0x14a2005c00b0982) (w 0x123418640cd8462 0x43605a8836819f 0x20ba235c5cd054d 0x4f40af44e59e0e))) (q (q (w 0x3840c244e980fe 0xb44174887c8a53 0x15544ce42e985a6 0x160424e82c68b9b) (w 0xb1e2c082c68c93 0x4043748987141d 0x27cc19f82408cef 0x9061848acf14e2)) (q (w 0xf041698b5d1c25 0x45c152469d893a 0x16044c346c785de 0x1cde45c8e230c4e) (w 0x166239fca831291 0x45c0b346318c62 0x1dd608c8d4e8ee7 0x1dde0a282c102c5))))))) (q (q (q (q (q (q (w 0x74c29e82470061 0x272c3bb800c83a7 0xe141c68571069e 0x37944518d91063e) (w 0x18c415442478846 0x74c12381d50c52 0xd3c4e5800d1b4e 0xe142ea85d9072e)) (q (w 0x74e18f8de51146 0x211c4108f9b03f9 0x137c3db4247911a 0x2104258881109fa) (w 0x2dec4e744b1907e 0x22e449084b103fa 0x1eec3e187050da2 0x6bc12385ed0f8a))) (q (q (w 0x13341de88370a7a 0x14cc36b848d099e 0xe742b88d910baa 0x159c21181d3084a) (w 0x3794451831f071a 0x75c58f901c848f 0x13041de815f0a7a 0x1446368441099e)) (q (w 0x159c2118361009a 0x228c18f8385071a 0x74c1ce8247076a 0x36442ea8de5084a) (w 0x211c8388890809b 0x1644070879d1646 0x369c0138cf30afe 0x74c1ce8247009a)))) (q (q (q (w 0xc7c6c8838d0ae2 0x379445184250baa 0x1361d884d8804f 0x2084028c4a5014d) (w 0x15c442388911106 0x1346d380e10502 0x29e21280271c32 0x24640e483b30b31)) (q (w 0x9c2ea831f07ee 0xf641eb8f9882bf 0x271c01781d3873a 0x17442e580a70232) (w 0x108c21280271c32 0xec40e9402f82be 0x9c70c85d10b96 0x29e01785e9084a))) (q (q (w 0xb7c3e286e9160d 0x57e420881b0bda 0x74e14881b10f65 0x91e30e84fb1479) (w 0x252c3f0839f1d41 0x91c2db809704ca 0xb7c16e8819112a 0x1ba41f3841703a6)) (q (w 0x24843dc88b10f8a 0x17b43e0872f0f86 0xb7c2528b0086c3 0x207c1b08810876b) (w 0x57c2f687bb076a 0x1ba43ce81d286c3 0xd8442485ef0f8a 0x3407085670066))))) (q (q (q (q (w 0x3bec6d3828119e6 0x3864211831f014e 0xbc6f28425004e 0xe241d982f2805f) (w 0x175418f85751232 0x9c6f288a3084a 0xecc2f39012814f 0x10942e8839d1a6a)) (q (w 0x17442e586508503 0xbc14083d907ae 0xbe0538027063e 0xec41ce83d903e1) (w 0x1094013802f0a66 0x74a013c5cb0ba2 0x3f44038883f05d2 0x1f1437483b1082a))) (q (q (w 0xed443e402f8bda 0x16da053c8751032 0xae41ff8265048e 0x2c041da88110fc2) (w 0x74c78387f483a7 0x1cbc3e189210f76 0x22120e9c5ed0f82 0x29c0e9815f82be)) (q (w 0xbc1c2834f1a6a 0x17b43dd8033091a 0x130470c8eb2805f 0x1fc68a831f205e) (w 0x9c5158de5001a 0x74e2028976814f 0x7c641b83b5101d 0x57a123c2d31601)))) (q (q (q (w 0x1eec0e98d3503e2 0xcc070802f0bda 0x11f4026402f80fe 0xbd423283851a6a) (w 0xbc03f813d06a6 0x57e32d8ff0805f 0xec40268bdb08fa 0xbc2ba86871b22)) (q (w 0x29c6a7845f0bd2 0x34545158de5001a 0xbe18f80270eea 0x2f6c23e895302bd) (w 0x1a1c6c883b1009a 0x1dd468a80a70aea 0x20d20f8c31f004e 0x57a132cff11276))) (q (q (w 0x2f6c23e82651632 0xdf41ea8d35073a 0xbc18f8775014e 0x57e0138d150762) (w 0x220c69a80511121 0x20d2028c8471042 0x1fc0af83890ae2 0x28ac6f2800d005e)) (q (w 0x1420afc31f004e 0xe341c28571069e 0x29c01781f102be 0x117c6f2800d00fe) (w 0x3845158775063e 0x9e0138d151a9e 0xbe45c8ca90a7d 0x3bda028c2df0ce5)))))) (q (q (q (q (q (w 0x1fe53f850118ee 0x74a0afc1111b61 0x44c00641d380f6 0x2ca20f8ce3d0ac6) (w 0x99631386230b52 0x2b147588fcf1a6d 0x264452a84548503 0x137c2ce83411162)) (q (w 0x5f400c829085d3 0x2ea00cc6af12ce 0xa4c141417d84ae 0xbce70c85088507) (w 0x97c14482350b61 0x16441ce4235859e 0x192c204839c85eb 0x179483085091fba))) (q (q (w 0x7e47a7436189d6 0x7e645c82d301f2 0x32ba1bec3e31821 0xfac2d743d58d3a) (w 0x1eec37481f887af 0x3e2c7d941f98f8a 0x195c1b043f78792 0x46008842e86c3)) (q (w 0x3462f080d10bf1 0x1f143dd8e230ced 0xb4c1e085ef04e6 0xe8407b8b7e8813) (w 0x34fa20ac435086e 0xaa2212c43d0742 0x15c46bf443d9532 0x11564bf8b388883)))) (q (q (q (w 0x1ba258c3f90da9 0x2aec3428bc11982 0x13060768e610cc2 0x13ee4898abd1eb1) (w 0x2f4427d80f90981 0xdb401c85831226 0x4041ac44c187f2 0x541a48cd286b3)) (q (w 0x1af438a8cad0002 0x38c420d83950da6 0xf1c66943498b7e 0x89417943c786ea) (w 0x7cc0238657031e 0xbce0d18046831f 0x218a27dcdb710b5 0x216c04d883b1dc6))) (q (q (w 0x11e44cd45338012 0x14f6038873488f3 0x20ac41a80d71961 0x160e416853d016a) (w 0xcec3fc81351151 0x384284883309b6 0x32c415e8a2d1ce6 0x130c1b180090cb2)) (q (w 0x63417b4509906a 0x17d466590a1133e 0x21ec00486591962 0x160c1b184c30a12) (w 0x31410545098e6a 0x3a62105c2730006 0x160e56d82b30842 0x142429ec53d1059))))) (q (q (q (q (w 0x18dc73d8e068a13 0x1c322f3c4c318de 0x130c052887b0012 0x246db87508beb) (w 0x17d480d9015105a 0x17d6284882506c6 0x3642bd85551309 0x114c36d901b0a82)) (q (w 0x17d441680b5014a 0x14f4284882506c6 0x2bac2e78636814b 0x3e7440640b58c12) (w 0x114e169812881b3 0x3b5a284c89b0c45 0xfc2a3453d8c0a 0x2a9c2dc85491cc2))) (q (q (w 0xb4c45c86231602 0x152624e8abe8a8f 0x376c34086f10e55 0x239a2e7c27305a6) (w 0x416441145f584e6 0x23043dd4629a0d2 0x18c669985ef0b76 0x18de48988b9113d)) (q (w 0x8d233bc351096d 0x1cbc2e786510b36 0x17bc3e287c10dd2 0x2adc35145cf84e6) (w 0x2b8c2a981510a8a 0x319a2a2c26300da 0x154e1fc806d16ae 0xe92342cac70bdd)))) (q (q (q (w 0x1eec45c87c50e0a 0x20921d2c7c31242 0xecc1c2421f843e 0x175c15243b38772) (w 0x7360e688248d0f 0xa9a357c5d90549 0x2052085c10b04f6 0xb2a35ec85b093e)) (q (w 0x32d432842cb84f2 0xf0e2bf83c28dab 0x58c02486af08d1 0x3d3408646af827a) (w 0x1cae170904e8e1b 0x20923bac8b31049 0x784533407d80fa 0x2409d8ce68eef))) (q (q (w 0x1dfe5ca86328ef7 0x259c45c85091a59 0x26c3e688248a13 0x1e0608c8b928137) (w 0x1e3e16f84a50c4d 0x250210dc21b1049 0x48415447958dd2 0x36641118c828243)) (q (w 0x3b52111c3530846 0x3084608812d0262 0x1ba42138e1c8f37 0x30843e280350e0a) (w 0x3c416885ef1822 0x1e7e07989a6884f 0x67a3d9c00910f1 0x105c236419f821e)))))))) (q (q (q (q (q (q (q (w 0x1ed62898f0888db 0xdb23dbc3092051 0x97c247849b1552 0xaea3dfc3f90b6e) (w 0xe8c77542bb8732 0xfbe6e983ee8f93 0x1d42112c6570449 0x17948304751a04e)) (q (w 0xf862f283e08f9b 0x1c72226c4f10899 0x2461b40838106 0x5d60d281748e3b) (w 0x1cc213ec10104f9 0xb4c32347318012 0x6607d80188c8f 0x22fa2abc5e30aad))) (q (q (w 0x68403b47d78922 0x1f961ff88aa80ef 0x33ea0f9c5e903e5 0x8c44a547eb836a) (w 0x62600581888463 0x20923f9c5151849 0x9ac41242bd857a 0x71e0e3882484d7)) (q (w 0x20922b9c5731049 0x15a441245778aee 0x15d62ba88248ad3 0x20922b7c56f1049) (w 0x84c412426984d2 0x23e04788248427 0x2092049c0931049 0x2244124095812a)))) (q (q (q (w 0x21604288248113 0x209203cc0791049 0x72c41240818102 0x7a60f488248397) (w 0x20920f5c1eb1049 0x72441241ed83da 0x73e0e788248393 0x2092046c08d1049)) (q (w 0x83441242118422 0x81e1038824841b 0x209215bc2b71049 0x85c41240d781ae) (w 0x85610a8824842f 0x76210cc2191049 0x7dc0eb41d983ee 0x15f60fb857c83af))) (q (q (w 0x15e22bdc1f70af5 0x7dc83a457983ee 0x7de0fb82c08feb 0x75a160c2d30795) (w 0x90e29b853b0486 0x17841e5c2bd0bfd 0x1fee7d687c48a6f 0x20462f6873d0f75)) (q (w 0xeaa412c2d315fd 0x1c346918bf90742 0x3dc3a1874f0ee2 0x10644f1836701ce) (w 0xe921d0c1351a42 0xf243dd88b91ba6 0xe963e189210a06 0x2f2a1d5ce9311f9))))) (q (q (q (q (w 0xbac7664827874a 0xa3201fc03f0676 0xa3607a814d002a 0x30443e280151659) (w 0x3c416885ef084e 0x4616c801085d7 0x109e7728e710cd5 0xc5241cc49d1b95)) (q (w 0x1c3c6e585870b02 0x322c374899b0fb6 0xc8c46d483b9492 0xf44fe483d839e) (w 0x1c4418b403d856a 0x280474481e2907f 0x204c036833b0e92 0x16741eb41e393e2))) (q (q (w 0x1c441f58e6e87af 0x16c1f1866f1576 0x10c05e466f80c6 0x150c3a640438182) (w 0x2f62df81351a46 0x30640680711001 0x2ba3a4c07110b5 0x1a3c00640af844e)) (q (w 0x258c69d42278ac6 0x271c30f839c9083 0x4192422c1251087 0x16944208cab097a) (w 0x210e08c8842897b 0x17f42fc857b0579 0x15cc29b45fd8012 0x234040800c8a6f)))) (q (q (q (w 0x7460e887ec908f 0x194c2bb87f50ad9 0x15b641b8fb10fa2 0x328435581690195) (w 0x18144cd86e7037e 0x2cc5248fb50dda 0x141c169864704e6 0x2ce00488810b02)) (q (w 0x258c58081d303a1 0x394c2ea8447091a 0x15c418f8a9b05a6 0x44400680b310fe) (w 0x5dc07081250246 0x7f2059c6151106 0x2bd4065cea30fd6 0x78436f86e5116e))) (q (q (w 0x48e21182828223 0x5a62ee84551631 0x26443ed8f5717c1 0x2e0a0e8c6df0dd2) (w 0x264428b81d38b36 0x11562ee83ca8507 0x25a408f46e58ae6 0x22e431a8a6901c2)) (q (w 0x1fb631a87ba8fd7 0x212659185ed01c2 0x15a428c81cf15f9 0x111c026838490b3) (w 0x32ac1ce8d990632 0x270a441c5a50846 0x9ec62583510a36 0x25542ca81f11a6a)))))) (q (q (q (q (q (w 0x13cc44183530ad6 0x13ce2d284230bca 0x169418c837b1e35 0xd4c0228cfe86f7) (w 0x13cc1bd82271107 0x6cc0c942278bca 0x29a45098f690c0a 0x1bf445c82630b02)) (q (w 0xb644e787010e5e 0x15dc06b85fe86f7 0xe042e48e5289e7 0x225618f85711632) (w 0x11ea44dc32b13ad 0x72c155489f8656 0x15dc2ff48a38236 0x90e2ea82429153))) (q (q (w 0x126022804919fd 0x134c13d81cd054d 0x2240b344d3856e 0x87c125821a9157) (w 0xe8e1d18e968497 0x2502459c57708a9 0x115a45ec01f003a 0x16ba45fc459079a)) (q (w 0x32460c25b0f42 0x1f404482110216 0xab615685828423 0xe00180e51c39) (w 0x15c418f8243088d 0x160e3fd85ec8487 0x2de0038085016d 0x17942758ccf1bb1)))) (q (q (q (w 0x8a40e48ad28ff7 0x1934308839d0b46 0x231628c864b20ae 0x23dc32683dd0ff5) (w 0x32e2463c4eb0846 0x23262ca84491ace 0x3412465cf43161d 0x224c2e1841f0e46)) (q (w 0x143425a8e188e47 0x143e59587dd0a1e 0x72404f826b0491 0x164c0e48538813f) (w 0x926044800c8393 0x127439f48cd80fa 0x1274204473f8076 0xfdc3db440994ee))) (q (q (w 0x11c447e8abd07a2 0x29947748cdf1292 0x1f0439787c31242 0xf461fc803b0be6) (w 0xfde62982ef101d 0x20a41e8849d0721 0x3db23dbc82f1056 0x23c207bc0f7062a)) (q (w 0xeb42c7894b079a 0x19442cd85af1f1a 0x118a467c47109b6 0x19342e88da1196a) (w 0x209a46ac5e50c96 0x209e2f982d3093a 0x3f1a46dc47520a5 0xb144a5847388e6))))) (q (q (q (q (w 0x3dac29048dd84e6 0x1004216899b130e 0x19546238fbc8a43 0x306c41b48df8c12) (w 0x1edc01d882d11c3 0x2924076852091c7 0x1c1416986f11066 0x22e43e286e90de6)) (q (w 0x17cc3dc89910f76 0xbac41148e591c6 0x161c3d842eb901a 0x9240b345478a8e) (w 0xadc08b81a31d7e 0x13ac819880f0493 0x58404489aa8f63 0x269c7fd80e102ce))) (q (q (w 0xadc01d87b11f0e 0x2262f787c50e0a 0x92404482d9101d 0x238c47284eb2066) (w 0x2b41ce40898f6e 0x101c02180bf0142 0x10c1cd88ca8087 0x3a42021c5e500f2)) (q (w 0x183c214835f1bf6 0x2862f2839b0732 0x3406a80dd08d1 0xe741af80a31c06) (w 0x16e4601872a8147 0x10a056c0fd0b7a 0x2e205fc10f034a 0x61c71285a707b2)))) (q (q (q (w 0x8a452b82cb1706 0x2fc135826908ba 0x43c27581a500f2 0x1f1438289df0fc6) (w 0x9a411440bf8be6 0xb94021826b01ab 0x10e41887e3039a 0x1f8a06ec1a50fc5)) (q (w 0x17cc3e2870513be 0x228405080a2830f 0x13ac3b78b9f078a 0x244c742853d0bca) (w 0x22e44ef80dd030e 0x17cc3e287050f76 0x37405f909f0086 0x1f1438287bb13be))) (q (q (w 0x1fe43cf880f0be6 0x2a9c77283268087 0xdf2050cfcb1336 0x3f2c4cd8aa71dca) (w 0x10c16b80a08147 0x23943db80890ff2 0xec416404391c6 0x10e2021c0430113)) (q (w 0x10c41440bf86d6 0x4c4ad40439056 0x4e45e8bab002a 0x314a0c3cbdd07ad) (w 0x233c28042498766 0xe3c165c4e507fe 0x1ee44c885e50c12 0x1f0439787c31242))))))) (q (q (q (q (q (q (w 0x20dc0c881770bde 0x9220c8c833104e 0x1194278839d097e 0x34b46728955059a) (w 0x3840a98109022a 0x182416587e2822b 0x1f3c05b4249906e 0x9345c183e70b36)) (q (w 0x3cb205bc34b08c2 0xe745f884050426 0x27415d80b71956 0x4ec2748609012a) (w 0x45432289ab0492 0x11442f48409106e 0x1ee44c886e90f76 0x1f0439787c31242))) (q (q (w 0x17bc3e280950322 0x92205bc0430bca 0x1f0c49087b91322 0x209c2f787c10e5e) (w 0x20cc2f280b70342 0x1ba43d6880e816f 0x20bc05b85ef0f8a 0x45613386f8816f)) (q (w 0x1c143748475154d 0x30845da85ef0f8a 0x1a9c3fc80f92016 0x3082124c5ef0f8a) (w 0x17bc3e286a720c6 0x2de05b8248849b 0x92660d8a49106d 0x1ba437987050a41)))) (q (q (q (w 0x26443dd88b90f8a 0x3215dc5f30f72 0x221c2748575107a 0xaec07f84530346) (w 0x384076810111c2 0x40cc04a8c1b0492 0x17cc3e286e90f76 0x20da07fc043016e)) (q (w 0x1ba460d87f9148e 0x2922124c5f30f8a 0x3fc12442bb8d86 0x97c7ae40b7816e) (w 0x9cc379876f1646 0x17b43e286a72016 0x22405b882a81ff 0x27e2c9809e816f))) (q (q (w 0x10b2124c3231d4d 0x22e43e286e90e0a 0x162c6e542cb8f76 0x2de05b882a864f) (w 0x292420082cb20b5 0xb2e2f787c50dd2 0x27c11482531fd5 0x15d40e682191252)) (q (w 0x1e7a129c0930c12 0x794020434b85b2 0x19ac03a83330256 0x3ac07e838502c6) (w 0x11dc054830101c2 0x1a2434683e717a2 0x1a644a483c911fa 0xd8c1c7849f15f2))))) (q (q (q (q (w 0x1f1438287c10076 0x2540a387bb1226 0x17ac3e189211cae 0x248472082b70d8a) (w 0x17ac3e0872f0f86 0x20dc4198609105e 0x1e6a020c0b70086 0x30241888585206e)) (q (w 0x1fcc3dd88a50a0a 0x1ee44c887c50d4e 0x543cd40758bd6 0x35412940a99822) (w 0x11b204fc2ef013e 0x317c21c839d09e2 0x1e6c1a9812b002e 0x3840878c111842))) (q (q (w 0x734494809f05ca 0xd8c3f187f91062 0x17ac3dd89130bca 0x1cbc3e189211c82) (w 0x27e30485eb0f82 0x27c3fc8af1101d 0x3ad47958f28813f 0x1d40548ee50d76)) (q (w 0x1a9c38287f90fe6 0x26443dd88a50f8a 0x27c28a85eb0f72 0x3904020804306c6) (w 0x1f0439787c31242 0x20dc05b86090bd6 0x3162020c833105e 0x248448987c50e0a)))) (q (q (q (w 0x1eec45c849d0f86 0x27e1b180758bd6 0x229428a8f0f180d 0x305a054c5eb0f76) (w 0x7c16b81c10d6e 0x2ff42c086270efa 0x1f14382849d013e 0x20bc2f587bb1172)) (q (w 0x10605b80430082 0x152204fc30f1d35 0x10404440d581c2 0x3fec7c386968083) (w 0x79627a82b70d8a 0x6941c584b92059 0x94e2078093061a 0x2d8416c80ad134d))) (q (q (w 0x7943fc40ad8956 0x20dc2f587c50e0a 0x2dc0208c1b0086 0x125430e819283cb) (w 0x1ff462785b685cb 0x175c21e430d9e6a 0xc3e29f85390602 0xc3a067c0cf0c4d)) (q (w 0xb34172830d0afe 0x1f8c4ef8267194e 0x22e448987c50e0a 0x17cc3e0872f0f76) (w 0x7342ba82531066 0x33a129c34b101e 0x277c41887e30b02 0x2a460440cf89d6)))))) (q (q (q (q (q (w 0x33c41988310b02 0x1eec45c87c50e0a 0xd2c129880f0be6 0x10c27581e5106e) (w 0x10605b80411836 0x14f455d85870c4d 0x68c3b94043a00e 0x2de304852c8153)) (q (w 0xba020c0410111 0x17bc34287bb0602 0x106020882a805f 0x2a604a82b70151) (w 0x14e10d80530495 0x28a2067c03b10e9 0x23f20f2c4c10f7e 0x337c1848bc117a2))) (q (q (w 0x395c125c8291062 0x1f0c4908a651226 0x1144129c5ef0f76 0xc3e417856905cb) (w 0xfe418481e506e9 0xf4441441e58026 0x9521b5c3d506bf 0x287c2ad855f06b6)) (q (w 0x104187836a84ab 0x94e417845104a6 0xf54187c10d1059 0xdae12980410ad2) (w 0xec42e81e510ed 0x1eec3e286e906d6 0x1cbc3e1892114ca 0x94c41785ef0f82)))) (q (q (q (w 0x3394194853a83cb 0x20dc31e85ce84a7 0x1d340ee855b118a 0x73c129812b1836) (w 0x147427585e32072 0x10428c8569132a 0x94e2f987c50de6 0x1fdc46f82bb1019)) (q (w 0x1040f285e30f5a 0x17cc12987c50dd2 0x114c41b425383ca 0x1eec60d88310577) (w 0x94e0f282530be6 0x256c82e82330141 0x286129882901f2 0x664115c22b130d))) (q (q (w 0x123434f853f1ffa 0x1bc46cb802f0346 0x10041698803035e 0x15a446f883703f2) (w 0xec02085e30a3a 0x1ba43d68b5b04e6 0x2840f285ef0f8a 0x21dc05282ba805f)) (q (w 0x21742f787bb005e 0xbe0f2803b0142 0x286c00681cf0dc5 0x7241ce82290852) (w 0x7b428c856f142e 0xe72050c91f03d6 0x254655844d12ca 0x1fe40ccc3510ade))))) (q (q (q (q (w 0x8cc1268aa68393 0x72407c905d12b6 0xbe0448041005e 0x264215829b0019) (w 0x3b041a8867716b2 0x72670c85108133 0x7963ff8601100d 0x1f1437480131d99)) (q (w 0x7e62f787c314ca 0x32126c56f0131 0x9e40e3820720aa 0x189430988a30d0e) (w 0xadc17781170d8e 0xb431682aa84a7 0xaee28c81cd0a72 0x3411485a31e01))) (q (q (w 0x228c3438279038e 0x45c36386250c26 0xca615b85e305de 0x178c28c8d3d0141) (w 0xf9c0be40a18ade 0x39542d785b104aa 0x166c25f8c530afe 0x15bc2f18d411a7a)) (q (w 0x5f6050809305de 0x14ec2bf83010c61 0x95628c81cd0a72 0xb450c8bd70c15) (w 0x15a40e682bb132a 0x2ea440e42bb8a32 0xb9c629436b90c2 0x14bc199857f160a)))) (q (q (q (w 0x1af425883090cc6 0xb9e246848f093e 0x81c17389111051 0x229453281af038e) (w 0x1f0c129836b0f76 0xadc41b82bb0bd6 0x81e0208199005e 0xb9e1fc83091661)) (q (w 0xbb411482790545 0xb9c3f4826b04d2 0x228a114c21504ae 0x7b40f5800d05da) (w 0x3904103810b0452 0x248453286090bc6 0x17ac3e0872f0f86 0xaec129836b0422))) (q (q (w 0x66401782b7106e 0x27c12541eb8082 0x11441b581eb0a26 0x22943e18a651226) (w 0x66415d85eb0f76 0xbc41b8253056e 0xce4331409f8082 0x3ad437a85ad0cd6)) (q (w 0x5ec60c849705fe 0x244429780fd01d6 0x22943e287051622 0x17ac3e18a650f76) (w 0x125c624417b8612 0x1ad403741eb8952 0xf3c2c28dc10382 0x543318fff0672))))))))) (q (q (q (q (q (q (q (q (w 0x81e18483c707d6 0x7ac5388e9d0691 0x206c184817b040e 0x27c0bdc85f10fe) (w 0x51c228854104a6 0x1cbc3e18a651226 0x17ac3dd88a50f82 0xadc0cc88370576)) (q (w 0xb9204fc041005e 0xbc15b81990576 0x27c194817b0082 0x244c4528a650e5e) (w 0x17ac3dd87c30f82 0xadc0cc88370576 0xbc0208541028e 0xd7c417409f88a2))) (q (q (w 0x71c0f6821882f7 0x5bc2cb823d027e 0xe7462984ef19ca 0x15bc202840b097e) (w 0x5be04982ef0c12 0x14ac19881af0241 0x5bc1c3830110a6 0x24c0be85d70a26)) (q (w 0x2841a8856f013e 0x1eec452804102f6 0xbc17787c10e5e 0x248472088310fc6) (w 0x1f0439786090f86 0x5ec02080a10bde 0x5be0498a748243 0x5f63fb87df093e)))) (q (q (q (w 0x1e6c3f0843302dd 0xc04188817d15e2 0x17bc3e1892106c6 0x2be469c86f482df) (w 0x2f444078e57093e 0xd442b7812102de 0x1eec48987c50e0a 0x1f0c4908e411062)) (q (w 0x17bc3e0872f0c12 0x27c0bd80410142 0x95204fc837105e 0x2a3c1d540a18ad2) (w 0xe445d68cf107da 0x2484489845117f2 0x17bc3dd88b90f86 0x7c7864121893a))) (q (q (w 0x2ff43be85810a46 0x127445c88a5100e 0x1c2c81e80f682df 0x305c36e84251296) (w 0x2fe46788bbd07da 0x1f14353870502de 0x22e43e189211226 0x3de24e85ef0f76)) (q (w 0x28409083630332 0x27c24e802f0082 0x486187809f905e 0x8820b7c03b10ed) (w 0xadc24e858101aa 0x1274050816f01ee 0x104090873f06c6 0x27c067809f005e))))) (q (q (q (q (w 0x2862758b64813f 0x33e020809f106e 0x155a06ac0590f75 0x1f1437982b50256) (w 0x174c2ec81dd0bde 0x94154821904e2 0x166411e8245065a 0x14e429d802d0772)) (q (w 0x10428c8569039a 0xadc06a85ea804b 0x35612688311052 0x81c00d820f0381) (w 0x289c38b863705ae 0x201c184909f0b02 0x39c05140f7914a 0x20c484f8a2705ae))) (q (q (w 0x1cbc3e18a6501ee 0x3542f587bb0f82 0x33c012824d1052 0x104275824d0142) (w 0xec416809f005e 0x2c5408240259056 0x3f243d0402f8036 0x27ec08a85011f66)) (q (w 0x1f0c490826707fe 0x27e2f787c10e5e 0x1c14562842d0db9 0x1eec45c87c50dd2) (w 0x28e2f787c31242 0xbe0de820b005d 0x31e36080c714fd 0x423c2dd89151f25)))) (q (q (q (w 0x1f143748f0514d2 0xb4c2f787bb1172 0x33e1398ddb130e 0x3565538bb51731) (w 0x1e4c55d8e612005 0x2d442ce848f0936 0x3cbc76c87450b6e 0x1ba4368826307f2)) (q (w 0x1cbc3dd88a50f8a 0x1a7441840e78f82 0x229441988371c56 0x20cc073882881ef) (w 0x179430486150bde 0x6445da87f881cf 0x6c40da8057154e 0x203c7cf81fd1e22))) (q (q (w 0x1bcc2f481f71066 0x1f1437487ad0da2 0x41601282630bde 0x30145da9003154d) (w 0x1ba435380f9183e 0x39a090c5ef0f8a 0x20bc39a8025020a 0x3dc082857c81cf)) (q (w 0x39c2f787bb0bd2 0x151c41c40f7804a 0x127416989970a7a 0xec07b883710f2) (w 0x22e43e286e904e6 0x17bc3dc89910f76 0x147a07bc0e7004a 0x29240958f110d2a)))))) (q (q (q (q (q (w 0x22044428f9f04c6 0x1b4437480e701ee 0x17bc0fb87c50de6 0xa0a073c0250bd2) (w 0x119c23285d10666 0x3e7c09580f78bca 0x1ee407384eb020b 0x942f887c50de6)) (q (w 0x5ee60d80e682df 0x1c140bd8f9d111d 0x5bc01285f30f8a 0xb347b7883682df) (w 0x6c47028e1d1492 0x7f45ad8035002a 0x7847cf87ad1e22 0x1bcc36886e904e6))) (q (q (w 0x3abc2f787c504c6 0xd601280e702de 0x1cc42cd8ed9105d 0x28744c440e784c6) (w 0x166c2d186430b62 0x5ee66f882e82df 0xd20bece611c39 0x17cc3e0872f01ce)) (q (w 0xd46478829004a 0x287457387e281cf 0x16842d18115097e 0x26a440787310b36) (w 0x1ba43d6803501ce 0x17cc3e0872f0f8a 0x98c6f4882f106e 0x3b47c040e7804a)))) (q (q (q (w 0x37e41ac8ad9058a 0x244c3e286e90da2 0x45613985f30f76 0x5bc0bd8c231051) (w 0x20dc4078831097e 0x1ba43d68263006a 0x45427884db0f8a 0x942f987c10e5e)) (q (w 0x20bc18a8e12806b 0x4044cd84790e1e 0x29244cb82d301da 0xe741cf8115006a) (w 0x98c07384f109de 0x1f1437486d10f76 0xd613980250be6 0xd401281210ff1))) (q (q (w 0x37ac01240359836 0x39c01a883681cf 0x14642b38a16806b 0x4562c88df281cf) (w 0x3b4a01ac0350111 0x4ac01c82b504ee 0xe60f080f70506 0x2be41ce8929101d)) (q (w 0xe426d84f109de 0x1f8c0fe8f11002a 0xd8c13186091066 0x1bcc3dc814706be) (w 0x1cbc72087c50da2 0x17cc3e189210f82 0xe641b8609004a 0x6cc630834516dd))))) (q (q (q (q (w 0x20c40fe8f1103c2 0x48613189911066 0x114401c835f06c6 0x17cc3e286d10f72) (w 0xfda01cc82f004a 0x10fc26d83b715f2 0x2fec1d9840b2072 0x11340488cab073a)) (q (w 0x1f8c1e8882906a2 0x24843e0872f1c82 0x20dc2f986090f86 0xe641780350072) (w 0x1bda0b7c1d31c69 0x2e0c2cd85b1046e 0x1f143828263139e 0x942f987c10e5e))) (q (q (w 0x131a0c8c609006a 0x2f4423b852503fa 0x166c2d8894b0b1e 0x252433a83c91706) (w 0x5dc24f8af91d72 0x1c1413180390322 0x1eec48987c50da2 0x1f0439787c31242)) (q (w 0x66630480250be6 0x39c421b8a9f0a95 0x16c42bf8639091a 0x19d41668b830b36) (w 0x6440798bbf139e 0x17940cc8881100a 0x1bcc38282630072 0x1eec48987c50d4e)))) (q (q (q (w 0x1f0439787b91322 0x64630480250be6 0x41f4403865d1011 0x13f42468c530b22) (w 0x1f0c49087bb114a 0x1f1438289cf059a 0x37f44178af90be6 0x114401a819109b6)) (q (w 0x17cc3e189210072 0x8120c8c837004a 0x149407581ff1d5a 0x39c83e88070fee) (w 0x11dc1ce801d12d6 0x13f447e846f17a2 0x15fc31c848d097e 0xfb42cd85a10b62))) (q (q (w 0xb344a1873107f2 0xe422889cf1cae 0x1b4438282630322 0x39043dd89130f8a) (w 0x1f0c49087c10e5e 0x182401a80250be6 0x15fc5e285b0803b 0xfb4246848f18a6)) (q (w 0x2484397894309fa 0x36bc3e187c1059a 0x37f41cf82630be6 0x1504012801d09b6) (w 0x20dc41786090322 0x180c5438074803b 0x252426d83f90c96 0x1f0c49085e509fa))))))) (q (q (q (q (q (q (w 0x12742f987bb1172 0x1d6244830c8073 0x18542f4865b0071 0x2c5c79a401d803a) (w 0xe645c89131eda 0x1c144e782d700e9 0x1eec45c89130f8a 0x7f413187c10e5e)) (q (w 0x1d62f587c50da2 0x109a073c5d30e39 0xb5c4cd830d0c3a 0x244c3828263139e) (w 0x1f0439787bb1172 0x1f143538c050cda 0x7441741918bd6 0x16843088b82803b))) (q (q (w 0x67c0cb88a11f9a 0x1e04e800709d6 0x17443078b0d0739 0x11742d18b82813b) (w 0x46c81984eb000e 0xe72003cff9013a 0x12da08dcec1089a 0x2b440b783330ba2)) (q (w 0x13ac07b812b09d6 0xe720b7c5ed0f72 0x3b04226808b063a 0x20ca0cbd03906a2) (w 0x306c41b802500ea 0x45c75f800d001e 0x7481984eb006a 0x2db438c883080eb)))) (q (q (q (w 0x1d441480070fc6 0x942f687c10e5e 0x3afc0068c1b106e 0x40cc2758035022e) (w 0x3b6c25b4007803a 0x22d401883331b5a 0x4840f0832303aa 0x1b443dc84511066)) (q (w 0x1d61b185ed0f8a 0x1324045812b0236 0x3afc00680071b4a 0x40cc2758025022e) (w 0x1e01a801d1836 0x22e27580f71065 0x1bcc40780ad1065 0x26443dd88b90f8a))) (q (q (w 0x11e2056c5ed0f72 0xb6417089a701d6 0x1b4440788290956 0x17b43dd88b90f8a) (w 0x40e4131800f106e 0x306c41b8007015a 0x1e00e84eb004a 0x26a40ab815300e9)) (q (w 0x17b43dc808b0256 0x306c00386c5032e 0x742758035004a 0x68c60d8b78800f) (w 0x1f143828007034e 0x1e012801d0bda 0x355a007cda50235 0x121c016407581e6))))) (q (q (q (q (w 0x22e00387f8805b 0x6444478ebd10cd 0x17b43e286d104c6 0x22c00e8c1b004a) (w 0x740b78832815b 0x2fc10240f3804a 0x166c0d780e11b92 0x105c5c182a3054a)) (q (w 0x1f1436885d10bb2 0x1f0439787bb1226 0xd6c0958eb704c6 0x13ac155810f1cea) (w 0x3cec0d7806d0d4e 0x2fe13187c50da2 0xacc5c18e750d59 0x6bc05f845d0b46))) (q (q (w 0xd40368a431e76 0x1f1436886a709d6 0x98c079801d0bda 0x1c71d8829004a) (w 0x3c04585e9004a 0x3e079801d09d6 0x269c07580fd08f1 0x1f14368826305b2)) (q (w 0x1eec45c84ab05c2 0x1ffc3fb880d0bda 0x208a05fc0a1004a 0x1ff41ca407580ea) (w 0x40940a68489055e 0x77c0d780390566 0x98c28c8a431e76 0x3a1402c834b103a)))) (q (q (q (w 0x1b44353806d00ea 0x1eec45c89130f8a 0x2842f687c10e5e 0x74079800f017e) (w 0x940038e3b006a 0xd2c40a40398bd2 0x2fc050803910ce 0x7400380f3001e)) (q (w 0x8401186be801f 0xedc1c28045001a 0x38641ce8e3b0a16 0x3b0422684650856) (w 0x3cc00783510cee 0x13ac01a80250bd2 0x2da007c007003a 0x27e45e140218caa))) (q (q (w 0x1d2011c1a504c6 0x64443340398322 0x2b405080230072 0x17cc3e2800f0ff2) (w 0x3e012801d000e 0x1afc241831d03b1 0x30840a780e100ae 0x36542b3839d0256)) (q (w 0x19dc760844d08ca 0x38ec07983510132 0x22c2f987c50d4e 0x13ac01280350bd2) (w 0x1e00e800f000e 0x3e0ea80870491 0x293c2a284331ef9 0x3f9c7d2401d87f2)))))) (q (q (q (q (q (w 0x222012c4790047 0x302c1b94007800e 0x2fca01ac06d07d6 0x1c41540398942) (w 0x3e0c1d48ef6800f 0x29fc1fc8e2f1e2a 0x3c4475180151da6 0x98c0f089b903fa)) (q (w 0x22c43e286d10de6 0x1f0c53287b91322 0x1162f987c10e5e 0x3a8c00a83ff00fd) (w 0x26e40fe8f11008a 0x1b44379826303c2 0x1ee44c888b10f8a 0x562f987c31242))) (q (q (w 0x98c3b78a051589 0x1162f987c31242 0x1ff431383a308ad 0x16242dd86051f06) (w 0x16613182d714c2 0x3a3a03acfb3065d 0x2f0a03fc0611fce 0x3a1c7d9834700da)) (q (w 0x7840ef8f81197a 0x1644cd871b04c6 0x19f43354089826a 0x266c0448ea3179a) (w 0x1cbc09a80590de6 0x22e43dc88b10f82 0x1b44131807f0f76 0x1662f687c50d4e)))) (q (q (q (w 0x3d8a03fc273132d 0x2cba044c66b1dca 0x1abc6f3408b84b2 0x2662b2811f0c5e) (w 0x179447b8d810da9 0xb3480940a18846 0x111c07083b91a5a 0x282056c4cd1ace)) (q (w 0x1c21180ad1bfa 0xadc04c40a18c12 0x17cc3e286e90142 0x1c2f285e90cb6) (w 0x20bc7df88d48133 0x23da04cc0991052 0x17946cc8dfd0446 0x3408e82c8816f))) (q (q (w 0x2b846c0864b0276 0xe7418c84230bca 0x2fe00385a50f9a 0x5cc0d680af0175) (w 0x3c8406f86450426 0xe344aa835308c2 0xefc0268031070a 0x3840d78d27089e)) (q (w 0x108c2f48b230b06 0xafc18c847b012a 0x11ec05f82bf0f3a 0x196c3e6839d0632) (w 0x17a404c85a5016e 0x236c0a54031800e 0x233c4a4409984e6 0x2644304861519be))))) (q (q (q (q (w 0x17cc3e0872f0f72 0x179440480af87f2 0x1b045da904c8177 0x3e344cd8aa70cd6) (w 0x18c05fc6510b36 0xfe4057818300b6 0x182400384230bca 0x1f0439787c50de6)) (q (w 0x29bc20140af8be6 0x2ea06fc33306d2 0xc42f4865b015e 0xfe441440bb9052) (w 0x248405d84db0a02 0x2ee41785f30f86 0x3ae55e83010975 0x1e603c80850019))) (q (q (w 0x19aa042c0310ff1 0x8d417e899b0006 0x9cc326859b1db2 0x1f0439787c50dd2) (w 0xe66f84db0be6 0x129447e80eb101d 0x299422888371f12 0x3ae238848d1242)) (q (w 0x33a419b85151cdd 0xeb44cd88fd0e1e 0x19342cd85af1f1a 0x39ba079c4db08e2) (w 0x266c2c083cd0e1e 0x3e2453085af11fa 0x193444786030b36 0x136c05780f30c96)))) (q (q (q (w 0xe441fc8cdf08e2 0x1c2f284510862 0x26443dd88b90176 0x1f0c4908a650f72) (w 0x2142f987c10e5e 0x3fa042c82f1052 0x2ee41b883305a6 0x255400680810709)) (q (w 0x111c3478963009a 0xe7418c84230ac6 0x1c05b80ba8103 0x196c3e680810ff2) (w 0xc404285a5016e 0x3872018c0070bd2 0x12941d240819f2a 0x1f0c49082d918f2))) (q (q (w 0x2668058098810b 0x60c61880df1699 0x1794218814f1822 0x1f1435380070846) (w 0x142205dc7c314ca 0x108c1698b830c06 0x1c2f288f707ba 0x23dc1ee8e79106e)) (q (w 0x17cc3dd85e5000e 0x1c079c4230ff6 0x1b34166826481ef 0x275c0e6832b001a) (w 0x333c2ca8449091a 0x40cc3ff40fd8846 0xcac07e800d06da 0x275c1808d071062)))))))) (q (q (q (q (q (q (w 0x29943dc8991114a 0x17ac3dd88b90f86 0x1c2118ccf0b2a 0x39e407b88371066) (w 0x1fec47b83dd0666 0x1c21185e50062 0x1c079803081ef 0x1c145cc882281e7)) (q (w 0x2a3207ec7c50d4e 0x73433782a90c0a 0x4fc63180c304f6 0x16c07e8bd90cf6) (w 0x10c41b6837107e6 0xc041a6812b028e 0x108c224848d13ae 0x1f0c53287bb1172))) (q (q (w 0x3cc2ca88290be6 0x23dc19983dd1cf2 0xc475d87fb199e 0x3dc00384230bca) (w 0x1c00580308187 0x34d469740c38186 0x3ce21190391ada 0x1cbc3798fcb017d)) (q (w 0x299400983f90f82 0x17cc3e286e90f86 0x20a430485410bca 0x1fe4061800715d2) (w 0x20bc061800701e6 0xc04164871c81ef 0x17bc3e18a6514a2 0x212207ec829000e)))) (q (q (q (w 0x221443f811b85a6 0xccc08e885901fa 0x2ba42f288f72072 0x3f607b80070186) (w 0x29940098fcb0005 0x17cc3e286e90f86 0x29a2001c5e90cb6 0x10b438e89870c06)) (q (w 0x10041698a4901ea 0x1ba4382800310ce 0x1c57487f90f8a 0x17cc3dd88b90186) (w 0xe41780f701fa 0x2bdc6148efd0a75 0x36c69540f78ad2 0x179407b860f0916))) (q (q (w 0x36e28c80070846 0x95c0aa8d170a15 0x166c2a882190436 0x1cbc3a681dd0ca2) (w 0x17b43e287c10de6 0x3f1404e839d096a 0x40cc81c88cd081a 0x108c58685e511ee)) (q (w 0xc75d812b0186 0x2124403409d800e 0x203465d82d301b6 0x30c2118b0d1836) (w 0x1f1437480070006 0x367a07bc09d0bda 0x36c227850b0cf6 0x2c3475d8ae9098a))))) (q (q (q (q (w 0x30c00384230006 0x2742f687c50dd2 0x2744ef80dc813b 0x292416980e1101e) (w 0x306c07b85f5106e 0x1f1437487050006 0xf7c4a440038bda 0x2762f987c31242)) (q (w 0x1c06180f30ff1 0x40e40e5855881b7 0x30c07387f9056e 0x2bc06d8003000e) (w 0x30c574882f1052 0x3ac66f40af800e 0x1f0c4908007149e 0x36e41788290be6))) (q (q (w 0x36a073cf711731 0x1c00180c315d2 0x2c3446440af815e 0x2bc06dc423199e) (w 0xe00380c30006 0x12f44aa89791905 0x20ca057c5a51082 0x22e44c886231aea)) (q (w 0xb7c2f687bb0f72 0x20dc417880f094a 0x270c62540c3815e 0x3de81a873a81d7) (w 0x1f1437480a1106d 0x196c46a40a18bda 0x28605086150bd2 0xccc05080b70185)))) (q (q (q (w 0x28600385e511ee 0x17a432d90571345 0x108c6b680f3000e 0x1c0509039023a) (w 0x17941fc8fc30ff2 0xc00385f30846 0x2840038ae91052 0x204440e40a1905e)) (q (w 0x255c4088806816f 0xfe45ba40b7816e 0x1f0c49088370c12 0xc2f887c10e5e) (w 0x88c41b40c39052 0x108c2f280c308c6 0x258c40740c3800e 0x2b44419808506ae))) (q (q (w 0x159423383330256 0x1c21185e511ee 0xc2f980c30142 0x1a6c38840f38ff2) (w 0x37c0008317020e 0x3f0c5fb80bb018a 0x10c42f280851aae 0x147403680070846)) (q (w 0x1f14353845120fa 0xc2f987c314ca 0x20a406180a101e6 0x9ec28d80ea8003) (w 0x7c405785950ad6 0x158c6c0846312aa 0x421185e515d2 0x28400380c30c2a)))))) (q (q (q (q (w 0x3f2c07b4001905e 0x2ee47080008143 0x47444d88111061 0x333c0019033001a) (w 0x30e00380010846 0x2c345248cbb17fd 0x421180c31012 0x1bcc3748105000e)) (q (w 0x2ec2f687c50f72 0x4ac00189c10006 0x2ee00380011d76 0x227c4188d071065) (w 0x275c1809033001a 0x12d46b3839d161a 0x11242f687bb114a 0x108c0008ccf0b2a))) (q (q (w 0x29ac14140c3800e 0x17a40618e3b1012 0x2c342f687b9069a 0xc0461f8e65106e) (w 0x359c1ce833313ae 0x333c2ca8449096a 0x2ec21185e511ee 0x20a400380030002)) (q (w 0x600380010016 0x1c30489590159 0xe740038423106e 0xe00084f109de) (w 0x427584db02f5 0x108c08f8d66815b 0x20c43ce88488177 0x366401382bf0006)))) (q (q (q (w 0xe7400388290ff2 0x2b400084f109de 0x255402686788007 0x1a3c22381250b2a) (w 0x158c6cc83191ace 0xc05d87ff009b 0x13ac00384230bca 0x427884ef073a)) (q (w 0x2b44144003815a 0x4ac61d80308187 0x123422780e11842 0x17cc3e1892109fa) (w 0xc64275800309b6 0x427884ef073a 0x157431d40c5800e 0xa6c04683b10892))) (q (q (w 0xd4461d83890706 0x30a046c3190846 0x2dc17540c5818a 0x30840958469015e) (w 0x12346f0844f01c2 0x17cc3e1892109fa 0x51c26d84230bca 0x30c18c8d990006)) (w 0x13c4277839d018a 0x1c0070002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14899929209),(1,118205620953141),(2,25389360799403214108672004),(3,1736825),(4,2040039),(5,123709488275657),(7,69218419471201666581176372),(8,4612100396324296531988),(9,99143280947737883534860293),(10,37783396438947093192974360),(12,15384854802590412783621),(14,871608923374582288203475394585),(16,139103321694260),(17,841888690619293825156612694021),(18,6896752153553255015682971391041554),(19,125908377215129),(20,30226466282644251840389124),(21,114859316620756203868667949),(22,4706086068665628226504392199807028),(23,51509653892534339878799525088938098709),(24,1035951074026922024),(26,13578280862363616092185),(27,56826565841011078508630176460699648004),(28,193522435891277),(29,8120885333),(30,93694370682996400970678276),(31,46524744602868279371458847564259049490),(32,126458065264680),(33,14611532742961547296828),(34,563016480385065001),(35,1121520015763570845),(36,1108003720128438407),(37,8301994210401048494200),(38,4990027425530301002985346862489652),(40,562997785734127641),(41,70126183936239890450153512),(44,4612231006764696674329),(52,328795759824764945),(56,139102516093015),(57,3763487111394867085351),(58,940945663945577409140448788528),(59,5792966772361092284561),(60,80274080735272),(62,84121834545192),(63,1387177408263987241),(64,122112871214141922577793028),(65,7231862353554964619397),(66,207266331238429),(68,14943123754331322499076),(69,68727597277225),(70,38552297654187848600544746572335194152),(71,84122371432488),(73,110510650499112),(74,110511187370024),(75,4612172460519565484112),(76,6491138689090510303433464987459604),(77,75263933868849319014531125),(78,307045703327864347361570029596),(79,66527299379217),(80,14943123774125753212953),(81,563016480385065013),(82,1139536065151549513),(83,1031448024021803161),(84,8301940143016330559528),(86,14429397065),(87,968391031363526813),(88,436899197472710678),(89,37222704532922573875942393052937248793),(90,77380587615849531149877301),(93,968391031631585332),(94,103374595022301687643021337),(95,500947156763669618219554942458129905926148),(96,5608368711287790272536),(97,14430044281),(99,119997325037492638943592452),(100,9187478466036428349572),(101,93702671956543991026360358),(102,1603336999258169389),(103,309521583590916044601656934404),(104,1153058408905760968),(105,123709487751315),(106,96724395944025939526074372),(107,136901613223976),(108,11807051197846651215896),(109,1040455223410860084),(110,123705863938064),(115,11807177255203897548806),(119,2515249074903823188994761794166790),(127,544992183787626521),(129,702645110458195989),(130,124833028856453483899297833),(133,828752501658509364),(134,8322211925),(135,86321663098932),(136,1391668915545219113),(137,117107988783156),(138,1139536614907412685),(139,86321931657268),(141,959335448227651637),(143,117108257234996),(145,9445872502353728037077),(146,117108525670452),(147,117107988668468),(148,15385147562958229307445),(160,14362542231),(161,139103322169557),(162,14362534021),(172,3984960646213588557860),(175,1031441426146369683),(180,136904567234656),(182,3579082721599223398408),(184,16980386011),(186,1153045214430208145),(188,486445391383273513),(190,983017481616919002364633989124),(191,463918595878305799),(194,4612100382582011928596),(195,4103756365176957972174636993005363871671795718),(196,9187505493131885453444),(199,616563056637872153560752521336),(201,111225160365187700286160940),(205,563003285104361501),(206,126033911278583508199702534),(213,990910129816969268),(225,10773348923201055662093),(226,450388552992464900),(228,9445746396616359223456),(230,125905154768936),(231,125905155432488),(232,93394131715169874986106921),(235,774709854475821097),(236,1026915284114505769),(237,846847712375011659791265374230),(241,8539149489011801638995480935735321),(242,4990037328143367244228049125416984),(243,77380587633858431631900873),(244,96218475716648),(248,8449577176790337634356),(249,9187505493130945429652),(250,126455515504777),(252,2454424131129010927875989008695302),(253,4612149944720518840373),(254,162734633459748),(256,1032497608812508673511202136116),(260,175925887311889),(262,101715899654184),(264,8597011484801921089576),(266,6789194543930004275240),(267,8560118009300832780328),(268,8560081975006121230376),(270,1139527817203261573),(271,8560118009300698333224),(272,55616048501535240717303860),(274,16711950555),(275,8265109736053242298420),(277,779177713801142276),(279,3763527650938406215705),(280,490941842641748017),(282,13578190807412156809261),(284,812186593374775202268605653062),(287,8117346605888185802900),(288,7221379649260275263791490535071748),(289,616563358684819084082625814569),(291,1878069770264682516),(295,33249260523596731722121289),(296,37783396411919995588902941),(301,1657393387718156329),(302,66524480380945),(306,940942633329894458006448947260),(308,97318524297256),(310,116556621946973),(311,563003285440110617),(314,36573695783999581769146393),(316,12550823988),(318,3726683702385613094917),(319,1153060608130375893),(320,871594417076403652994768642073),(326,93097618525725993520513029),(327,37782732347132897147518996),(329,1153060607257886927),(330,67707742059714627722715161),(331,68914380091248749100630040),(332,98417364869172),(334,103916265185332),(335,101715899752500),(336,37782658546666145734770756),(339,828760198978109492),(341,846777896022474804),(342,846844682422641374278917087236),(344,9445872513898734010420),(347,101715093651496),(348,1585320401323089999),(350,136901614051368),(352,84931650977870220683026452),(353,136351858229301),(354,1387164214124494893),(355,4612149944720518979657),(357,563016480586113064),(365,129660504269983906628026388),(369,1837662168523980829),(372,1860043277463117903),(375,139100905775156),(376,198174328200798214),(377,1121520015763546265),(378,1139541013222342862),(379,9445840977704145616949),(381,4612140928723895885849),(387,124833692403246359770636313),(391,14362312789),(393,309514329703943463147992875012),(400,15385147562958229454892),(403,14020088501504192389173),(414,1121531562246217780),(417,56630687506439),(422,1013428127953821748),(430,455615737116792044564228309044),(432,1121522766153744599),(434,563003285842878534),(435,15975443365620353409049),(439,12618969113984703545351),(443,59378997100592),(444,563009330606145553),(445,563006585048473629),(447,130297497092144),(448,70126147105815334437290036),(455,88520953921552),(457,1585320400987480137),(458,224306412503116),(464,37782732329133344192536601),(471,2535556245424212792756328995127304),(474,15385147560757058314260),(477,982955524242563334848475709461),(480,563000536660877332),(481,8117504253867792105581),(485,1121531562715979816),(489,3449113),(491,1657384043413102665),(493,68725986926652),(496,126458535796936),(497,1787969185918369801),(498,96725429168886591577825300),(503,1711436584387829820),(512,68727597342756),(515,123709689569425),(520,16712007804),(522,56494218289627460961221326760437153817),(535,15938549880221713530900),(544,136904567431369),(546,1139534415548227636),(554,136904768167976),(559,959382182505422900),(565,1112490274037334068),(569,1860040528415645746),(570,1441321209106374676),(573,968391031027605556),(575,563005484932866077),(576,574471886228703599404045074567),(577,828760199582089268),(601,1022418281489924148),(607,139103053660317),(617,64382679281240604087320616),(618,76171514123198172359172303),(633,1121531560634777640),(637,64080447601123426092523545),(643,563006585048571949),(647,1153045213960806560),(651,1612349146650951721),(659,31133418915280304214450201),(660,5497692734500429537321),(664,9335174023513430991036),(665,616562149463792962499334545433),(667,1121522215726293032),(674,3800466168482948653076),(678,15975119085003753037832),(679,7268863942936511954996),(681,9335173950935461601305),(682,136901614051380),(688,138554371514557),(690,990910129816936500),(692,128108608659496),(694,75263491489295913360261216),(695,128108608430120),(697,136904835899432),(698,128108474212392),(699,136904835670056),(700,1117020816129425449),(701,1049465172316979241),(705,66524480446500),(710,563005484932898857),(714,117107988676660),(722,118211795869897),(729,1112492474402897972),(738,1896082519909613618),(742,136904298405940),(751,1112492474402766900),(755,77380587534781988608737468),(762,169328347684889),(766,9445854497301738356889),(768,74356870569256874620395593),(771,611612505554079163135789662260),(774,9445872502353861918877),(779,1819623581026787378),(781,1139527816062410804),(783,120410818715796),(788,1135023664799686749),(789,1139537709519003701),(794,15385543905566645854268),(800,1139536064345776180),(803,1878069771338424340),(804,4612149944720854523977),(807,9298185943824139460677),(815,3726548580652896616489),(816,216055242866692),(818,1121523864993734708),(819,270242367599198228),(820,7859159753297231028276),(821,222652312633348),(822,153934379556871),(824,68916630976875146406559796),(825,391846156487073817),(829,10201784453),(830,207263780380679),(831,436896997912944662),(832,3186732),(833,1441181019024703492),(837,3350793),(840,213861052039244),(841,25388475337673277540712452),(844,27114602525),(846,126039077015468333349904437),(847,76171071383292465822990389),(848,1013430326977044532),(850,3514649),(851,3547417),(852,11363433064927097757716),(853,3318043),(856,3547421),(859,3252517),(860,17181687919),(863,950360687451996212),(865,83568588398613),(866,7933005276386017091636),(869,3579082725450735730696),(871,3578997139463481761797),(872,3547433),(873,216060075294796),(875,8301994212603360124980),(876,222657145061452),(877,116556286443604),(878,3350572),(880,2951807853050911178760),(882,136904566841384),(884,3547445),(885,1031445275242373253),(887,463926290513469462),(889,3547447),(890,1441201364016922653),(898,3547457),(899,54500376308330998775789920149679185990),(901,3252549),(902,1531277205459083332),(903,3318085),(905,3252551),(913,465557455315002485479525575704118275940377),(914,3481929),(915,2941257),(918,224307217989731),(919,3481969),(921,1878068121400131634),(923,8458074317540075610998315457748996),(924,9445872513899271258321),(926,15385543892920651128873),(928,3579091728799551922196),(932,9334953287748799856712),(934,170427859386390),(936,1139537163924963430),(938,9445872513898264248477),(939,1477231810236194886),(942,118486167762954011510226950),(943,3318111),(944,881516674855433495610571014148),(945,3800421132488621236246),(950,812117985543140903312953999404),(951,8120664112),(954,1121531562514907176),(955,31132791662929753703522312),(956,9335065928324669931654),(957,1121514518138265747),(959,77380587633862830148198610),(960,1013427026496037017),(961,2924897),(963,1927590123772936221),(965,4058770141607283261478),(966,3481959),(967,14020088505352818434077),(969,37480722248671019093557292),(970,238047824478228),(974,138548934582325),(976,61029741084716),(980,495455339148984400),(981,59489890207579233004888689873069998096),(982,169330495365149),(985,136903559790678),(986,1062975412785160229),(990,563017031751532604),(995,68726255165481),(996,29017651170518961557717020),(997,562996686222655517),(1000,16980582632),(1001,123710025187532),(1003,563009333559517271),(1006,15101321420),(1010,53332622671889),(1011,1769943792292634630),(1013,126041880848525338205790268),(1014,13909804379669881724988),(1018,101715026550825),(1022,202317387915312),(1033,99135717629532080812924953),(1042,563016480049242132),(1052,14020088505352818696245),(1053,37782326388163834145832964),(1055,1010258207663805861157492817924),(1057,959379983817744537),(1058,959379983817744436),(1059,110510717607976),(1060,7858875991880922267701),(1061,9187491968584946090036),(1062,689132662241525788),(1063,563003285104304157),(1064,6789090951241090170896),(1066,76171071383307859187179668),(1067,6789090951233842315273),(1089,9076766475296462413959),(1097,12618036868861838114889),(1098,76171514145711771509784628),(1099,2892073),(1100,3579082725447514112020),(1101,1031442526463230085),(1102,1540282755446382614),(1103,8449577176787116400692),(1105,6936804518167793008680),(1106,3416421),(1107,9445872502354197463197),(1108,1121531560635858984),(1109,6789122479188067000360),(1110,1657393389731881001),(1111,118211594543302),(1112,3383639),(1113,136902687793192),(1115,3383607),(1116,3416445),(1117,563003284903239740),(1119,1540278906820091926),(1120,111225787577009151679250473),(1121,153937466564628),(1123,77380329289372156064080072),(1126,84122438541352),(1128,990909030104014982),(1129,9445872513348978516116),(1130,1153047963343970504),(1131,911223011752837792160704438289),(1132,122060220809366),(1134,1022631563464518140298466525237),(1140,31133049917337438513209366),(1141,139104932954332),(1142,1711436586065690677),(1143,1153060609405583580),(1144,1612349146651205702),(1149,563009333223718953),(1150,427891448395448396),(1151,1589821251701121029),(1155,140754468913263),(1159,27203967239144241109311494),(1161,3416405),(1163,8596867351469420511256),(1166,31133418946815949248544841),(1168,3514721),(1169,176478126571600),(1170,1540282755446284295),(1175,193520556802065),(1176,1589803657367797780),(1180,2535531480880623379406947543465988),(1181,9482761497894420971673),(1186,3023207),(1187,4612140935870990065712),(1188,66526963794000),(1189,49483258363948),(1190,140754200223928),(1198,120960709206164),(1201,121510330744989),(1202,1044947826982305928),(1203,3416373),(1207,563003284634542109),(1208,9445872513899338244253),(1209,139103724904655),(1213,270245118056202276),(1214,3579082728199984545812),(1216,3514709),(1217,463924093772226582),(1218,139104932921528),(1221,3449209),(1224,3383655),(1225,563006585048571945),(1227,11363757328498919055401),(1229,3309612),(1230,16711950520),(1231,139103322153148),(1233,981901830849675412),(1236,118207768879236),(1238,15790975927630359339028),(1241,1771072099553237975048),(1242,3800466180030908145689),(1244,1612476689999912967),(1245,1391681012522254396),(1246,454896551270359060),(1247,4612140935322240884796),(1250,117111142457365),(1254,7416311777694326096017),(1255,21475328041),(1256,1044949476249731081),(1257,1873566171241513008),(1259,118211795779732),(1260,140754468913359),(1262,3726512548007385571366),(1263,21475328017),(1270,175930249445405),(1271,139104932896969),(1272,3449161),(1274,609131486949961250117997895705),(1280,3449129),(1281,436900845800964164),(1282,27448549437),(1283,1589839394113216572),(1284,4612122919274396909628),(1285,4612235510914415722556),(1287,169328817643556),(1288,178676679950412),(1289,1878069770868719652),(1290,31133234447846166000902212),(1296,13134545706772720951337),(1297,454892702778335261),(1298,5497566633712541106244),(1302,9445872501804441968788),(1303,3121495),(1304,25692699261630871540932613),(1305,3800421130838011592726),(1307,3023169),(1308,563005485268672541),(1309,562997787881807901),(1310,68726792339534),(1311,6789122479188066500624),(1315,1387177410411536409),(1316,169333179719700),(1317,1540282755446382662),(1319,193520556802121),(1320,1477234008990990404),(1326,3578997151558109806600),(1328,208915598884909),(1329,1711436586065240109),(1330,3514697),(1332,1711436586065633340),(1334,12101424440460527869977),(1337,85772108210197),(1339,15385147562959034818613),(1341,15237506057473788264470),(1342,563003285439946777),(1343,218254266122244),(1346,563000536660877337),(1348,4612140935321905438793),(1349,633901773896698884565002584278),(1351,1026930674592751688),(1353,125352714608681),(1354,486442092244631613),(1355,238054401056788),(1357,1044949476249731207),(1360,544964693916327958),(1363,3244076),(1367,1261048029516038151),(1370,15385147566807593812028),(1372,70126184003803232857030790),(1373,217709342736460),(1376,9076766473640080891927),(1378,1837662170403053655),(1380,486442092244631600),(1381,3394583760612538630164),(1382,17249017980),(1389,93695551441253603532226564),(1390,176477454934023),(1399,12544222866021097775177),(1401,3210116313280722411545),(1402,3481897),(1403,1031444175731146949),(1408,15385147558008749203476),(1413,1540284404982276118),(1420,1121531562515046584),(1422,1112516666678870180),(1424,15237474527328594370598),(1425,66524480446484),(1426,1823973793681547270),(1427,31133234447846165530722324),(1433,33551491978498189254107173),(1436,1153058410315161801),(1438,4464575984433589985302),(1439,4464575988282216226838),(1440,436900845800882217),(1443,1035945576267300947),(1447,12101951365465422241817),(1451,16980582495),(1454,1032512118910716580204273639445),(1455,13208364209365737611302),(1457,138551150108828),(1459,130869429945467405881982980),(1461,1441201364016922677),(1462,1657393389127671825),(1463,1612345298226036774),(1464,13208332683068834390057),(1470,1135017067729715261),(1474,12618036868861837647879),(1475,139104932823228),(1476,4612140932572992127049),(1477,140754468913374),(1478,14647106647829904506884),(1485,7647013178574725871260090027810886),(1486,27203930345656096844718084),(1487,49483258363953),(1493,1477234008990973960),(1494,1585335794821480533),(1497,139104932700348),(1500,1771072099553237975057),(1501,224306882363473),(1502,1711543788650594349),(1503,1261030437598470149),(1505,1950085029682159624),(1507,1842126184927272985),(1510,544961945942671368),(1511,544961945942654984),(1512,1531277205727518788),(1513,544994935452770372),(1520,1612345298024710185),(1521,1612345298226036777),(1523,118211594543305),(1524,153933305790469),(1531,1261048030589820950),(1532,1585335794821406800),(1536,14021128846212858519629),(1537,13209264929291949719559),(1539,563016480653590596),(1542,886468435086380007404119646281),(1543,13209454080476299665487),(1545,66522131382280),(1549,16980386007),(1555,114860570999345522087223366),(1559,14021128846212858257453),(1560,25389360799404313821626372),(1561,13134644785966536564809),(1568,940942028867065720432688177160),(1570,463918595072901145),(1574,74356870952060642312658969),(1576,119687382821052574121762885),(1581,139104931913789),(1585,8412674679794329354372),(1587,3579091732647842619400),(1588,9076798001593969737874),(1593,139104932839639),(1594,1657393389127729200),(1595,1585335794821341201),(1598,544973491284549637),(1599,3579091732646768836616),(1604,1711436585126035547),(1605,8389361709),(1609,8560257638483815964807),(1613,463926290513469460),(1624,1139547610023633080),(1625,563016480049487932),(1630,188022797295635),(1632,1585320401457192977),(1637,1139547610023633044),(1638,3726683699638444826694),(1639,123709488251015),(1642,4990042279903893536822650238845076),(1644,14021128846212858413109),(1646,3579096241748115554348),(1647,66526963810377),(1648,1333088032240377873),(1652,1612345298024783945),(1654,495449291499372592),(1658,16711614560),(1663,1108003720128938134),(1665,1842020078028251140),(1667,1603350193733673028),(1670,120960709206212),(1671,8301719446290067685400),(1677,10201260055),(1678,1603340847884836900),(1680,563003285842878486),(1681,1540278906820018201),(1686,169328817643540),(1688,15053106167432971141196),(1690,139103053717710),(1691,1842001386330562566),(1693,990909029500035205),(1701,139102516387987),(1702,6247229764068414440926157362896902),(1703,1031441426750709908),(1705,9335178530960543547549),(1707,544975689837912084),(1708,1607818055877165076),(1709,1108003719927685270),(1710,1121518367436087446),(1713,16980582622),(1715,117112082899092),(1719,1121514519011123350),(1720,202315508588581),(1723,23958356009),(1725,1031448024021835924),(1727,16712007905),(1729,130307430326444),(1730,1121518367436087431),(1732,1108003719927357575),(1737,1261048029516054545),(1740,1139528917520589001),(1741,68727732019278),(1745,114852565040353889917304861),(1749,120960574529683),(1751,8120664105),(1753,8560302670631463428232),(1754,36573769570975876607320084),(1755,463918595274252313),(1756,1139533859148005463),(1757,1153060607123661005),(1759,175930249388061),(1761,138554371571901),(1762,1108007568822427783),(1764,202317522141225),(1765,1711436585126035509),(1769,1711436584253612092),(1770,8560329696078257004680),(1774,1819663178142818396),(1776,1031445275377049801),(1781,68727597342761),(1782,16980582584),(1786,139104060448981),(1790,14967038156),(1791,138003474980885),(1794,93693595892720407729455108),(1796,1540282205959020614),(1799,114860054490519153861533766),(1800,1842018980395655174),(1801,15385147560759206117436),(1804,123709689569481),(1807,218258896773124),(1808,767553050712384809165394165764),(1809,15385147558008279416877),(1811,1697904893777821703),(1814,391846156487041044),(1815,15237474527328594370601),(1821,136351858229289),(1822,1031442526463664276),(1828,1585320401322975249),(1829,15385147558008749203492),(1830,12101528027100852330564),(1831,1139536064413335652),(1833,9298203974172413665476),(1834,15906668685),(1835,193520556744781),(1837,81921736933429),(1839,1153045214430617760),(1840,1787975784867209222),(1841,563003285439946772),(1843,911230263721344474257608540221),(1844,990909029500035206),(1845,1878069770868924493),(1846,463918595072925721),(1847,812186592452325406393152118854),(1851,11363649242107861958661),(1855,9445746392766927315089),(1856,222122823983133),(1859,1540278906014343187),(1860,12618036865012607426579),(1861,13208364209366475923529),(1862,1585320400316342301),(1865,1711436585126076507),(1866,1013427027301343385),(1867,432397797070323788),(1868,12618036865013211799574),(1870,1603336998251765833),(1873,170430141087763),(1876,436898647314645036),(1877,6936816843473492692218193844944900),(1882,27114602556),(1884,193520556679197),(1885,123709488275606),(1889,30830486416546749686530052),(1892,15090976935049859096580),(1893,1612345298226176079),(1894,3763315956463528099844),(1895,119860794826897),(1900,1657385142522028080),(1902,1711436586065436741),(1905,3800484189479333339161),(1907,954848886466486293),(1908,1585320400853246025),(1909,29017651170518961356374044),(1914,76171514145711771711250580),(1915,1783478785128718412),(1916,1013427028241186973),(1917,990909029500002437),(1919,10920927384338698674184),(1925,1121522215726686392),(1928,1333122117772058632),(1929,13245226167367962869833),(1930,12101528030949210136644),(1932,1860038328989302809),(1934,12618969110132251762695),(1937,299612621892783982372876247058),(1945,76473745033098096429047830),(1949,10920801280799883427865),(1951,12986944727639021772873),(1954,16712007864),(1955,1540298698364862486),(1957,108211478923908318638039113),(1960,32644723813294625893433412),(1962,59930162446414),(1966,767553956152370923124220403716),(1967,93695551288131216201687061),(1968,24190933721092),(1972,563009333223563293),(1977,1333121018059104264),(1978,1771072098453726347272),(1980,29319661214948087363190792),(1981,12987985061900783788040),(1983,7859141725703172726920),(1985,202317387923497),(1986,1711436585126060123),(1987,175930249289745),(1988,1585335794821341257),(1990,202317522141229),(1991,3579091739247999860761),(1992,1787968085936906244),(1995,3984960646211441074212),(1999,1396172512890789910),(2000,3579096240098244132908),(2009,202316515500080),(2010,4612149944718371233828),(2011,98530332314965985013850118),(2016,1012738319093439253095324467204),(2021,66525352632327),(2023,1261055727171215367),(2024,1135030266232430748),(2027,76171514226785362506326217),(2028,1139547610829070551),(2031,1121518367436087494),(2032,866661394199545996824520835094),(2036,983023526799527498958405967942),(2038,1612398075388420194),(2039,117108525670534),(2041,1121518367771648213),(2042,8302034749398522765457),(2043,732891636823281217303117709316),(2045,123705863905296),(2048,14020088496555383365692),(2049,1387137825308483604),(2050,9298280511169976664088),(2053,1261074419674193925),(2058,1139528367697231896),(2060,71335183677961896652873934),(2067,1139537163924217958),(2069,1153058410314539060),(2071,1031448024424554697),(2072,123325045007318954772365341),(2084,1121531562715979828),(2088,13208364209366475989071),(2093,450384154677518357),(2099,6936816843473492732752789715984390),(2100,954848891298914397),(2105,114859316620748507757060116),(2107,8412417927876459175964),(2108,106390084249002788580802564),(2110,8412152194057900466201),(2111,9298122839000980299817),(2113,563009333559107613),(2116,68913383840948738905677849),(2118,55528894308381),(2119,15975335279227618893862),(2121,3579082728199984422941),(2127,15385147562958229413948),(2128,77380587534781988608737440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751906 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1794001804d0185 0xe7427580070846 0xe00084f109de 0x206c43f82d11091) (w 0x36644428843004e 0xe7400380ad10be 0x427584f109de 0x15bc046404d8006)) (q (w 0x13bc1ce804d0062 0x2b4001885f09e2 0xc6003800109d6 0x38f424680e1048d) (w 0x1366cc88851bc2 0x1eec026873d10fd 0x217c6cc88850be6 0x13bc1ce8007015a))) (q (q (w 0x4275800309e2 0x211411340318062 0x2b4001885f0062 0x1c00084eb09e2) (w 0xe00488328003 0x1ba404484751335 0x16c03187050d4e 0x3e42808c7f0ee2)) (q (w 0xc641a83f916ae 0x194c3fc82bd1299 0x23615e8dec809b 0xc6018804d1069) (w 0x20a4026c5770fa1 0x2343ff40ad906a 0xc601880ac811b 0x1f7a056c5770795)))) (q (q (q (w 0x241c3d440b78126 0x194c42d83f90187 0x3142bb85f8818b 0x358c329857f09b6) (w 0x20d4062c5e111d6 0x23aa018c48d0062 0x3fcc6868dfd0772 0x1dc454b8cfe81bf)) (q (w 0xfe450185010666 0x20d406f803081d7 0x194c05a4031891a 0x123405ac5e10012) (w 0x3ce2b4853881bf 0x17843fc80eb1051 0x34341808ff309b6 0x203c4ae811901c2))) (q (q (w 0x3de18c8dfc81d7 0x343407b84a501d5 0x3ae41b848d1fe6 0x292412f801b1eb9) (w 0x1bcc37482ff141e 0x3f613982d30e0a 0x9b2083c5730bf5 0x20dc018883501d6)) (q (w 0x3ecc51e40318062 0x2d04380872f0b6e 0xb4c13183f9139e 0x6dc6ac8a2081d7) (w 0x3843a088288243 0x20ac7f9895d09b6 0x1234018849d106a 0x3fcc07b8d0c827f))))) (q (q (q (q (w 0x127441a813f1056 0x464404413f891a 0x46440e414d903e 0xc946fe4153900e) (w 0x3840a6812102a6 0x3fcc686895d0602 0x4fc415800905a6 0x123424e84a5106a)) (q (w 0x15343b841218062 0x37242ce8792827f 0x259c39786a90b6e 0xfe44e786fd0e02) (w 0x3fda0a9c2d104c6 0x197c3c282cf0da2 0x27320aac2631442 0x25c46fe41578342))) (q (q (w 0x5be3048d630ca6 0x34720b9c0031069 0xb3443681b71aee 0x23ac5c3816f0afe) (w 0x2d4070895d02f7 0x1234070895d10e6 0x5cc41a81210062 0x151407b88668307)) (q (w 0x34344ae8119101a 0x1dfa0c8c8731fe6 0x108c304865302de 0x5ee246819102f6) (w 0x222c0a9831f10cd 0x34342518493137a 0x123443988230f3a 0x60c0bd80df02f6)))) (q (q (q (w 0x5cc41a81210062 0x404076815481bf 0x5bc41841538866 0x54e41b815302ab) (w 0x54c05ac0b50c51 0x54e64d8431091a 0x20da0b7c16f100d 0x10c405a815302aa)) (q (w 0x484018848d01be 0x2532018c173106a 0xc441740b58fea 0x37e3fa8f0a8063) (w 0xc4246800906c1 0x108c66788d08063 0xc601888348243 0x21ba0a9c5e11671))) (q (q (w 0x23aa0aac88f093a 0x26ec696417b9fb2 0x4b403186828307 0xfe444c8151155e) (w 0x293c3b886a70e0a 0x4862628120825b 0x34d20c8c30103f5 0x226a0cbc77f0526)) (q (w 0xfa47264199823a 0x58408488cc833f 0x10ac03b410982ca 0x15340ce407799aa) (w 0x1dc43b3833f066e 0xfec1308e490d96 0x2a14442416580d6 0xc4096419d90d6)))))) (q (q (q (q (q (w 0x69e4ec84be834b 0x3162f08653018a 0x16e4674823105fd 0x372c45d8a0b07de) (w 0x1c1445c899105a6 0x293c3b887670eca 0xfe407c800910de 0x106c6748b6a835b)) (q (w 0x244c4c884370b7e 0x1dc43b387650e0a 0xc44be85030606 0xfe441a80091012) (w 0x9040b78834837b 0x140c3b38913114a 0x20d400488090062 0x15cc34e416f87f2))) (q (q (w 0x192428188070ece 0x2024018816f101a 0x5be1fc88350012 0x4fa0e3ca7d10cd) (w 0x21bc527854504c6 0x3e40b6413f80da 0x4fe004806d027e 0x98c0b6c90719d9)) (q (w 0x36649180d88397 0x39840e9c8b90085 0x80c19f83370d92 0x75613182d314ba) (w 0x17e20eece230dd9 0x108c0cb41df8ae6 0x3e406241978c12 0x77c0cb81a51dce)))) (q (q (q (w 0x31641a85e10ca6 0x6965288333115d 0x6b643981ad0259 0x6b60d680f90259) (w 0x112c4d183010349 0x1da44f8812d01c2 0x241f08423149e 0x31441a8031035a)) (q (w 0x4040b78102818b 0x77c0cb8801037a 0x31441a85e10ca6 0x2c0482d8e4a8207) (w 0xb4c64585030ece 0xfe4018851d025b 0x5be0628103101a 0x65e37480e11491))) (q (q (w 0x372c18087db0896 0x1604400842303f6 0x20340b7880703ca 0xc406288090206) (w 0x31641a85e10012 0xf84081c6530245 0xfe44fa813e8247 0x1fd42ff413f8bc2)) (q (w 0x696169852882df 0xfe42f086530395 0x6f60ee899a835b 0x4fc1fc81ad01b1) (w 0x20a441a8031018a 0x31460d882e818b 0x33a46cd8dca827f 0x1ba42dc87890fb6))))) (q (q (q (q (w 0xb4c52481831602 0x62633d8188835b 0x20bc75d8d7f0ae6 0x23520e5c0c5106a) (w 0x21ba0eec4eb0cae 0x3e441541e5950a 0x79600481e5035a 0x77c403830903f5)) (q (w 0x202440288010cae 0x72c2f0800903ca 0x20d4018813f106e 0x62475d413f818a) (w 0x195c0ef88610a66 0x178409f87ff10be 0x20ba09fc0c5106a 0x195c05a40c5818a))) (q (q (w 0x2d641a813f018a 0x136c3ce893109fd 0x58c6ae80e10232 0xc040fd8836818b) (w 0x4f4006811d0896 0x108c1398831018a 0xaf446683f90006 0xaf46f6877b0a6e)) (q (w 0xfe4096888a818b 0x20ac3008836823b 0x37b429b85e1023a 0x275a062c0c5057a) (w 0xc0443587db032e 0x16040fd82c71b96 0x314440887f106e 0x14dc00480311bda)))) (q (q (q (w 0x267405a8835057a 0x20a405a8835057a 0x3409e8d5a818b 0x4fe0e88d2c823b) (w 0x2426b82f71765 0xb4c09f41898ca6 0x33fc6b3833301c2 0x346c2813d1bfa)) (q (w 0x4fe2f084230332 0x5ec08181a70311 0xf842f086530bfa 0x4fc41841038012) (w 0x4fe00188370f8e 0x4ac33581bd0569 0x4040ea807700ba 0xe3c40780e101da))) (q (q (w 0x59484983c10fc6 0x9cc1fc882b106e 0x4fc419882f03c2 0x243bd85e10206) (w 0x2d4018800903ba 0x17641480c5106a 0x111a03bc0931b65 0x2bc4b18fdf01ee)) (q (w 0x2be2bb84108127 0x14fc26d81cf0191 0x372c2d6857f09fe 0x1bf43b387db05fe) (w 0x2bc5248b010dd2 0x378407089630f3a 0x16943e88e3d063e 0x169404940b58aee))))))) (q (q (q (q (q (q (w 0x414444340938846 0x160451e85ab09fe 0xbfc36e8dcb1776 0x1e242dc86050fb6) (w 0x60c37486fd0ece 0x3166458a491602 0x275c40e8191103d 0x2bc06280e101e2)) (q (w 0x24c3ce8009016a 0x20bc3fc85770fa2 0x20aa049c5771afe 0x1f44057c83714fa) (w 0x35fc0ce80930aee 0x2d604985770fa2 0x14fc1068fed0711 0x16ec2ce843b0602))) (q (q (w 0x188c6cd857f0b72 0x1e244c087db1b96 0x292458089ad0dd2 0x203478586c305a6) (w 0x24c40085770fa2 0x31600480b51012 0x300c374817d154d 0x372c37687890fb6)) (q (w 0x1604283812904fa 0xb4c06288070a2a 0x2d4404880d1002 0x9cc2bb87d10012) (w 0x20d402e80310126 0x3fbc26a8a9a8127 0xc7c71e857112c6 0x3b8c43940b59bc2)))) (q (q (q (w 0x37b2062c88f1116 0x61441b40f78fea 0x38f405a80e10f3a 0x178459c865309ea) (w 0x178459c8653015e 0x25744b1881c815f 0x1f1c0c280e101e2 0x37b42d2883705a6)) (q (w 0x1f1c844886c816b 0x1fd46f680b5018a 0x2be057800908a2 0x2674440899310fd) (w 0x3dc3fa88371e16 0x2032057c0af0012 0x37c40387c701ee 0x1740188093015e))) (q (q (w 0x17840564093906a 0x4144b28dfc815b 0x1b7c0e886ed0666 0x2f82057cd2d1602) (w 0x264429c803d0a26 0x6bc0da80ed116e 0x61464586fb0afe 0x1f8c10488fb12f6)) (q (w 0xb4c0f0827304c6 0x20c0d78e4a807b 0x26a47cf83230dda 0x2bc07081570256) (w 0x20dc169803d0122 0x3c2c49d80271056 0x2ce432985711066 0x24c00480ad0bc2))))) (q (q (q (q (w 0xc6018883500ba 0x5e44ee8c5b106d 0x9cc0f088310f8e 0x24c01880ad0006) (w 0x87a018c83500ba 0x35ba01ec21703ea 0x108c63189a30cf6 0x216a02ec00907c2)) (q (w 0x29f44474083838e 0x78c3d3409190de 0x3ca049c2631b92 0xb040a540ad8a32) (w 0xe5402d8d37015f 0xcec1b2867f0dc2 0xf8c69b83ae816b 0xd9426f8ef7072a))) (q (q (w 0x1c1475a40c58676 0x3ce335874f01bf 0x107c6e98a2f1d31 0x191c390875681ef) (w 0x1d642c387e7035a 0x4d407b84e11d2e 0x40e19d834305a6 0xd044588e971139)) (q (w 0xb4c5238af30dbe 0x110c1c24105821a 0x28ca094c77f0e72 0x284209fc27303c2) (w 0x16dc2da82390b3a 0x13e4503891c82af 0xae4021416587f2 0x384c4c087670fb2)))) (q (q (q (w 0x185a021c49d0e1a 0x1bd436c86fd12ce 0x5f626f84dd04e6 0x12941fc8a390259) (w 0x5ac2498180825b 0x6435b82910386 0x19ac55380fb1cee 0x32f449286ab04be)) (q (w 0x1ac44588eb505fe 0x1d9c3b287050dd2 0xb441fc85010ee2 0x7f42cf401984e6) (w 0x1b4c3c987970362 0x1cbc4908ed91d1a 0x1c0c0cd83771402 0x288c13186ff0e02))) (q (q (w 0x9cc16883f9139e 0x150c30285c482d7 0x3b248478ec31776 0x13e43ed87d50272) (w 0x20e444e8a4b0572 0x29dc2c087470ece 0x3b4169841904e6 0x43424e83c10202)) (q (w 0x39840e987468303 0x1064139817f1d32 0xcec3bb4183821a 0x144427384068313) (w 0x4d447441918a1a 0x26444838f4a832f 0x2d5c28087651162 0x20b42ee83f902e6)))))) (q (q (q (q (q (w 0x20a401888350ca6 0x67626d8b408333 0x20b20ccc199105d 0x14444741a78062) (w 0x36409641ad9012 0x6b40cb880d094a 0x4b206cc3f90012 0xfe4004888f109e)) (q (w 0x5f428a8ccc832f 0x1b9419d83f91116 0x20d40cb812d0032 0x137426f816a8033) (w 0x36416880191682 0x203c0cc81a7106a 0x3666d1878e8033 0x6641780191051))) (q (q (w 0x17e42e385cb03cd 0x5ae3fa8576825b 0x22a20bec2d10ce5 0x17742bb87d1200a) (w 0x221c0f080ca832f 0x177400486531672 0x1bfc45b8a01106e 0x65c84689cf0df6)) (q (w 0x640be82d1106a 0x29fc81840cb834e 0x3ae4099812f1a06 0xffc05b838c82fb) (w 0x137c06c40b787ce 0x1d9c37484ff0fb6 0x129416f83b51492 0xef42ea901881b3)))) (q (q (q (w 0x353c22783970732 0x2dc06c80e11dea 0x2de2bb8615063e 0x20ec37980e915b5) (w 0x3ed43c7801f0fb6 0x2dc403858103f6 0xaf4645880904e6 0xb7c1b180091152)) (q (w 0x14c1c440b7894a 0x7ec7da8301035e 0x1b9415e809510da 0x2405b886f1002) (w 0x15dc2ee84a505be 0x1460288a3b106a 0x22dc72582851c41 0x3a407d86fb0dfa))) (q (q (w 0x6143e389cf1916 0x129400c805105be 0x1f42028c1a70196 0x1882029cded02d6) (w 0x2b1451e8fc10b76 0x3943a787710fb6 0x2bc07e8d2101ea 0x260c02988230f3a)) (q (w 0x51c004881f026a 0x2de0cb8834815f 0x7840bc8c5b13b9 0x205c013881d016e) (w 0xc440c810d1046 0x20d43fb8009103e 0x2d7421a40b784e6 0x41a440b89130832))))) (q (q (q (q (w 0x15c40138d2d0dfa 0x22cc83b8111139e 0xc440c80b705a6 0x20d43fb8009103e) (w 0x206400c8835015e 0x6641780510062 0x3c41688e2d034d 0x2942ee81de80a3)) (q (w 0xdfc31940af8cb2 0xf9c6dd839d090a 0x56c288850d1cbe 0x130c6588ccb0fea) (w 0x20ac131865905a2 0x20d441b810d015e 0x2672057c031105a 0x32e3fc80b7857a))) (q (q (w 0x188c47684991479 0x2f8428b85b90b3a 0x3ec5b387910fb6 0x4444cb828b01d2) (w 0xc19d82d104e6 0x6441a80af0196 0x20a40188051105a 0x2be2bb8d7e80a3)) (q (w 0x9fc0e440cb906a 0x4b43fa857102b6 0x19642618cb11996 0x27740b48e4e81b3) (w 0x3643a8827303c2 0x20dc00480310196 0xb4441a801909ea 0x35fc00c40cb80a2)))) (q (q (q (w 0x36602888350aee 0x15c40538fd702dd 0x14400c88351526 0x29e06c80cb0c2a) (w 0x3a601887cb10d1 0x21b444381110f59 0x3a42ee86571672 0x20d400482630f8e)) (q (w 0x32c00c8051014e 0x15dc096401981b2 0x6600c880e80a3 0x23ac26d857f0185) (w 0xfe42ee86531ac6 0x29c0268862814f 0x220444784d10012 0x9a410c40a78012))) (q (q (w 0x3cca061c5730c1a 0xc441680a7026a 0x20bc41488350032 0x13441a40cb906e) (w 0x111c2ea8e5281b3 0x20da074c31f071a 0x20d2065c0cb01b2 0x2c82046c0cb011a)) (q (w 0x136c28087650566 0x36679983f91ac6 0x29c06c81970119 0x20bc41a8019105a) (w 0x23641b80310196 0x2e1c6b182cd0339 0x2ac0c680b8814f 0x1d5446987391caa)))))))) (q (q (q (q (q (q (q (w 0x18243298b8711d6 0x3dd402b80670fe2 0x221c0db8e6904c6 0x29c431821d0486) (w 0x19e09a800909a2 0x90c30486531515 0x19c2938829043a 0xc4416801909a2)) (q (w 0x90a033c08d106a 0x19c41b40a79a76 0x246db888080cf 0x2e42b6885e8173) (w 0x20d4018882d028e 0x19e046801900ce 0x53405cc65311a5 0x13440bb88350012))) (q (q (w 0xcec09f40cb8032 0x2e608c80b881b3 0x14a07dc4d10ffe 0x6407d84d10172) (w 0x202029c83500ce 0x194349866b2006 0x4e40c481370222 0x14c06c83f904c6)) (q (w 0x43400c81770196 0x19c417808d105a 0x20aa029c8370062 0x14c018882d021a) (w 0x393c2b8898480a7 0x243a886ef0fea 0x1960a38031106a 0x19e2f3818d2141)))) (q (q (q (w 0x104c29a80790185 0x397c28889711df2 0x7a42e385cb11de 0x14c445381df031a) (w 0x1964265805100ce 0x1466658fef1a96 0x14465881470fe9 0x20d400c8053106e)) (q (w 0x358c08a87d280cf 0x13442d80a5044a 0x14c41b80190996 0x20d4416810d00ce) (w 0x13ec419404d8062 0x20b408680670012 0x1e60268031106a 0x13403c813500c9))) (q (q (w 0x20dc018882d00ce 0x14408c87f4809b 0x14641b8cb11996 0x18241ce89710bf9) (w 0x397c2ee8225008e 0x13402890150346 0x14c41b84cb0cb2 0x11e00c88350062)) (q (w 0xe2455c834f12c5 0xc7c0af884701d2 0x34da026c5770012 0xb4c7168eb515ba) (w 0x4bc09980c480a3 0xb4c1fc88bb016a 0x5cc414804700a7 0x2e1483c4065834e))))) (q (q (q (q (w 0x1d3c3b880f501ca 0x19e16980fd1c5a 0x11c0d3806502e6 0x6fc1898d0680cb) (w 0x141c3c287db1b96 0x21dc07e85811f6a 0x20d4004803110f2 0x1441ca407985a6)) (q (w 0x137416983db0db2 0x1e4419806709be 0xc40328363009a 0x185400c88350012) (w 0xf5a026c0470862 0x3ca028cecb128a 0x38b422d80f501ca 0x136026882e80cb))) (q (q (w 0x3ac2a687db07dd 0x1b416982630a8a 0x2443c804710ba 0x3bd203cc031106a) (w 0x29c24684cf034a 0xc403c907f10ee 0x11c30a8019106a 0xf4c490828080f3)) (q (w 0xb4c4e786ff0e06 0x1e6026804700f2 0x3a5c1f985871f05 0x1f543d38dd31f66) (w 0xb4c13187c703c6 0x217c00488810862 0x1ba445887228103 0x1ca438f859d0b0e)))) (q (q (q (w 0xcec53680931f06 0x1f1c13181e30f4e 0x204c3da8e8a811b 0x1b44392878d040a) (w 0x15fc2d4874f0e96 0x181420f88ed1126 0x3c4a049c26300da 0x3bac31182650b76)) (q (w 0x2341f583f30126 0x1f1c0f1887f0faa 0xcec04082d304c6 0x2204218817710be) (w 0x2cc77a40818012 0x1f1c43f80a7099e 0xc443a80810c2a 0x64023804d00f2))) (q (q (w 0x37c394404d906a 0x1b64169833b1cde 0x1ffc372886080f3 0x3bdc38580788103) (w 0xb4c26f84dd07b6 0x236040807987f2 0x16041fc8b9f06ed 0x10c404682d307b6)) (q (w 0xc41484df09ba 0xc4416882f106a 0x419a046c047009a 0x22c4507828b124a) (w 0x9cc394871f0dd2 0x5c345806e8127 0x294473783730e22 0x1bac00680930066)))))) (q (q (q (q (q (w 0xfe42188177100e 0x233442840339b56 0x1f940198119057a 0x93a019cdab02ee) (w 0x38420b828f1666 0xa84180844f088e 0x123425080330a2a 0x282400181650676)) (q (w 0x20d441482d307f2 0x20bc023882d0032 0xce0468031009a 0x1342bb84550ff1) (w 0x3fa2019c8350066 0xf6c37f8ef713e2 0xb4c19d83f9139e 0xba4348406f8f8e))) (q (q (w 0x39bc0ab87090f46 0x2d02046c33b07f2 0x20b400182d300de 0x20bc0198835008e) (w 0x1be41484310062 0x20d43fa89171e89 0x9c41840b386c6 0x11c3e380b3016b)) (q (w 0xce026806f0066 0x13641885731afd 0x134081858100a1 0xd0c032800309ea) (w 0xb4c00181350676 0x20d401981a71052 0xaf43c0404d808e 0x6441a804d0ff2)))) (q (q (q (w 0x2d3c227404d8066 0x1a437f80e113e2 0x1f8a032c3fd13be 0x1314032865702ea) (w 0x64023882905a6 0x19641a804d0066 0x17dc29c823f03ad 0x187c3758af71cbe)) (q (w 0x1a626284490baa 0x172c03486570bf9 0x3a543c084490d3e 0x18543fc81190346) (w 0x11c0268065098a 0x13600c8033106a 0x19641a8033015e 0x1fbc18c83c306f1))) (q (q (w 0x38643ee80e10316 0x63c287804b1cfe 0x29c3e38657044a 0x134023814700ca) (w 0x6401984c5106a 0x29c179880680d3 0x1a4169809b00ca 0x20d4023804d06c6)) (q (w 0xce00c8033098a 0x9cc70f83bb164d 0x244440404d8832 0x29f403c89b480cb) (w 0x1a4579886a80d3 0x185403282d30676 0x20c42f40698012 0x14e029806680df))))) (q (q (q (q (w 0x19403482fb10d6 0x185403788350012 0xc40238033052a 0x97c340870880cb) (w 0x2824250808d1cde 0xb4c03c809302ca 0x3bda033c3f90676 0x2474181830b009a)) (q (w 0x19c20c849d142a 0x640bb882907f2 0x194416882f008e 0x266a026c1730062) (w 0x25c18286d90a0e 0xcec1fc80511ea2 0x20a402385150b02 0x20b44178173009a))) (q (q (w 0x4d4082404d8062 0x1465428495094e 0x398c032c0331055 0x602033c047105e) (w 0xf6c18a406998a2 0x3984388804300d2 0xd8c139817f1c22 0x40420c804705a6)) (q (w 0x19441a800300ce 0x134018882f105a 0xc27a80508087 0x11c021883500ca) (w 0x2dc400404d834e 0x1340218033106a 0x2db40c887f080cb 0x427c5c487a5091a)))) (q (q (q (w 0x68c32b86e5110e 0xb4c004880910c6 0x61c0c140678832 0x1ba43978a4901da) (w 0x4ac22c874f0e96 0x1fe40d182bd0212 0x1064169827302fe 0x13403280670676)) (q (w 0x640238043034e 0x26c0404065906a 0x10c41a804d00ca 0xa032c04705a6) (w 0xe27a882b00a2 0x26c033c2f31a1d 0x69c03283630006 0x10c0198019106a))) (q (q (w 0x224a001c04705a6 0x1d3c3d787db00ea 0x387c03f8b670eb6 0x4fc5188111026e) (w 0x9cc20c82630676 0x20ac27a882905a6 0xc018882d02e6 0xc602380330086)) (q (w 0xc41b1804d00cd 0x6441a80030f8e 0x8ba001c043008e 0x4d437382db00a2) (w 0x43453e80f9148e 0xc627b87068033 0xcfc019c05b06e5 0x3f2c26d80be8087))))))) (q (q (q (q (q (q (w 0x1cbc37983f919be 0x409c2f186090f82 0x1f0c53280130002 0xc2f587c50dd2) (w 0x7e401f80328027 0x36d409a80e5056a 0x4009887d04e6 0x1f1435386f307f2)) (q (w 0xc2f587c314ca 0x544031817c8027 0x1f1435380f11542 0xc2f587c31242) (w 0xfe000882c8067 0x4c05180478006 0x409c44740138006 0x355c4e28a4e809b))) (q (q (w 0x1c028cbab0602 0x1f0c4908a6500da 0x4e00180130be2 0x182407f82cd1ccd) (w 0x1f04397800110fa 0x17ac3e1892107f2 0x1d5c04e405b8006 0x1ee419d82e90066)) (q (w 0x248452783f914ca 0x16c00185eb0f86 0xc00980070862 0x170430e8d4c8067) (w 0x33a41eb8f8d11e2 0x124447e83370b3a 0x1ba47c48cdf149e 0x24843dc89910f8a)))) (q (q (q (w 0xfe402187c10e5e 0xc2f587c314ca 0x4e009803300a6 0x1f0c4908a6500a1) (w 0x4c00185eb00da 0x1d72009c003000e 0x36d409a8fcb0fce 0x20ba019c00304e6)) (q (w 0xfac53640138026 0x37fc3254043866a 0x1374246865b07ca 0x337c1c9850309b6) (w 0x20141fc85e91f12 0x1c21880c100e2 0x24843e286e90e0a 0x440185f10f86))) (q (q (w 0x4c40485e30006 0x14e2488f3e80a3 0x266a02dc3351cdd 0x1b640ab8029185e) (w 0x3c5401c8373002e 0x14c02882e90676 0x22e453289210e5e 0x1ee43e187c1114a)) (q (w 0xfe406085f10f76 0x10c400988051006 0x4e00180070002 0xdc200bc149107d) (w 0x1460148abb171a 0x17ac3e286f30065 0xfac1b940338006 0xec6208eeb066a))))) (q (q (q (q (w 0xfcc2c388c080c7 0xec3e0872f00a2 0x1f0c532804300da 0x1d4a028c0030bd6) (w 0x1814257806307c6 0x160453483051b96 0x1eec45c88a519b2 0xec2f587c314ca)) (q (w 0x20da031c2d30006 0x1c023806580e2 0xcc02340678006 0x1a66ab80028067) (w 0x115c3998d030e59 0x144302841f1ba6 0x3cec77f8287050a 0x1eec45c87c50da2))) (q (q (w 0xc2f587b91162 0x98c07280f500da 0x19c023803300d2 0x17046748eea8067) (w 0x209414585871c12 0x1f1437487bb0c8e 0x264419d803b1162 0xb4c00185eb0f72)) (q (w 0x16747078eea80a3 0x29ec7a380f71966 0xec4588b3f167a 0x9d2034c0030676) (w 0x1ba407890730b02 0x17ac3dd88b90f8a 0x3d400b406f8006 0x4cc03180511a6e)))) (q (q (q (w 0x22e4169806f00d2 0xec3e18a650f76 0x1ee419d88b11d12 0x4c27a80030bd6) (w 0x5e0198067008e 0x16a42d68f2316bd 0x3a5c3028c2714c6 0x10c53683f30e46)) (q (w 0xcec74480171026 0x299402380670066 0x1ba445c88b11322 0x1f143dd87b90f86) (w 0xc00984f50bd6 0x5e00088028027 0xa009c0130ff1 0x443c40338002))) (q (q (w 0x146000887c8087 0x3d7a031c00110e9 0x36e4442406784e6 0x1f14119879480d3) (w 0x1be00185ed1646 0x16e42dd8c0d1271 0x388c01581bb0eae 0x26e40378583026e)) (q (w 0x1f14374833b04e6 0x264445887bb1172 0x17c43e18a650f72 0x3812037c2dd0006) (w 0x2924200801b055a 0x1ba437982731372 0x1ee44c888b10f8a 0xdb203ac0030be2)))))) (q (q (q (q (q (w 0x1e61f884a12002 0x9cc0378f470055 0x22e43e286e90676 0x17c43dc88b10f76) (w 0x443b402b8006 0x134315804680df 0x11e41b80030066 0x19a03fc2cf00cd)) (q (w 0x1fc3b78a0f045a 0x1ba435387050132 0xc2f787c50de6 0x2172023c04700ff) (w 0x442e40818e92 0x402c7b0814e8107 0x8b410f86a700ae 0x1dbc0d787c504ae))) (q (q (w 0x17a420085ef0586 0x15bc02382d30006 0xc00980430106 0x1fc00180470146) (w 0x1fe2508d308087 0x3b3453185bb1c4d 0x9cc3dd88b9019e 0x16743e4408d8006)) (q (w 0x19c11a8d7108e6 0x1cdc072808d017a 0x64524874d051a 0x9cc20085f5026a) (w 0x1ba435386f305a6 0x1cbc3dc88b10f8a 0xc2f787bb0f82 0x20b200cc0470086)))) (q (q (q (w 0x20c03180070016 0xc00980430032 0x4c6f580028027 0x191a009c7f9008e) (w 0xb4c2c0863501c2 0x252c03f8c888033 0x46c00140438dba 0x28b41668e5a808f)) (q (w 0x11c43e8655133e 0x20bc001800710ee 0x8ac2cc40478066 0x283c0d7801b015a) (w 0xb4c59180e11af6 0x19e28e80030c2a 0x37d44b9817105e9 0x1f14374806710fa))) (q (q (w 0xc43c80070bda 0xc0318033008e 0x20c45b68828808f 0x20da046c7e3106e) (w 0x17b43dd88310032 0x11c001800700e2 0x1f1437480668033 0x20bc00c80030be2)) (q (w 0x11c0018071106e 0x664198003000e 0x292401782cb0005 0x4c0a3840104a2) (w 0x17bc3e286e90de6 0x1c441b80030032 0xfc00184310a82 0xdbc755402f8006))))) (q (q (q (q (w 0x22c43798013028e 0xa2c144801b0f72 0x17bc3e286e904e6 0xbc003401b8006) (w 0x1fc193402f8006 0x137c26e86dd0db2 0xb14169801b1336 0x1f1437482730596)) (q (w 0x9442f787bb1172 0x237200dc4310006 0x39241d380310a2a 0x137c1fc87ab06da) (w 0x29943748013028e 0x22c44c887c31242 0xc2f787c50f72 0xfe43d540318676))) (q (q (w 0x219c0188cc1008f 0x2994490801b009a 0x1ee43e188b11322 0xbc00981470bde) (w 0x6e00180710862 0x4c0a3802b00e9 0x1c441b80191052 0x66416801b0006)) (q (w 0x4c01387eb1061 0x17b43e287bb0dd2 0x20dc00c800305a6 0x104416800300e2) (w 0x4e0198003005e 0xc00cc0651059 0x36bc009401b8066 0x4e00d82d30006)))) (q (q (q (w 0x1a00dc0b51051 0x17ca001c0030026 0xe3c51f4013810a 0x134c235811c8057) (w 0x9c08f81cd056e 0xbe001889f0846 0x227c4d485e51ab5 0xc21185651a6a)) (q (w 0xbbc6a94031906e 0x3ecc27140338006 0x337c4a4875f08e2 0x182401988191d02) (w 0x1c143978f830afe 0xfe42f987c50f82 0x10c403882630102 0x6601880188067))) (q (q (w 0x20d4018c5551bd9 0x6641b80190006 0x10641b8071007d 0x206416a8bbf01a9) (w 0x38ec30d8daf0cda 0x1f1435387050bd2 0xc03888030be6 0xc06b8774809b)) (q (w 0x15c4441838880cb 0x178418f81f106a6 0x178403240678006 0x246093889a80eb) (w 0x24e03380090245 0x319c52e8ac11365 0xfe4131806d03c2 0x2660208834812f))))))))) (q (q (q (q (q (q (q (q (w 0x1e1a049c8370126 0x230c44c86a50946 0x1774032409b826a 0x16547e88480813b) (w 0x112c2238333024a 0x28e72985d51cda 0x261200cc0190ff1 0x20a2053c0d70ae6)) (q (w 0x35c08340af93de 0x2bc2ee86531b6e 0x24c41688370032 0x2441980030132) (w 0x11f46e240198132 0x11ac085839d001a 0xadc0178565113e 0x2ec00181cd023e))) (q (q (w 0x13c0b1402f8006 0x8ec006807d042a 0x117c13c82f90656 0x1afc15387810216) (w 0x185408f82b70556 0x13e00181cd0032 0x1f68178e190701 0x24e001831f0aea)) (q (w 0x15a405685610a75 0xc0e680190c2a 0x2be28e801a8133 0x1e41b9805f0051) (w 0xcec1748f150f56 0x20cc1fc89911162 0x299449080af00a6 0x1eec3dc87c31172)))) (q (q (q (w 0x20b4218851d0bde 0xbc027882f059a 0x12cc15580190132 0xc15b811f039a) (w 0x366c313402f906a 0xcd42468b9a809f 0x31f401484df0572 0x96c7c185870eda)) (q (w 0x147413183f900a6 0x2484532811f0862 0x1f0439780af0f86 0x64017803f0bde) (w 0x13c3de40298006 0x142c407848d05b2 0x22e43f184071fea 0x235c7fd85ef0f76))) (q (q (w 0x35ec1ce83c509da 0x1f1436886a1023e 0x1f0439787c314ca 0x20bc05780190bde) (w 0xa6001802f0052 0xfec03582610311 0x1fe40148834805f 0x1c1c2dc8edc8053)) (q (w 0xcec7178f1517c2 0x16a027c3f91322 0x266c3d085870e1e 0x16e12d8dc91f06) (w 0x2b1436c8a051d69 0x3c740028421117e 0x52c01c8c1317d2 0x1a9c3798705010a))))) (q (q (q (q (w 0x2c2c3e189210f8a 0x4d42f787b91162 0x6421880398006 0x17e4178029007e) (w 0x3ad2035c0030121 0x26442a40798142 0x6430a8519015a 0x20cc0018125039a)) (q (w 0x364c40784c501ba 0x20a418381350d4e 0x1f143e18a650126 0x13d401f85ef0f72) (w 0x24416c80788123 0x1a9c38280931052 0x17c00c85ef0f8a 0x3eda02fc8350052))) (q (q (w 0x10847518e87117e 0x1e609a871314fe 0x3f3c045806d154e 0x1bcc09a8c1317d2) (w 0x1ee445887c50d4e 0xa401f80190bde 0x32014c83500be 0x1dec05d8dfd1b0a)) (q (w 0x1ac03387f90006 0x25a02fc82d0052 0x20a441785e10846 0x218c626888080d7) (w 0x242f0842300d6 0x178432b88c680d7 0x19c03a806b0012 0xc946e140678052)))) (q (q (q (w 0x16cc2e48b1d0a72 0x73406b857300ca 0xc01480190c2a 0x14fc2bf8f6880d7) (w 0x17c033882c80eb 0xc1a6882e80bf 0xc7c2b8807c80cf 0x1fda03ec0030052)) (q (w 0x49414f848d00ea 0x394c2ea8d4f088e 0xc7c2b888950702 0xa400c8615004e) (w 0x6c3ff40278006 0x155442b8a5c8037 0xc017833b03c2 0x1d619d8762805f))) (q (q (w 0x5dc092802f1a35 0x9c28e801b00ea 0xc02f802900d6 0x58c02b8a5c805f) (w 0xcec0f0811f0aaa 0x25bc3fb408b8006 0x1d4095802f0116 0x6428e80270036)) (q (w 0x6e035802900be 0x1fe400185cd0051 0x24419801b105e 0x346c03a401b8052) (w 0x13f416b8192804f 0x1bec3b287a3139e 0x28f413181e11e32 0xdda017c1351306)))))) (q (q (q (q (q (w 0x1d627b807f140a 0x15c41c0807d0145 0xa400c8615063e 0x6c6db88290006) (w 0x24419806b00be 0x1c41a40198052 0x3772014c0190037 0x1a9c45c866d0112)) (q (w 0x1dc43b388ff0e0a 0x4624f801080bf 0x20da016c02d0555 0x64415406b9bda) (w 0xc00c802c80fb 0xc0424f8a24805b 0x14e429f87f70966 0xfe4016862d05de))) (q (q (w 0x15cc29b81df0ffe 0x178441b81cd01ae 0x226001810d105a 0x194c0bd848d02d9) (w 0x17843ff83f90117 0x224131803113de 0x20dc086882d13de 0xc6001807d0052)) (q (w 0x22600185550ff1 0x224048c5dd1631 0x181c03240898052 0x640e680d70ae6) (w 0x1712049c0030052 0x9dc20e81fd0e5a 0x186401281c50dba 0x1b4448989cf0046)))) (q (q (q (w 0x1dc43b387690e0a 0x98c1fc85031592 0x20a4001849d1916 0xc404480930a3a) (w 0x15cc016402380fa 0x9600181cd01ae 0x3382016cacd02a5 0x3a018c92f112e)) (q (w 0x27444d9400f8006 0x23641ce812b0636 0x3c006842b17ce 0x23f42378c93021e) (w 0x395c1f383ed09b6 0x1f8c02f8bf9175a 0x1274018826308a2 0x44407400f8006))) (q (q (w 0xb4007814714e6 0x3c2c06b857103c2 0x24419800300fa 0xa406b8090801f) (w 0x21c00640118006 0xe84416402d80f6 0x3c008807d061e 0x1052008c0290046)) (q (w 0x17c1b38bf90e86 0x3e3c2ee84df00ca 0xc3c0aa81351a42 0x21bc3a88879168e) (w 0x14741b1800f0022 0x8c01480090032 0x941778836801f 0x9bc41440118006))))) (q (q (q (q (w 0xa400780230022 0x10bc433401180fa 0x24841538a4f01c2 0xbe4381870504f2) (w 0xf412b823b05fe 0x444c2862916c6 0x15cc01282cd00fa 0xa400481cd01ae)) (q (w 0x460018019001e 0x21cc098819b1861 0x1b42a986cf1366 0x98c42d83f90a8a) (w 0x72012c00303c2 0x1b45e187290ee2 0x44012882904c6 0x64011800f0052))) (q (q (w 0x9bc053888e8023 0x2400c886f10c6 0x98c045401d8006 0x223c18785e1003a) (w 0x21bc43183f904de 0x2400c800f0022 0xaaa007c0230052 0xc09240118006)) (q (w 0x7600181128033 0x49a011c0030539 0xc0e040258006 0xf600182988063) (w 0x213202fc00305dd 0xc22240658006 0x1f6001904880f7 0x120a043c00308f5)))) (q (q (q (w 0xc00240898006 0x22e001907c800b 0x153a048c0030355 0xc2b240938006) (w 0x2660018220812f 0xac2050c0030bbd 0xc32040a38006 0x2b60018664814f)) (q (w 0x19c2057c0030cd1 0xc42540b38006 0x2e6001835c816f 0x1b1205ec0030d7d) (w 0xc36b40bf8006 0x30e001861a8183 0x1a82062c0030401 0xc81540cb8006))) (q (q (w 0x356001833c819f 0x45a06cc0030aa9 0xc08f40dd8006 0x35e00180d681bf) (w 0x842070c003056d 0xc45140e58006 0x2a600180a881d3 0x89a075c00309e5)) (q (w 0xc06d40ed8006 0x2ee00180ba81b7 0x352001c0030041 0x2dc43240218bba) (w 0x1ecc43d40b78ffe 0x3ce003887081e3 0x20ba04ec09d0051 0x110406840f5801e))))))) (q (q (q (q (q (q (w 0x34601480f50cae 0x2ce44048027016d 0x20b432b85dd01aa 0x2404e800f105e) (w 0x3e06880290bd2 0x20cc4168db71051 0x177459c800f01a2 0x2404e80f50cae)) (q (w 0x94006400f8052 0x6540504027803a 0x22aa014c1611ab6 0x4ec049800d032a) (w 0x108c4b18029027a 0x384043809701be 0xa60078830801b 0x3e22043ce9d15dd))) (q (q (w 0x3aa049cc330f06 0x2240ec409d8bc2 0x3bec22485d9017a 0x17646314089801e) (w 0x2de07087808143 0x292068c0270ef1 0x3d642e80d5801e 0xc207bcaaf01cd)) (q (w 0x3dfa018c6810d66 0x28207cc0e1012a 0x3c07080af01d2 0x10602080068143) (w 0x123c47e40af906a 0xfe45278ee90a02 0x21c5e8839481d3 0x1a9c48988a5178e)))) (q (q (q (w 0xc2407487710ece 0x33a4393819e810f 0x26a043c515010e 0x1a6437a8b2507ea) (w 0x3ee01f883481d3 0x3404b83e109b1 0x258c048400d8176 0x252c502825c8123)) (q (w 0x3e8203fc49100fe 0x31dc03f84fd177a 0x1f143828515181e 0x1ee44c887bb1172) (w 0x1fe2f687c31242 0x2e7401883f51ae1 0x301c68e8e93003e 0xec28a85811d96))) (q (q (w 0x26443dd88b9114a 0x17b43e0872f0f72 0x113c1808c068177 0x145405d882f098a) (w 0xec0798019015e 0x11a05dc0fb0052 0x1f0c53288b100fe 0x11e2f687b91322)) (q (w 0x11c41780b70ff1 0xec07980af0176 0xaa05dc02901f6 0x1fdc070806500fe) (w 0x17b401d8085008e 0x203c7c38ffa8057 0x38406f809502ce 0x17b43e287050ff2))))) (q (q (q (q (w 0x28416687ea808f 0x1f143dd86e901be 0x20bc02387f90bda 0x3cc05780bb0056) (w 0xae01480fb0076 0x3baa01cc03b0071 0x35c431386051802 0x160401882d714c2)) (q (w 0x301c68e8ecb003e 0x22e445285150b02 0x1cbc3dc89910f76 0xe401d85ed0f82) (w 0x334178403182ee 0x1c1428a89ed0296 0x1eec45287c50d4e 0xd0c018880f0bda))) (q (q (w 0xa4057802b026a 0x1f8a015c83501f6 0x3e441781a1013e 0x1c3fc802b0152) (w 0x1dc3ef4031901e 0x1c1414b8f870602 0x17bc04287c5105e 0xb6401588090ade)) (q (w 0x1c03888370062 0x15bc6ea4039801e 0x32c1ce8e191066 0x20ba01dc0950182) (w 0xc401c803b0026 0x1c03888370056 0xcd422d4013807e 0x5745cf812b09be)))) (q (q (q (w 0x23c0d08c750942 0x2341fc80530132 0x3c07088291062 0x22c406f8013106e) (w 0x1cbc3e189210f72 0xfc03885ef0f82 0x203a009c80f000e 0x1c009882f016e)) (q (w 0x1fb441840138ff2 0x20dc16c80df0bde 0x1fe4007800700e2 0x1ca009c03f0026) (w 0x10847438ea3117e 0x53c5f4867d000a 0x1f1435386f30296 0xc609a87b91162))) (q (q (w 0xd8c00385ef0862 0x170c01b8d228073 0x38c33e8ecd056a 0xe40a5814f17d2) (w 0x1f1435386f3026a 0xd8c2f787b91162 0xde009803f0056 0x2a9c1fc859f1f19)) (q (w 0xe4c5f480c70f32 0x1a9c37980311f96 0x1cbc3e189210f8a 0xc609a85ef0f82) (w 0x10843ad8f851fc1 0x2fa400280c70ec2 0x1a9c3798fcb1186 0x1eec45c88a50f8a)))))) (q (q (q (q (q (w 0x4d42f787b91162 0x20a400788310b02 0x10c40388031106e 0xfc01b802b000e) (w 0x39c1a340058026 0xad42e18d23117e 0x19f43308ecd0e2a 0x52c0a78be901c6)) (q (w 0x1c140158135000a 0x22c43e286a70de6 0x4c01f85ef0f72 0x16940484005906a) (w 0x395c73587668027 0x1a9c45881da8057 0x1dc43b287050de6 0x2b740774031826a))) (q (q (w 0x1bd416a8667006f 0xb8c1f686dd173e 0x4d405880310a02 0xdc04d40398946) (w 0xe427b84df0dea 0xde09a80b10946 0x26fa01cc03109f9 0xee1fc8581152a)) (q (w 0x20b2023c0df02c5 0x22a44ce8009001a 0x3606b8ded0bba 0x20a474c8a130e8d) (w 0x2cc20b80bd035e 0x114406f812b028a 0x20cc1668029001e 0x2846f68837001a)))) (q (q (q (w 0x177400480df1152 0x35c023800501ae 0x20ba006c82b000a 0x20dc41480290c02) (w 0x3ac06b899d1bda 0x11e00680050bba 0x142ee80eb1051 0x14c544883080a7)) (q (w 0x11c416882f061e 0x1406b899d001a 0x3942ff400d801e 0x1406b85dd001a) (w 0x2e7c03a400d8ff2 0x22a46f68866808f 0x19600285dd01ae 0x1aa02ec00f00b9))) (q (q (w 0x2e2a035c00501ae 0x17e02f8bb31bfa 0x85412b8c751061 0x176c3b5803d0e5e) (w 0x12426d863f0a02 0x9c01280c91b12 0x146c211894d00ba 0x241b185dd028e)) (q (w 0x35c006806b07f2 0x20b40078053000a 0x1604023803a804b 0x19fc28a89b50126) (w 0x1ac02981351a42 0x240148833001a 0x33d2012c025000a 0x14012802781ae))))) (q (q (q (q (w 0x178402f40259056 0x20a201dc0050ca6 0x193c043403d813a 0x3c086888f1116) (w 0x203c53980f6808f 0x14043b887050d4e 0x11c01d8c7309b6 0x340a3800907f2)) (q (w 0x194012830f013a 0xf4002403b800a 0x243a023c82d007b 0x1f5c1a18acb1306) (w 0x12740238419026a 0x34014802b0b02 0x3372023c0250076 0x2d1c0788f8f0fae))) (q (q (w 0x142f48009008e 0x160424e8c8b0862 0x3401e80290056 0xec13780250076) (w 0x140138025001a 0xb340d78010800b 0x160445286351a3a 0x3dcc7bd894a801b)) (q (w 0x1a9c57a87250ee2 0x3de469088870d46 0x1b409a8db717ee 0x4600780050116) (w 0x3c0028db70115 0x9e004857a804b 0xae07980211001 0x177432b857b0bf1)))) (q (q (q (w 0xee002800f0012 0x22b416b87fd0f41 0x1fe441887eb0b02 0x1eec007800504c6) (w 0x20dc00a87c50dd2 0x17cc3e0872f00e2 0x5601f8005105e 0x17fa009c01301d9)) (q (w 0x1ffc43280d9004e 0x4c013c005001e 0x3a8c56d40138bca 0x9c437681b30372) (w 0x160405c800d1f2e 0x1413181e11062 0x1234006c833001e 0x3643298089106e))) (q (q (w 0x20d400485dd019e 0x1fe4002882d01be 0x177401340138026 0x4e00a801310ca) (w 0x22c0268045106d 0x1400781470002 0x18c02c8068802b 0x1bd200ac005002a)) (q (w 0x166c75c85b1146e 0x178c32880311eaa 0x2c44448263111a 0xe426f84db026a) (w 0x9e002800f0116 0x22c475c80791575 0x18437d8031116e 0x7841a189b301d2)))))))) (q (q (q (q (q (w 0x2c401c84df004e 0x18240618821006e 0x51c1318e3b1122 0x3c002808b026a) (w 0x34d409488d2804f 0x20dc304865313b2 0x31144d9833300ae 0x22c09a826303c2)) (q (w 0xc6002800f0bba 0x207c01b8b570071 0x24018888f014e 0x14007808b004e) (w 0x136c35c878a804f 0x98c0f0802f0a2a 0x3c00285810116 0xf600a88348063))) (q (q (w 0x3b3c00685f70715 0x20c43f1803100ea 0x98c51e802f0012 0x3c00c861f0116) (w 0x3aa4564400d800a 0x207403a858d0063 0x15c51e9083001a 0xbc5dc89b30666)) (q (w 0x98c0f08c451306 0x1404581351a42 0xf40048833001e 0x360098015004e) (w 0x205426d80370071 0x22c43380a71ac6 0xc2013c00f000a 0xbc7cb80750366)))) (q (q (q (w 0x260c0138a8f1a42 0x2184432800910c6 0x4d400a8263001a 0x3c00280130116) (w 0x4e009882a801b 0x1ec39c8d831535 0x130c6fa80d10c12 0x2d200ac00f0caa)) (q (w 0x15c1c5833316de 0x15e413181e11e22 0x1f1436885e90a82 0x38642f687b91322) (w 0x1fe400780050196 0x2f4c1808e94804f 0x1eec31a8a8f16fa 0x2042f680df106e))) (q (q (w 0x4c00088610ffe 0x9e0098027001e 0x1c451680df002d 0x1e8200bc00f0caa) (w 0x1fac456802f85ae 0x3041ce83c50052 0x1eec3e286e90196 0x1fe400287c10e5e)) (q (w 0x4c00b88370bda 0x20d200bc829004e 0x4c00b87f90042 0x20ba009c0130056) (w 0xb402a400d801a 0x5040f780ab06aa 0x143c05185790352 0x3443048015003a))))) (q (q (q (w 0x12c32a84c30006 0x3c002800b106e 0x267a001c1470082 0x20dc6588ccb0046) (w 0x1c407a40038006 0xec43388650286 0xe00680130006 0x1427a8059007d)) (q (w 0x7c3fe8b9c8017 0x1c0455a8a130e5e 0x36fc24c84ad0dfa 0x6441082d91ed2) (w 0x2c444804b0b02 0xc009814704c6 0x2e0078005001a 0x22b43fe81b30f41))) (q (w 0xa42c0837b1426 0x36fc37e87010e5e 0x7cc00c880f05b2 0x4c0a382630016) (w 0x3c0028003001a 0x17 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1761401),(1,117106310545480),(2,40),(3,1736825),(4,2040039),(5,117111477928008),(6,15034130504),(7,229),(8,1035896640282107929),(9,5637734424),(13,2031828),(16,16711950489),(18,56631358988313),(20,100),(23,563010983162396733),(25,76472454256465522901917737),(26,13578280862363616092185),(29,16711950536),(31,991318),(33,114852565035850290290065452),(39,562209615136129991286556667224509012058153),(40,138546787590230),(44,4612231006764696674329),(45,61151140745971969020960095334402957353),(51,118211795460192),(55,125352446558294),(62,136905708339353),(65,109959283654728),(69,1026874047126118425),(75,120960709206169),(82,1139536065151549513),(86,136904768675993),(95,968384433152589977),(98,126037305763245687684472917),(105,123709487751315),(106,139103322161225),(108,16711622809),(109,127008694264021),(110,10537345173),(111,14295441557),(121,16644735060),(144,123709488275613),(161,139103322169557),(172,3984960646213588557860),(249,9187505493130945429652),(391,14362312789),(400,15385147562958229454892),(445,563006585048473629),(575,563005484932866077),(701,1049465172316979241),(794,15385543905566645854268),(877,116556286443604),(919,3481969),(965,4058770141607283261478),(976,61029741084716),(1000,16980582632),(1022,202317387915312),(1110,1657393389731881001),(1116,3416445),(1187,4612140935870990065712),(1221,3449209),(1224,3383655),(1257,1873566171241513008),(1330,3514697),(1363,3244076),(1464,13208332683068834390057),(1510,544961945942671368),(1511,544961945942654984),(1521,1612345298226036777),(1588,9076798001593969737874),(1594,1657393389127729200),(1727,16712007905),(1755,463918595274252313),(1782,16980582584),(1873,170430141087763),(1972,563009333223563293),(1992,1787968085936906244),(1995,3984960646211441074212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2751906 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xec43280590105 0x3427a80030016 0xe41580050026 0x2e007806f1111) (w 0x20d400280010065 0xc1b1882f106e 0x242bd87d0801b 0xc1b18837001a)) (q (w 0x20d2006c005001e 0x31d43d3898b0bd6 0x20bc1fc82630016 0x13c02d4013800a) (w 0x22e4532872f18ea 0x1eec3dc87c30f82 0xc1fc82630bd6 0x340098835000a))) (q (q (w 0x10a009c003105e 0x1e2c0d988b90b3a 0x7840ac87a5128e 0x20242c08c750a2a) (w 0x141fc8263100e 0x177403e8805001e 0xd8c00980090af6 0x3c002800d0006)) (q (w 0x21d4033881a802b 0x21fc4408db706f6 0x3c00280090022 0xc00680150026) (w 0x9403e8800801b 0x21ac00386db0bba 0x3407980090af6 0x3c002800306c6)))) (q (q (q (w 0x20dc0a180d4800f 0x20842468f68801b 0x202c43d8121012e 0x340058581007e) (w 0x14001800701e6 0x37c01786348023 0x1cbc3fe88ad0f76 0x2dc413185810f82)) (q (w 0x142f887b91322 0xa441a800d0ff2 0x3cc00380030022 0x40528050801b) (w 0x50c43d4001801e 0x20da000c0011122 0x6000845101aa 0x1cbc01a87a11159))) (q (q (w 0x1f040d981e114ca 0x17ac5e78bcd0f86 0x46002806d04c6 0x208406d837b1119) (w 0x2c008887b0242 0x162005c0050002 0x2c41a800509ea 0x1c001800d0002)) (q (w 0xd8c01d400181e6 0x600080070006 0x2f8a001c01b0862 0x1e2475182031f22) (w 0xc8455386ed0d92 0x16747cb81b30372 0x160428a81e10f16 0x141318001000a))))) (q (q (q (w 0xffc06289d2800f 0x3740d082630fc6 0x15ec05f8ded106e 0xc06c80ad0012) (w 0x2e00780050002 0x1274005847f101d 0xc06c8ded106e 0xa44178001000a)) (q (w 0x114404587f88017 0x2c417800f000a 0x34c2e88c688017 0x242bd81f30c96) (w 0x13ac32b80210bc2 0x14001800b1afe 0x1c4164005801e 0x40148005061e))) (w 0x180091066 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h28 h31 h32 h44 h52 h56 h58 h59 h64 h79 h108 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u127 := (R (R (R Z3980 u15 15) u63 63) u79 79)
  have good : Claims4 f s2751906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3929,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1013 u28 28) u52 52),Z2033,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z177,Z4134,Z177,Z177⟩,Z1288,(R u101 Z2310 101),Z3345⟩,⟨Z479,Z1712,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3617⟩,⟨(R Z697 u16 16),Z1860,(R u56 Z2764 56),Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3958,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53),(R u57 Z2080 57),(R (R Z3180 u58 58) u64 64)⟩,⟨Z288,Z1331,Z2343,Z3434⟩,⟨Z502,Z1753,Z2548,Z3653⟩,⟨Z814,(R u37 Z1906 37),(R u127 Z2849 127),Z3825⟩⟩,⟨⟨⟨Z113,Z4025,Z113,Z113⟩,(R u85 Z1108 85),Z2150,(R u127 Z3242 127)⟩,⟨Z405,(R (R Z1442 u91 91) u96 96),Z2366,Z3501⟩,⟨(R (R Z561 u79 79) u91 91),Z1782,Z2594,Z3713⟩,⟨(R Z904 u17 17),(R u101 Z1941 101),(R u57 Z2927 57),Z3862⟩⟩,⟨⟨⟨Z155,Z4106,Z155,Z155⟩,(R u32 Z1199 32),Z2214,Z3319⟩,⟨Z459,Z1520,(R (R Z2406 u15 15) u63 63),Z3564⟩,⟨(R Z614 u108 108),(R Z1817 u97 97),Z2645,Z3756⟩,⟨(R u27 Z945 27),(R u101 Z1998 101),(R u121 Z3028 121),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,Z2048,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z181,Z4145,Z181,Z181⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),Z3357⟩,⟨Z486,Z1726,(R Z2482 u108 108),Z3632⟩,⟨Z707,(R Z1868 u108 108),(R u56 Z2768 56),Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3969 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2102 121),Z3187⟩,⟨(R (R (R Z324 u5 5) u15 15) u23 23),(R Z1339 u122 122),Z2347,Z3445⟩,⟨Z506,Z1757,(R (R Z2563 u52 52) u58 58),Z3660⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1911 37),(R u56 Z2862 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,(R (R Z2166 u108 108) u122 122),(R u127 (R Z3259 u95 95) 127)⟩,⟨(R u1 Z420 1),(R u85 Z1490 85),Z2370,Z3509⟩,⟨Z567,(R Z1791 u33 33),(R (R Z2616 u52 52) u59 59),Z3719⟩,⟨Z922,(R u37 Z1960 37),(R u121 Z2936 121),Z3868⟩⟩,⟨⟨⟨Z159,Z4114,Z159,Z159⟩,Z1214,(R Z2220 u108 108),Z3323⟩,⟨Z465,Z1536,Z2413,Z3570⟩,⟨(R (R (R Z642 u5 5) u15 15) u29 29),Z1825,Z2677,Z3760⟩,⟨Z968,Z2016,Z3052,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3943,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1031,(R Z2058 u120 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z185,Z4165,Z185,Z185⟩,(R (R Z1314 u28 28) u58 58),Z2332,Z3408⟩,⟨Z492,Z1732,(R Z2487 u108 108),Z3641⟩,⟨Z711,(R u37 Z1875 37),Z2796,Z3792⟩⟩,⟨⟨⟨Z87,(R (R Z3973 u15 15) u79 79),Z87,Z87⟩,(R u21 Z1080 21),Z2117,Z3204⟩,⟨Z353,(R u27 Z1355 27),Z2353,Z3458⟩,⟨(R u27 Z520 27),(R Z1763 u97 97),Z2579,Z3666⟩,⟨Z894,(R u101 Z1933 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),Z2170,(R u127 (R Z3263 u95 95) 127)⟩,⟨(R u65 Z440 65),(R u32 Z1512 32),Z2374,Z3515⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1799,Z2626,Z3742⟩,⟨Z927,(R u37 Z1972 37),(R u121 Z2940 121),Z3874⟩⟩,⟨⟨⟨Z163,Z4121,Z163,Z163⟩,Z1235,(R u37 Z2278 37),Z3328⟩,⟨Z471,Z1546,(R u127 Z2425 127),Z3578⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z1842 u44 44) u52 52),Z2687,Z3764⟩,⟨(R (R Z983 u81 81) u91 91),Z2022,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3951,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1038,(R u57 Z2067 57),Z3167⟩,⟨Z190,Z1322,Z2339,Z3417⟩,⟨Z498,Z1749,(R u121 Z2516 121),Z3647⟩,⟨Z719,(R u101 Z1891 101),(R (R Z2803 u117 117) u120 120),Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4017,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R (R Z2141 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨Z401,Z1435,Z2359,Z3493⟩,⟨(R u27 Z532 27),Z1772,(R Z2589 u122 122),Z3707⟩,⟨Z899,(R u101 Z1937 101),(R u57 Z2923 57),Z3858⟩⟩,⟨⟨⟨Z149,Z4048,Z149,Z149⟩,(R u32 Z1193 32),(R (R Z2194 u44 44) u59 59),Z3302⟩,⟨(R u65 Z447 65),(R u32 Z1516 32),Z2379,Z3522⟩,⟨Z602,Z1810,Z2641,Z3752⟩,⟨(R Z932 u81 81),(R u101 Z1987 101),(R u121 Z2944 121),Z3878⟩⟩,⟨⟨⟨Z173,Z4126,Z173,Z173⟩,(R u121 Z1268 121),(R u37 Z2290 37),Z3337⟩,⟨Z475,(R Z1550 u96 96),(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨Z681,Z1847,(R Z2695 u120 120),Z3774⟩,⟨Z992,(R u56 Z2028 56),(R (R Z3099 u108 108) u122 122),(R (R Z3919 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1014 u28 28) u52 52),Z2042,Z3105⟩,⟨⟨Z178,Z4138,Z178,Z178⟩,Z1293,(R u101 Z2311 101),Z3351⟩,⟨Z480,Z1723,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3618⟩,⟨Z698,(R Z1865 u108 108),(R u56 Z2765 56),Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3959,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u121 Z2093 121),(R (R Z3181 u58 58) u64 64)⟩,⟨Z291,(R Z1336 u122 122),Z2344,Z3436⟩,⟨Z503,Z1754,Z2551,Z3654⟩,⟨Z816,(R u37 Z1907 37),(R u127 Z2850 127),Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),Z2152,(R u127 Z3245 127)⟩,⟨Z406,(R (R Z1443 u91 91) u96 96),Z2367,Z3503⟩,⟨(R (R Z563 u79 79) u91 91),Z1785,Z2610,Z3715⟩,⟨(R Z906 u17 17),Z1957,(R u57 Z2928 57),Z3863⟩⟩,⟨⟨⟨Z156,Z4107,Z156,Z156⟩,(R u56 (R u32 Z1200 32) 56),(R Z2217 u108 108),Z3320⟩,⟨Z460,(R Z1525 u29 29),(R (R Z2408 u15 15) u63 63),Z3566⟩,⟨(R Z615 u108 108),Z1818,Z2646,Z3757⟩,⟨Z946,(R u101 Z2000 101),(R u127 (R u121 Z3036 121) 127),(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2050,(R u121 Z3137 121)⟩,⟨⟨Z182,Z4146,Z182,Z182⟩,(R (R Z1311 u28 28) u58 58),Z2325,Z3359⟩,⟨Z488,Z1727,(R Z2483 u108 108),Z3635⟩,⟨Z708,(R Z1869 u108 108),Z2770,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3970 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u121 Z2106 121),Z3198⟩,⟨Z332,(R Z1340 u122 122),Z2348,Z3447⟩,⟨Z512,Z1758,(R (R Z2565 u52 52) u58 58),Z3661⟩,⟨(R (R Z826 u79 79) u96 96),(R u37 Z1912 37),(R u56 Z2863 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1156 85),(R (R Z2167 u108 108) u122 122),(R u127 (R Z3260 u95 95) 127)⟩,⟨Z429,(R Z1496 u95 95),Z2371,Z3510⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1796,(R (R Z2618 u52 52) u59 59),Z3721⟩,⟨Z923,(R u37 Z1961 37),(R u121 Z2937 121),Z3871⟩⟩,⟨⟨⟨Z160,Z4115,Z160,Z160⟩,Z1220,(R Z2221 u108 108),Z3325⟩,⟨Z466,Z1543,(R u127 Z2414 127),Z3572⟩,⟨(R (R (R Z644 u5 5) u15 15) u29 29),Z1831,Z2681,Z3761⟩,⟨Z969,(R u56 Z2017 56),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1033,(R Z2060 u120 120),(R u121 Z3150 121)⟩,⟨Z186,Z1315,Z2333,Z3412⟩,⟨Z495,(R Z1734 u33 33),Z2488,Z3642⟩,⟨Z712,(R u37 Z1879 37),Z2797,Z3816⟩⟩,⟨⟨⟨Z88,(R (R Z3974 u15 15) u79 79),Z88,Z88⟩,(R u21 Z1081 21),Z2135,(R Z3205 u122 122)⟩,⟨Z389,(R u31 (R u27 Z1358 27) 31),Z2354,Z3488⟩,⟨Z521,Z1765,Z2583,Z3668⟩,⟨Z896,(R u101 Z1934 101),(R (R u56 Z2883 56) u64 64),Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),Z2188,(R u127 Z3291 127)⟩,⟨(R u65 Z441 65),(R u32 Z1513 32),Z2375,Z3517⟩,⟨Z594,Z1800,Z2630,Z3745⟩,⟨Z928,(R u37 Z1973 37),(R u121 Z2941 121),Z3875⟩⟩,⟨⟨⟨Z164,Z4122,Z164,Z164⟩,(R u57 (R u27 Z1239 27) 57),(R u37 Z2281 37),Z3331⟩,⟨Z472,(R Z1547 u96 96),(R Z2430 u79 79),Z3579⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1843 u44 44) u52 52),Z2688,Z3765⟩,⟨(R (R Z984 u81 81) u91 91),(R u56 Z2023 56),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3952,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1039,(R u57 Z2070 57),Z3168⟩,⟨Z191,Z1325,Z2340,Z3420⟩,⟨Z499,Z1750,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3649⟩,⟨Z720,(R u101 Z1895 101),Z2806,Z3822⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4022,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R Z2142 u58 58),(R Z3210 u122 122)⟩,⟨Z402,Z1436,Z2361,Z3495⟩,⟨Z542,Z1773,(R Z2591 u122 122),Z3708⟩,⟨Z900,(R u101 Z1938 101),(R u57 Z2924 57),Z3859⟩⟩,⟨⟨⟨Z150,Z4103,Z150,Z150⟩,(R u56 Z1195 56),(R (R Z2195 u44 44) u59 59),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u65 Z449 65),Z1517,Z2382,Z3524⟩,⟨Z603,Z1811,Z2642,Z3753⟩,⟨(R Z934 u81 81),(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122),Z3879⟩⟩,⟨⟨⟨Z174,Z4130,Z174,Z174⟩,(R u121 Z1271 121),(R u37 Z2291 37),Z3339⟩,⟨Z476,(R Z1552 u96 96),(R (R Z2457 u16 16) u44 44),Z3614⟩,⟨Z690,Z1848,(R Z2696 u120 120),Z3775⟩,⟨Z995,Z2029,(R Z3100 u122 122),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3931,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R Z1015 u28 28) u52 52),Z2044,(R u57 Z3111 57)⟩,⟨⟨Z179,Z4139,Z179,Z179⟩,Z1296,(R u101 Z2316 101),Z3352⟩,⟨Z481,Z1724,Z2476,Z3619⟩,⟨Z700,(R Z1866 u108 108),(R u56 Z2766 56),Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3963 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R u121 Z2096 121),(R Z3183 u58 58)⟩,⟨(R Z296 u69 69),(R Z1337 u122 122),Z2345,Z3437⟩,⟨Z504,Z1755,Z2560,Z3656⟩,⟨Z818,(R u37 Z1908 37),(R u127 Z2852 127),Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4027,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),Z2161,(R u127 Z3251 127)⟩,⟨(R u1 Z408 1),(R (R Z1445 u91 91) u96 96),Z2368,Z3505⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1787 u33 33),Z2613,Z3716⟩,⟨(R Z908 u17 17),Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3864⟩⟩,⟨⟨⟨Z157,Z4111,Z157,Z157⟩,(R u56 Z1201 56),(R Z2218 u108 108),Z3321⟩,⟨Z462,Z1532,Z2409,Z3568⟩,⟨(R Z616 u108 108),Z1819,Z2675,Z3758⟩,⟨(R u27 Z956 27),Z2009,(R u127 (R u121 Z3037 121) 127),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3938,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1029,Z2052,(R u121 Z3138 121)⟩,⟨⟨Z183,Z4151,Z183,Z183⟩,(R (R Z1312 u28 28) u58 58),Z2329,Z3388⟩,⟨Z489,Z1728,(R Z2484 u108 108),Z3637⟩,⟨Z709,(R Z1870 u108 108),Z2771,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3971 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u121 Z2109 121),Z3199⟩,⟨Z333,(R u31 (R u27 Z1352 27) 31),Z2349,Z3449⟩,⟨(R u27 Z515 27),(R Z1760 u97 97),(R Z2566 u58 58),Z3663⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1913 37),(R u56 Z2875 56),Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),(R Z2168 u122 122),(R u127 (R Z3261 u95 95) 127)⟩,⟨(R u65 Z434 65),Z1500,Z2372,Z3512⟩,⟨(R (R Z589 u28 28) u44 44),Z1797,(R (R Z2619 u52 52) u59 59),Z3722⟩,⟨Z924,(R u37 Z1969 37),(R u121 Z2938 121),Z3872⟩⟩,⟨⟨⟨Z161,Z4116,Z161,Z161⟩,(R (R Z1230 u96 96) u120 120),Z2222,Z3326⟩,⟨Z469,Z1544,(R u127 Z2416 127),Z3574⟩,⟨Z650,(R (R Z1839 u44 44) u52 52),Z2682,Z3762⟩,⟨Z972,(R u56 Z2019 56),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3949,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1036,(R Z2061 u120 120),Z3158⟩,⟨Z187,Z1316,Z2335,Z3413⟩,⟨Z496,(R Z1735 u33 33),(R u57 Z2490 57),Z3644⟩,⟨Z713,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2798,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3978 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R (R Z2138 u44 44) u58 58),(R Z3206 u122 122)⟩,⟨Z391,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2356,Z3489⟩,⟨(R u27 Z522 27),Z1770,Z2586,Z3670⟩,⟨Z897,(R u101 Z1935 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3837⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R u85 Z1171 85),(R (R Z2191 u44 44) u59 59),(R u127 Z3293 127)⟩,⟨(R u65 Z443 65),(R u32 Z1514 32),Z2376,Z3519⟩,⟨Z597,Z1801,Z2636,Z3746⟩,⟨Z929,(R u101 Z1985 101),(R u121 Z2942 121),Z3876⟩⟩,⟨⟨⟨Z167,Z4124,Z167,Z167⟩,(R u57 Z1245 57),(R u37 Z2284 37),Z3333⟩,⟨Z473,(R Z1548 u96 96),Z2435,Z3598⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1844 u44 44) u52 52),Z2689,Z3769⟩,⟨(R (R Z988 u81 81) u91 91),(R u56 Z2025 56),Z3085,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3953,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1040,(R u57 Z2074 57),Z3178⟩,⟨Z284,Z1326,Z2341,Z3432⟩,⟨Z500,Z1751,Z2541,Z3651⟩,⟨Z722,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2812 56),Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4023,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),(R u127 Z3239 127)⟩,⟨Z403,Z1440,Z2362,Z3496⟩,⟨Z547,Z1774,(R Z2592 u122 122),Z3710⟩,⟨Z901,(R u101 Z1939 101),(R u57 Z2925 57),Z3860⟩⟩,⟨⟨⟨Z151,Z4104,Z151,Z151⟩,(R u32 Z1196 32),(R Z2196 u59 59),Z3317⟩,⟨(R u65 Z450 65),Z1518,Z2383,Z3525⟩,⟨Z612,(R Z1813 u97 97),Z2643,Z3754⟩,⟨Z936,(R u101 Z1996 101),(R u127 (R u121 Z3026 121) 127),Z3881⟩⟩,⟨⟨⟨Z175,Z4131,Z175,Z175⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3340⟩,⟨Z477,(R u32 (R u31 Z1608 31) 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3615⟩,⟨(R Z692 u16 16),Z1850,(R Z2698 u120 120),Z3776⟩,⟨(R Z1010 u28 28),(R u56 Z2030 56),(R (R Z3101 u108 108) u122 122),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,Z2046,(R (R (R Z3129 u29 29) u53 53) u63 63)⟩,⟨⟨Z180,Z4141,Z180,Z180⟩,Z1305,(R u101 Z2317 101),Z3353⟩,⟨Z484,Z1725,Z2477,Z3620⟩,⟨Z702,Z1867,(R u56 Z2767 56),Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3964 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u121 Z2100 121),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z298 u69 69),(R Z1338 u122 122),Z2346,Z3439⟩,⟨Z505,Z1756,(R (R Z2562 u52 52) u58 58),Z3658⟩,⟨Z821,(R u37 Z1910 37),(R (R Z2855 u117 117) u120 120),Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),(R (R Z2164 u108 108) u122 122),(R u127 Z3258 127)⟩,⟨(R u1 Z414 1),(R u85 Z1481 85),Z2369,Z3508⟩,⟨Z565,(R Z1788 u33 33),(R (R Z2615 u52 52) u59 59),Z3718⟩,⟨Z920,(R u37 Z1959 37),(R u121 Z2935 121),Z3866⟩⟩,⟨⟨⟨Z158,Z4112,Z158,Z158⟩,(R u56 (R u32 Z1202 32) 56),(R Z2219 u108 108),Z3322⟩,⟨Z463,Z1533,(R u127 Z2411 127),Z3569⟩,⟨(R Z617 u108 108),Z1822,Z2676,Z3759⟩,⟨(R (R Z959 u17 17) u23 23),Z2011,(R u121 Z3039 121),Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3940 u15 15) u79 79),Z35,Z35⟩,Z1030,Z2055,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z184,Z4152,Z184,Z184⟩,(R Z1313 u58 58),Z2330,Z3401⟩,⟨Z491,Z1729,(R Z2486 u108 108),Z3639⟩,⟨Z710,(R u37 Z1873 37),(R Z2778 u53 53),Z3791⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3972 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R Z2112 u97 97),Z3200⟩,⟨(R (R Z352 u69 69) u79 79),(R u31 (R u27 Z1353 27) 31),Z2351,Z3452⟩,⟨Z516,(R Z1761 u97 97),(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨Z883,(R u101 Z1932 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R (R Z2169 u108 108) u122 122),(R u127 (R Z3262 u95 95) 127)⟩,⟨(R u65 Z437 65),(R u32 Z1511 32),Z2373,Z3514⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1798,Z2621,Z3724⟩,⟨Z925,(R u37 Z1970 37),(R u121 Z2939 121),Z3873⟩⟩,⟨⟨⟨Z162,Z4117,Z162,Z162⟩,(R (R Z1232 u96 96) u120 120),Z2276,Z3327⟩,⟨Z470,Z1545,(R u127 Z2420 127),Z3577⟩,⟨Z651,(R Z1840 u44 44),Z2683,Z3763⟩,⟨Z981,(R u56 Z2021 56),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1037,Z2064,Z3166⟩,⟨Z188,Z1317,Z2336,Z3415⟩,⟨Z497,(R Z1737 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3645⟩,⟨Z718,(R u101 Z1889 101),(R (R Z2802 u117 117) u120 120),Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3979 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R (R Z2140 u44 44) u58 58),(R Z3207 u122 122)⟩,⟨Z400,Z1434,Z2358,Z3491⟩,⟨(R u27 Z528 27),Z1771,(R Z2588 u122 122),Z3691⟩,⟨Z898,(R u101 Z1936 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3854⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,Z1182,(R (R Z2193 u44 44) u59 59),(R u127 Z3296 127)⟩,⟨(R u65 Z446 65),(R u32 Z1515 32),Z2377,Z3521⟩,⟨Z599,Z1808,Z2639,Z3749⟩,⟨(R Z930 u81 81),(R u101 Z1986 101),(R u121 Z2943 121),Z3877⟩⟩,⟨⟨⟨Z172,Z4125,Z172,Z172⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2287 37),Z3335⟩,⟨Z474,(R Z1549 u96 96),Z2437,Z3602⟩,⟨Z671,Z1845,Z2693,Z3773⟩,⟨Z989,Z2026,Z3096,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3954,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1041,(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64)⟩,⟨Z287,Z1328,Z2342,Z3433⟩,⟨Z501,Z1752,Z2547,Z3652⟩,⟨Z723,Z1905,(R (R (R Z2832 u23 23) u53 53) u63 63),Z3824⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),Z2148,(R u127 Z3240 127)⟩,⟨Z404,(R (R Z1441 u91 91) u96 96),Z2365,Z3500⟩,⟨(R (R Z559 u79 79) u91 91),Z1775,(R Z2593 u122 122),Z3712⟩,⟨Z903,(R u101 Z1940 101),(R u57 Z2926 57),Z3861⟩⟩,⟨⟨⟨Z154,Z4105,Z154,Z154⟩,(R u56 (R u32 Z1197 32) 56),Z2211,Z3318⟩,⟨Z455,Z1519,Z2387,Z3563⟩,⟨(R Z613 u108 108),(R Z1814 u97 97),Z2644,Z3755⟩,⟨(R u27 Z944 27),(R u101 Z1997 101),(R u121 Z3027 121),Z3895⟩⟩,⟨⟨⟨Z176,Z4133,Z176,Z176⟩,(R (R Z1282 u81 81) u91 91),(R u101 Z2307 101),Z3341⟩,⟨Z478,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3616⟩,⟨(R Z695 u16 16),Z1851,Z2753,Z3778⟩,⟨(R (R Z1011 u28 28) u52 52),(R u56 Z2031 56),(R (R Z3102 u108 108) u122 122),Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
