import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (lf 16040468655) (lf 53331750363153) (lf 16980549845)) (node (lf 113809185431687) (lf 34088551759894) (lf 16711950489) (lf 141304359002353)) (node (lf 100615582834823) (lf 140200551866551) (lf 53332689952801) (lf 3277119)) (node (lf 12148056197) (lf 963883583378350214) (lf 1080994217999302828) (lf 139648178307096))) (node (node (node (lf 11074084997) (lf 131956831289446) (lf 11074084997) (lf 11074084997)) (lf 11216124826914795126800) (lf 6107619411) (lf 2056315)) (node (lf 12013707411) (lf 12819341499) (lf 1810525) (lf 9482761497348356702400)) (node (lf 13745371906056) (lf 141300197744829) (lf 59930162274341) (lf 3260747)) (node (lf 12282290311) (lf 14631420108) (lf 140203907735759) (lf 109963242962996))) (node (node (lf 10134560903) (lf 3557187603) (lf 50583239688212) (lf 68726792364093)) (node (lf 29138736029701) (lf 4362575917) (lf 8389369933) (lf 3211543)) (node (lf 6241394709) (lf 42336097181701) (lf 16040911047) (lf 3211631)) (node (lf 1532079) (lf 14832738445) (lf 62129789599792) (lf 131953610063926))) (node (node (lf 9739988966106397196292) (lf 32988906012692) (lf 14430150857) (lf 69827243663423)) (node (lf 954862087250813074) (lf 1564735) (lf 12913153249393756520526) (lf 3309863)) (node (lf 53330676293649) (lf 1630279) (lf 68727060930661) (lf 126453501706256)) (node (lf 15906349229) (lf 16040714439) (lf 2007251) (lf 123158724870216)))) (node (node (node (node (lf 1106053) (lf 138552827412566) (lf 1106053) (lf 1106053)) (lf 12819226767) (lf 101553901283135817486237712) (lf 16443416757)) (node (lf 113261375774854) (lf 855784546461073558) (lf 1117015867118911640) (lf 141304358969537)) (node (lf 118209782145159) (lf 1144019321196298414) (lf 53332488618016) (lf 3178821)) (node (lf 125905692565637) (lf 44535120453701) (lf 62129856897103) (lf 1638472))) (node (node (node (lf 13221601413) (lf 136355548954736) (lf 13221601413) (lf 13221601413)) (lf 106114751783057) (lf 14430150867) (lf 8523833435)) (node (lf 14161207443) (lf 16845889723) (lf 68725718605909) (lf 3227907)) (node (lf 10268893321) (lf 106115557105825) (lf 59380406452260) (lf 3211601)) (node (lf 127005875298439) (lf 7315529805) (lf 140203773452463) (lf 125356405981236))) (node (node (lf 13355835527) (lf 12282405043) (lf 1761367) (lf 68726725247036)) (node (lf 5704425477) (lf 68723570810925) (lf 139103322218701) (lf 3326231)) (node (lf 6241624085) (lf 55531042086981) (lf 1974503) (lf 3252619)) (node (lf 4094042157) (lf 6376005711) (lf 17248952557) (lf 109964048269376))) (node (node (lf 10268778631) (lf 846776247694688404) (lf 16711950551) (lf 69827176546366)) (node (lf 30238247673875) (lf 69823350956087) (lf 140202833862875) (lf 3244331)) (node (lf 123708011454609) (lf 56630687899719) (lf 68727060930605) (lf 1245208)) (node (lf 3288719399) (lf 16040714383) (lf 2023635) (lf 136352864600136)))) (node (node (node (node (lf 1409359877) (lf 131956428636256) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 132506252353741) (lf 17114783975)) (node (lf 7674638247921714299016) (lf 1107989974220062870) (lf 8255152219) (lf 141304224751841)) (node (lf 1253401) (lf 35738356162593) (lf 9445746397716005126304) (lf 3162439)) (node (lf 30239724199943) (lf 40136872591368) (lf 62129856700463) (lf 1867876))) (node (node (node (lf 1105927) (lf 139654620758136) (lf 1105927) (lf 1105927)) (lf 16174686381) (lf 14430134419) (lf 16980599003)) (node (lf 29138736029715) (lf 4362575931) (lf 68725987057749) (lf 3318163)) (node (lf 1270064576834265106) (lf 1153027620231151792) (lf 1892455) (lf 3293535)) (node (lf 1450149) (lf 3984911095072614285324) (lf 1144046262788145326) (lf 139650057355316))) (node (node (lf 7305658333200028598407) (lf 12282388627) (lf 51682885648454) (lf 139104127525053)) (node (lf 117108257235091) (lf 139101174472891) (lf 1826911) (lf 3195173)) (node (lf 4362346521) (lf 11953940561512800755716) (lf 1974501) (lf 83572547584016)) (node (lf 7315234853) (lf 5302181903) (lf 1007667) (lf 125357211287616))) (node (node (lf 10268844169) (lf 9002857884217955877012) (lf 15101239497) (lf 141304358756543)) (node (lf 47832447000599) (lf 11732417495893935570990) (lf 140202699612375) (lf 3178801)) (node (lf 1351717) (lf 56630687883271) (lf 13429734148748914294828) (lf 116558433779736)) (node (lf 3154436111) (lf 62127843434569) (lf 2056371) (lf 123159530176596)))) (node (node (node (node (lf 4630683653) (lf 131956697071716) (lf 4630683653) (lf 4630683653)) (lf 35737416605713) (lf 1728595) (lf 16577781943)) (node (lf 1543675923) (lf 8254890043) (lf 14967087323) (lf 141304224555201)) (node (lf 18143619751945) (lf 292768064666468384) (lf 15436906723) (lf 3342663)) (node (lf 1324114368627269638) (lf 181425459019852) (lf 13503584177088541343790) (lf 2064508))) (node (node (lf 2617434119) (lf 16174817457) (lf 51132995510293) (lf 16846119099)) (node (lf 46732801122323) (lf 8389107771) (lf 8389402717) (lf 3211529)) (node (lf 4093911067) (lf 1153027620096835744) (lf 60480052543558) (lf 3342691)) (node (lf 483373) (lf 14832738501) (lf 62129856716849) (lf 117659958689846))) (node (node (lf 13745036271621) (lf 33538661834789) (lf 14967038151) (lf 9445872513899808129212)) (node (lf 117110136316053) (lf 139101174472877) (lf 69825498701911) (lf 3162407)) (node (lf 6510092321) (lf 125907840311429) (lf 1974473) (lf 109960827043856)) (node (lf 15906250925) (lf 14027448519) (lf 67076786634802) (lf 138551351017536))) (node (node (lf 95117487743109) (lf 34638307581975) (lf 14295834777) (lf 9445881521099197104318)) (node (lf 10256777027746147745798) (lf 140200686117051) (lf 1144037465621446862) (lf 3326257)) (node (lf 1315106069726666756) (lf 127008023109831) (lf 139104396091597) (lf 126454038577176)) (node (lf 4058562945784431820814) (lf 62127843418185) (lf 9224480056518695862450) (lf 136353669906516))))) (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (lf 12819226791) (lf 62127843385361) (lf 16980549813)) (node (lf 113811198713999) (lf 105015642841239) (lf 16711753881) (lf 141304359002337)) (node (lf 118207768879239) (lf 140200551833775) (lf 53332622934096) (lf 3309887)) (node (lf 15369412773) (lf 1035941177416278150) (lf 1135037413527748780) (lf 1474612))) (node (node (node (lf 13221568645) (lf 136354877866086) (lf 13221568645) (lf 13221568645)) (lf 12953460911) (lf 5839151123) (lf 8523849851)) (node (lf 14161191059) (lf 12685107379) (lf 53332555817045) (lf 3162371)) (node (lf 17593863946248) (lf 106115691323553) (lf 59380406698052) (lf 3293515)) (node (lf 15503646887) (lf 1679437) (lf 140203907735727) (lf 116560312827956))) (node (node (lf 13355786375) (lf 3959873587) (lf 14832804037) (lf 68727664902236)) (node (lf 46730922074117) (lf 68723839311917) (lf 139103322218715) (lf 3227927)) (node (lf 4093911053) (lf 55531042054213) (lf 9076870067985174806694) (lf 3244399)) (node (lf 12483674284) (lf 15906480269) (lf 62129655382064) (lf 136351656640566))) (node (node (lf 9740205138888510980100) (lf 29140413874196) (lf 16711868629) (lf 69827243532351)) (node (lf 954862087049461892) (lf 35738356244535) (lf 12913288357932669026382) (lf 3326247)) (node (lf 106113677861009) (lf 47834058006599) (lf 62129722662989) (lf 131951059927056)) (node (lf 15906218125) (lf 13893165199) (lf 2007219) (lf 125357748158536)))) (node (node (node (node (lf 1204357) (lf 139652339056726) (lf 1204357) (lf 1204357)) (lf 16040583343) (lf 101553901350691461298487312) (lf 17114800375)) (node (lf 26940249612297) (lf 1107989974220161190) (lf 1794139) (lf 141304358904033)) (node (lf 819738705199775878) (lf 1581121) (lf 15101321437) (lf 3227973)) (node (lf 125906229436549) (lf 40136939708425) (lf 62129856897071) (lf 1736788))) (node (node (node (lf 11074183301) (lf 138554572243056) (lf 11074183301) (lf 11074183301)) (lf 132504104607919) (lf 14698586323) (lf 8523833403)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 6241869909) (lf 3252619)) (node (lf 10805780629) (lf 141300197728433) (lf 15906676933) (lf 3162451)) (node (lf 1035927981531652230) (lf 6241755205) (lf 140203773255855) (lf 126455917625396))) (node (node (lf 11208417415) (lf 12550840499) (lf 52232641470535) (lf 139105067180253)) (node (lf 5704687637) (lf 8389107765) (lf 139103053717709) (lf 3244315)) (node (lf 270233571573268492) (lf 46734412128261) (lf 2040039) (lf 3187075)) (node (lf 7315267629) (lf 7449747535) (lf 9445818464107209818288) (lf 116561118134336))) (node (node (lf 13490004103) (lf 1098981675319574692) (lf 15101255833) (lf 69827176415294)) (node (lf 47830433718291) (lf 69823350956079) (lf 123710025162959) (lf 3260715)) (node (lf 105563922038928) (lf 47833655336967) (lf 62129722466349) (lf 100065759117336)) (node (lf 4228259887) (lf 8781650092566125265038) (lf 2023603) (lf 138551887888456)))) (node (node (node (node (lf 2483101701) (lf 138553498501216) (lf 2483101701) (lf 2483101701)) (lf 35737416622097) (lf 132506252353681) (lf 17114783959)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 6376087635) (lf 141304224751809)) (node (lf 18143619768341) (lf 35738221944865) (lf 1859683) (lf 3211591)) (node (lf 56628540203047) (lf 43985364631560) (lf 69826438291535) (lf 1884262))) (node (node (node (lf 1543577607) (lf 139654889193596) (lf 1543577607) (lf 1543577607)) (lf 106114751766673) (lf 981902380739747986) (lf 16980598971)) (node (lf 46730922074131) (lf 68723839311931) (lf 6510321749) (lf 3326211)) (node (lf 12483518610) (lf 1153027620231151776) (lf 61029808365639) (lf 3318163)) (node (lf 1351817) (lf 14832771277) (lf 1974385) (lf 105565330604086))) (node (node (lf 1122313) (lf 12550824083) (lf 51682885648406) (lf 9445872513900345131228)) (node (lf 117110136283283) (lf 139100906021045) (lf 53332690034775) (lf 3227941)) (node (lf 6509830169) (lf 11953940565911115702276) (lf 2040037) (lf 1179664)) (node (lf 7315365933) (lf 7449862223) (lf 811091) (lf 126456722931776))) (node (node (lf 13490135177) (lf 1098981675319459988) (lf 16711950549) (lf 9445881521099734106334)) (node (lf 47832446984211) (lf 11732696719620923932718) (lf 140202699579599) (lf 3211569)) (node (lf 55528894341157) (lf 12027664488512367419398) (lf 13429788193594314162220) (lf 117657945423896)) (node (lf 7449468967) (lf 62128917192783) (lf 1859795) (lf 125358553464916)))) (node (node (node (node (lf 4630814725) (lf 136354743648356) (lf 4630814725) (lf 4630814725)) (lf 62126769446957) (lf 5839167571) (lf 16577650871)) (node (lf 1812127763) (lf 4228341811) (lf 14832853147) (lf 141303419248833)) (node (lf 144128933447761928) (lf 35738289045536) (lf 1876069) (lf 3162443)) (node (lf 12282355879) (lf 1695949) (lf 13503584176538181550126) (lf 2080894))) (node (node (lf 4764917767) (lf 1466419) (lf 50583239802948) (lf 2072701)) (node (lf 1677893637) (lf 35738221977645) (lf 68725718556749) (lf 3326217)) (node (lf 6241345557) (lf 1613893) (lf 60480052543526) (lf 3178861)) (node (lf 163831125229612) (lf 15906480325) (lf 62129722499121) (lf 123157516910646))) (node (node (lf 40133315338245) (lf 29140480991253) (lf 14967038103) (lf 9335178535360133824700)) (node (lf 117110136283269) (lf 139100905971885) (lf 69825498701903) (lf 3211559)) (node (lf 35736342700049) (lf 125908377182341) (lf 2040009) (lf 116557896908816)) (node (lf 12684992677) (lf 14966989007) (lf 2023669) (lf 139650862661696))) (node (node (lf 112161729937549) (lf 34088551858214) (lf 16711852185) (lf 9445881518900173848766)) (node (lf 10256777044238822162438) (lf 106115691372719) (lf 1843297) (lf 3227955)) (node (lf 12148121765) (lf 118211393151111) (lf 139104396091565) (lf 131951596797976)) (node (lf 11879702695) (lf 62128917192781) (lf 16980582645) (lf 138552693194836))))) (node (node (node (node (node (lf 155655) (lf 131955757547606) (lf 155655) (lf 155655)) (lf 11745419407) (lf 62128917192721) (lf 16443547861)) (node (lf 113811198697607) (lf 100617327796375) (lf 1117015867253227720) (lf 141304359002305)) (node (lf 118209782161559) (lf 864796144299327662) (lf 53332622934048) (lf 3326271)) (node (lf 99517413499013) (lf 1035945575462789254) (lf 1957999) (lf 1490998))) (node (node (node (lf 10000375941) (lf 138553901154406) (lf 10000375941) (lf 10000375941)) (lf 11879702673) (lf 6107586579) (lf 8389615707)) (node (lf 10403111059) (lf 12685107355) (lf 68725987057755) (lf 3187075)) (node (lf 17593863929864) (lf 141300197744817) (lf 59380406698020) (lf 3342667)) (node (lf 15503515783) (lf 5436448837) (lf 132507191861423) (lf 117659824472116))) (node (node (lf 10134610055) (lf 3691405331) (lf 14832803989) (lf 68727664902204)) (node (lf 46732801155093) (lf 8389140541) (lf 139103053766869) (lf 3277079)) (node (lf 6241624097) (lf 46734143692805) (lf 1892581) (lf 3285391)) (node (lf 1417261) (lf 1695823) (lf 16175194349) (lf 138550679928886))) (node (node (lf 84122371432583) (lf 32988905898004) (lf 14430150809) (lf 69826438225983)) (node (lf 954862087250813060) (lf 69823350956091) (lf 12913288357382577635406) (lf 3162411)) (node (lf 123705863905425) (lf 56630151028807) (lf 62129722662957) (lf 138548129792016)) (node (lf 8707709976289488437388) (lf 16040845519) (lf 2056439) (lf 126457259802696)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 16040452239) (lf 132506252353743) (lf 16712130775)) (node (lf 44533509398537) (lf 1107989974220161174) (lf 6376104027) (lf 141304358904001)) (node (lf 963853893275631750) (lf 35738356260913) (lf 15101321377) (lf 3293509)) (node (lf 1026919682631049348) (lf 44535120453641) (lf 69826572574799) (lf 1753174))) (node (node (node (lf 13221798021) (lf 139654083887216) (lf 13221798021) (lf 13221798021)) (lf 12953460909) (lf 14295916691) (lf 13946306041455445753914)) (node (lf 1220629) (lf 1548349) (lf 8389369947) (lf 3260675)) (node (lf 10805780617) (lf 141300197728417) (lf 15906676901) (lf 3211615)) (node (lf 1368201) (lf 7315497029) (lf 1144046262788341966) (lf 131953475846196))) (node (node (lf 13355901063) (lf 12148170899) (lf 47834326425623) (lf 141304224653501)) (node (lf 46732801122309) (lf 8389107757) (lf 1008927827197329612) (lf 3277083)) (node (lf 1318945) (lf 55531042021381) (lf 1892553) (lf 3219847)) (node (lf 4094009381) (lf 6375989319) (lf 1007715) (lf 117660629778496))) (node (node (lf 9731907717) (lf 1098981675319574676) (lf 14430052505) (lf 69826371108926)) (node (lf 30238247673863) (lf 69823216705591) (lf 140202833862871) (lf 3309867)) (node (lf 123156108083344) (lf 56629748359175) (lf 68726792429645) (lf 105563317338136)) (node (lf 7449485359) (lf 1712209) (lf 2056419) (lf 139651399532616)))) (node (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (lf 62126769446959) (lf 8855446076609906933904) (lf 17114783927)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 8255168603) (lf 141304224686305)) (node (lf 13745439023113) (lf 35738289143856) (lf 6913040483) (lf 3227975)) (node (lf 56628540137479) (lf 43985364615176) (lf 69826438291503) (lf 1966192))) (node (node (lf 2617319431) (lf 132504104607917) (lf 1744981) (lf 17114816731)) (node (lf 3556941843) (lf 4094124085) (lf 68725987057741) (lf 3350935)) (node (lf 14631002258) (lf 9445602264933595480224) (lf 56631493189671) (lf 3162467)) (node (lf 96768164659336) (lf 15906513101) (lf 62129856946257) (lf 109963377180726))) (node (node (lf 13745036271623) (lf 837769598330101906) (lf 47834259308566) (lf 9445872513900345131196)) (node (lf 99516071190661) (lf 106115557138605) (lf 69825498701915) (lf 3309861)) (node (lf 4362346513) (lf 125908377215173) (lf 1876169) (lf 98965710602256)) (node (lf 11879686309) (lf 7449731087) (lf 811059) (lf 131954281152576))) (node (node (lf 7379382255801213173892) (lf 1499191) (lf 15101239449) (lf 9445881521099734106302)) (node (lf 47832446984199) (lf 11732696719070832541742) (lf 1008928926708973774) (lf 3244337)) (node (lf 55528894275589) (lf 12027736546106405347334) (lf 13429788191944442740780) (lf 123155503644696)) (node (lf 4228243471) (lf 53331750412305) (lf 1859763) (lf 126458065109076)))) (node (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 62126769446929) (lf 6107603027) (lf 9372063017957162926262)) (node (lf 3025491222364862709779) (lf 8254906427) (lf 16846119067) (lf 9482770506747171700960)) (node (lf 144128933447761928) (lf 35738154827808) (lf 59930162520133) (lf 3195211)) (node (lf 11745419399) (lf 1794253) (lf 140203907735783) (lf 100067638165556))) (node (node (lf 4765048839) (lf 3691421747) (lf 50583239802900) (lf 68727732019293)) (node (lf 3556974613) (lf 4362575925) (lf 6241820749) (lf 3244301)) (node (lf 6241624091) (lf 46734412161093) (lf 56631426072614) (lf 3309933)) (node (lf 1433773) (lf 13758931085) (lf 62129789829200) (lf 125356540198966))) (node (node (lf 40133852209157) (lf 33538661720085) (lf 9076798001593970114710) (lf 9445872510601273245884)) (node (lf 810731505810817156) (lf 864795044787683500) (lf 69825364451415) (lf 3227943)) (node (lf 53328528744465) (lf 954875284611965060) (lf 1117024664420122824) (lf 117657408552976)) (node (lf 15906218149) (lf 16040730831) (lf 2056437) (lf 116561655005256))) (node (node (lf 112161729912964) (lf 34088551858198) (lf 16711950537) (lf 9408965512754617893054)) (node (lf 100615582834835) (lf 140200686117047) (lf 53332690051153) (lf 3309875)) (node (lf 11611185285) (lf 127008023044231) (lf 139104127590605) (lf 136349643374616)) (node (lf 12819243183) (lf 53331750395921) (lf 16712114357) (lf 139652204838996))))) (node (node (node (node (node (lf 141838207991812) (lf 136353804124246) (lf 141838207991812) (lf 141838207991812)) (lf 16040452263) (lf 101553310987325458780586000) (lf 16443547829)) (node (lf 113259362508934) (lf 105015642742935) (lf 1008923978503880856) (lf 141304358969585)) (node (lf 118209782145171) (lf 1144019871287689390) (lf 53332622835744) (lf 3350935)) (node (lf 125906229502117) (lf 1646665) (lf 69826572574823) (lf 1572928))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 16174686383) (lf 12470404365078758055954) (lf 8389615675)) (node (lf 12013723795) (lf 12819325083) (lf 6510321755) (lf 3195139)) (node (lf 10805780631) (lf 141300197744801) (lf 55531914428452) (lf 3178833)) (node (lf 127005875364007) (lf 6241787981) (lf 140203773452495) (lf 123157382692916))) (node (node (lf 11208351879) (lf 11289668611578937106450) (lf 9003002017000365523092) (lf 68727664771132)) (node (lf 3556941829) (lf 4094074925) (lf 139103322218709) (lf 3293463)) (node (lf 4093812749) (lf 55530236715013) (lf 16175128777) (lf 3342703)) (node (lf 3288703013) (lf 5436465223) (lf 132507192107185) (lf 139650191573046))) (node (node (lf 9731907719) (lf 103915996881045) (lf 15101255881) (lf 69827176546398)) (node (lf 1237015) (lf 35738356211759) (lf 123710025195735) (lf 3195179)) (node (lf 123708011454617) (lf 43435608825863) (lf 68727060930637) (lf 139647641436176)) (node (lf 1433647) (lf 14966972559) (lf 2023651) (lf 131954818023496)))) (node (node (node (node (lf 9798992004) (lf 126458870415456) (lf 9798992004) (lf 9798992004)) (lf 8781505959783715618958) (lf 123709085573265) (lf 16712130743)) (node (lf 6493974569610265067656) (lf 1107986125593821334) (lf 6241869907) (lf 141304358772929)) (node (lf 963870385950048390) (lf 35738356260897) (lf 15101304993) (lf 3342661)) (node (lf 1368103) (lf 43985364631620) (lf 69826572574767) (lf 1835104))) (node (node (node (lf 7231862348606289805445) (lf 138555109113976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686289) (lf 14698602707) (lf 17114833147)) (node (lf 1677893651) (lf 35738222026805) (lf 53332555767885) (lf 3293443)) (node (lf 720660063086346376) (lf 869299194305052832) (lf 9003074083391570215076) (lf 3277151)) (node (lf 11879620745) (lf 7315628109) (lf 1080995317645164718) (lf 138550545711156))) (node (node (lf 13356032135) (lf 12550856883) (lf 52232641372183) (lf 141304224522429)) (node (lf 99516071190675) (lf 106115557187765) (lf 1135030266232520908) (lf 3178789)) (node (lf 2214797329) (lf 11953868503918762827780) (lf 16175112393) (lf 3342715)) (node (lf 3020201997) (lf 7449731143) (lf 1007699) (lf 123158187999296))) (node (node (lf 10268778629) (lf 1098977826827436180) (lf 16711868569) (lf 141304358887647)) (node (lf 47830433718279) (lf 69823216672815) (lf 140202833862863) (lf 3326251)) (node (lf 123158188531856) (lf 56630687948871) (lf 68726792429613) (lf 109961363914776)) (node (lf 4228243495) (lf 53331750412361) (lf 2056403) (lf 117661971955796)))) (node (node (node (node (lf 2483200005) (lf 126459138850916) (lf 2483200005) (lf 2483200005)) (lf 62125695688721) (lf 8855446076609772716176) (lf 16577781975)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 4501428942933745877018) (lf 141304224686273)) (node (lf 18143619768329) (lf 35738289143840) (lf 194620404039779) (lf 3293511)) (node (lf 1324087980348203014) (lf 745549) (lf 13503521126143398363182) (lf 2031736))) (node (node (lf 4764803079) (lf 12953460881) (lf 51132995624981) (lf 17114816699)) (node (lf 5704425491) (lf 68723570860085) (lf 6510321741) (lf 3178761)) (node (lf 14631256219) (lf 1153027620231053472) (lf 61029808136231) (lf 3309923)) (node (lf 385069) (lf 14027432077) (lf 62129856946225) (lf 116560447045686))) (node (node (lf 40133852209159) (lf 1482805) (lf 51682885550102) (lf 9445872513900345000124)) (node (lf 117108257235077) (lf 139101174472885) (lf 53332690001999) (lf 3326245)) (node (lf 6509830161) (lf 117111747289221) (lf 2040049) (lf 100065222246416)) (node (lf 12685025453) (lf 4058707078566841466894) (lf 679987) (lf 136352327729216))) (node (node (lf 9887797121270329483268) (lf 34638307680279) (lf 16711852233) (lf 9445881521099733975230)) (node (lf 10256632912558071889926) (lf 106115691405495) (lf 1144037465621479638) (lf 3309873)) (node (lf 1315079681447600132) (lf 12027736550504854511622) (lf 139104396091621) (lf 125354526933016)) (node (lf 7449600047) (lf 53331750395977) (lf 1728691) (lf 131955623329876)))) (node (node (node (node (lf 10000343173) (lf 139653278580836) (lf 10000343173) (lf 10000343173)) (lf 11215908654132681342992) (lf 5704933395) (lf 2039929)) (node (lf 10134659219) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 9482770504547611443392)) (node (lf 17593863946260) (lf 106115691421857) (lf 55531981545509) (lf 3244363)) (node (lf 15503581351) (lf 1794255) (lf 132507192058031) (lf 105565196386356))) (node (node (lf 9597689991) (lf 3959857203) (lf 46734747664404) (lf 68727731888189)) (node (lf 5704458261) (lf 68723839311925) (lf 8389369941) (lf 3162391)) (node (lf 4093911061) (lf 55530505183301) (lf 60480052314150) (lf 3342701)) (node (lf 1532077) (lf 15906611405) (lf 62129789829168) (lf 126456051843126))) (node (node (lf 40133852274697) (lf 32988906012708) (lf 15101255893) (lf 2089087)) (node (lf 954846693886673028) (lf 1135012671898730668) (lf 69825364418639) (lf 3260711)) (node (lf 53330676293657) (lf 1026932878649892996) (lf 1941613) (lf 125353990062096)) (node (lf 12684992653) (lf 14966972615) (lf 2007267) (lf 117661166649416))) (node (node (lf 96216999387271) (lf 30239925518358) (lf 15101141145) (lf 141304359002361)) (node (lf 118207768879251) (lf 140200686117039) (lf 53332690051105) (lf 3211583)) (node (lf 15369347237) (lf 1035945575865450695) (lf 139104127590573) (lf 138548666662936)) (node (lf 11879702671) (lf 62128917192777) (lf 16980549861) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4241ac36908a1 0x9ca144c2890bd6 0xa32134c2690bc6 0x188c33542918492) (w 0x20e620d8452906f 0x20ee32185cf0875 0x70a41ec3430a51 0x19aa41fc2f905fe)) (q (w 0x177432c48418b9e 0x31413046598cba 0x5e2421c23d0cbb 0x1a8c35288458d9e) (w 0x3c408f4847800e 0x212e2c386689093 0xe8403e80810121 0x21362e8827c8103))) (q (q (w 0x9f2427c5d708a5 0x18bc3294851847a 0x106c21e48538c02 0x33c06a800e90ab) (w 0x216605e826090af 0x1b7a42dc5d7057a 0x145429c46df8e8a 0x11ec24187dc90bb)) (q (w 0x1fa423c87f88907 0x11dc3b844838906 0x217e241877d0ede 0x218631786850cad) (w 0x1e3a431c74d0e39 0x18bc32b486582ce 0xb5c301886090cf 0x18bc16d865690d3)))) (q (q (q (w 0x11b43ff486b8d06 0x11fc3ef486d8fc2 0x1142436c86d08d6 0x174c293486f8ba6) (w 0x21ce2ad878890e3 0x1f2a43ac5530fa1 0x199a43bc7c908f2 0x173c33348798c46)) (q (w 0x1f3a43ec45110f7 0x205243fc7c908fe 0x1e3a440c7ed08fe 0x19a2441c78908fe) (w 0x18bc32a48858c46 0x1ed423c87b6910f 0x222e174866a9113 0x1a0c433488d8c46))) (q (q (w 0x22460bd81c2911f 0x70a449c6c101f1 0x8f41314895845a 0x7d40f8827a912f) (w 0x7d611c833883e3 0x2266250855f0cb5 0x174411f866705e9 0x1f7406c87a09137)) (q (w 0x227e2bb8658913b 0x1c8a358c6b10d8d 0x6ec1cc86ed0e66 0x22860d0828e8d8f) (w 0x228e069824d04d9 0x21f2452c0d3001d 0xcc21e8c3d107aa 0xb8414643d58472))))) (q (q (q (q (w 0x229e16b865690fb 0x1ad437748a98c06 0x185414646ef8376 0xa22456c2fd1157) (w 0x20fc19848af8342 0xa32458c2d702f6 0x175429348b384a2 0x22de31981c2916b)) (q (w 0x19b2361c7490d85 0x92413648b98b0e 0x1b2635a86c89177 0x196245ec1d50385) (w 0x94400748bf8af2 0x230e0cd82889183 0x1dfa180c3010385 0x59c3cf48c58962))) (q (q (w 0x157c32c48c78f4e 0x232e314866a9193 0x23362f485f7051d 0xa3a467c631093d) (w 0x175c21f48d18c2a 0x1bb637681ba91a7 0x114a46ac8c1051d 0x186c14748d79082)) (q (w 0x40407e800e91b3 0x237626c850691b7 0x191a46fc8db0f8d 0x2292470c4b90596) (w 0x158432448a581b6 0x2396311864691c7 0x98231cc6390bf1 0x218c3a048e78bae)))) (q (q (q (w 0x23ae2cb88e98732 0x19ca476c5d11115 0x1d2435448ef8c5e 0xb4c16d81c291e3) (w 0x1c478871e91e7 0x8f412f48f18732 0x23de3a4871e91eb 0x9ba47cc5cd0a49)) (q (w 0x136422848fb8492 0x23fe174831a91fb 0x70c12986330bf1 0x24062ea827a84a7) (w 0x222481c23d04f5 0x1ad43594205840a 0x1ad612680aa8d67 0x10ec482c5d30a45))) (q (q (w 0x242612785f8920f 0x1142485c24f0385 0x188c321490d8836 0x24461748902921f) (w 0x10f2489c5d3087d 0x245e25989158196 0x1f2248cc5fd0f05 0x141248dc7d10686)) (q (w 0x15843e0491d82be 0xffc284491f8f7a 0x248e31b81c29243 0x249626c80f108ad) (w 0x1912493c5690c89 0x39c09149298b6e 0x24b61a1843a9257 0x6ea497c2bf0c8d)))))) (q (q (q (q (q (w 0x1aa435586e98dd2 0x1aa40034931800e 0x173c21e46a98d56 0x24ce25886ab8c86) (w 0x24d610181fb0661 0x24de13185d70879 0x24e63f185610fcd 0x1ea231cc42f0c71)) (q (w 0x1d1a49dc7a10686 0x39c08f493d8dde 0x1ef41a187b4927f 0x250e1d686429283) (w 0x25160d3890b0519 0x70a4a3c24904d5 0x31444b4949833e 0xd341a287e29297))) (q (q (w 0x253e2b08642929b 0x11024a8c237065d 0x174413049539236 0x24bc15f80c512ab) (w 0x255e11e8260925f 0xd0c2204959857e 0x25761ff838e92b7 0x257e0af84b11241)) (q (w 0xe624b0c5cd0a45 0xb3c0e1471f8e3e 0x25962e7864692c7 0x57c49049678876) (w 0x25ae1a1838e92d3 0x9b24b6c02b04d9 0x314131496f83b6 0x25ce259892092e3)))) (q (q (q (w 0x25d61ff84050eb1 0x10ea4bbc5d10cd5 0x1a8c0034979895e 0x12cc21e46a38d4a) (w 0x25ee07884548d4b 0x14124bec0a90bf1 0x188c4a7497f8966 0x12c406288549303)) (q (w 0x2616056811e9307 0x4924c3c62f0ce9 0x8f413f498980ba 0x132c26283a09317) (w 0x11542eb827e931b 0x26462eb8454931f 0x4924c9c0f1131d 0x174432349958182))) (q (q (w 0x9824ccc261132f 0x267605e899b8596 0x8ec146499f847a 0x10b412885f89343) (w 0x269626c85049347 0x25ca4d3c1a30f65 0x32c13049a982b2 0x26b6472879a9357)) (q (w 0x19124d7c93d0b2d 0x1cb24d8c5690592 0x1394431c39910c6 0x26ce2e7845089cb) (w 0x1e544dac5610f21 0x1e241ff8794936f 0x26ee1ff85029373 0x258a4dec4d90f35))))) (q (q (q (q (w 0x76c16f496385aa 0x56425c892083b7 0x27062af85be937f 0xc724e1c2bf0639) (w 0x21524e2c2c502a2 0x272606589c7897e 0x11544e5c5d30a71 0xccc1148962939b)) (q (w 0x2fc4e349cf866e 0x274e04f80de93a3 0xccc19c8233107d 0x17c40ea826a93ab) (w 0xe4a4ebc1d90caa 0x161c33349d98806 0x277625f843c93b7 0x277e00580090219))) (q (q (w 0x251a4f0c5a90385 0x10fa4b6c24912da 0x3a4f1c34310e2 0x75413449e5820e) (w 0x13b433b41d58672 0x10fa4f3c61b05fa 0x145429d49e99236 0x27b625f864693d7)) (q (w 0x5c413449ef8c46 0x164c2ca86c693e3 0x27d62e9853c93e7 0xcda4fbc58713d5) (w 0x173429c49f98456 0x27f62b0864493f7 0x16144ffc3610a85 0x280e17088369403)))) (q (q (q (w 0x76a502c5610a51 0x76e137826d0542 0x9b2503c04d0a85 0x8d40e14a098be2) (w 0xccc19c82f705f6 0x28364fa84549417 0x14f2507c36908ad 0xbdc0e14a1186c2)) (q (w 0x185417e828a9427 0x7c0108268942b 0x285e05689f08043 0x19524f3c68f13cd) (w 0x161c3fa4a198aee 0xda43f34a1b8fee 0xda422a4a1d900a 0x92c0fe88bc943f))) (q (q (w 0x9ce19c826d04e6 0x9ba45ec133093d 0x19d22efc5df0bea 0x1acc0034a218402) (w 0x288e11589628d67 0x258a0d4c1a9051d 0x289619c833705f6 0xc1a513c3690a7d)) (q (w 0xc0c18043078542 0x181c0c5826e8603 0x28a62c286748317 0x19d4515c2070515) (w 0x28b630a862f0606 0x9241488203051d 0x179431981c3145f 0xa4451783069463))))))) (q (q (q (q (q (q (w 0x25be4b7826e9467 0x28d60058009021d 0x28de0c782e10511 0x27c251cc5870b7d) (w 0x161433e49f1855a 0x7ee0fd82889477 0xa4251ec4030b85 0x145429e4a3f8602)) (q (w 0x1952521c3691483 0x28cc1364a458c42 0x185451f4a338492 0xbf430a8290947f) (w 0x92451688f2948f 0x28e05185f89493 0x36006800901bd 0x1d42525c04b0515))) (q (q (w 0x8044914a4d8806 0xb6416881c2949f 0x294e06589dc94a3 0xcda52ac5f10ce9) (w 0x1f120fdc2fb03f6 0x168c4914a57858a 0x209252cc67b0cee 0xb143f54a5b858a)) (q (w 0xe6447b870a94bb 0x282a52fc35111ef 0xce2511ca251446 0x14ba512c2d5046a) (w 0x298632985ed8bda 0x9ce16b82730665 0x19e633c85e50cf5 0x19ee3f583431039)))) (q (q (q (w 0x251a023c0470409 0x183c14842058bfa 0x23ee2fe88fa94c7 0x2982435c60310d5) (w 0xb6c4eb4a618bfe 0x251630c894493af 0x226a1e8c4df07a1 0x1abc003489b847a)) (q (w 0x1a9e35380068d5f 0x6ea003c6ad000d 0x1b9c0dd46ad8dca 0x6ee37581ba8dcb) (w 0x91a373c6fb048d 0x1c6c1cc42478dfa 0x1bee38e83988dd7 0xe6237ec7210731))) (q (q (w 0x1c941cc471b8e46 0x109e39584268733 0x145a38ec7390a2d 0x1cd428b47218e6e) (w 0x18b63a7862c8a2f 0x1b6235fc74b0d7d 0x1d2c38846d98e96 0x1ab63a586ac8e23)) (q (w 0x109a375c74b0dd5 0x1d2c28b44278e96 0x1b463a686d08a2f 0x1b92353c74d0d4d) (w 0x1d3437d46e58e9a 0x1b4e3a486d28df7 0x1c2a36ec7490db9 0x1d2438a470b8e92))))) (q (q (q (q (w 0x1b9e3a486e68e2b 0x6ea003c745000d 0x1d1437e41bb8e8a 0x1c36399870c8dfb) (w 0x1cc238bc7330e2d 0x1ccc35747238e66 0x1c6e399871a8d5f 0x1b5a382c7070e09)) (q (w 0x1c1c37146d78e0e 0x1aee38386ba8dc7 0x25b237cc7070df1 0x180c4eb47078bfa) (w 0x1cae4a282888e4b 0x98a040c0090101 0x157c29747318baa 0x13bc1d047338c92))) (q (q (w 0x90411f89308e6b 0x1ce60ed828a8e6f 0x195a39ac4e90e69 0x1d262c0874583c2) (w 0x18dc4b782df04d9 0xc04455474b8be2 0x1d3e15e831c8e9b 0x28f24a2c0cb087d)) (q (w 0x1b1a4b6c21d0ac2 0x149429381cb075a 0x1e841b487aa93af 0x19dc105830494cb) (w 0x1aa2182c62f11de 0x114c22b842306d6 0x207c1a187ec94cf 0x29ae10e831a94d3)))) (q (q (q (w 0x924536c18104dd 0x17743a54a6f8c06 0x29c60d0800e8e97 0x293a3a4c7490ca5) (w 0x8cc5094a4f83ae 0x8ce19c83330452 0x8a4509c2fb066d 0x111a539c23314a2)) (q (w 0x16143344a758676 0x7f4104808e94ef 0x29e6015826a811f 0x190a53dc709069d) (w 0x23c253ec5250b9a 0x110253fc41f083a 0xffc1ca4a81817e 0x2a162598a809507))) (q (q (w 0x174c13481710a4d 0x2a1e220843b015a 0x2a261df81dd0b01 0x17ac32a865704d6) (w 0x234c1304a8b8bca 0x195c0ec88b6951b 0x18bc33b48b78cb2 0x2a4607486a8951f)) (q (w 0x232a549c2e1065d 0xfec1cc48cb89aa 0x158c2de4a9587e6 0x2a6605d8124952f) (w 0x226628488990b85 0x2a6e2c284d10ce5 0x3ec54ec0070d89 0x1c6c39e8574953f)))))) (q (q (q (q (q (w 0x2a8e122827c9543 0x128c21d4aa581d2 0x2aa626a8504954f 0x184c5474aab8946) (w 0x1e1417e879a955b 0x2ac61df8580955f 0x1762559c5d704f9 0x18cc32b451d8a3a)) (q (w 0x2aa62538aa8956b 0x1aba55bc3bf0cad 0x161c29c4ab9815e 0x174413d4abb8a2a) (w 0x2afe3428a8e957b 0x2b06382862b05e1 0x2a42561c3fb0a11 0x12c42844a9181da))) (q (q (w 0x2b1e31189fc958b 0xce419782fd0d39 0x15842588a7c9593 0xbcc0dd87009597) (w 0xcd2566c29505e7 0x189c323433585c2 0x19f2568c2b9159f 0x4244f24ad38c26)) (q (w 0x7ac0f6866895ab 0x7ac0f6866c95af 0x2b6e342888695b3 0x2b76375873b0ae5) (w 0x7ac0f48abd15ad 0x1c9e3758726957b 0x72c2b944098812 0xd3c359870e8ae7)))) (q (q (q (w 0x1a044774adf8032 0x2b8e2ce88ee95c3 0xbf419882d514b1 0x1be41cc4ae58d1a) (w 0x7ac0f482808df3 0x2ba60e4864895cf 0x2bae2b68349120d 0x14f2567c2b3159d)) (q (w 0x7a44f54aed8076 0x14542924aef83da 0x11041a48a7e95e3 0xf4c29c4af3887a) (w 0x22ea57bc3cd15eb 0x2bb257cc60305ae 0x1aa437a4aed8072 0x2bee28a85228deb))) (q (q (w 0x251a57ec3ef0e3d 0x1f0257fc60305ae 0x2c063e287b30d2e 0x2c0e1d583af0a51) (w 0x2c1638f80af0d51 0x2c1e13885f10cad 0x1cfa584c60305ae 0x15ce2b98b0b8dde)) (q (w 0x2c36172862b0cd5 0x2c3e34086850fa9 0x2c3c3ed86971059 0x1f643468832961f) (w 0x148a587cb0f1056 0x180c5834b11875e 0x2c4e28a8aec960f 0xc5a58ac429088d))))) (q (q (q (q (w 0x157c3294b17855a 0x141c1e586669633 0x7243224b1b89b6 0xb9418b4b1d8ade) (w 0x2c864b08644963f 0x2c762b788f91639 0x1a82574c1cb15d1 0x2c8e33b867d0b3a)) (q (w 0x19aa592c61b0521 0x13c22e4b2785c2 0x2cae0b885289653 0x23ba596c62b0cd1) (w 0x15ec4434b2f8b42 0x219a598c60305b6 0x2cce30188678d02 0x2cd61d283a91075))) (q (q (w 0x1cf638d873d0ae1 0xa1c22e4b3783a6 0xacc58f4b398cfa 0x2cee175831a963f) (w 0x296259ec6811661 0x185417e8ae5046a 0x1c0417a4ae58d1a 0x2cfe180867685eb)) (q (w 0x2d0631786811662 0x10ea5a1c42908b9 0x23b413e4b45883a 0x1a3441f8a5891db) (w 0x2d1e1a3839094b3 0x14125a4c24304f9 0x15ec32a4b4b8792 0x1c6a5a6c1c311e6)))) (q (q (q (w 0x1c7a5a7c4db09aa 0x2a9a5a8c4db09aa 0x19fc4434aa7883a 0x2d562b085c296a7) (w 0x19f25abc4a10a09 0x12c42824b5987c2 0x2d761fe850896b7 0x70a5afc4b90a09)) (q (w 0x1d6a11ac2350456 0x2cc441f4b618802 0x2d8e2f8826e9663 0x2d96073836108b9) (w 0x2a1e54382ad12cd 0x2d9e2588561120d 0xc725b4c6250c85 0xba44764b6b8586))) (q (q (w 0x29e653c826c91db 0x23bc5b6c20b0b5d 0x2adc5a94b6f955a 0x2dce2c3879296e3) (w 0x2dd62bc84cb10a5 0xfbc1c783cd0a0d 0x2de605f89dc96ef 0x2bd25bdcaef0635)) (q (w 0x15b42914af586ca 0xeec1af4b7d867e 0x2bde57b850696ff 0x14225c0c03d06e5) (w 0x64c13d4b4b9696 0x65413f4b8385ce 0x1ba43578a91170b 0xf1c29c4b878dda)))))))) (q (q (q (q (q (q (q (w 0x2bde57b8b898796 0x2e2e033806d001d 0xc725c6c7410b31 0x66c1454b8f8432) (w 0x2e4e0e881769723 0x2e561a680c30881 0xe0a5cbc2bf0c89 0x3da5ccc54107c2)) (q (w 0x141a5cdc0070d8a 0x25fa5cec15d0802 0xba418b4b9f82b2 0x2e8e07382889743) (w 0x7525d2c58710f1 0x756347883f05aa 0x1a64139c60304e5 0x2ea630a8986974f))) (q (q (w 0x194a5d5c6950ca5 0x8d45094bad8aee 0x8d650582d114a2 0x6a2505c343150d) (w 0x158459041a98c32 0x2ebe1a18390950f 0x2b6a5d8c55f0a45 0x168c52883310b8e)) (q (w 0x1a144c345c7930e 0x8d634b82349767 0x14e25dac3ff0a0d 0xcca5dbc58906ca) (w 0x2eee5128bb9907e 0x2ef6351870906a1 0x20d25dfc60904d9 0xa240c789f593ea)))) (q (q (q (w 0x2f0650782e101ce 0x28aa5e1c369106e 0x292c5314a2b8416 0x171a5e2c2490c1e) (w 0xd0c5404bc79662 0x16a452a8a149503 0x74456e41a7834e 0x3ac07786b294ab)) (q (w 0x1c7c1cc8a6715bb 0x7660ec83309793 0xd8c1e8c3d107ad 0x1b4c38f43d78b1a) (w 0x2f361cd84cc9797 0x19e433b8a2b1245 0xd0c2934bcf8602 0x2f4e344867697a3))) (q (q (w 0x27625eac4c70cb1 0x5a453949d980be 0x1294269850494e7 0xb0c574831c97af) (w 0x1234249843c95d3 0x2f6e0a9850897b3 0x54c5eec0bd023d 0x2f860af811e97bf)) (q (w 0x2e7a494c9290cd1 0x60c1344be389b2 0x2f9e2ce867297cb 0x13bc33c4be98c22) (w 0x18bc16c865497d7 0x5e25f6c57f0bfe 0xafc18b4bef8da6 0x2fce2fe826c97e3))))) (q (q (q (q (w 0x48a5fac2e91095 0x2db433b4bf780be 0x2fe63058b6d8ce6 0x982446c4d91119) (w 0x17fc5d64bfb857a 0x2ff60a88316975b 0x22124cdc23d1335 0x10c40554bff8b0e)) (q (w 0x300607f80cf049a 0x233a601c1fd0b95 0x1a6445348cf89ce 0x28662ff8a18914f) (w 0x127a602c2e90629 0x19e224fc4e90c6a 0x249a1edc3db07ba 0xba413e49278586))) (q (q (w 0x3026078823d180f 0x302e10e84030b81 0xc5a606c23d10b1 0xf6c2e54c0f82b2) (w 0x304634a889e87b7 0x194a609c61b0525 0x17fc31785770d02 0x305e0f98598982b)) (q (w 0x2c6260cc18f0a79 0xa2258cc5230942 0x1a0c4294c1b85fa 0x68c1474c1d898e) (w 0x364304826e983f 0x308e11d82609843 0x9ba0ecc1d9110d 0x9ba612c2490c0e)))) (q (q (q (w 0x309e3038183019e 0x3092597c4ef165d 0x213c13f4c258306 0x60c125826a9853) (w 0x225611188949857 0x1152616c6190515 0x12341cc4c2f8836 0x18644844c31875e)) (q (w 0xbb417786c69213 0x14f40f981969867 0x15842914c358a72 0x190c1d5838e986f) (w 0x1d4a61cc56707f2 0x57c3b44c3b82c2 0x2e406686b2987b 0x259e2588966987f))) (q (q (w 0x1ad2620c1e30125 0x233a35ac42d01a6 0x2ea2467c4c3085e 0x213c13e4ba98602) (w 0x70a622c0f11887 0x195c32981e10542 0x5c3598c30988f 0x97c32382610c8a)) (q (w 0x9c00e81b49893 0x9e39b8260803b 0x191a39bc62311c1 0x6c5cd48e18592) (w 0x984132823d0482 0x2fbc3744c4b8872 0x31360e8864897df 0x313e10683e90b5d)))))) (q (q (q (q (q (w 0x31361648c4d04bd 0x3d413f803d08a9 0xba426c88d698a3 0x315620d8a1e98a7) (w 0x28a62bc0d50315 0xbec5c840a38552 0x182406d8a6c8553 0x228608488a094db)) (q (w 0x43262cc56114f9 0xa2c15581a1014a 0x317638a874298b7 0x195243dc87b08a5) (w 0x261a62fc4c90b02 0x196a630c59d0c22 0xc74250855f055a 0x10140b085090b86))) (q (q (w 0xeb41c74c63843a 0x1614268867898cb 0x19f42f7845c98cf 0x188c26c866698d3) (w 0x31b625c850898d7 0x1172637c4010a11 0xb3c6154c7181ce 0x53c0924c2b8c0e)) (q (w 0x258c41f89f898e7 0x16624fccbbb144a 0x1a409748e991d2 0x31d62c285bc9777) (w 0xd563028355088d 0x1212302c24f0515 0x2b0a039c12f00e6 0x58c19b4ac3895e)))) (q (q (q (w 0x31e62d18a5098ef 0x247263dc6290bb1 0x173c47e491d89b2 0x2eca63ecb1b078e) (w 0x19da63fc61505fa 0x17ec5a94c818c42 0x2fb63428bec96a7 0x2f4a630c68118c1)) (q (w 0x180c4534bd38c16 0x228630d88a0914f 0x2baa3a5c62f0e95 0x18bc5b84aeb8976) (w 0x22c634288b096e3 0x2d02545c5db1515 0x184c5b74b418c2a 0x27e634689f896df))) (q (q (w 0x69a598c68d1661 0x1a6453941a78c32 0x2d363018b4c94e7 0x2ce258ec1c71639) (w 0x86c5b54b398c36 0xf5e26f83d696d7 0x2c8a5e7c615179d 0x1a345e34b238c22)) (q (w 0x171e34285c6978f 0x105620b839b0829 0x386070800b01c9 0x39627b839f09f1) (w 0x2dc220bc24d184d 0xc0c0d344f78cfe 0x13e625d8b34834f 0xf5a59ac4d91069))))) (q (q (q (q (w 0x180c5e343d787e2 0x2f1e0bd8afe96e3 0x309e25184af0731 0x160255cc0bb1571) (w 0x5d413143c38786 0x321634188ee9907 0x1152643c3bb0cb1 0xda4644c42301d6)) (q (w 0x1abc2c786ec9917 0x1744120823f0cce 0x32362b2852104c6 0x882647c0d511b5) (w 0xa5c13d4c918dea 0x240429d4297852a 0x3a480c1ed03d6 0xda429c4c9380d2))) (q (q (w 0x48264bc515192b 0x18542fc4c9981e2 0xb6c32c4c9b8c5e 0x13241d04c9d8af6) (w 0x10f2650c4c3193f 0xd40cb4ca38ba6 0x329e0758452994b 0x3ac654c36f11e1)) (q (w 0x138a655c83908a2 0x148a656c6fb0e5a 0x174c19f8caf8ac6 0x184c217845c9963) (w 0x12ec4a1843a9967 0x32de0f9859a996b 0xd8c48683c90725 0xbc1e0807a9973)))) (q (q (q (w 0xda41c7407b8886 0x1e343c487930783 0x81c2ae85cb07da 0xd5c2c18963033e) (w 0x1ec223833b06b6 0x58c194832d036a 0xb5c16a806f0c12 0x11e406c818104d2)) (q (w 0x11ec2328a6d0bee 0xd5e0ab850880f7 0x6d2221c4b90802 0x258c44a8583840e) (w 0x29b41248a349977 0x1bc232807b025e 0x133c223407b81b2 0x6d411c855c899f))) (q (q (w 0x3c025804d0a86 0x177c2f5824d1976 0x136167860904de 0x1e6a51ac35f088d) (w 0x26f43c64cbb906e 0x32ee65d8798997b 0x316265fc4b90c91 0x1e643c887950972)) (q (w 0x12e44fc89ac98b3 0x5c462c8799055a 0x11e403d80d9009a 0x4a409382d708f6) (w 0x12c44a81b4809b 0x13420b8183001e 0x136167807b0252 0xca40da819d12c5))))))) (q (q (q (q (q (q (w 0x4a60078069025e 0x1ec06c84170306 0x9340944417809a 0x1ec06c860904de) (w 0xb5c5af87988253 0x330e33a8cc1997a 0x1442a083e106fd 0x3c0ce8cc3041a)) (q (w 0x1422a0c5e90bde 0x330e10685a506fe 0x13d41ce84991469 0x331433c8cc0998b) (w 0x1574661820f010a 0x1e52042c19d0c12 0x152462c4cc1976a 0x11e42a0800f010a))) (q (q (w 0x5c416b847b08ca 0xb3c03d889512c6 0xc7c0a684170252 0x364026812f065a) (w 0xe7424d8a34810b 0x4a621686b5026e 0x1ec06c8609010a 0x105c02682cf08f2)) (q (w 0x4a63048128810b 0x1d92196c35f099d 0x4a4007442d8972 0x13420b808500d2) (w 0x11e403d80d9059e 0x9340ce800e809b 0x21630480d904da 0x32f4094c5a90cf9)))) (q (q (q (w 0x141465e883f09a2 0x43c1058a06882f 0x1a72087c12f065e 0xe6c32d8cc50252) (w 0x1284223835f0776 0x43c0a68327082e 0x88c04281b30aba 0x11ec232847900f6)) (q (w 0x17c42f588bb17ca 0x9b412685f70bea 0x134134817b0c12 0x9b412581c301b2) (w 0x364026826902f6 0x225419c40858c12 0x12844548cba821f 0xb8441f8cbd0a0a))) (q (q (w 0x43c0a688950662 0x5ec136824b0be2 0x182406c804d04d2 0x32ea042c08508ca) (w 0x11943468cbd0d2e 0x4a611c832f05c2 0x141c20084b90fd5 0x5340b18505085a)) (q (w 0x1a5c3468cbd0252 0x134042846508f2 0xe6c1cf832c8253 0xc9e007805106fe) (w 0x22a42508cbd0a09 0x20fc1048549064e 0x24d40a68127025a 0x70c09481f50662))))) (q (q (q (q (w 0x92c0bd80850472 0x9a42f885f7049a 0x18240268be504da 0x119423c807b01b2) (w 0x23e44fe404d8f1e 0x2160ab875280f7 0x49e30889e10a85 0x4a620284010fcd)) (q (w 0xc9e30984ed08b9 0xcb624784930a05 0xdfe0f481f30b81 0x2a8220bc1a31429) (w 0x10b62de85c10396 0x3e2247c15b171d 0x126e13e827b0072 0x133e31484dd0ccd))) (q (q (w 0xdd22a0c84d0cd1 0x137c36348f98e32 0x8fc32e493589ba 0x27862bf86528cbb) (w 0x281e28383a70a09 0x1fda5c7c49909e9 0x66262cc77b08f6 0x65a65dc6af0dc2)) (q (w 0x1b1a661c6af0dc2 0x1f7a10cc4090432 0x1a8c35b4cc587fe 0x1abc36a4cc780c6) (w 0x1ba436e81969993 0x33361ff85c09997 0x2f42667c4d90cd9 0x5645af4cd18a2a)))) (q (q (q (w 0x1a1459883d499a7 0x12641d04b3185ae 0x335e1ff8a5e99ab 0x33660c982ef1205) (w 0x13321dcc3b9190d 0x321e32a86590c62 0x194a63ccc791765 0x336e31789870bb6)) (q (w 0x29363bd8a4d0edd 0x97c1308017108d 0x199c1e485bc99bb 0x9742944cdf8b1a) (w 0x1142670c343087e 0xb72671c4df06c6 0x97a672c1bd0382 0x134c38f4ce782e6))) (q (q (w 0x66c4854ce989ae 0x2662485c2890e9a 0x19f2675c4bf0196 0xaf44d54ced8602) (w 0x33c619e88f099df 0x271c21d80c9016e 0x33ce1b583630836 0x9f260fc619183d)) (q (w 0x150a67ac23d01e2 0x1c541ba4cf78346 0x41414747158e3e 0x33ee062812099f3) (w 0x325267ec5690d8d 0x19941404cff8baa 0x340e30886749a03 0x23e2682c0f11851)))))) (q (q (q (q (q (w 0x175c4bd48f98d66 0x108c2ec4d0784fe 0x342e07984529a13 0x1422686c6111765) (w 0xf244784d0f8942 0x340e1708d029a23 0x25ea689c97704f5 0xa2a68ac0f11566)) (q (w 0x5c0bb4d178492 0x7340e985249a33 0x347608282889a37 0x347e15782bb0ddd) (w 0xa2a690c8411069 0x1a9c4494d238bc6 0xb8407382929127 0x27d61b489f49a4b))) (q (q (w 0x28361b880f51419 0x1ba2693c15f0635 0x9aa694c1770da6 0x2e8a695c5db0bd6) (w 0x13c1c14ba385c2 0x34be2c586c69a5b 0x2ed2698c6230c89 0xba45ff4d3389b2)) (q (w 0x34de35786e09a6b 0x5c41324d39986a 0x20d42e98c949a77 0xffc26c85029a7b) (w 0x35060628a8c9a7f 0x350e2b285630d8d 0x10fa024c0490705 0x2c45c34d458686)))) (q (q (q (w 0x3526074811e9a8f 0x2f0a6a5c4b11415 0x2e4c2914bc389b2 0x8fc12f4b938a4e) (w 0x136c2c986669a9b 0x3141a18a8c9a9f 0x354e26e88f09aa3 0xd0c5a2c4a91689)) (q (w 0x108426e84509aab 0x90454f4d5786d2 0x1c9e393840a9ab3 0xfdc1ca83ab0a11) (w 0xcfc58885089ab7 0x15c37a4b1187ee 0x2cb237ac22100ba 0x7cc3774d5d85ca))) (q (q (w 0x189424686429abf 0x20e408988549ac3 0x141c2528a949ac7 0xadc3224d658a0a) (w 0xab432c4d678c4e 0x35ae0e486c69ad3 0x30da6b6cc1f0705 0xc526b7c5150686)) (q (w 0x72c2de4d718436 0x2fc26bac5c11ae7 0x12bc2844bf182be 0xdc01a8d069aef) (w 0x1b9436d4d0781e2 0x35ee24780629af3 0x159c32183a70b79 0xf241e6838e9afb))))) (q (q (q (q (w 0x35e66bc81989aff 0x360617582e50dd9 0x32d24fdc9fb1095 0xf3c1cc4cb58836) (w 0x36162e6853a9b07 0x2d726c3c58713b6 0x6545064b5d896a 0x7bc0fb853a941b)) (q (w 0x2a7654e849a9b13 0x21c26c5c1d30b85 0x175c48b48718686 0x35b422e4d8d99de) (w 0x363e06686a89adb 0x17026c8c4ab0df5 0x29aa6c9c3d30792 0xb046c04d9582b6))) (q (q (w 0xc6c09f83149b2f 0x27b616289ec9b33 0x2a3a6cdc0f50d65 0xdc422a4d9d8d06) (w 0x21e26cfcadd0d66 0x56c0314da1879e 0x2b8e30c8ae29b47 0x191a6d2c1510249)) (q (w 0x19126d3c4a90c4a 0xac06f4da98ade 0x18a015caf915fe 0xe6435d8dab829e) (w 0xeac1a1834d1a0e 0x10fc4248c9917b2 0x106c4bd83cd087a 0x19126d6c0f11072)))) (q (q (q (w 0xba43344daf8c4e 0x31d663a867c9b63 0x36ce00a838b1779 0xf3400a838b14bd) (w 0x4926dac4550242 0x2f646da4db7802a 0x10f421f83ab1072 0x14dc1404db98836)) (q (w 0x8742e14dbb8a82 0x186430a88269b7b 0x5141324dbf851e 0x370e0fb82f09b83) (w 0xe62123c6af048d 0x3ac56e8bbd06c6 0x57c2844dc581de 0xaec0b982649b8f))) (q (q (w 0x19b42488d829b93 0x360e3578d810cd6 0x3141a68dc915ba 0x372e07780eb0756) (w 0x48408f80371b45 0x368e35d8add08aa 0x48408f80371b55 0xe6435d8add08aa)) (q (w 0x2f6421e83ab09be 0x31421f8343069a 0xb0c6d44dab8836 0x37363178bac9b53) (w 0x373e1a2836311e1 0x374616b86990671 0x1a7a6c1c6b31b05 0xa642ec4dd38b92))))))))) (q (q (q (q (q (q (q (q (w 0x361c51b88b89bab 0x1884593828c9baf 0xbec0e14b278bca 0x376614682fb85ee) (w 0x1964583855f1655 0x12ac25e88f0960f 0x9244684b2b8192 0x37763e288331bb7)) (q (w 0x16f20b2c1650ea5 0xe626efc3c7079e 0x18a41cc4de1867a 0x19b433583cf1bc7) (w 0x379e0648b9a9bcb 0xa543354de98132 0x37343e04deb8c56 0xa4a6f6c7c71282))) (q (q (w 0xebc2ba42938c2a 0x12ec254871e9bdf 0x37ce15b8d4c9be3 0x10f421f83ab1779) (w 0x124414c862c9beb 0x12466f0843a8533 0x1e526f0c3ad0c91 0x33ca6e6c7991b9a)) (q (w 0x2be43e34cf38c4a 0x2a3a6fbc8330f62 0x1f042bf86150602 0x17fc3178bad0ca6) (w 0xab469d8a609bf3 0xd42530c577113e 0xdac6e74d3b8726 0x2b8c3c94dfb867a)))) (q (q (q (w 0x1f3a571c6810f0a 0x170a6fec6950d2e 0x37fe54a8399075a 0x2afa700c3ad1541) (w 0x1f44701c61505fa 0x1a6440a4e058f7a 0x1a1434187ce9c0f 0x382470387da9c13)) (q (w 0x276079809c9c0f 0x19da705c0f308a9 0x1152706c61505fa 0xe6436283cd01ee) (w 0x33420d8c3f000e 0x236c51f40078172 0x9240c5896f187f 0x20743e288330c0e))) (q (q (w 0x3832707c7af0efe 0x1ec43ce879f0c5e 0x384e05b8b2a9c23 0x1ec43cf86851c21) (w 0x18442d48c849c23 0x2a8e0798aa29c2b 0x9ca70bc0110729 0x1e0440a87db02ce)) (q (w 0x75419942739c0e 0x50418b4e1982ce 0x9cc3d84e1b8292 0xe641d2850884e7) (w 0x387600c86b302b2 0x2e6a6eac2431ba9 0x258c1344e1f8132 0xcdc10089629c43))))) (q (q (q (q (w 0x386634781671c32 0x19e2711c8650ed1 0x288a0eac1d51c32 0x8441974a238d36) (w 0x389617386ec9c33 0x29f44f8c9f10c91 0x147631e851c9c4f 0x32b231eca2b19d9)) (q (w 0x384c21f4e299866 0x33b451588f29c57 0x1854317896f04da 0x1eec40a8e2d8492) (w 0x185459f4e2f8c06 0x2cfe341862f10d6 0x2b2c32481cd02ed 0x168c4b14e318ac2))) (q (q (w 0x106c05f843c9c67 0x1a344084e358ed2 0xdc43544e378d1e 0x1c7c22a80c9016e) (w 0x38e620d8aeb087a 0x10f471dc0c50f05 0x10f271ec41b0ed2 0x15643c44e3f818a)) (q (w 0x352c721c7951c83 0x38c43cc4e458f32 0xd341a48ce90da6 0x95c20d8e450876) (w 0x388c4fc87949c63 0x15847134e458222 0x391672287991c4f 0x3914723c0ad10a9)))) (q (q (q (w 0x3142718ce351c62 0x32c3c14e45847a 0x38c642a8e311c93 0x1e1a725c92d0f11) (w 0xcc2718c79b1c62 0xb5441f4e339c66 0x393e19b83391c9b 0x88c11689631771)) (q (w 0x2b0c66b4bb99c9e 0x15443c84cd78a12 0x39463478bb89c9f 0x1e02729c0bf0ed1) (w 0x38ec3b44e55817e 0xce4116883e9c77 0x157c63a4e578666 0x14bc19085eb0be2))) (q (q (w 0x181c5f285df04de 0x14045dc87910306 0xcec00c8cd7029a 0x106c26b84d30876) (w 0x75263ac0ad09a2 0x1cca0eac68f02ce 0x177c156843b0676 0x204c0c1860717ca)) (q (w 0x75420d8c75101a 0x1e520eac4d1015a 0x38d472481d51c9e 0xab439941d59c62) (w 0x60c3038be50bbe 0x31d601983928e67 0x1e1c42a81d50f35 0x22c4125889483ab)))))) (q (q (q (q (q (w 0x180c16b826904da 0x20fc44a83369163 0x1a1472b82d905a2 0x22c272cc8c71c63) (w 0x32c42a4e5b9c8e 0x75472d87831cbb 0x2b406582729cb7 0x18cc62f42738222)) (q (w 0x1c9444a88b71856 0xb5c6e881f50446 0xbdc44a47258c06 0x284a45bc3390666) (w 0x22dc1688a51112a 0x26f4139843c9427 0x75420d8e351cb6 0x292445d41d58f0e))) (q (q (w 0x92c18242738c06 0x3143b54c5f8bd6 0x93c62d4dd18f3a 0x316e30a890b0386) (w 0xc6c35480f515cd 0x1bb272dc2e71546 0x396c72fcacf15d2 0x398e5768c349cc3)) (q (w 0x1b4c732c52102f1 0x1744674825f189a 0xafc3248647075a 0xc740f583169ccf) (w 0xafc3244e5f9cbe 0x39ae3ce87c51cd3 0x32d4324830f1099 0x1acc01b84549cdb)))) (q (q (q (w 0x57c0598add0246 0x1ccc3bb4e6f8836 0xd241d28dc70efe 0x39bc3b44dc78676) (w 0x134c26b8dc70732 0x106c21d8019015a 0x1e626e3c1d510aa 0x106c21d80191cc2)) (q (w 0x1c6c3c2815910aa 0x75426984d719d2 0x1f1439987bc9cc3 0x10ec1d68e6c8e67) (w 0x15543f54e6d8836 0x1ccc7368e6f903a 0x14240a6807301ce 0x39841a483a5067a))) (q (q (w 0x13ec30f8449086a 0x10ec19d8855015a 0x371e6e3841b03aa 0x390a730c5590f29) (w 0x1e643c8892d1c4e 0x2b420d8dc7184a 0x174412f4dc790aa 0x1e0c73387989cdb)) (q (w 0x106c21d80191b8e 0x1da26e3c1d510aa 0xf343c28e6792f6 0x39c620d8dc7195a) (w 0x754739c2c50c8d 0x39c63cc8e71092a 0x389c4a085590f81 0x215405687330a36))))) (q (q (q (q (w 0x1cce20d843b0676 0x32e423f80710eb1 0x5340308073025e 0x1abc35b8e5f02aa) (w 0x26407a82c50d46 0x10d41e6845501ce 0x64056861f0892 0x44442a841b0876)) (q (w 0x32b41628da68d6f 0x371c0ea87330d6e 0x192235bce710f32 0x106c21d83ad058a) (w 0xcf41a48e6f0e67 0x75435b841b0876 0x106c1e68e668d6f 0x14e42a287be9cbf))) (q (q (w 0x32b43de83cd07a6 0x17442e6825f0a42 0x39ac15f86471b4e 0x1adc21d8dc70f3a) (w 0x3372733c41b03aa 0xafc626825f0a42 0x2e4722823d1cd2 0x1e0c20d843b087a)) (q (w 0x1ccc0ea86b71cce 0x14d40cc473383aa 0xabc15d86ec9ccf 0x1ccc06587ae9cd7) (w 0x1ade20d86b7087a 0x203a399c5590ef5 0x39be40885491c72 0x15642a68e391041)))) (q (q (q (w 0x1d2c5f387e49ce3 0x39c43f3868b1c72 0x13441e6844f1cde 0x106c4968dc70616) (w 0x75442a80ad1c4e 0x20825f3c6b70c2a 0x63c52087e50ab2 0x11540738c1f11a2)) (q (w 0x106c496824917ce 0x215405686b71c4e 0x1fb42ac882c91a3 0x106c4968e2711a2) (w 0x30943c88855015a 0x234635b8855015a 0x75446884951ce5 0x191a5f3ce3d11a3))) (q (q (w 0x38e62908e279cda 0x238a71ece69057e 0x24ec2ac87ad058a 0x1e0a49dce3d0a36) (w 0x1c3469d4e3d91a2 0x5e422a86d50066 0x313412f83cd0792 0x369c00385d1195a)) (q (w 0x39a415f83ad0c8e 0x2f9c088893b1c7a 0x215421d801911a2 0x9d46e381d50836) (w 0x311a003c7990d6e 0x2a3c2d485a7193e 0x1a0c3178611190a 0x23462be83a08d6f))))))) (q (q (q (q (q (q (w 0xab40b889d70639 0x1754121826d04de 0x396c70e8c510476 0x1c3018159016e) (w 0x135c42a8019015a 0x10ec1a48ce909a6 0x24ee3c2841b03aa 0x3d452f836b08a9)) (q (w 0x2dc2848e1d074a 0x56466b4a5f82b2 0x297c3de85510f82 0x215421d80191276) (w 0x75420d84d709a6 0x24ee71a83431106 0x10ea52fc5150a4d 0x9ba49dc41b1276))) (q (q (w 0x2f9e0c1860318be 0x2f9c2ef864d0a5d 0x1e44301818317ca 0x2b4268879b0616) (w 0x24ec21e843b0676 0x75600381d50836 0x177e31786150c79 0x9b44b788f3197a)) (q (w 0x13442248855015a 0x9ca31ec2490c06 0x391c13a8e2f0d06 0x207c49688808c9b) (w 0x1934723841b184a 0x134471a81d50c7a 0x153c3ca4007800e 0x392421e41d58f12)))) (q (q (q (w 0x19e2003c41b000e 0x311c2de854f8b0a 0x194c67283ed0abe 0x1a0c317888f0a22) (w 0x193657187948c7b 0x1e22440c54d0f25 0x21a43c3493b8aaa 0x2f9e3018e2c95c7)) (q (w 0x32b266bc4b3000d 0x12343c284bd1cbe 0x1e22672ccd7000e 0x11fc09780531972) (w 0x9e45358dcc9973 0x1e4c42e853f0f22 0xb4c182861108aa 0x1e1c3018683111e))) (q (q (w 0x5340b381650f32 0x39443ec4d3b8836 0x39c65c4ae395c6 0x32e620d83cd08aa) (w 0xc141d085e9093d 0x14441da82d30266 0x180c34186530cae 0x32e406787990c5e)) (q (w 0x1e3c69d8ae30616 0x32b41e283cd07a6 0x13443c284bf097a 0x335c003848d0942) (w 0xacc18b4ae399ca 0x339666b878e9973 0x30fe0bd8181187d 0x307c0c7853f0f25))))) (q (q (q (q (w 0xf4c61780e7051e 0x12ec2468cad079a 0x30be1248615000e 0x30ba69dc3011721) (w 0x1e62617cae319ae 0x12846728c2f167e 0x1e0c57184d1000e 0x22be08088ae95c7)) (q (w 0x8c611382310385 0x36e259fc2571c75 0x1e12617cdad01e2 0x18bc34187871c1a) (w 0x380c3c34cd78f32 0x371e3c287991b5b 0x1dc109c2130e9d 0x4c40a581cf004e))) (q (q (w 0x6c35486bd0d96 0xaf40a8865d04ca 0x115407780eb1b8e 0x1da421f8cad079a) (w 0x13ec24684d10836 0x12fc57180cb19ca 0x1f4a03bc007097a 0x134466b46bd8a8a)) (q (w 0x1b2e6728007097e 0x14e41708a6b0c99 0x1a0c1e683d3151e 0x1e6465681650c2a) (w 0x53427d84d10f0a 0x12343658cef0baa 0x12fc571807719ca 0x1f120b2c007097a)))) (q (q (q (w 0x18f2326c7b31c62 0x11fc6f689410bfe 0x18f618587c50d06 0x14e40738c1f0f25) (w 0x32b41e683d308aa 0x33bc11d85d50c7a 0x12f40b286cb128a 0x134420d8077097e)) (q (w 0x95c003848d0942 0x1de67284fb15c6 0x5e20b2ce670bb1 0x18b436785d90a3e) (w 0xb1c04e86b30d46 0x10fc00d82b5027a 0x32c25f889704c2 0x2b8c03b8e45047a))) (q (q (w 0x1e003848d0836 0x1de3038183128d 0x30d2003c0070f35 0x39c41c409d8a2a) (w 0x18b67188786827b 0x18f60738a470f0d 0x6401d8d631735 0x26421d84510a0a)) (q (w 0x12cc20d883910aa 0x8b462d46cb800e 0x29ae17e83310446 0x20e2571c0cd1c3d) (w 0x335e3b48c5b81e2 0xcc2365c0070d96 0x185417e823918f2 0x358e36d809c99cb)))))) (q (q (q (q (q (w 0x2b4282814d00e5 0x187c224843510aa 0xf9427a4dc789f6 0x242a6e6ca8f130e) (w 0x39c6e3490b8602 0x17626e3c4b31072 0xa66359851f0532 0x1b2e0038dc70d95)) (q (w 0x98c1308c830531 0x5ec4a34299887e 0x114401d8ae29bdb 0x387605f876a9c1b) (w 0x20e43c2863d0f05 0x18f60038cd7000e 0x3882716c1671ca1 0x30fe50a819b187e))) (q (q (w 0x21540568e5100e5 0x219430f8449086a 0x388641c80e70f0e 0x21a471684bf1025) (w 0x16a44c34e2d8942 0x388471687869c5f 0x388600386cb0c7a 0x191c2288cf30f41)) (q (w 0xab425f841b08fe 0x396434787af1cae 0x3884463879f0f4e 0x18f636580070c7a) (w 0x387a18ccaef0631 0x64228803b017e 0x215420d843b0f4f 0x1e62463c0071072)))) (q (q (q (w 0x12fc3c2890b10d6 0x12843c7883901ce 0x1e0c3658007118e 0x37a2435c00719ae) (w 0x231e20d843d0222 0xb9c6cc81e904f5 0x2ef42b786e9118e 0xeb42e886251b9e)) (q (w 0xb1435486490c8e 0x10ec56780990192 0x106c228803b087a 0x15243c948c79072) (w 0x231e25f88c6977b 0x33ce341868b1055 0x36663c4892d0f21 0xda46f4c5451049))) (q (q (w 0x1e4a70fc67b0fd6 0x38b61b48e218a8a 0x11fc20d87891b32 0x21ac20d878f08a2) (w 0x209271ac0070d96 0x1fac0c781a31486 0x4443e28e0f1bba 0x1a0c13987849c1f)) (q (w 0x20e4073847f1c1e 0x1b2c31e88c70f1e 0x3772707c86b000e 0x11426eec7c514e2) (w 0x6d40ff805106c2 0x23cc0078069033a 0x3774301888f04ce 0x39c70780cf01aa))))) (q (q (q (q (w 0x1e3c250841b1072 0x18f443588c71c6a 0x38aa028c0070d96 0x12f425583631b9e) (w 0x7fe20d847f0f12 0x170c31ec2110369 0x3d40ff8450918f 0x1e3c028883901e6)) (q (w 0x1c365886b0836 0x37ec71540519c6a 0x7fe255841b06c6 0x37d2028c0510f05) (w 0x1514406486b8036 0x1b2c3c74dcf901e 0x98c14c886a9bbb 0x339a435c43f087a))) (q (q (w 0x2abc4554e0f8576 0x142715c0e70f0e 0x8ec43549c99392 0xec0758e2b03fe) (w 0x29aa435c41b087a 0x1dfc347862f05b2 0x1e14485886b0eda 0x272407380cb0892)) (q (w 0x1446ee80071072 0x335c003841b08a2 0x314571486b800e 0x106c571c4510076) (w 0x38d602880071072 0x1ae4376821300c5 0x36cc35386af1b92 0x8fc13281250036)))) (q (q (q (w 0x33bc15e81ff02a2 0x37a66f4867a8427 0x84a71dc5450f21 0x10fc1d5876901d6) (w 0x114401d8e35087a 0x14443588390836 0x84e0038cd7000e 0xcda435c0cb00a1)) (q (w 0x38d634782fd045a 0x27a425085ff13c1 0x242c23f89e1887a 0x1f643178e09027a) (w 0x38f620d81670f66 0x18bc704838713c1 0x242c71a87d910fe 0x38f4326883901ce))) (q (q (w 0xa64423464d8836 0x10f421f801b039a 0x20e4079889704c2 0x2724326823d1c8a) (w 0x1b2c003841b10d6 0xa661098ddd00a2 0x444326c2bd1895 0x10fc21e86cb8076)) (q (w 0x1c41c84510836 0xa6420d886b0426 0x2942003c79b00a2 0x307a028c8b703f6) (w 0x85418d41fb8492 0x7bc0cc421385ce 0x2b741e383988533 0x30c2838aab140e)))))))) (q (q (q (q (q (q (q (w 0x20e43b484d90226 0x106c00388fd09b2 0x21fe2af852490d7 0x21ae20d886b0d49) (w 0x3a45bc9d10ed1 0x388c5d349c9813e 0x2b405f87750efe 0x274405f876c93a3)) (q (w 0x2786424878493a3 0x534711879915f2 0x1c9634c87249bbb 0x204a704c7750efe) (w 0x1e6271ac7bb15f2 0x38246178e35174e 0x39045454ba79bba 0x1e443c9869919a2))) (q (q (w 0x27c0fd8dd90f1e 0x2f1c015807702e2 0xb5c21a824915fe 0x534711879913c2) (w 0x30be392879893c3 0x2e9c4f08ddd8f1e 0x1e1c43588b713a2 0xbbc0b2486b8f06)) (q (w 0x59613e827f0cc6 0x14742ec85330e41 0x199c6f58daf0536 0x14cc38a429b8c46) (w 0x370a28ecdfb0bb2 0x199c1e7871b0e06 0x1472299c41b08a2 0xa6c29980f304ee)))) (q (q (q (w 0x199c01d83cf0e36 0x12ec254843f08a2 0x188c41b88551072 0x22a213bc0070836) (w 0x147630182d71412 0x3662299c0530369 0x2f943c7847f097e 0xab44f747218836)) (q (w 0x1c26c8721116f 0x13644328ddc8e43 0x1242390c721000e 0x1c82248ce130d66) (w 0x1e3a390c9c7015a 0x30ba4e8c00709b2 0x1c8400384d910ca 0x1242390c86b13a2))) (q (q (w 0x1e1a248c0c9016e 0x2192390c7830e42 0x2746390886b1b8e 0x22dc13481af065d) (w 0x20e417080e7025e 0x1c844e88007106e 0x4f403948b790d6 0x30bc30f8449086a)) (q (w 0x21ac39089d1116e 0x22de6e3878e80e7 0x10fc228847f1c3d 0x11fe45b87250836) (w 0x6760ce80690369 0x1cc056827708fd 0x1e1c390886b13a2 0x15440c640738f06))))) (q (q (q (q (w 0x7fc21d4277836a 0x1a9c38b834b06ea 0x66436d86e10df6 0xa0429b81f3007a) (w 0x7fe20d84550a82 0xd1421f80110721 0x1c861a28cf088ff 0x165c21f83f91c2d)) (q (w 0x1c5c3a3834b06ea 0x1b8437186fb0d4e 0x14dc0f981990db6 0x19b46898629079e) (w 0xec174888b01e6 0x1c41c841b08a2 0x10e41a68da28697 0x30c359486b8836))) (q (q (w 0x21ac6da488b8166 0x22de1a18db890d7 0xe624e8c5550f79 0x10fc42a83ab10d6) (w 0x106c00384df09ba 0x1da4729843f116e 0x1ed2435c0730836 0x5446db48b793a2)) (q (w 0x1c841d583991b46 0x1e424e8c855087e 0x2fc4e849e1984a 0x21ac3b480eb01de) (w 0x137c26e80730836 0x13740ff486b800e 0x1c1748aa309be 0x27462a2877683ff)))) (q (q (q (w 0x163c3344a098ef2 0x11540198390974f 0x10e4709888306d6 0x1c26f84d90836) (w 0x27843c24be590d6 0x2f9421d89e18686 0x1c26c88830836 0x27844414be590d6)) (q (w 0x136420d8be5087e 0x6d25f2c86b000e 0x22bc0d088f303fa 0x3c0c1807700d2) (w 0x35406787990f22 0x212c1758196915f 0x30d42c385cd0a7e 0x1f042a287bf06d2))) (q (q (w 0x250400780310aa2 0x33c1c38343115e 0x106c056843f01aa 0x1b844e38883115f) (w 0x215421f83ab0e36 0x1cc20d8be5015a 0x1c26f84dd09b2 0x124421f4be590d6)) (q (w 0xba4551841b0e42 0x220c07a8073000e 0x137c4358be503fe 0x1c03984d909ba) (w 0x114401d8de683ff 0x44420d88390132 0x278421f449183fe 0x1b6a248c41b0922)))))) (q (q (q (q (q (w 0x338c4e388af1b22 0x2b421f88550756 0x1cc24880070836 0x12445f188828923) (w 0x1de2248c00700e6 0x2caa435c76b03f6 0xec21f843b0132 0x106c67184511072)) (q (w 0x1c7463d48af800e 0xd0c6fd8add048e 0x21ac45780eb068a 0xec0738b0d06d2) (w 0x7fc41c841b08a2 0x91e248800700e6 0x124420d8e53087d 0x20e420d87a690d7))) (q (q (w 0x23ca3d3c1ff10d6 0x36943b448af9186 0x35ec6d249e1802a 0x360c5cd86b90582) (w 0x106c228803b0d4e 0x2a8c24889e09547 0x91c3d388550756 0x1c03981ff1072)) (q (w 0x3ac3b4424790d6 0x7fc2488839048e 0x1e0c03981ff0696 0x1cc20d894480e7) (w 0x2044432823483ff 0xc52123c7cf1026 0x26c46c086690b6e 0xd2e31182bf0c8a)))) (q (q (q (w 0x124634a840d0a21 0x19941c985bf0815 0x52c18a803302aa 0x7440e381cf08aa) (w 0x5e43908dfb0262 0x33bc1328241047e 0x1364039841b057a 0x1b3437d87290872)) (q (w 0xeac1cc86d70dfa 0xd1400384df09ba 0x1a543ec41318686 0x287c710414b8d36) (w 0x219434c805101ce 0xd0c09887910f0e 0x12fc3cc84d90836 0x2b5c18a4131800e))) (q (q (w 0x1364098888282ab 0x1cc72e81ff000e 0x1e1400384d90f1e 0x74400d8e648263) (w 0x73e15f864504ca 0x1da2205c58f0b7d 0x37044ca46cd9c7e 0x36e456e80150036)) (q (w 0xe6421c80731b56 0x1c26f84dd0756 0x4c40ffc1ff0ed2 0x1e9c20d86cc8f4f) (w 0x37c2098c0730262 0x10ec05c80cd0d52 0x73c17846cd887e 0x1c6c36986ff0536))))) (q (q (q (q (w 0x10e42548df10df6 0x1b340fb8623196a 0x114401d8879079e 0x33449841cf8836) (w 0x10f44708deb0172 0xec0fb81cf11ca 0x20dc41c845110f2 0x1cc003841b0c46)) (q (w 0xec5cd41cf8262 0x20e4571843e8537 0x1b3609880730836 0xeac2558dc50c99) (w 0x11441a183450076 0x1cc09888390836 0x6c18782648f4f 0x3ac6d98df5024a))) (q (q (w 0xeac21c841b1b96 0x33bc32689770076 0x1c3d3864d8076 0x20e420d845100e6) (w 0x1af44f447a78262 0x1445e48e228d7b 0x37a435e86990956 0xe1c1a28ce306d2)) (q (w 0x39c27d83ab0872 0x23e2028c41b08a2 0x1f441a68c8d1bbe 0x1db407587d30a8a) (w 0x114401d8073000e 0x2b0235ec8390836 0x361c4ed839903de 0x1c35e88b906de)))) (q (q (q (w 0x114436683ab0872 0xbc235ec1310836 0x18ac42ac6e50dfe 0x199c3368ad90396) (w 0xf1c1e78ddf0b82 0x12ac7218dd70e2a 0x114401d87a700a2 0x1c20d883901ce)) (q (w 0x1b341d581cf0262 0x1e9e0bc826280a3 0x15240a68507101d 0x12cc6e74865846a) (w 0x144366834306d2 0x21ae098841b08a2 0x91e20d8917048d 0x220e3f0854d101d))) (q (q (w 0x1b2c1238dd7122e 0x20e4073845110d6 0x4c403980070836 0x91e02886cd039e) (w 0x373c2518bc91411 0x106c2288ce306d2 0x1b2e1d583450686 0x20e420d864d08a1)) (q (w 0x20841e388648c9b 0x219638a87d3104a 0x8fc4bb8d8905e1 0x32ac00d89710baa) (w 0xdbc61387050e66 0x1e2401d854d10ca 0x106c228878f0946 0x1b2c0e7864d1072))))))) (q (q (q (q (q (q (w 0xeac1238051000e 0x73e03981310d9a 0xcdc1978a510d39 0x53417082111186) (w 0xf3c283866d0b82 0x1af46eb8715078e 0x1e3c25181cf0b66 0xeac32f861f0c9a)) (q (w 0x106c228803b01ce 0x91c03986cb1072 0x1c09886cd00a2 0x383441c40518f0a) (w 0x106c21e8e3f0262 0x5e2028c07300a2 0x33846734131839a 0x1b9461885d90e3a))) (q (q (w 0x1b8c0f7866305da 0x59413f827d0db6 0x8f420d844f06d2 0xe9c1c741cf89be) (w 0x1acc3908399048f 0x73c22a847f01e6 0x1cc028841b1c8a 0x73e00384df09ba)) (q (w 0x1c5c2ec853506e9 0x9fc13e86e10cc6 0x59626f844f02ca 0x23c223fc23d19dd) (w 0x10fc13183ab0036 0x59422a80f30196 0x8f426e84df039e 0x1cc003841b1c8a)))) (q (q (q (w 0xbbc6f2416580a2 0x73435986a90dd2 0x312c1318deb0036 0x3cc4a284390756) (w 0x4440b2890d1072 0x1c20d8e45047a 0x335a003c05100e6 0x2454028800703fe)) (q (w 0x1ce2003c0730836 0x2fc3be40518492 0x1e5c2408e5280e7 0x1c079c4d90f1e) (w 0x73e1818c4682cb 0x19f4219839f0b5d 0x2a400741ff8bf2 0x3952054c5190bf2))) (q (q (w 0x2b413a8a3311be 0x14644be81fe8607 0x1443438a2b0346 0x28fc1808bcf19da) (w 0x604181874b17ce 0x183c2fe88fb12de 0x10d41248c250f2e 0xc2c05680070892)) (q (w 0x1460b2878309a2 0x28ca0b2c0070f2d 0x183c32f85fd027a 0x1440b2830b015a) (w 0x7fe07786ae80a3 0x2a2028c0510f05 0xc045e2828b0346 0x604181874b147e))))) (q (q (q (q (w 0x183c2fe88fb12de 0x1c1248c250f2e 0x1443c1830b015a 0x25bc6ec8a3280a3) (w 0x183c2fe813d0492 0x197c05680f30f2e 0x30fc03940a98f06 0x92405688310fae)) (q (w 0x2fc46d876c80e7 0x258a079c7db147e 0x604079813d8552 0x17f447d826d12de) (w 0x2b412480730c1e 0x1c02880a90f06 0x1ce2688a3a80a3 0x2692054c9df01bd))) (q (q (w 0x152c3c940f38962 0x1e4c66888728553 0x156c3f643038f22 0x5c461283028867) (w 0xc0e0b2854b11f6 0xc0c04f8c8f0151 0x3a054c449086a 0x40406f43038e0e)) (q (w 0x76a06fc09f0012 0x1e62326c26d11e6 0x183c51788f3138e 0x70c051800e8d0f) (w 0x81403b817b0a32 0x68432686870e0e 0x7ec5318a2f051e 0x59430785fd0152)))) (q (q (q (w 0x14612480510616 0x25bc4b182fb1721 0x17f4307824917e6 0x2a6124813c8147) (w 0x28c04f80df0606 0x59430784350f0e 0x37640bd8204813f 0x183c04f87870152)) (q (w 0x1e0c124805102ca 0x27e258843c80a3 0x19e2051c16118dd 0x37e34682391c66) (w 0x47a09ec1670e49 0x12fc496430382a2 0x2aea343c7890836 0x1a1c3cc46bd86d2))) (q (q (w 0x1b2e4b0894e8d0f 0x1e42366c06f1925 0x59434387078aa6 0x24b2343c1650ab6) (w 0x194a38ec41b0966 0xc12399c67f1762 0x17ac13482d305ae 0x1c743c4473984de)) (q (w 0x10fa38ec4810f1e 0x92c08748399282 0xb5c349826b0256 0x564490410f8bfa) (w 0x21964d488188d27 0x1f442408557101a 0x21ae3f1826905ae 0x1f4246fc1590a11)))))) (q (q (q (q (q (w 0x155c08788190d26 0x21ac240880d0966 0x1e4a087c71d0fc6 0x43c3c4817119a2) (w 0x5942a581650d0e 0x156c0b285530f22 0x2bec3df410f82ca 0x25042ab854b123e)) (q (w 0x3c450f471d8f8a 0x145461b879490d7 0x209247cc3430f26 0x106c47c877f10d6) (w 0x152c38e87890aae 0x43c0b280510f22 0x21ae2c38c6a8e3b 0x102a47cc515186d))) (q (q (w 0x3c462a48fb95ae 0x106c70e843e921b 0x142c39c49158686 0x1dec35e87810e66) (w 0x2b413785f10aae 0x14542fe86910686 0x33440b8843f0552 0x43c15483430836)) (q (w 0xda44bd805102ca 0x121c0b2841b0552 0x1442248435122a 0x121e3c4871d021e) (w 0x3c42a58a1f102d 0x1f8c3de87770836 0x43c0b28051090e 0x43e2c38c9480a3)))) (q (q (q (w 0x1460b2855300a1 0x9b4134824b1121 0x142e26c8836890f 0x162c2fec1930a75) (w 0x1cce2b38cfc8e3b 0x1e0c0b2855b00a1 0x1ce658c843a80a3 0x32ea448c1f30cd1)) (q (w 0x155c3e0491586fe 0x169c3088c84928b 0x126624c84cc92fb 0xb5c458812b1cad) (w 0x10fc12d85269163 0xbac0aa49a58bb2 0xd0c4b089fc82ab 0x25545cb49618ac2))) (q (q (w 0x85420549c7857e 0x27a602b812093c3 0x6b446a4a3b81de 0x23565db8720835b) (w 0x2a32531c6d502f1 0x156c3f24a8d8036 0x12a43634aa38a96 0x147c21f4ac18976)) (q (w 0x2a4e1568a9295c7 0x2c6613f81ef1599 0x1e62585cb0b0ae1 0xc9430249839306) (w 0x35143c84605912a 0x2e4607887849657 0x32a25cdc6dd19d1 0x6544984bb186e2))))) (q (q (q (q (w 0x2f9636886b8978b 0x38925f3c6af1b01 0x10441d04bf385c6 0x4c1324c27881a) (w 0x15ec17d8330985f 0x18bc5354c358472 0x1a1c348878e94d7 0x2cd4154469182ca)) (q (w 0x1a4420d855b0f12 0x1a1c33f879b02ca 0x156c3f3468782ca 0x86c66546918aae) (w 0x26943108738966b 0x1ce620d83430a2a 0x1adc70a84c3188d 0x1ce235bc62f151e))) (q (q (w 0x14434387070bf6 0x1a1e439854b0f26 0x375a383c6331129 0x20fa39cc45301ce) (w 0x2fb633b89a597da 0x18bc33a83e5151d 0x30fe2bd883e951f 0x3352625cc61110e)) (q (w 0x1a1c0b24c55877e 0x1a1e111833082cb 0x16ba637c5a91a19 0xbec61642018402) (w 0x31ee12481a3178e 0x294416c883f18dd 0x32365e382fa98df 0x1d2647c5cd13b5)))) (q (q (q (w 0x53419a4c938082 0x252c0988842866b 0x31565478c548263 0x2ea2654c57b0385) (w 0x261a655c57b0b8a 0xfcc55049878b5e 0x33461d48aa0996b 0x261a1dac3b50e91)) (q (w 0xa8416e4987951e 0xed61da865299ab 0x34ba66bc2151cd5 0x17ec27b4ce18b12) (w 0x32ce2788cb289ef 0x315a536c24914d9 0x1a0c5974c578492 0x15ce0e58572965f))) (q (q (w 0x317a2e4c5c91955 0x6f42ef4c5f8492 0x30d634b8c348bbf 0x2c9a480c1931201) (w 0x9d47154b278be2 0x339e1768b2c9957 0x33aa535c68514d5 0x197c6554ceb8596)) (q (w 0x22c634288b09957 0x1102676c4b30a11 0x33442e04cf1828a 0x3326664817699a3) (w 0x195c32c86331951 0x33f602f81249953 0x165a697c1d30b7d 0x2adc4434c5d98ba)))))))))) (q (q (q (q (q (w 0x35ee4798dec956f 0x1cd22cdc93d0b35 0x85437747358afa 0x23cc243493d8436) (w 0x360e07381fa890f 0xa324aac30f12a9 0x121a2f3c5e70bea 0x2ad40e144878c06)) (q (w 0x337255ac60311e6 0x9a0dcc1b9055e 0x36466e4826502ea 0x21826ccc2fd151d) (w 0x13645934da398de 0x18bc3a28852964f 0x108447e47458c02 0x1741f7838d1792))) (q (q (w 0x36ae15e87d09b4b 0xc5c13082e11341 0x36ce63e85069343 0x335e18b8cd70635) (w 0x71c2e14db59b02 0x6ec17a4db783a2 0x7f60fe81c28377 0x1e2a17ac3f90b79)) (q (w 0x349418b4db982ca 0x3602692c1510606 0x308c6924dc18436 0x18043c54d25857a) (w 0x14941d689349b87 0x9644bb8ba70a4e 0x98c11f85d10baa 0x39ac6c8425984ca)))) (q (q (q (w 0x371e1878d909b8b 0x3ac0ff4dcb85d6 0x984641830f023e 0x68c30c8d2483ff) (w 0xac416086ec9baf 0xc5c6e0831c9bbb 0x375e6eb87829b83 0x158c19f83f90761)) (q (w 0x108431484968763 0x158c17a449789ba 0x1bb217ac4cf0732 0x9a6f2c2b5058e) (w 0x163c6f2826502e6 0x3ac56e86af05ea 0xd1c45a42f581de 0x1c7a45ac1751906))) (q (q (w 0x114c53384211962 0x375e6eb87869bcf 0x4943c4805f0ea5 0x29cc509814d1bd3) (w 0x9647034ded8d32 0x32f40e28dcf1022 0x213c19782e105f6 0x5c41328263055a)) (q (w 0x284c7188605036a 0x47c090814d00a6 0xbd212cc30b0892 0x1e4455788b507ae) (w 0x39c14487950f12 0x68c30c853104b2 0x15342a487831bda 0x149a12ccdd70a8a))))) (q (q (q (q (w 0x6dc73542f5802a 0x1e12302cdb51b82 0x98212cc76904b2 0x17d46164db5847e) (w 0xd842c282e10a86 0x114c22b887b1082 0x27fc2284dcf8c32 0x27fe33688410b0a)) (q (w 0x35e26ebc4231975 0x7bc68381cd052a 0x33d413f8c9912ae 0x3266078823d112e) (w 0x96629882590f06 0x30a422982ef1bad 0xc726ebc0f1188a 0x37c615d8265038e))) (q (q (w 0x115a12cc2590ed1 0x3d413f8df5807a 0x96605e82589bf7 0xd4a704c15f062d) (w 0x39c51b4e0d8e12 0x384e1d28390946f 0x375a12cc2590f05 0x375e0788c291bea)) (q (w 0x108465883630e3d 0x37d6229845714ce 0x1e224e0c1f71381 0xe7427a4e178a9a) (w 0x10842294e1f8736 0x9643b44e2589ba 0x342e2118d0a84b3 0x281c2838aa915f9)))) (q (q (q (w 0xb8c25b86c695fb 0x71c26b84d303d6 0x2ed418e83170a12 0x8f415e815904be) (w 0x35c0074e2b87fe 0x11d412c40d181a2 0xbec39540d78f1e 0x366630a8d988e57)) (q (w 0x1d22719c0c71905 0xbf470f8dcd098a 0x18bc30086151c06 0x38d605e88489c3f) (w 0x2f7a625cc6f1895 0x38f63b482751722 0xcc271fc4c510c1 0x30fe11c8adb187e))) (w 0x18546e68c791c7d 0x18042248aaf0f0a 0x71fc65f09f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8120885333),(6,116558434312327),(14,96768164470917),(16,103366240837765),(19,18135842856281024290144260),(21,76472380379407893694447762),(35,13825794191),(36,1035941177416278159),(38,1008923427472842905),(40,5839167540),(57,9408965512751395758175),(59,125906699346101),(61,4612194984565687156772),(64,539804728798110070748749037703),(66,9664471073),(71,7047444454062500708488),(78,10847149441632870776838),(79,563003285440184340),(81,436899746289295377),(84,1107991623890297013),(104,117108257235078),(107,9335092949921024442455),(111,9408924967160811864245),(112,116560313385109),(114,139653010940118),(121,4686035998007800537120),(135,4685981958111545188425),(147,77077544414117043620905126),(148,1080973868241920017),(152,88255274563518880117104644),(158,1139534413736353945),(165,1157557610485874752),(170,572024227247915055),(178,16979255381),(197,1031423832416747653),(206,792729752691744903),(211,9445881510650816422063),(212,1040432131183132807),(214,9076622325469475291268),(220,30225543832836830037950470),(221,4648863265240792809516),(231,633902378470293668717298966711),(234,15368847432),(236,633902378470266619079974944941),(237,76171329511625752231428244),(248,30239925592079),(250,1153054008711544992),(253,127005875413142),(254,105015844151468),(255,8214625979663397105617850123624468),(256,1080995317645164721),(258,1121499673590669476),(265,508942495712141344),(268,18611017558423014092934938014148599854),(280,16174760113),(281,9445602263833748177041),(282,1139543209829392544),(291,418877101442646084),(297,626472017819337755739647475859),(300,1139537711398584407),(308,103366241058964),(313,9445881522744773222548),(315,72844422252376046773010564),(324,104465886920854),(328,1107989974220185750),(329,9408695262138332397718),(331,33539064520742),(332,1324114369768120326),(333,2619680866042317520900),(340,2039910),(377,4648867771589467684908),(378,454917440850173957),(381,106115691372716),(384,140200551833772),(385,35735805804564),(386,633902378470275642222282490038),(387,1144019871287713966),(396,31133566390147655244570656),(403,9408852905719624155286),(406,53332421533776),(410,9445602263833277620257),(421,14905541237437054328885),(426,8449599694789079015572),(427,53332488618001),(447,62127776063527),(460,224306412503116),(472,4169419074803425943564),(474,633901773896676373164203933905),(476,1153060606586691772),(480,463918595744276548),(481,1080994217999040653),(488,38387453479846891496267846),(490,1153054008711561404),(491,572019280922140745),(493,633902378027517763353822347440),(516,33853243727977340482420752),(517,572019282331172911),(522,1080987069898621072),(523,1148544911525994674),(531,14351972260597132320786),(534,307043285955912527111399260236),(537,139654687866952),(545,68725986893841),(575,46733606707253),(577,84120693276744),(579,139100369043604),(583,292766964148019217),(584,76473450434700800018735264),(587,572007736318550042),(588,1008928926910283980),(589,84023517582450822507331602),(591,9408852908469007302810),(615,69826371084375),(626,4649007398023202455628),(635,1148557009912176828),(636,68725181653069),(645,572025878663061566),(651,213861857525859),(654,9445872497404247711892),(665,96768164659209),(672,572017629976780822),(679,1153061707239112815),(697,37480832969660160073408558),(705,1076457079710187656),(717,38085258954455229361668140),(739,77078356160953571847184574),(740,1148557009375568055),(751,9408979010355669123247),(755,124807321936022),(758,9261364533069014925476),(766,495452590436704303),(770,14905541230836763238432),(790,140204712394816),(796,74357940935341591244529842),(798,91270472073265),(806,73751559406503730701779092),(812,1153060608667254972),(814,382838957635182617),(828,1153061708313116862),(829,9298185943824139460677),(835,1153027620231151791),(840,16711024712),(841,508960090381426753),(849,213856219611140),(850,53332018872340),(851,216055242866692),(852,218254266122244),(853,563009333223923732),(854,213858904293420),(855,222652312633348),(856,3318039),(857,224851335888900),(858,959366236768223379),(859,633902378470275654319527960798),(861,3350793),(862,4685981958111746515017),(863,3186967),(865,3252503),(867,3320765255823988736044),(868,3350807),(869,4612194984565687418948),(870,10268852361),(872,3219749),(873,3252517),(875,3350821),(876,3186983),(878,3252519),(879,3285287),(881,3350823),(882,216057927548972),(883,14646976032994075500562),(884,217707194990636),(885,213861052039244),(886,222105241501740),(887,224854020571180),(890,2271810629665761341908344792809481),(892,167681563672652),(893,216060075294796),(894,220458121805900),(898,3350847),(899,139105066819761),(901,3252549),(902,3318085),(904,3187015),(906,30830929165428868883472390),(907,3318087),(909,222657145061452),(910,508963389318815791),(911,217709342736460),(912,27203967239142594794635270),(913,3318111),(914,1139534413736353952),(915,33853465129440271045066768),(917,1040437629076996246),(920,54429382639636),(921,37783101318059662709833774),(922,9408979018605093724383),(923,69827377766453),(924,55313042229327396019560530),(926,33853944789827131569438764),(930,9445881522747256512685),(932,633901773896676373164203933900),(933,1148555906575147156),(934,1148518522240204950),(935,35737685065760),(979,88255274419400942658158596),(1050,463922444504809545),(1051,69827377741886),(1052,68916151235365213707878420),(1053,563009333223923780),(1054,486444290798067748),(1055,140200686117036),(1056,69825297276990),(1057,382838957366747161),(1058,1747451633954234372),(1059,3689546993467687747588),(1060,391843406298685460),(1061,572024230469492798),(1062,67624126308374),(1063,51682885394454),(1064,34088551882774),(1065,9445881522748330311893),(1066,2361467000100808409132),(1067,99516071190662),(1068,32988906012697),(1069,45634095063065),(1070,60480052568134),(1071,65976335400984),(1072,9408979022452780179644),(1073,192970331111500),(1074,72543961342588656793755713),(1075,9408979022454189686972),(1076,1148557007965921461),(1077,4686036006804967399511),(1078,84119082680392),(1079,54432134520902),(1080,454910297179234340),(1081,2039880),(1082,136902083379264),(1083,864775246732394560),(1084,69827377872990),(1085,572017632124526614),(1086,1107986125593690175),(1087,130298906689572),(1088,1646694),(1089,123152148201544),(1090,69827377872958),(1091,9445881522748867313852),(1092,819739250458689590),(1093,1842018978516606982),(1094,4686035998007800373303),(1095,9408979022453115945148),(1096,572024227046481959),(1097,3172948079714691497988),(1098,12953534641),(1099,30240126828564),(1100,5132068673494926788620288161873952),(1101,96113661366432238636785710),(1102,7379386762146062336052),(1103,9445872508951536042172),(1104,118209782366343),(1105,1098995419684708499),(1106,117110136283270),(1107,9335178524913699397813),(1108,9445872513898734166197),(1109,1148522370866495638),(1110,1148524020133937302),(1111,9334908289142364741782),(1112,1148557006153883801),(1113,1107989974219931795),(1114,454903698095767557),(1115,100062269603894),(1116,572019281996005438),(1117,1098981675453816980),(1118,75566055071195379099189394),(1119,9445872508950931939516),(1120,100617327526020),(1121,104465886994582),(1122,9297843613625530097688),(1123,6125057697584834773072),(1124,1153060607593250925),(1125,69825498669118),(1126,116010759012502),(1127,1139534415481462938),(1128,1139541013222342862),(1129,46733808001044),(1130,2292167330482734923580456246067206),(1131,572008835561537558),(1132,968374537145335958),(1133,100615582834820),(1134,572010484829126688),(1135,53332488618049),(1136,563017029805056045),(1137,563012082607030332),(1138,69827377725500),(1139,45633759518740),(1140,38085295888482371839295534),(1141,33854018585810625662386222),(1142,572008834085085206),(1143,9445881522749001547998),(1144,3320765255821304053764),(1145,139100905971886),(1146,32989040255012),(1147,178676679950412),(1148,563012082741321796),(1149,572024230469533743),(1150,572010484829143110),(1151,571992890495336480),(1152,56628540219439),(1153,34088551882790),(1154,59380406575172),(1155,486444291267928132),(1156,75566866777478066511241399),(1157,140200014872726),(1158,3800421139085892444185),(1159,69827377856604),(1160,571992890495377446),(1161,54431530385428),(1162,34155917900213722808369156),(1163,53332018872373),(1164,16712114228),(1165,8412616123095850721344),(1166,4685909894469454929945),(1167,8855464076159572877366),(1168,508960090381426720),(1169,140204578291884),(1170,4685909891719534927897),(1171,563017031214440493),(1172,38388007008284184792236081),(1173,83015275585544),(1174,454914145604223049),(1175,4612100396326712680473),(1176,2140029502323630850052),(1177,563009333559468052),(1178,38386900045993434027507756),(1179,414377898519330836),(1180,8855464086055177527368),(1181,1876040),(1182,1842034374364053553),(1183,83015275585556),(1184,8412616117598292582454),(1185,563017029805252677),(1186,136901412388918),(1187,1098981675453816996),(1188,127006076666023),(1189,382836208453320729),(1190,1026930671908069381),(1191,563017031214735452),(1192,869299194304921745),(1193,68916151280405058473689108),(1194,4538191810746502094868),(1195,32989040254996),(1196,562985691240636436),(1197,454914145604149268),(1198,508960089106333764),(1199,37783101264013718066831385),(1200,4612194980716322824252),(1201,106115557138606),(1202,68725651431484),(1203,563003285440069692),(1204,4169401060404647960601),(1205,454910296977907782),(1206,4612194980715517452305),(1207,1098977826827509908),(1208,382835108740366361),(1209,508960089911664672),(1210,900799097895395409),(1211,69825297104947),(1212,436895898602676292),(1213,391858252256043033),(1214,9408979015306290381007),(1215,53332622876704),(1216,572025879736918108),(1217,9297595910147929448473),(1218,81915763957782),(1219,633902378470275652120437309614),(1220,328780366661976069),(1221,30240126844950),(1222,139103053717710),(1223,391851654179504150),(1224,47833453846550),(1225,391851654179504153),(1226,238708374114467845),(1227,68725651243059),(1228,563000534983155732),(1229,68723168157716),(1230,68723033915417),(1231,68723168157721),(1232,609121813218970453612662358036),(1233,75566940623001156706558099),(1234,1148557008569901247),(1235,1040437078246555702),(1236,508960089911664705),(1237,46733271146546),(1238,139646366089276),(1239,33854018585804027250196524),(1240,563017031214342189),(1241,67626274054214),(1242,125352715100269),(1243,131956697178221),(1244,131954817900625),(1245,508960090515800137),(1246,139644487065687),(1247,563012082338439233),(1248,1067415238322028591),(1249,562985691106377760),(1250,68723839205401),(1251,563009331411722260),(1252,83023128215684),(1253,60480052420678),(1254,495452589698629654),(1255,9445602264933125587089),(1256,127003794374680),(1257,954846694020915332),(1258,9445881489759759761553),(1259,250093509938992619872183500836),(1260,508946894765105169),(1261,572024230469492830),(1262,68725181661204),(1263,117657945956485),(1264,572019282331312175),(1265,454910296507842580),(1266,968374535333134468),(1267,9408965501208202059959),(1268,328776518169952263),(1269,60480052568102),(1270,68727664713793),(1271,69827377668156),(1272,6678387956154433765413),(1273,38387490413869084560539692),(1274,463922444504735782),(1275,572019281996062758),(1276,1148550409084117152),(1277,4685981961960171290686),(1278,563017031214735420),(1279,609136323133165828765366542398),(1280,9076838540034976899143),(1281,105011884302430),(1282,563012082606833700),(1283,53332622811168),(1284,83569729634328),(1285,6678284360167790911561),(1286,56630687752199),(1287,463922444504735766),(1288,109408319979558),(1289,1153060605781270688),(1290,1148524020133937318),(1291,103366240018453),(1292,9445872513900143747260),(1293,8855473099851636269140),(1294,8855401035659521876039),(1295,463918595878494230),(1296,77380661420849018577494191),(1297,8892344059559316725920),(1298,9445818439364506919072),(1299,495452589698654246),(1300,9445881521099733713007),(1301,1108016912255041711),(1302,9445881522744773197999),(1303,1107986125795221654),(1304,9335183005420965167254),(1305,628947897897755379059177734292),(1306,4949472510447701054496573549084804),(1307,100609542119447),(1308,572019282331623472),(1309,391853301433532423),(1310,508966136420106257),(1311,1148518522441531542),(1312,56631627399206),(1313,463926292795432998),(1314,9445872510601272983675),(1315,1148524020133961878),(1316,9445881522745175892149),(1317,9076653868811560345735),(1318,8855337958878606925848),(1319,1148555909729329329),(1320,139101174472878),(1321,68725181661237),(1322,37480832969667857997201445),(1323,1135007166018068534),(1324,9408947495606255362220),(1325,1135033556780195901),(1326,1135017062092513341),(1327,56631627382820),(1328,633901773564567414845756317716),(1329,1819509227992162308),(1330,8486403092793753395252),(1331,14647138180724011745284),(1332,9371972920119111884869),(1333,77078356016810342667968664),(1334,117110270763141),(1335,1139511323186593925),(1336,100616522317956),(1337,1139534413736370321),(1338,9003002017000365129797),(1339,131400163344446),(1340,1098981675319574661),(1341,14315051745353585434628),(1342,563009333827960868),(1343,3136320334185749331972),(1344,454914145604149273),(1345,508960089106317320),(1346,53332018757657),(1347,563012082606833724),(1348,1080994217999442085),(1349,77380587620358628872519861),(1350,3136216737647807332357),(1351,9445881522749001294014),(1352,1787959290313760772),(1353,869291495843684413),(1354,1837530776884428881),(1355,508967237811044429),(1356,17593863831557),(1357,9445881521099733065823),(1358,212944427136656475319624056836),(1359,3173083187703512612868),(1360,37480722248671019093557292),(1361,16710942792),(1362,34088551653395),(1363,53332421550148),(1364,69825498669088),(1365,572010485097603104),(1366,9445881522747390746814),(1367,106115690905654),(1368,1080994217999442092),(1369,45633893752854),(1370,9445872497403442348204),(1371,77380661434362020106969276),(1372,222652782518278),(1373,572019281996062790),(1374,69822679752751),(1375,9408979023552426025150),(1376,37782363340203724858834988),(1377,508960089911697440),(1378,563003285440167968),(1379,572025879736918076),(1380,5111781310923520682971924109066400),(1381,4612194980717128228900),(1382,4648867771589669011500),(1383,68725651284027),(1384,8389361723),(1385,9408965508355497582782),(1386,118209782145156),(1387,69827176046639),(1388,69825296998447),(1389,9408979022453853921468),(1390,1842020078028251140),(1391,25390246441303524251942918),(1392,9408979023553701462238),(1393,3726688205987186515988),(1394,9408924967160811806901),(1395,30239858483222),(1396,563000535318634528),(1397,68726255427661),(1398,56631425687559),(1399,56631627227183),(1400,59380540940324),(1401,30528771529027799841030148),(1402,463924644064911433),(1403,463924644199129120),(1404,1139516820879220884),(1405,59380540940356),(1406,14610393316863263711264),(1407,1139516820879220900),(1408,9482446177196128600118),(1409,55531578957860),(1410,27203708975691972105781252),(1411,633901772789619494721535385668),(1412,77380587498735597255950484),(1413,33853944789819433645621292),(1414,69825297129531),(1415,1157494381789184064),(1416,3726683708984293662752),(1417,56631627014151),(1418,9003002018100078477460),(1419,103908211408928),(1420,311980235037594166445973274646),(1421,572024229395554336),(1422,68726255132717),(1423,572025876515348512),(1424,563009333827764284),(1425,5172638446277990141194655717916862),(1426,968378385771700374),(1427,9261089766205899415639),(1428,74357129229057801099329671),(1429,1026867449788178452),(1430,69826370846779),(1431,9408979023553701355727),(1432,1148557009375207605),(1433,9408979020803512697013),(1434,279794096063130213722599251974),(1435,33853944789827131569438781),(1436,5172633490890096238072543470608551),(1437,571992890025566240),(1438,1148557009375109293),(1439,83568588398613),(1440,9408979020803646873781),(1441,9076798001594171441302),(1442,68725584339012),(1443,454903699236519941),(1444,34088820334614),(1445,53332488609824),(1446,77380587633869974691815598),(1447,1824027674583752780),(1448,1783495277937418316),(1449,1148557009912430780),(1450,563012082606932016),(1451,121502545199136),(1452,77078245480477032680317118),(1453,563003286044188704),(1454,563003284902903825),(1455,68725987065888),(1456,7822068058931142991945),(1457,1130537659036631188),(1458,9076798001593969074199),(1459,4612194980717128228932),(1460,68726725247067),(1461,563012080190726176),(1462,633902378359595187678180262094),(1463,633902378470248625024578281678),(1464,9408979023553701093557),(1465,126452360945775),(1466,9445881522748665798861),(1467,436892599463739424),(1468,68725181661209),(1469,3800484178484821090336),(1470,563005485335814217),(1471,1067478469435760772),(1472,12027664488512367419431),(1473,463906499438460975),(1474,463901001544548359),(1475,2089231806845254059076751080964100),(1476,56631426162767),(1477,9799082121),(1478,14462814868921438027822),(1479,1008928926910300366),(1480,100061396803607),(1481,10773353456489376153604),(1482,454914145603756037),(1483,563017030878896181),(1484,131405062922374),(1485,1328615222764298316),(1486,436900845800595473),(1487,53332622876737),(1488,571992890830938144),(1489,100616454529047),(1490,572025879736934494),(1491,572024230469156911),(1492,9445881522748464226476),(1493,76473782561672966145056988),(1494,9445872513900143747292),(1495,454910296508121096),(1496,31133160660864922755940356),(1497,9408979023553499766974),(1498,508960090515644448),(1499,508963389319012425),(1500,1153061705292882080),(1501,720660063086346375),(1502,1974374),(1503,959370086871089300),(1504,55312156700034667538595903),(1505,55313042283370591749333065),(1506,255033179546521786635035754500),(1507,1139516820879220909),(1508,232759931426677612220204130308),(1509,161084493905996),(1510,1008927827197329615),(1511,9445881505702342967468),(1512,454917444139032612),(1513,9408965514402811355326),(1514,9445872506202488479932),(1515,563003285842878496),(1516,52232909922324),(1517,53332488618009),(1518,29139205824534),(1519,53329870921750),(1520,436884899660742676),(1521,572010484829167681),(1522,2400521),(1523,38385793133245025526792196),(1524,9445881521099398504670),(1525,9445881514501254799550),(1526,633902378470293669817414828225),(1527,3689610048812018343940),(1528,4612122903329531928601),(1529,1819489987813892140),(1530,4686022496006085025847),(1531,328780366661992465),(1532,633902378359608698477062373582),(1533,35737685082132),(1534,35738289143833),(1535,572025879736934462),(1536,968373436022988947),(1537,77380144857966262831538351),(1538,571992890830938160),(1539,571992890495352854),(1540,4685864843627626668057),(1541,508967235931873297),(1542,32989040255001),(1543,53330676531260),(1544,9335137994716412084412),(1545,7932955736241568268438),(1546,1148557009375502556),(1547,13503584177088541343783),(1548,91816133935174),(1549,1148524020133838998),(1550,1148557009039925461),(1551,127005875388566),(1552,959366238378950809),(1553,98410317651988),(1554,125906363785364),(1555,132506252427473),(1556,423386197419933718),(1557,125907034923189),(1558,1040435979809603750),(1559,270245116042616837),(1560,1837528577726980174),(1561,38386715538020300621275180),(1562,9335137999112310849719),(1563,563012082607079492),(1564,4612235519709502054470),(1565,79171347292193),(1566,83569393803297),(1567,77380661434358721370661052),(1568,71636529450430094686429326),(1569,423386197889835030),(1570,423386197889835033),(1571,77380587633871626241040558),(1572,2535603286540910613948541442342918),(1573,77380661434358721370972353),(1574,563000534513369133),(1575,131957436235919),(1576,391858251249369095),(1577,4685909891719199383574),(1578,633902378470275650470700359870),(1579,1031424932129742981),(1580,1121528256127467544),(1581,423386199433338905),(1582,12064675088394053337134),(1583,77380661434346623454322867),(1584,1148557009375518910),(1585,76473782561602588071436305),(1586,490936345016475718),(1587,1153061705090981983),(1588,631423777755100336306609701014),(1589,572025879535558743),(1590,68725986951200),(1591,1148557008704118973),(1592,9076798001593970114583),(1593,13745237663752),(1594,360328107061862407),(1595,9445602264932789985425),(1596,77078356160951919358492861),(1597,1139537712271253685),(1598,4685909891720273322016),(1599,1148557009173881015),(1600,9445881518899099844731),(1601,454892702778163205),(1602,9408979023553500029150),(1603,633901773675279406685503455420),(1604,47833453633555),(1605,463918595274121235),(1606,1139516821416108213),(1607,572019281996046430),(1608,277313379838514083846355468292),(1609,7379382259649973657732),(1610,495452590436966473),(1611,495452590638293065),(1612,3763527634444456501268),(1613,77078356151936474907336882),(1614,9445872508950931742893),(1615,1139534415615705294),(1616,139103322218702),(1617,54432000286740),(1618,1324087980348203017),(1619,423386199231766547),(1620,77380587606848379209351342),(1621,1148518522239320087),(1622,4649011904371877331020),(1623,508962289807368260),(1624,508962288800735305),(1625,1148538315932745878),(1626,2515298598248603998723620597235756),(1627,13503584176538181550119),(1628,562985691710447648),(1629,3763342978061292322820),(1630,139652338819167),(1631,68726725287996),(1632,1080917243191697440),(1633,1992455546985175367684),(1634,7896107245602079424593),(1635,2656412220204165152772),(1636,1918659562391570792452),(1637,2140065532221906542598),(1638,508967237542551600),(1639,572017632325853246),(1640,2515298598551167508531403343396908),(1641,68725987065921),(1642,864796144500637868),(1643,14905478154053499658272),(1644,572013781216305199),(1645,77380661434355422500454590),(1646,30225359338372845508116486),(1647,572024230469533775),(1648,34156250045217882449068076),(1649,572004986935435337),(1650,9445881522748665634999),(1651,69826370822199),(1652,1783478785128718412),(1653,8389304373),(1654,53332018855968),(1655,46733606690866),(1656,382843355815747604),(1657,1157565307067269232),(1658,391847256133115929),(1659,9076870067985174806711),(1660,9076766458802244731033),(1661,382835107062530056),(1662,328780366661976081),(1663,495452589698654259),(1664,4685972946511357853718),(1665,9445881521099197177919),(1666,423386197419933721),(1667,391843405828792327),(1668,549493036447842323),(1669,51682885427219),(1670,9408979019154983493822),(1671,121502545084448),(1672,28715308994614063085436932),(1673,572008833883758630),(1674,391851654649405465),(1675,1107989974220185766),(1676,1315079681447600149),(1677,55531914371117),(1678,968378385771577497),(1679,1842007985816510510),(1680,4685936917166730846270),(1681,1108020211259728038),(1682,74355690162263947768700948),(1683,436884902143983641),(1684,2140056525022651785220),(1685,135802303979684),(1686,1035941177416278183),(1687,508967235126427693),(1688,69827377856572),(1689,4685981954812271992864),(1690,4686036006804967137335),(1691,162179173105668),(1692,31133455732196810258694148),(1693,9408947463717465219244),(1694,495452590168531017),(1695,4685981954812607651913),(1696,382843355748802585),(1697,34156176249234388490338350),(1698,454910297112125460),(1699,17114986961677228093904426061900455940),(1700,247715573369307155),(1701,6678284360168126455881),(1702,32989308690468),(1703,572024229798355023),(1704,3726625148993857298457),(1705,314465485176787228646323568644),(1706,563005484866117705),(1707,572013783632502857),(1708,25993897608793307228454916),(1709,436891499951816712),(1710,69826370871355),(1711,1842033274382549031),(1712,68726725271643),(1713,14462711280079942893574),(1714,15053106176229332729888),(1715,68726724976693),(1716,1153060608667254845),(1717,27203708975711765798461486),(1718,40878264097695866861828848542771495046),(1719,4612194981816908292169),(1720,508942496182009901),(1721,508967236401504301),(1722,62129789599789),(1723,436895898468458528),(1724,3763397025106856566790),(1725,9335151480223573590189),(1726,563017031214809165),(1727,52232104517700),(1728,1819524072808636460),(1729,127005875413015),(1730,67627347927078),(1731,572019281996005414),(1732,56631426015279),(1733,508950742452011053),(1734,53332018733109),(1735,14647097629632178044934),(1736,30527775292244086690578438),(1737,62128782958640),(1738,508942496181723153),(1739,1819524072808636477),(1740,9445881522746383933623),(1741,15089828495700107870212),(1742,9408979023552627589310),(1743,123616465476733266517180420),(1744,572025878461669447),(1745,9408979022453518598337),(1746,2576106208444350366860598569017353),(1747,68725584339004),(1748,563017030409134125),(1749,1026926274868125749),(1750,1148557008100057152),(1751,68726724984891),(1752,572024230267854903),(1753,4685909895568966672416),(1754,32989308690452),(1755,62127776047141),(1756,16980279383),(1757,4685936904520669257750),(1758,508966136890007569),(1759,6752310062980900307046),(1760,14905541230836763295776),(1761,16980549716),(1762,122105234316143551899140102),(1763,250083535304744022612348403718),(1764,454899300049461268),(1765,314467297753792344709077827590),(1766,633902378470275643323539177662),(1767,69822218338743175975985174),(1768,6715425574331791884309),(1769,9482770504547410116800),(1770,441397847553171511),(1771,38387158331941710465277956),(1772,9076667379610442629270),(1773,1148518522441482390),(1774,222105711386670),(1775,62129655373895),(1776,563000536124137532),(1777,1837538475210555468),(1778,222105442885678),(1779,279804977723820953424692953092),(1780,900799092458987540),(1781,69825297096763),(1782,76472860026284505225699348),(1783,13429788191944442880044),(1784,292763115857379348),(1785,68723436593188),(1786,34155881069802362142638084),(1787,76773910655343426886090804),(1788,633902378470199081030495633462),(1789,423386197420032007),(1790,1157564208629153856),(1791,123314603001751481291939888),(1792,37480722248671019093499948),(1793,1148557008100139191),(1794,77078356079876674463203382),(1795,1157564200911634496),(1796,436884902144081945),(1797,391858252256043027),(1798,14315123807345938309124),(1799,454899300049502253),(1800,76472749255711228795732020),(1801,364833905914200072),(1802,9408979015306290380975),(1803,1892424),(1804,869299194304921649),(1805,51131653275669),(1806,819738700769837077),(1807,42540468506036442949183450917614657719),(1808,1876070),(1809,106113677393944),(1810,69825095983126),(1811,563000534983155748),(1812,237713202851774116047855476780),(1813,34155733464316877956636725),(1814,125899920449607),(1815,77380661434359820211175599),(1816,140204712665248),(1817,55528894382085),(1818,391843407708028953),(1819,1157565304919687264),(1820,37782953708079374922121269),(1821,1892452),(1822,684600475513184309),(1823,5192928284428313553112348198887478),(1824,1974344),(1825,917576),(1829,900775456986013778),(1830,1148524020670898357),(1831,1974372),(1840,1646704),(1841,10847149439983603335191),(1844,563009333223759925),(1845,1819489987679658030),(1846,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131432883db09e9 0x236c48543db8cf2 0x1e5471e8e3e89eb 0x1e4c4fa87888ca3) (w 0x2dfc01681b5031e 0x336c2688c15088e 0x168c2f4867907b6 0x13ec30084490b8e)) (q (w 0x225441f8a5108f2 0x38c4096812b05a2 0xb6328879505b2 0x18040168c3f0f29) (w 0x1d8420087e4805b 0xb4625879487b7 0xb5c3c1402d8c02 0x19460bd826a8b8f))) (q (q (w 0x31e2040c0430101 0x17e25bfc2d9107e 0x1d1428c82dd0546 0x3734262842b182a) (w 0x195c317860118c2 0x18bc3008dcd098a 0x111c05082548547 0x63c52140a18bf2)) (q (w 0x2f409244c58516 0x30fe02f8756982b 0xa8a51dca3b004d 0x2612625c6150602) (w 0x29d45834c79829a 0x22a42f782d70c02 0x2c1e5288ca894eb 0x3c467a8335023d)))) (q (q (q (w 0x21661568858866b 0x2faa654c6010cae 0x152430e4beb85fe 0x2c28982550bf2) (w 0x111c19d835f0a46 0x157c1568261015a 0x18c42158bab0cae 0x7042638601073a)) (q (w 0x15e420885ca8c3b 0x8e42ac861d0742 0x18c42e28baa8c3b 0x1dba2e2c4c70c02) (w 0x98405e8779192e 0x15e45ea8559055a 0x16142cf85c50742 0x11d4224823d0c3a))) (q (q (w 0x197c30084c7160e 0x53c5fb459f84ea 0x1e0c2cf87908b8b 0x5cc45a8a3a8b3f) (w 0x324c13b461d84ca 0x66c461855913be 0x6f411c8a7305f6 0x9dc2cf878484ef)) (q (w 0x11d430084c7160e 0x11d43b4459f8892 0x10ac152849e9477 0x223c3a283a105ba) (w 0xb76263860116ea 0x2c40608d070d5d 0x161464b88269927 0x1e6a66dc5cb0a92))))) (q (q (q (q (w 0x34c51a42dd85ba 0x10ac24f81330016 0x7043008b750742 0x2e2638c9d156a) (w 0x145424fccbb04fd 0x111c19d85230baa 0x2b405d80af1a0e 0x28d6078811f0246)) (q (w 0x99c71ec5330249 0x66c1af8447015a 0x157c51a87c714da 0x18c42158bab0cae) (w 0x79c2638601073a 0x336a1afc81f044e 0xd7c1d085790822 0x1fb423a878102a2))) (q (q (w 0x89c005881f0fb6 0x15642638c9d156a 0xd7e36e87428017 0x1d142778cd50cf1) (w 0x131c300888f0b42 0xb8c64986ec8823 0x383c08f812305ce 0x2eae11e80f119ea)) (q (w 0xe12208c4110f35 0x824040c3eb0102 0x13bc33c849102d6 0x1694206839f0736) (w 0x299a0b5cc9d156a 0x1bec56e8d9f0926 0x16643a087470e86 0x322c42e8347067e)))) (q (q (q (w 0x209c28a83690a46 0x5ac40f87ed0f02 0x16942e5855f0a92 0x112455a81e7044e) (w 0x327420683c50b66 0x1564263841108ea 0xe6c041808082d7 0x319c4e64081873e)) (q (w 0x89e2d58bea8413 0x23c21c2cc0d0f59 0x287c6458bb70842 0x103423887a0881b) (w 0x2bc450685230036 0x1ea46d187ab0a2a 0x157c0788385181a 0xe8c434888f055a))) (q (q (w 0x180431784c70e92 0x18741a74385983a 0x5d42918d9f0e1e 0x1e442ea85d70482) (w 0x59405e826104ca 0x284c2868e02881b 0x104420687be8823 0x157c6d18a5103ce)) (q (w 0xe8c44782ad183a 0x180431784c70e92 0x10443ce8769070a 0x1da42638869070a) (w 0x2b42958446870b 0xe8e300823d04c2 0x299433c85851399 0xe8c6d1883f0f56)))))) (q (q (q (q (q (w 0x21a43a2860101e2 0x9842c28cfe8747 0x20fc05e87bf0cf2 0xe8c70887b51b46) (w 0x1d1432f830b0c02 0x11c43b48e0310d2 0xe14468842b09d2 0x307444782ad08ea)) (q (w 0x14721d1c4c70c02 0x10363d8872518f2 0x34c5458a4b001d 0x32345e38a6d1462) (w 0x37dc16b88a90492 0x104631d87b10f8e 0x22a40c185f104d5 0x89c528449185ae))) (q (q (w 0x89e2638601111e 0x208219ac0bd0669 0x11c450e84d11c2a 0x28d420c897b08a6) (w 0x11243ea881902a2 0x30742af84c70c02 0x124e47981e701e2 0x34544e682e10a9d)) (q (w 0x17a422344e981e2 0x153e0cd8a508a57 0x115a277c4ef12f9 0x13a607884e909a2) (w 0x1bb2115c22b14a1 0xab459945e985da 0x56428283170942 0x2fa463084d105c2)))) (q (q (q (w 0x187631787930f06 0x283c41a82791081 0x58c3b347a993ea 0x29967078cca92fb) (w 0x54c3bc4a678bae 0x2cce25b85089517 0x377418e4beb87ee 0x312e625879c98c3)) (q (w 0x7cc1e78c5d06e9 0x25dc13d88fd0a6e 0xba407a88410cda 0x2bc2629c4d918a6) (w 0xc746c8857304b6 0x1b1c160848e84b7 0x281c5548c7d0812 0x15ce26c8b0d0a0e))) (q (q (w 0x14aa016c5b30059 0x54c424452b815a 0x16e4267871a98bb 0xbc2633c31d1b82) (w 0xa7645c89db053a 0x31f64ed85cf0e71 0x324e4ed85cf1069 0x2aec39c844d10f5)) (q (w 0x86c5f947398b0e 0x349a66ac31d062e 0x336e0ac831d1b2e 0x2a666d28a991791) (w 0xab46ee89c10cb5 0x27060ac831d1a4e 0xab438d83fb1131 0x22660ac831d1382))))) (q (q (q (q (w 0x366a4e0c3fb1665 0x213c6fd4cff9a16 0x33fe68586b319fe 0x342e1fd84b70a05) (w 0x36462c4836f10b9 0xa726cbc4d91b65 0xa766c388b903de 0x366e33381f70b2d)) (q (w 0x1144229803b0e29 0x174c73184568e2b 0x14126d2c83506d2 0x28c26fbc4d3094e) (w 0x292e12485e51496 0x174c21088e91929 0x37ee4fa88350326 0x1eac34b802d104d))) (q (q (w 0x281c1f78dfb0a92 0x1d9a3d5c5b30a0e 0x4bc0388157005a 0xce41568957015a) (w 0x1e0c11c8697029a 0xcdc1708c4301ce 0x13ec02687ab029a 0x2ef23d5c2390d2e)) (q (w 0xb23d4c7ab0f52 0x39023d5c79b0d2e 0x38c43cd47a98f52 0x14ac6e64c43829a) (w 0xab41ce83bb12ae 0x20fc42988610e92 0x1804224862f0e8a 0x5140a089568a57)))) (q (q (q (w 0x2ed41ff850310c3 0x14142538a949c2b 0x11e43c44e3f8a0e 0x1ea43ca8e151c8b) (w 0x1ea627d804d0f06 0x133a45ac0c71169 0x36945de4e478b0e 0x39267208afd0dba)) (q (w 0x114404c80170535 0x210446b826104be 0xcdc15682e112ee 0x1eac724814d0672) (w 0x8e434b87a90222 0x26627d804d0f06 0xa6e3e08e1f1059 0x1f1c3ab81631c61))) (q (q (w 0x284c70f897c91af 0x13ec14d840511ae 0x235e23c87ec8537 0x141c660829b0d0a) (w 0x1f8a14dcc430892 0x16d4291497d88f2 0x174c7198667069e 0x1c2438a85d70b9e)) (q (w 0x281c2838aa90dd6 0x1e54444897d0e72 0x3da1a7cdb31982 0x213c36284510076) (w 0x98437e85d70482 0x342c0a28141094e 0x44469f83d70d8b 0x153439c87928e2b))))))) (q (q (q (q (q (q (w 0x1c543c287890f22 0xa6c0b2834f0f2a 0x1343c187a90132 0x33fc1cc409989f6) (w 0x129c28383ef140e 0x36ac4ab429b8a0a 0x26414d80c7116a 0x1e1c30e879a8537)) (q (w 0x2641f78dfb0536 0x39042838a070b66 0xa6c340879a8537 0xd3e0ac87868537) (w 0xd3a14dc0990536 0xd7c2cb461d8132 0x7cc41a8ce30332 0x344c336884101ea))) (q (q (w 0x2643c382e911da 0x1e1a1afc29b0b66 0x26414d835f18a6 0x1ac407b429b8b66) (w 0x283c01c84230dc2 0x3de4fa88351b4a 0x1e6c3c286150545 0x1b746a7871e8547)) (q (w 0x20d46d285cf0842 0x44407b8bbc86bf 0x59443b40f78536 0x1e6c34082a28e2b) (w 0x112415e831705c2 0xa6c07b871509f6 0x1c540ac82570132 0x312a151c09901ee)))) (q (q (q (w 0x1ce63d886810e8a 0x1a0413985590f69 0x128439c80d911ae 0x56427d84490a0a) (w 0xa6c04c87150546 0x7ac10c427381ee 0x2aa415e874f062e 0x36cc2d98787161a)) (q (w 0x1f2214dca070a0e 0x15643d042a38ab2 0x79c10c8c608e2b 0x1c6c38a80d9090e) (w 0x281c6d985b31552 0xa6c1518b0d0a0e 0x866139809901ee 0x3dc10c815910ed))) (q (q (w 0x266660809902ca 0x1c6c66a82131bb9 0x86606c878281ef 0x26630e80991c89) (w 0x2ed4139c5510f29 0x154404c429b8132 0x1e0c70a87948547 0x1e1c15184fb009a)) (q (w 0x208214dc29b02b2 0xe643718da50a8a 0x281c5da83ef094e 0x1b1230ec5070a0a) (w 0x9842eb845106c6 0xffc28181450282 0x13602687828d8b 0x364612471589f6))))) (q (q (q (q (w 0x1b1438a87b30f3e 0xa8c30e81590f2a 0x1e2414d80990222 0x1ed204cc0990aaa) (w 0x2c44474429b984a 0x290c64b85150326 0x32f4342852a8547 0x13643d584fb0892)) (q (w 0x1eac3ca452b8132 0x14ac250850907fe 0x14ae3c3809909b2 0x13ec295804d0f0d) (w 0x2fa415187928a57 0x32f43c8862f0d02 0x135c26c84d10892 0xa8e04c85b309a6))) (q (q (w 0xa8c2958e2b0f29 0x1e0c06c84868c3b 0x1bec0f98b8c890f 0x3352362cc971486) (w 0x2fac38d87159bba 0x1ce63ca848703ce 0x1ce23d4cbeb0d89 0x134c295861d0546)) (q (w 0x1544151c09909ae 0xe3c00a83528a57 0x32dc13f461d8726 0x10b430e844f06d2) (w 0x33a437d870b0e82 0xffc26984d709b2 0xeac716838e8f57 0x1e543d583ff0a12)))) (q (q (q (w 0x14ac0b2863b0a36 0x14ae04c82a3047a 0x1342a887390f0d 0x135c27d82a30a56) (w 0x1e12151c09909a6 0x112465e852b9b5a 0x1e4a39cc09909a2 0x2fa42d987910f52)) (q (w 0x32923d4c62f0d02 0x162c1c98b111736 0xda464b8a430a2a 0x5c46a647ab87fe) (w 0x85410d81b50d8e 0x1ec63a782bd0422 0x2c0c2b18171118d 0x1eac3c981a30f62))) (q (q (w 0x318c284875300e2 0x1e143c8879507fe 0x18043d484d309ae 0x134c26b84d909a2) (w 0x18bc15187390132 0x121c12485de8e73 0xa8c39c87850f06 0x112465e809909a2)) (q (w 0x1c2c67442a38132 0x38b41c783ab0c3a 0x15443ca83ff0a12 0xa8c28d809902ca) (w 0x5340ac862c8547 0x108c70542a38546 0x5403086b90d4e 0xda4506838f0726)))))) (q (q (q (q (q (w 0x26415189bc890f 0x39ac66a40999c8a 0x270407b42a38e36 0x18b615e83168bbf) (w 0x13a239cc1530ed1 0xb43c344e986d2 0x197c31d8b0f0f2a 0x30405886b2805b)) (q (w 0x141c1c684568f53 0x2c123d5cbeb19d2 0x281c22b83c7094e 0x2cca253c5070a0a) (w 0x18c2538ce907fa 0x1aa435386b90f56 0x341c1fec011015e 0x1ce4078811f0246))) (q (q (w 0x1da2253c0990ed2 0x3741aa47ab8132 0xb6c69d88f281bb 0x30b21aac6150492) (w 0x112c29c47b18602 0x2e445ee444b8ba6 0x108c0608cc69113 0x22d6229811f0246)) (q (w 0x2abc34288c3130d 0x185432f80e70f0e 0x115c1b888b4918f 0x101444488c7116b) (w 0x141c01685b3176a 0x26412c87ab094e 0x94406e87a0805b 0x28ac2158bb513be)))) (q (q (q (w 0x1eb45c78e1f1186 0x33945d989871b9a 0x185434282fd1b32 0xb43ce879f1c22) (w 0x129c27d84490cbe 0x1e6a016c09904b2 0x2c1206ec4a706be 0x47c210842b8182)) (q (w 0x39023cfca0708a6 0x1e540168a0701ba 0x1bfc26786fa81bb 0xfcc3cd829d0b0e) (w 0x129c2838a0701ba 0x26412c8793005a 0x3762538784805b 0x1e7a37fc85b1069))) (q (q (w 0x48c22b83f5006e 0x2ec21fac507116a 0x37dc092840900b2 0xff23cfc36f017a) (w 0x48c08f8457006e 0x22262a887e287fb 0x281c1fa80eb0f3d 0x5d417a43f58a0e)) (q (w 0x1bfc1fa479f932a 0x1c1444d43f58f56 0x16e410a8e0904c2 0x1d3c15e80bd1c7e) (w 0x216c22883f50a0e 0x2b6466d43f58f56 0x281c6fb85730e36 0xfd43c145739b2e))))) (q (q (q (q (w 0x26412c8793005a 0x4c3988e62805b 0x47c092844f15ba 0x33a41cc86dd017a) (w 0x27041fac4d309ae 0x1344253852a8b73 0x14ae0168449197a 0xb425384b707e9)) (q (w 0x4c64843f58f56 0x7ac12080ef011a 0x98408f81251be2 0xaf405e8e0904ca) (w 0x14ac1fa85090e9e 0x15543c8408d8f56 0xb425385b887eb 0x1e4c3c1808d0f56))) (q (q (w 0xff2016c09904b2 0x28fa046c7ab1722 0x23430a8a2f1af6 0x180401683fd01ce) (w 0x1564040408d8f56 0x18c410585790742 0x22a45838c9d0cb2 0x2d5c16b83d50472)) (q (w 0x3940b688dd07da 0x1f0458082d703ea 0x112431d87c70f66 0x129c04c84fb0c02) (w 0x1a5c1ea4081805a 0x1e1c072c2d7191a 0x21fc32d452b805a 0x206400785151496)))) (q (q (q (w 0x2bfc03b80d302e2 0xb5c57c8bc7191a 0x1414250852b0faa 0x14c40408a6d0c02) (w 0x1c1414e4081805a 0x20425387c71c7e 0xbd4663429d811a 0x47422b881f006e)) (q (w 0x114c2e9842318fa 0xa2217ac40507fe 0x5c417a80e714e2 0x2bfc03b80ad01a6) (w 0x1eac16b8af9191a 0x141c0168a6d011a 0xbd463e87da85eb 0x20614e808d0102))) (q (q (w 0x129c3e3835f0ae5 0x1eac0468081140e 0xbd617088ae853b 0x196a1afc2ad1c12) (w 0x5ec51886571ba6 0x187c300835f128e 0x2262295c30b09f6 0x22e4267830d0c42)) (q (w 0x365c2c38c6713b6 0x39c29587c7053a 0x141450383fd0942 0x180404680810a0e) (w 0x20601687ab094e 0x2b40bd893f0e99 0x9241aa88bb128e 0xb430080dd011b)))))))) (q (q (q (q (q (q (q (w 0x11240408cbd0f56 0x37dc54c85728103 0xa7650385071b2e 0x1ec2295cdcf0fb5) (w 0x251c3e989a702f6 0x15ce124835514d6 0x14aa2dcc0810f25 0x7ec0d18c7b01ce)) (q (w 0x180422485730b72 0xb404084a70132 0x7ec07383fc8133 0xd5443344a79042) (w 0x7ec14e88268a57 0x129c29583fd01ce 0x195a14ec5050942 0x7ec1af8827164e))) (q (q (w 0x23434f83fd01ce 0x1414250829d0b66 0x187c30080990616 0x37404087ab09f6) (w 0x23465e4081805a 0x180422480dd0102 0x1eac0a9802d0f56 0x20605e8d24805b)) (q (w 0x99412080ef108d 0x2f4130811f1be2 0x30bc092408d857a 0xaf405e808d0133) (w 0x37656e870e811b 0x101a14ecab91bb9 0x1bec6c087291b2a 0x17042b285630e36)))) (q (q (q (w 0x17546c4435f8b7e 0x101e016878e87fb 0x11d420344a79476 0x8f442c83348a57) (w 0x1e6c6728784866b 0x1d4a2b9c239066a 0x83c04187890b8a 0x2c1c2cf818f0b4a)) (q (w 0x3c467a827f05c2 0x131c30f8601047a 0x1e12041c2570472 0x18042248b0704ee) (w 0x20c12b84c70222 0x157c51a40838ae6 0x1c945ea85ef029a 0x1e0c0f382d7114e))) (q (q (w 0x20c2638601160e 0x15ce13b879c83cf 0x79c2b980e50f09 0x20c58381110892) (w 0x101c2638601094e 0x15643c8802d1bfa 0x1c1c65440838f0e 0x8f434c84c7066a)) (q (w 0x325c3328a0e83cf 0x1ed435e87c0866b 0x15cc05e8dec8ae7 0x1eb20f3c1e70f36) (w 0x29d22cfc7a10d7a 0x10342cf872518f2 0x1a641c284c701e2 0x131c208440d8222))))) (q (q (q (q (w 0x292c00744118d32 0x29b45e388a701a6 0x15cc2cf8af9191a 0x131c0f3840d0822) (w 0x4442038699070a 0x90435341e78f22 0x198c0cb85d90db6 0x11c40f343859b12)) (q (w 0x1e1c04184a7080e 0x79e5598a1e8107 0x2e34a816b0015 0xc540e3801b1991) (w 0x157c1568af115f6 0x131c3008c1d111e 0xda47318334881b 0x71c51c44118a2a))) (q (q (w 0x350c10d8a388ae7 0x27ac26783711996 0xb942c38abb1b22 0x36ec68a459f85d6) (w 0x29922d2c0f105d2 0x217433383710ba2 0x16e617582e513d6 0x115c2288b1314cd)) (q (w 0x3046e446638a6e 0x112c1b883851996 0x145433289eb10ba 0x18b21c2c2eb05ca) (w 0x2c16e444b82a2 0x101c34a830b02d6 0x383c5f3400b8106 0x5ae229884f0846)))) (q (q (q (w 0x149c57883ad04b5 0x39ac6e281730226 0x113435785d91b02 0x14f41b8816b01d6) (w 0x16942dc86610cc6 0x5ae17582e50a2a 0x43cf80c11b95 0x14542d2838502d6)) (q (w 0x5ae31d844b0b66 0xcd42088b131a6d 0x1745a3425b9916 0x39041b4825b05bb) (w 0x251c0b889d684b7 0xc6c18b82ad0562 0x164c26e878502a2 0x1e2464b8d210b2a))) (q (q (w 0x96c28a86010f06 0x20c00585a502d6 0x2e3c88559094e 0x2fcc05880c10d5d) (w 0x8f41878e0f04c2 0x330a0b5ca0d1756 0x96e4f5885d06e2 0xcd6077837108ad)) (q (w 0x371a1c2c423194d 0x7fa208c79f0182 0x96a0ffc2410162 0x65c37081ff0822) (w 0x36244f5885d06e2 0x2ae438a41ff8a2a 0x283412dc1510606 0x322c69c441181e2)))))) (q (q (q (q (q (w 0x5ac253444d86d2 0x124c447416b8106 0x131c300882d0f5a 0x101c0b5830b0822) (w 0x20c25385151b12 0x2ea43c2416b8016 0x1a0c3a281ff0b0a 0x1e6c04184a7098e)) (q (w 0x1e120ffc40702d6 0x1804447878306aa 0x5ac0ff879b098e 0x313c049416b880e) (w 0x56c3c287531752 0xc5418b8211029a 0x1d141da82ad0786 0x18bc60e8683111e))) (q (q (w 0x7fe3cd84c70c02 0x129c005840719ea 0x10321dac16b0106 0x20b21e1caa5141a) (w 0xa040c983c304b6 0xed40ff80f1141a 0x20c253840702d6 0x1e520b5c7910016)) (q (w 0x2cd20ffc5a50b3e 0x2cb41b8835f15de 0x2aec35e84cf13d6 0x7fc3ca85871b22) (w 0x2320ffc5a5005a 0xdc44e6408d82a2 0x7fc3c8435f81de 0x20c253800b02d6)))) (q (q (q (w 0x20e11383a28017 0x5ae4e682790a7d 0x161c33485cd1929 0x1bec2b58a3883ff) (w 0x65c66586db0436 0x273429f8039044f 0x161c267836907ae 0x7fe0ff82eb05ca)) (q (w 0x1e1a1d1c6990921 0xb470385510106 0x2732041c4070f36 0x3c467a8a0f0cca) (w 0x1741c943b586d2 0x1b6c37d86a707f2 0x173433481ef032e 0xd7c2678c950a7e))) (q (q (w 0xed43ca858707ae 0x15441b48c8b0106 0x20c23887888107 0x199422b4083880e) (w 0x65e0788d15139a 0x18043c383a30f05 0x129c0418407098e 0x1cd46fc40838016)) (q (w 0x131c4168c1d0d06 0xed626888348747 0x32920dcc23f0371 0xfe439783930dbe) (w 0x108429e8cad09c6 0xda45078a1f0ba6 0xd0402e83908787 0x85466889e08683))))) (q (q (q (q (w 0x146c04641b7836e 0x10461758226881b 0x129c041840d0015 0x1cb41a086a6881b) (w 0x10841e984e3195a 0x28344bd89cd08ae 0xd06645836901e2 0x27342c585890785)) (q (w 0xbd418b43c386d2 0x5445c88077055a 0xe8c3c183c301ce 0x101c2a8802d0682) (w 0x60e0c1878285eb 0xa6e238829b0f41 0xc0a17ac2f51275 0x2c3411343a3815a))) (q (q (w 0xdbc22781b71b0e 0x10420dbc587099e 0x323c42584df05ca 0x6dc29f85390b9a) (w 0xd7c267829b0746 0x16943ca858703fe 0x146c31d840d05ea 0x20c00584070aa2)) (q (w 0xec2005c793094e 0x370438f8149028e 0x379c35786a909ba 0x48c00880af00ae) (w 0xc5a041c1510606 0x35a0a3c2e50562 0x111a06bc00b005a 0x7742f785810772)))) (q (q (q (w 0xb5c58488a70cb2 0x6de26386010d32 0x7fe55c89890d5d 0x1c92113c0f10605) (w 0xb4295876d1c46 0x2a016c0d7080e 0x2e444c2429b8a92 0x31ec39281b7029a)) (q (w 0x35c203800b0f0e 0xc5a016c29b005a 0x23cc0a885a91a06 0xab43cd862f0d06) (w 0x6dc447879a836f 0x101c263800b0c02 0x6de253802d01ae 0x1b943a3821b0b2d))) (q (q (w 0xab436d86e3180a 0x90c0f9826d0332 0x150426f803d0476 0x23b468a828104fa) (w 0x180407881b705d2 0xb406b800b0a62 0x186468b4199894e 0x18443418e2e836f)) (q (w 0x252447981b70f8e 0x2ff217ac2db05a6 0xab417a83a385c2 0x223c45d87c685eb) (w 0x3ac0ff43c385ea 0x20c6e080ef081b 0x1ef43e083d702a2 0xe8c0db40838f6a))))))) (q (q (q (q (q (q (w 0xb6c16989490106 0x22ec3c24411855a 0x18040cc83c30822 0x35c20384c70016) (w 0x666253802d0536 0x223c1818d830f8d 0x68c0db42f585ea 0xc0c2068ddc836f)) (q (w 0x3c041803102a2 0xb8417581b70f6a 0x1ed40ff86ec8107 0x3ac160821503f6) (w 0xc5c18d80e701de 0x1e540a88303028e 0x36c11382f50106 0x129c0cc80ad01a6))) (q (q (w 0x131c00586010536 0x153401680d7080e 0x2e00585450016 0x1f4c3e48c930fa9) (w 0x1ab4378402d89b2 0xbb433540838442 0xd0c5b340d78c56 0x51e06d818a81d7)) (q (w 0x16020c5c4b10c8d 0x13dc29681dd0b92 0x666524820516a6 0x10f20dbc41908b9) (w 0x304354422791ce 0x2e241e4886e8537 0xf0e0b0850685eb 0x2dba203c19313d5)))) (q (q (q (w 0xa94099440d8d06 0x5943c64411814a 0x129e2ff85808927 0x138e0918b650725) (w 0xcc02e823d1ab1 0x149e08f812504c2 0x230a295c00b0f15 0x104618f8a510822)) (q (w 0x6fc09980a51ad9 0x178c2ff88a10b02 0x104432b8659186a 0x130c1ce839f0c36) (w 0x119c2178631119e 0x1962052c69909ce 0x284a099c57b05b2 0x296052839d8d32))) (q (q (w 0x632208c5db1a45 0x16b20c6c1b50a5a 0x1ac043820f04ee 0x66c46189df031a) (w 0xb6418f832914a2 0x185430c86570ca6 0x130c454839f0bb6 0x5a405286990c62)) (q (w 0x1ac086408782ce 0xa2c4ef8251031a 0xca4528819b1186 0x195c32982d9063e) (w 0x5946e1406b9152 0x130c03580a50f1a 0x59c05286990c62 0x2f467e406b810e))))) (q (q (q (q (w 0x1e943ae87730fbe 0x18c405284c31152 0x59c0b4814d0d32 0x1d6c02f87dc810f) (w 0x436239878a814b 0x21c0c6c1650f2e 0xca60b2852a841f 0xe740358087041e)) (q (w 0x39413b8b0680d7 0x21e30084c70d32 0x1e5a072c8950661 0x1e2c005820f88e6) (w 0x139e0a68c1484ef 0x230c296c0e717b9 0x307a2b5c31f14a2 0x19a42c388030a5a))) (q (q (w 0x18cc44a833105c2 0x195c40585f10c42 0x534263860114d6 0x21c40286991426) (w 0x1e942b582770ee6 0x1a64509814d0ee6 0x1a1c55a408784ee 0x21c16b8bc7191a)) (q (w 0x21e22f84c70d32 0x284c23380a509cd 0x139e3d18a730d32 0x2f1c01581071bb1) (w 0x186c273802b8492 0x9dc04387ef0ee2 0xae30d802a810f 0xa3405582f7026d)))) (q (q (q (w 0x186c1288431020e 0x15fc61a855c8157 0x11a4233850f0cb2 0x376418f86991426) (w 0x284c30d8c1f051a 0x230c52842778d32 0x143c32b428d863e 0x9dc2f885e3051a)) (q (w 0x39213bc6991426 0x2252072c24f0506 0x472141c3310556 0x7760ee81b500a6) (w 0xa0c17d8323050e 0x4d4509814d0caa 0x1a6407280e700d6 0x5f400e81e489cf))) (q (q (w 0x14b6325801d801e 0xa1c29681dd0cb1 0x18cc44a833105f6 0x2fc509814d09ce) (w 0x139e08480e70d32 0x2fc509814d03b9 0xc8c143801d0d32 0x139c2ee828305f6)) (q (w 0x2ac09a8a1301ca 0x424073806b0d32 0x9843aa401d84ee 0x17c13087a080d7) (w 0x2bea035c11d00d6 0x119c03540ab8686 0x29440cd828b0476 0x39c00e82ad063e)))))) (q (q (q (q (q (w 0xac07080bf04ee 0x1a645098a73029a 0x1da430d8087086a 0x742498086803b) (w 0xae1638178803b 0x7600e81670739 0xe82035c6131909 0x163433640878986)) (q (w 0x4408f40e189b6 0xdc44c940e58246 0x2b3c3744109832a 0x13b46ce416795d2) (w 0xcc57941dd8c26 0x9de5ca811f024a 0x196432d862f0d3d 0xc8e25283988507))) (q (q (w 0x10f4019801514fd 0xdc608f81250882 0x48c01a80370a79 0x2b9c18d439d9626) (w 0x90c01a893089cf 0x9f414080e50246 0x1eda296caa509ce 0x1f322b5c7b902ca)) (q (w 0x1cfc2ba4581800e 0xfec54b45758dde 0x165e26c8c9287f7 0x16f22cfc17d0369) (w 0x2a6c22b45a599c2 0x2c3f845ad939a 0xafc12f45b982ca 0x2a432882fa8b93)))) (q (q (q (w 0x1e0a319cb250492 0xafc18a464b92de 0x91e1d582468ca3 0x19862b085bb0c39) (w 0x1aa331c86309c1 0xd941c7406b89da 0x1a0450c46879712 0x33454e469f8c5e)) (q (w 0x31a235ec23d0172 0x1b7e30983e307d2 0x14fa370c0b91b1d 0x10f237fc19506da) (w 0x1ca605c8707883e 0x2732396c3d90705 0x1cbe2c38bff1746 0x1cc637286f3043d))) (q (q (w 0x1cd61c9808b043d 0x1d5619e85671075 0x14e23aec10b08b9 0x2da23cec53b1702) (w 0x18fc130479f894a 0x25944ee463f8ba2 0x10e432447a1897e 0xba44948c048f47)) (q (w 0x232429147a58c46 0xab422085d30942 0x12ec3aa47ab9a8a 0x2cc06186ae8eab) (w 0x30e25885028167 0xcca3d6c5cf129d 0x1ec633c8337149e 0x26c416481731cd9))))) (q (q (q (q (w 0x14a412e8b20906b 0x266241dc3431a8a 0x1b1a423c2cb017a 0x12b415c82cd11f6) (w 0x3584228484f8982 0x134c28148598842 0x173c22a485b87fe 0x6f417f82de90c7)) (q (w 0x163443c42df8542 0xb3432242ff9b26 0x24b2437c6ef0e66 0x12c50a487f8b9e) (w 0x27f244cc249148e 0x188c4878cdf109e 0x21fc321484f8ac2 0x36606c8bbe90ff))) (q (q (w 0x234a44dc4bf1415 0x1a9a453ccef0196 0x362418c48af8162 0x36245bd43198a2a) (w 0x21c421d48b58a2a 0x3a40ff871490e3 0x17402b844c9177 0x230e25a8508889b)) (q (w 0x135c22b48c787ee 0x235e2e889fc9193 0x18ca14dc0b10535 0x72c18e46338c36) (w 0x3b409148e783a6 0x2bc56f48e980ae 0x2f4165826491db 0xb342b4864891f7)))) (q (q (q (w 0x172611e85c89253 0xd4a49fcb1904f9 0x71c1324949874a 0x13e4284494f8392) (w 0x2d3c37644f98962 0x226106808892fb 0xcc2106ccbb052d 0x222100c6750402)) (q (w 0x15c354408987d2 0x161c4fd429780ba 0x26265768b8487d3 0x269e30989a5151d) (w 0x26f6342861317d9 0x11724ebc685134d 0x1392142c5f7050a 0x36c2251c5070946))) (q (q (w 0xf4665484d909a 0x1036276840c93bb 0x1684279861315c1 0x25e619e897893eb) (w 0xc724fdcd9b0cd5 0xdc1bb4a0d82be 0x140a50ac38f072a 0x28c626d8a2b87de)) (q (w 0x2e8251ac61314b1 0x41c1474a4382be 0x34a2523c61b04a2 0x7342944a4b9a36) (w 0x1b1c16182f0949f 0x19ac43c81f71bd6 0x1c0e38d87030c46 0xc6a146c28d0661))))))))) (q (q (q (q (q (q (q (q (w 0x14b45218a518392 0x2fda532c15f05d2 0x2d4457e4a6782ba 0x29ce31a8b6c94d7) (w 0x23ba53ac68116e9 0x18bc33b8c470416 0x2a5e3008681151f 0x24c22d8c20b0b61)) (q (w 0x2a6628a8aef073a 0xa601483bd06b9 0xd0c2b089051a89 0xef606088ae86bb) (w 0x185433e85f10515 0xbd61e382f4915f 0x6d415081d703f9 0x304009889683af))) (q (q (w 0x174c73141fd932a 0x2d62150c45708a2 0x1f2a1c0c38107be 0x4040d443df858a) (w 0x25bc3a68a328353 0x5943b9496f8492 0x59440349958ee2 0x12344754a338ff2)) (q (w 0x19a40f685b707a6 0x2e5c1d783150cd6 0x2a6e15f88e50c46 0x19240f583a90d8d) (w 0x2ba4567831d062e 0xdc01a898e953b 0x2ace05e8c72931f 0x2ad65208c1710b9)))) (q (q (q (w 0x9fa56fc113062d 0x3512570c27d0532 0x1b5435180b3083e 0x2bce02b805d0d9e) (w 0xb0c18a81cb0c89 0x15c41a3838e95fb 0x2bfe38d83d70796 0x91c48783a918c9)) (q (w 0xf2c63a86a8848f 0x108421186c715fe 0x1cfc43c845708a2 0x1bb437786e9126a) (w 0x20dc0fb88788847 0x2c063428d9895ff 0x1b7a451c6091145 0x180c24843e787ce))) (q (q (w 0x66633f81988923 0x21c236fc3631191 0xb9c27348718686 0x232630c8cf689cf) (w 0x1eba582c1590bbd 0x1e623d7c77f018a 0xb0c2474b0782ca 0x5945298798891f)) (q (w 0x13744fd4a538836 0x27ee6f187470732 0xb2469881d111e9 0xe64311886e9613) (w 0x1894246864690df 0x48c076888a961f 0xfdc6bb4b11824a 0x1acc4458d489627))))) (q (q (q (q (w 0x222e588805d00ae 0xa2a292c1c70a49 0x16043e54b1185f6 0x26ba58cc7d70b03) (w 0x27cc0fb85b50796 0x2c9e41b88790a06 0x2862599c0d504d1 0x17fc34b85770bda)) (q (w 0x59400587f48bdb 0x2cd62ba85bc9433 0x21e25a3c3cd1b41 0x14fa5a9c3cb0792) (w 0xe425abc1ef03ee 0x21ea4a4c3931292 0xcc4c74b598a6e 0x1acc6748e3e931f))) (q (q (w 0x2f046904b698d52 0x2d8a5b6c36909b2 0x107c39045dd8bba 0x1c86220843d083a) (w 0x352246cc24911b1 0x3845824b639572 0x1bc409280590442 0x377435686af1572)) (q (w 0x3a447f88cb157a 0x299415882c101da 0xb06174815f1486 0x29fa0ecc2d903b1) (w 0xd0c2208d45075e 0x12ec2e9892c85b3 0x2a544614a6596fa 0x359426b84d30732)))) (q (q (q (w 0x15bc68d8d3089a7 0x141409c88e48adf 0x4e626c84a5092e 0x22224bc4d915fd) (w 0xfe0498097007e 0x1702044cd5f0e8d 0xe4a039c50300e6 0x1d0c37d82971c26)) (q (w 0x29ea049c5990e82 0x57c56245998dd6 0x1d0e42c88f08e83 0x22ca42cc99104f9) (w 0x248c33e48b385c2 0x239c69848c38b5e 0x2bcc2e98b9291e3 0x26460928d4500ba))) (q (q (w 0xffc53dc4b917b5 0x70c4918908958b 0x2bce1f785069213 0x263254eca9d0a11) (w 0x14fa54bca9713ea 0x190a582c1e903da 0xea625a85030752 0x174c13f8b650a79)) (q (w 0x1ab25b2c5d70832 0x641a84b7585ce 0x1354399435197b2 0x35141b081b696f7) (w 0x5444c841b792d6 0x27a607689e89323 0x17424f4b818e42 0xe4c57385d7131e)))))) (q (q (q (q (q (w 0xd8c6c984551912 0xe7c539449f81e2 0x9161228ae094e7 0x16f42e081cb0e61) (w 0x3c46808d048e63 0x24c605b893095cf 0x30ca024c3e30091 0x210433382c70796)) (q (w 0x173c20e83a512ae 0x140c06589170882 0xedc03e43cb8966 0x6f4114808f012a) (w 0x23e4fc878280fb 0x1e0a114c0cb1335 0x1c943c143b792c6 0x1c961e6853887c7))) (q (q (w 0x250a4b1cc2b0f05 0x2c3cc49438756 0x27e60748b869337 0x18ac12182ed053d) (w 0x184c4d28200853f 0x17025c2c62f134e 0x1e0a500c38f1402 0x924610474b8e96)) (q (w 0x7d616b81f4971b 0x29ca5c7c5371249 0x80c0d54a7389e2 0x64c48081f88357) (w 0x2e5617781f10b2a 0x1fda0fccabd03f1 0x2f125cdc00b02ca 0x8f4428827f03de)))) (q (q (q (w 0xe940768d109743 0x49420f841d002a 0x2a144bf811f0a12 0x54c25980bf0d4a) (w 0x2a161e485088d4b 0x9a213bcb4b04ed 0xb5c56d88691512 0xb2c25c899685af)) (q (w 0x9046844997933a 0x2d2e1658d309513 0x24da010c0210f05 0x1c3fe4ba3818a) (w 0x1e2a5d5c80b1753 0x2b943c14bb1800e 0x2d365a6878295cb 0x992146c28d1425))) (q (q (w 0xb246988a1383a2 0x243c1d48b269767 0x239416682b90272 0x2cca09cc4b90c46) (w 0x2a4c4724185830a 0x28644014a93906e 0x2c9e2dc87fe9433 0x3372599c2af0cb9)) (q (w 0xe825dfc2610162 0x158443f435986b2 0x2f065a7860490ff 0x20e25e2c4d10a0d) (w 0x1ef44a089051ba2 0x241616186ee9073 0x7625e3c4bf1501 0x158403d41d985fa))))) (q (q (q (q (w 0x260e0b2898280f7 0x9c25eac0e715c1 0x1b2a5edc24d01a6 0xb8c65c46cb8ac2) (w 0x3d41b5845697cf 0x2fa6252850281eb 0x1e625f6c0390d79 0x2fb413d4bf78926)) (q (w 0x20ea5f6c23d04fa 0x1584365835d086e 0x275472689ce886f 0x273e25889809077) (w 0x12c42b089f11595 0x27c633f8a8e93ab 0x198a602c0f10f19 0x5943e64c158c52))) (q (q (w 0xab450b4c178f96 0xd0c4b0835d140a 0x169c27988ee942f 0x307655286a88b4f) (w 0x1cca094c1290ec5 0x12cc13b47338b1a 0xaf4606427782a6 0x30864c68da2983f)) (q (w 0x3832615c0c512b5 0x1e8c1304c2f8dd6 0xe9c67047a39642 0x1e521d3c5bf0b86) (w 0x235c3d14c358aae 0xb8c5ba47a38ac2 0x1964253865691af 0x20ee41d8782894f)))) (q (q (q (w 0x10962ec84250d51 0x2dd62b085670c39 0x61e0c382d504d5 0x1c7a621c2111999) (w 0x31443548cdd0ada 0x173c31280b5018e 0x313432389570c92 0x26ca623c23d0596)) (q (w 0xb2c6238647078e 0x312e12888ac9367 0x48253cca790f05 0x1bb2628c05d0182) (w 0x8ac1994c539572 0xbbc437422b866e 0x22146738d7d09be 0xcce31184cf10f2))) (q (q (w 0x17542e98ae312e1 0x2b642e044cf818a 0x2cdc487486f8b1e 0x188c25882470316) (w 0x36024b8c4db09aa 0xba442648f191e2 0x168c6018674909b 0x2b8e26b8af295b3)) (q (w 0x1e0a4ccc2bf1331 0x1294282424d849a 0x115c6448d52966f 0x2b5c2e04c03848e) (w 0x2b1c5df4c618b1e 0x188c4d882b7047e 0x1aa4120899c98cb 0xe346308c650dd2))))))) (q (q (q (q (q (q (w 0x15c31189b11806 0x1a5c0994c0387ae 0x65e1b481968267 0x333c420853711f9) (w 0x28e60e88a3898cf 0x31a60a880bd1be1 0xc745cb81c71cd9 0xe5263ac2bb11ce)) (q (w 0x1e0a63cc94307f2 0x95c12a417b82f6 0x9ae135878284ab 0x1e0a137c26f0f05) (w 0x9b43c142918522 0xb3e167878284db 0x1e0a16ac2d50f05 0x9a43c1427184e2))) (q (q (w 0x38e12b80e284d3 0x1e0a067c0cf0f05 0x3543c140d381a6 0x36e06d878281ab) (w 0x1e0a301c6030f05 0x181c3c146098c12 0x6060c087828c0f 0x1e0a124c2490f05)) (q (w 0xb4c3c1424b8496 0x99e133878285a7 0x1e0a16dc2db0f05 0x8143c14947928e) (w 0x28965128782840b 0x1e0a0edc1db0f05 0x29243c148f391e6 0x28fe51f87829493)))) (q (q (q (w 0x1e0a517ca2f0f05 0x2c943c14a6f94de 0x2be657c8782964b 0x1e0a5a0cb410f05) (w 0x21a43c14b3d967a 0x2296452878290d3 0x1e0a5b8cb710f05 0x30043c148a99152)) (q (w 0x215e42b87829803 0x1e0a35ac6b50f05 0x282c3c14c25984a 0x29b653687829417) (w 0x1e0a63dcd2b0f05 0x352c3c14c5798ae 0x32266ed8782990b 0x1e0a06fc0df0f05))) (q (q (w 0x2a43c14c5f98be 0x7ee0fd87828153 0x1e0a326c64d0f05 0x2ee43c1407780ee) (w 0x288e51187829773 0x1e0a28ec51d0f05 0x4f43c14b319662 0x22c64588782827b)) (q (w 0x1e0a06cc0d90f05 0x95c05044918922 0xd561aa87828143 0x1e0a319c6330f05) (w 0x95c12c41998332 0x228e451878284b3 0x1eba44cc8990f05 0x25bc3c147af84ae))))) (q (q (q (q (w 0x51e0a3878292df 0x1e0a46cc8d90f05 0x226c3c145dd8bba 0x2e365c687829137) (w 0x1e0a0fac1f50f05 0x6143c14bdb97b6 0xb5e16b8782830b 0x1e0a12bc2571071)) (q (w 0x285c3c1483993aa 0x61e0c3878293ab 0x23fc55e8ddd17f9 0x320a3c1c15105d2) (w 0x1fd2469c34d11a6 0x26aa50bc7f90a96 0x2fc5c049ab847a 0x298e38d8a629703))) (q (q (w 0x20dc5fec3d30cc5 0xe4a646c6230cd2 0x992647cb53168e 0x2aca546c0cd151a) (w 0x157c0554ab380be 0x30c2649c6551923 0x2b5c6b54c979a3e 0x337c2df8d61052a)) (q (w 0x35f443c88851a62 0x12e46234c9d8c46 0x135c4d98502988f 0x1dea4d9c4b9188e) (w 0x1e2a543c777150e 0x5944014c478926 0xafc3d14ca5942e 0x329e12581c28f47)))) (q (q (q (w 0x24125a1c6131685 0x158464e42b38566 0x26d45a549058b0e 0x32a62c3884c936b) (w 0x9b265bcdb90fdd 0x149265cc6030b8e 0x6c69441cb8396 0x158453e86cb15a2)) (q (w 0x330e0b1808e8a4b 0x184c31a84f10ce5 0x1aa4503871e9993 0x1e1a503c0c10226) (w 0x1e643c78785003a 0x7ea667c2eb05de 0x17ac1374cd195aa 0x1a140ec45db8bb6))) (q (q (w 0x8ae34b822a83b3 0x191c5cb83af0ae1 0x235c4224cdb857e 0x3345f688f5108b) (w 0x7cc0fb890291af 0x189c2b08bee83ef 0x33763238c4d0c92 0x20fa662ccc50a11)) (q (w 0x78c0174ce382f6 0x1912017c1890a5e 0x30143dc41898ba2 0x2d646eb41e39722) (w 0x13640788d05124a 0x34c00746458182 0x9ba5accc2514da 0x2b545924c0581a6)))))) (q (q (q (q (q (w 0xdbc4e58450964b 0x21ea228c4d70b12 0x19c40e7487b89b2 0x136409c41cf8c5e) (w 0x23c647883168273 0x1c1422980f105e1 0x1c1647589fb0842 0xf0a4e5c0370d65)) (q (w 0x135459b43c38802 0x27c630589f093f7 0x86c12f81d10b7d 0xabc6da4ce58576) (w 0x16fc0e9831499d3 0xffc0614cef8436 0x33de1ff85bc8187 0x1e0a67fc3f10b79))) (q (q (w 0x2fb23c1c15103fe 0x1c4c50a4bed818a 0x31841bf8d849a03 0x294418b4d038b0e) (w 0x1cf409f8b1294a3 0x243c1b681d30e42 0x136c258818b12e2 0x1e724b8c62309aa)) (q (w 0x19a437285cd0e26 0x7a46c2479d965a 0x35cc6c94d0595ae 0xcf45e54d098792) (w 0x110400d8179083a 0x2e8e0628ba3087a 0x64617781911205 0x2f2e481803910a1)))) (q (q (q (w 0x266411e8c4d11ad 0x8546c948d7857e 0x1cfc1f785710a06 0x1b3c36b86ad0dd6) (w 0x389c4bc8e6902f2 0x62c2e786250c4e 0x266406682bf0a36 0x15c42e88c4c8ae3)) (q (w 0x1c822b8c2bf0316 0xba460746258dc2 0x25e655e8ddc8c4f 0xdc622083a506e1) (w 0xafc7348e3912cd 0x2b413849998962 0x313637d8d0084e3 0x1ae46bf83c300c1))) (q (q (w 0x2e437086a70e3e 0x1b8606688d28d73 0x12bc1c780370d71 0x12be1ff8aa71506) (w 0x293a35ccd7f1455 0x2c4c1cc41d383a6 0xddc5d748d39116 0x1c4c5c980010026)) (q (w 0x10741cc86fb0dae 0x2eba1bbc5d317a2 0x11021e3c395078e 0x2f344f84a2b8c82) (w 0x19fc53985fb16de 0x327a306c60d0a96 0xc1454785190c72 0x2d043018c5f0b3a))))) (q (q (q (q (w 0x13b43098b2f00d6 0x12fc6758a0a8c73 0x264605f8990949f 0x130c39083c50741) (w 0x22fa597c4a10992 0x11c451948bf8992 0x2c65b447d88fa 0x11f43c68a338926)) (q (w 0x78c08f447d88ce 0x2ebe005878c83c7 0x311a107c45f041e 0x2f461078bcd88d6) (w 0x2f2c64fcb3f05b1 0xb841a18afb0dc2 0x269c55687790eee 0x1dbc1e2869909de))) (q (q (w 0x2654275877108fa 0x327a4cac20f17a2 0x145437080ab1312 0x12f436346e1847a) (w 0x5e400087210956 0xad416386ad0d9e 0x1b8459f89ab112e 0x1e041e2823d172a)) (q (w 0x1dbc1078771132a 0x26aa370cbd108fa 0x1eae1a18b3f0f56 0x1a64370877913a2) (w 0x2f443b8847d0ede 0x83c3c546e1841e 0x17942f78c70932b 0xab402f865719f6)))) (q (q (q (w 0x103c1ec82610ea6 0xf6627580c50a22 0x8f41ec84a11701 0x1a642ff86e1078a) (w 0x1d4a1ecc9950926 0xf640a6816919fa 0xf663708995018a 0x5d429189e905b1)) (q (w 0x1e441a18897099e 0xf1437083d9018a 0x5d623e8789132a 0x1dc216cc5570f2d) (w 0xab44ab80bd167e 0x1a6426485790cb2 0x103e267852287b3 0x124e3c487910686))) (q (q (w 0x1a6432c8c110abe 0x21c42182ad08fa 0x1eac3bb408782ea 0x130c3188bad099f) (w 0x1a64043876f0742 0xf643c5817508fa 0x117c3c64087979a 0xb64043800b07b3)) (q (w 0xb6615689aa810f 0x132432c857d099d 0x1dc416c876f0d32 0x133a275c47d041e) (w 0x18c432c84a70afe 0xb6427583a10986 0x5d434c876f0ee2 0x133e23e820f010e)))))))) (q (q (q (q (q (q (q (w 0x18c4253857f0925 0x128432c855f0742 0x31442182ad0882 0x15f62be879089d7) (w 0x21c0ba847d09d6 0x128432c855f0a46 0x210c15686990882 0x13ae062843f0ba6)) (q (w 0x129e253857f0f21 0x1962275c4eb099d 0xe842618631094e 0xab404381750d32) (w 0x19620bac4cf1086 0x1a640ba84c90afa 0x5d62678843055a 0x13aa249c51b0925))) (q (q (w 0x252c0ba84930a42 0x83c3c584cf08fa 0x4f609e817597a2 0x1dca107c00b0f2d) (w 0x1474056820f03c6 0x9d41f1814d08e6 0x1a640ba84c7027a 0x78e3c5845f0f16)) (q (w 0x9a2249c24d1971 0x20f43bb44a78302 0x9ac0b88de90ede 0x124405685f10abe) (w 0x143c28e88a90cb2 0x1a641f1814d02d2 0x78c0ba86030b8e 0xfaa09ec47d027a)))) (q (q (q (w 0x5c42f641758b0a 0x23a4552878283c7 0x1e34519818c87c7 0xfae5e58d78831b) (w 0x11f632a8ab10cad 0x124617788911205 0x2044415815f1385 0x1d32261c7d50ef6)) (q (w 0x251c53c817b15aa 0xd56301824906aa 0xa2a263c8a113c9 0xbac49a44c983ae) (w 0x2ffc5d28d7d1aba 0x133e31189270b0e 0x2d4c2c984df07a1 0x7ec53684c687a3))) (q (q (w 0x361442544c78492 0x444e544eb8b0e 0x2fba287c395071e 0x23d4063813b053e) (w 0x2394584849112ae 0x2a6a063c2cb0c46 0x3b4351413b85d2 0xd4570452381d2)) (q (w 0x1b64291898b19f6 0x17a201ac1310d9e 0x1e2a2bec2ef1612 0x1bb22f2c7990962) (w 0x12cc3db45e99ace 0x1ff40b2880a8bdb 0xd5e20283568bdf 0x18c63db80070f71))))) (q (q (q (q (w 0x29aa01ac23d0069 0x47c5f5805d1522 0xe7c26646d9824a 0x743dc439b8736) (w 0xc03146e1827a 0x100c6de474d81f6 0x1eae53b85ca8f07 0x23c41598ad71675)) (q (w 0x2d744fd871b0732 0xb5a41ec62302c2 0x129a16bc60316e2 0x11ac3c7489181aa) (w 0xefc56d48a98f1a 0xefe30185c710d2 0x23c6067824d04dd 0x14220c2c2d50309))) (q (q (w 0x252e0a6816316c2 0x7d2094c9750251 0x33c24941f58d2e 0xc2403f807c8927) (w 0x260b1800900ca 0xedc19585830cf9 0x129c41f85dd08b6 0x3c0c2818100de)) (q (w 0x2ee430980ff0206 0x16a42d5838280cb 0x1f6309867d08ba 0x1fe26880850a09) (w 0x1fc03e849d026d 0x10c416783b70642 0x1f6236800f1802 0x5ec0d7883f065d)))) (q (q (q (w 0x1bc038807d04d2 0x12e4032812f00d2 0x1965dc88b10f32 0x9aa03ec4f10269) (w 0x16ba09ac24b0362 0x178422e837b06fa 0xaac03e867d026a 0x2254111824b0c6e)) (q (w 0x61a03ec613065e 0x157422e86070bee 0x5ec0da81a5009e 0x187c41f8671064a) (w 0xcac0ce404f8c26 0x13c03e83b704ce 0x33c007810300d2 0x11b45dc806501aa))) (q (q (w 0x1960948508809f 0x13c0b1846d029a 0x13e45887990972 0x330c51a84b900fd) (w 0x13c598879902f6 0xc7c095826880fb 0x53428284d101be 0x1e6403e84b9011e)) (q (w 0x22a43c6804f1662 0x1ff449687ec809f 0x1f64728965103e 0x129c15685510972) (w 0x1fe27d804d01aa 0x14ec56882cd13e5 0x207c40b841d067a 0x282c21e84411946)))))) (q (q (q (q (q (w 0x16544be8a9281bf 0x2b4416689eb0ada 0x1fcc3fa894b121e 0x37e25c80df0ffa) (w 0x353c018894d14fd 0x10f4220862315d6 0x1fb43f187e5001e 0x2b406780df113a)) (q (w 0x63c03e82ad04d2 0x8e40da85490aa2 0x12e4027855900fe 0xc645484fb009a) (w 0x1e243c58a0b0f21 0x156401881830972 0xc645484fb009a 0x142420088710eb5))) (q (q (w 0x15442ac87910f12 0x58c0a684fb009a 0x1fe0b8879903ea 0x2d3206fc12b0a39) (w 0x9ac10185f10496 0x37c250807f036a 0x171c34b81f50662 0x22a401887990c06)) (q (w 0x124c00740318472 0x1e24221875280ff 0x1a42ac807f0f32 0x1e4203fc07100de) (w 0x37e3c4878b10e2 0xc6018807f1151 0x129c00781031775 0x1e2a03fc4930b8e)))) (q (q (q (w 0x13ec026812b8966 0x5340b18064826b 0x6162368135026f 0x37a032c08500c9) (w 0x258c125826b02e2 0x19411b832f0012 0x13ec02685c70c06 0x18cc24980d5001e)) (q (w 0x1fc06a800f0206 0x180c249846d030a 0x2142844009826a 0x8dc0948237026a) (w 0x1fe09b833880cb 0x19403f82ad1359 0x187c27d869d026a 0xc423680090f32))) (q (q (w 0x26454878d009e 0x1e5a018c55b0f2d 0x11bc3cb404f8aa6 0x263c6800900cb) (w 0x24c203fc105145d 0x1fca06fc92915a2 0x28841984103800e 0x1e5a09ac83f0386)) (q (w 0x11d400481379762 0x14400441858902 0x614026878a8013 0x2143c740098012) (w 0x14612481a8809b 0x61634487b117a5 0x220c3c5571059 0x11bc3c6419d99d6))))) (q (q (q (q (w 0x6be0ce8b070353 0x6bc0d8c47b0f15 0x80e2cb8788835f 0x2cb2133c2cb197d) (w 0x3b46634295852a 0x3a608f812501d2 0x25dc6d883d3135d 0x333c5d342ab8ba2)) (q (w 0x31a40f58026859f 0x47c18e8033062e 0xc2605e82bd024a 0x132218fc0bf0f41) (w 0x29e400f88f30336 0x604124860314de 0x4de09b878c8643 0x1e3a192c1510ed1))) (q (q (w 0x1c3c6432b987a 0x4da249c78b08df 0x4de23a848108d6 0x1e3a24ecc3b0f1d) (w 0x228209bc13702b2 0x5ec4a344a78492 0xc9228ec8f30993 0xc846684137826e)) (q (w 0xb8427545ab8c36 0x2b5446c8291031e 0x186c1aa83210f36 0x16ae3cc85ab0f26) (w 0x1e6c3c78d3310e5 0xca43cb819908e6 0x4dc2d5878d188e 0x146412945ab8f32)))) (q (q (q (w 0x23cc4a3807702f6 0x41c2188a2f03f6 0x186c4508321001e 0x155c3cb83290f1a) (w 0x1e6430185ab0f2a 0x315444341078492 0xc0443386811682 0x22fa0fdc6030c2a)) (q (w 0x18bc55b42538d2a 0x1ee4005856a8643 0x113c02e8c028ad7 0x8541a18b348b57) (w 0xabc6c98b7707a6 0x37c42938bc109ca 0x1c1ff815f0a0e 0x2c3c59b45e1818a))) (q (q (w 0x18de00487688c67 0x3292344c60917b5 0x17ac14246959432 0x17ae3098a72850b) (w 0x169a079c0f3160d 0x17ec4f845a78c22 0x1a764f78b068bf7 0x26f23d8c54b17f1)) (q (w 0x92458848678c5e 0x22564e78b06910f 0x101a44ec54b1645 0x33464144078b2a) (w 0x7b60f68d04819b 0x552399c58f0e65 0x1a0c31c41558c46 0xdbe1b783d08c73))))))) (q (q (q (q (q (w 0x1af21e8c5670cc1 0x14541ce4661818a 0x9de05f8276873b 0xf5235ec6150f35) (w 0x92406c43d585fa 0x259c12e895a81b3 0x9761a184b110e2 0xd0c0558a2b1aa1)) (q (w 0x2ecc42a48a1818a 0x20e56b80829153 0xa0412181f30555 0x2c3c54e42ab84fa) (w 0x1d1a458c5090792 0x1b1455a84211b3e 0x1c12362cc8b06d2 0x24941d480d7079e))) (q (q (w 0x2234285849718d6 0xaaa06bc62309b2 0x188c1748db11b52 0x31141b482988557) (w 0x1b7407a8c2908ae 0x3d60788e250e3e 0x2c9a14cc3290f31 0x4c1314457831a)) (q (w 0x33e2285c0c10242 0x51438347058c36 0x27a429186a3023e 0x22fe05f8c728e8f) (w 0x1e4117806d012d 0xaf404c830880db 0x2660a88079817a 0x3e4367800302f1)))) (q (q (q (w 0xabc15d86b10d5a 0x65413082631cd6 0x8f413d8bed04fa 0x1bc03481ac81f3) (w 0x9ee2c48cfe835b 0x1c7c38783f10c39 0x17402b82970d66 0x25ec29a898a84fb)) (q (w 0x1e6a184c5d301e2 0x213c06345358d1e 0x1e2a063c7990f2a 0x1e34387c00708ea) (w 0x175415b8c489263 0x32741af8d7d0846 0x2e941b4810f1362 0x322c311836f0b0e))) (q (q (w 0x1da43cc87950f12 0x1e544278790821f 0x1e52211c7990a8a 0x2d5a4a5c88516e6) (w 0x43c442878906d2 0x1e344a6c6990d36 0x24c429a87990b0e 0x25324b1c7930d32)) (q (w 0x2014410810f0b2a 0x1a6434d879912c6 0x3192087c5351262 0x8fc4ce45358002) (w 0x26c457f883710aa 0x16ac63c46998c46 0x5e22d5c623048e 0x26c449a8df30a6a))))) (q (q (q (q (w 0xe6436b884f0c46 0x1da419487990b56 0x24c626e878907ae 0x8dc19b8423021d) (w 0xb84201875302d2 0x1e1c4988ba718c2 0x16ac3c7871b0696 0x197c22484dd197a)) (q (w 0x1e6431187690b66 0x43e3c483d70652 0x26c45e485350d8d 0x159c5a544238c46) (w 0x108e57f83d70846 0x9942da801b0729 0x1aa415f8b970182 0x26c43748855052e))) (q (q (w 0xe545868698872b 0xe5c71280f501de 0x2bfc41b83850846 0x188c1eb810f10f2) (w 0xca43b487990f12 0x1dfc005877081eb 0x9640058694821f 0x17d44ff42598892)) (q (w 0x39c144828f05c2 0xe5630c81a31b9e 0x1e2c1cbc4750f1d 0x112432f8395197a) (w 0xca4063878487af 0x1c07a83d70b66 0x2c3ee40c78f26 0x14fc51b894a81eb)))) (q (q (q (w 0x1e643c48369139a 0x161c29885b30652 0xccc3c243d7818e 0x31c2c383290f32) (w 0x5c0bc40c787ae 0xadc11f8df304c2 0x35c2199c6d10dca 0x743b543d78576)) (q (w 0xdc01d81208847 0x14d617e833689bb 0x27aa2d5c1a30e09 0x22b40c785f11452) (w 0x16d617e86151836 0x2e3231ec1710c79 0x68460d46958302 0xbf459241018202))) (q (q (w 0x24c60f98d788d33 0x167a1d2c3a50e4d 0x2424007822d00de 0x178c2fa85f704a2) (w 0x167e20b81010346 0x6600d8019112d 0x158441a8d6705e5 0x1c9e15b8db485e7)) (q (w 0x115622a83cd08a5 0x17d4093854d0701 0x68c0de81c10be2 0x18442cf84170202) (w 0x1c185fa 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(4,12953264180),(5,139102516093015),(6,116558434312327),(12,37936842579973),(14,139103321989303),(16,103363288014900),(19,18135842856281024290144260),(20,116561655931021),(21,10773348932547776913412),(22,594280739471172763566899650624),(23,604183958513249633632395526277),(24,1646712),(26,30831298131823994318561284),(31,8818480512723420586124),(35,13825794191),(36,126457260597391),(38,15033565217),(39,1876088),(40,1040432129505288244),(50,14429659256),(53,1148557009174143191),(54,936843840987472005),(57,5172633493306766826251792895574064),(59,125906699345972),(60,35737684934681),(61,563012082606768164),(62,76775202215699644704063548),(63,9076766458802043297844),(64,9076622334260735811609),(65,38387896282753508818911248),(66,9664471073),(67,9335137992515239993397),(68,1652882090032988199),(70,450407795855368217),(71,1148550409083945012),(73,20937612838337926415639070233078210578),(76,4362510361),(78,10847149441632870776838),(79,563003285440184340),(80,340323245631276408314010312469946798882869),(81,436899746289295377),(82,7822320286348798533641),(84,1107991623890296884),(85,486445391383535689),(89,1824004580007124998),(97,4612194978517903646793),(99,7379269653164534194229),(102,454910295165779973),(103,84122639949876),(104,117108257235078),(105,117107988783156),(106,84122639835188),(107,314474553042879639991171342361),(108,959370087005102132),(109,117107988668468),(110,1463717709329129476),(111,309519165370332922820027269124),(112,572019281593229374),(113,954845044417790005),(114,17593863946245),(116,21762694039040366508900356),(117,4612194980717128228937),(121,572010484829167648),(122,9334953287748799856712),(123,34155475169369098644021280),(124,17115838899642535859787111778115502104),(128,1148524020133732487),(129,1026937271394009175),(131,100613635973172),(132,463918594066161671),(134,16711950420),(135,5608368711287790272536),(147,77077544414117043620905126),(148,1080973871396167761),(149,14227873885),(152,88255274563518880117104644),(153,1139543211641413805),(154,633902378359595161836838142124),(155,532513),(156,69827377766487),(157,4686036000755102965813),(158,139103321989175),(163,1031441424602669108),(165,1157557610485874752),(170,572025876515356719),(178,16979255381),(179,14610384306913283522592),(181,4058747614811174461495),(186,8191291231262276173935),(189,11611185204),(192,11074052148),(193,15369281588),(194,9408960995957830828192),(195,139654687866992),(196,68726724984883),(197,563017030140862524),(198,16980386006),(200,571987392802971655),(203,4685936913317500477465),(204,1148557009911996468),(206,106113140760661),(211,9445881510650816422063),(212,16711360598),(213,1035932929870848134),(214,1107986123915968649),(215,16711688345),(216,16711360596),(219,4990022472861050915551807011364884),(220,3689641581156839342086),(221,4648863265240792809516),(224,9408879926766491590809),(229,55531914272813),(231,77078356151934826311049399),(233,55529901105197),(234,15368847432),(235,860291443818004616),(236,9408979022450968158381),(237,76171329511625752029855796),(238,1148557008301646014),(241,76473450452700903064961061),(243,3800421132488084480022),(246,69825900978223),(248,30239925592079),(250,1139543209829204020),(251,61026586763311),(252,38387453335714109019439118),(253,77078356138404783492268084),(254,247727118711201797),(255,14942191480071398768646),(256,42540468498610616544949466179386720444),(257,7379269648765816676439),(258,1121499673590530100),(260,633902376145341804362129260566),(262,252558206309930223141543526404),(263,139104865656919),(265,508942495712141344),(268,117108257234996),(275,414377898989232148),(276,68725181440053),(277,1139543209829449888),(280,16174760113),(281,9445602263833748177041),(282,1139543209829392544),(290,10847144912741254455302),(291,572025877320769606),(292,12282388532),(293,12550823988),(294,12013690932),(297,1139543211977056444),(298,837769598262722613),(299,564561110920413586165705654325),(300,9334737114967692730421),(301,34154552728566126377877510),(302,4612140935321771122741),(307,68726725287989),(308,103365100077108),(309,1098981675118133300),(310,1098981675118002228),(311,1098976176620339252),(312,9002857882567747993621),(313,1876080),(315,55531847458841),(317,508966138433626185),(318,18777373904276899189622926607334391817),(321,5132063721736688662495436910100668),(322,8191322751510859112615),(324,104465886920854),(326,77380587377136758183821462),(328,1107989974219931700),(329,9408695262138332397718),(330,69826370838587),(331,1787969185918369801),(332,8322490455),(333,1787958190802116614),(334,2398351474449956642822),(335,571990141984759834),(336,10847149437785721061430),(337,2292135137996567806704209902288928),(340,2039910),(341,314474553042879642188718202902),(345,1842040971433844782),(352,572010483352526873),(359,4686031508153813434415),(361,139100906020916),(362,106115557072948),(363,77078356160944772532568116),(364,103909553528885),(365,139100905906228),(366,454903699236659205),(367,1148556456263917743),(377,311998673001197845845612339246),(378,56630687965263),(381,106115691372716),(383,572025879736737840),(384,140200551833772),(385,35735805804564),(386,633902378470275642222282490038),(387,1144019871287713966),(388,3800475183379724541977),(396,3800484178484686872608),(399,68725181480985),(400,9445881522748867059900),(401,15053106167432971141196),(402,10201079841),(403,9408852905719624155286),(404,16979533911),(405,123155503390753),(406,53332421533776),(409,14499703846868267417644),(410,463922444504342535),(416,38084963779533401053650969),(421,14905541237437054328885),(423,12885696545),(424,802215372107708032169250717765),(426,1148557007630295092),(427,62128917282833),(428,1031444175261311109),(430,4612194980716322824212),(431,495452589698260999),(439,572025879065714767),(440,27808430162463454560198676),(443,16949705682579025691499415636627980340),(447,62127776063527),(450,51682885181459),(458,1040432127760121943),(459,14295441504),(460,224306412503116),(461,123160135106767),(462,463926289104052231),(465,105007723020313),(466,33853465129440271045009424),(467,279807093676073700546348187692),(468,563017030140936269),(472,4169419074803425943564),(474,1004359347591594057),(475,106115557081140),(476,1153060606586691772),(478,1769943792292634630),(479,1148557006959288372),(480,463918595744276548),(481,436900845800923153),(483,3726625152293264719880),(485,4685909895568832258101),(488,802222928558244474498472001585),(490,9445881516148374601911),(491,508942496181952557),(492,15101239382),(493,8486403073003550941265),(495,954868682508107837),(497,38386088290167302222250009),(499,9408807865323961368719),(500,572019281995808830),(501,252558508504491642501588156455),(506,1646692),(509,508967237811183693),(510,56629077106735),(515,572013784303329327),(516,33853243727977340482420752),(517,572019282331172911),(518,77078356133924276428005582),(519,3984951630217435586585),(520,134702926586022),(522,1080987069898621072),(523,1148544911525994674),(529,9335065917326264549400),(530,119990389043708725337047044),(531,14351972260597132320786),(533,27203708975707365537128454),(534,307043285955912527111399260236),(537,139654687866952),(539,37783101282028116576337973),(545,68725986893841),(549,35738289086489),(550,31133455808768451700531209),(552,508963389251969103),(554,47834259382294),(555,139102583201888),(567,14362288213),(574,633901773896676373164203671724),(575,46733606707253),(577,84120693276744),(579,31133049948873632765902864),(583,562985690569318417),(584,572024226576769071),(585,14363033721),(587,572025878663061551),(588,1008928926910283980),(589,84023517582450822507331602),(590,123154966519841),(591,2292164853695851285129792976248857),(593,2555823798538430366061444473651232),(595,118209782014004),(599,153823748624187642602093403217713736884228),(609,623994323614014656020375576624),(610,609123930057148818479163039817),(611,1040449725718257716),(612,1098981675453751348),(615,4686036006804967317569),(617,15053106176229332672544),(622,39034340671495),(625,4990022472863264430258459691393032),(626,4649007398023202455628),(627,292764215503224854),(628,77380660758732454326886425),(629,572019281995743270),(631,1148557008704381135),(634,1148518521837396100),(635,1148557009912176828),(636,563003285440143392),(645,238718269719232517),(647,15089796980401340850194),(651,213861857525859),(654,9335151480223103819828),(657,1751930493294796804),(658,37783101282031963457568812),(659,25994598616594405698773012),(661,139096341798996),(662,19647332212725034982252566),(665,96768164659209),(666,9445881489759424348320),(672,572017629976780822),(679,1139516821281890471),(693,1139528365683712054),(695,572025878931587117),(696,567014320503649851265023221813),(697,4685981960860659458085),(698,37480722248663321169739820),(702,14905541237433698803765),(704,963886881375723584),(705,1076457079710187656),(715,4685981958111478079561),(716,27203930345656096844718084),(717,38085258954455229361668140),(722,279807093676060184251115978796),(723,9445881522747994726607),(725,1040449723704950937),(726,633902378359595112352035946518),(728,1144046262788145343),(730,77380661164109202516140133),(732,1139533859148005463),(738,40133852315665),(739,139101174472756),(740,562985691240636452),(749,135800693096500),(750,137999716352052),(751,34155733477830425617817632),(752,168800160858374197514638827182708870258713),(754,138552692973661),(755,124807321936022),(756,14905532220887924064300),(757,9445881515601102069975),(758,954863183070994486),(759,1144053407936053374),(765,1148557009912316124),(766,495452590436704303),(769,16980549684),(770,14905541230836763238432),(771,16443547700),(772,16443416628),(774,631425893781194101271981383892),(782,97926681115946059326627910),(786,119989282180510362326441990),(787,572010483352567863),(790,35738289086496),(792,963886880704634934),(793,563003285842657312),(795,12952436760),(796,631425893485992153446385975348),(798,91268592312357),(799,563017579627978772),(802,38386973832958183657906197),(805,1098976177224319028),(806,73751559406502081165688884),(808,562985691710398512),(812,1153060608667254972),(814,382838957635182617),(816,25995041347460474903633926),(817,3542202753600629358668),(828,1153061708313116862),(829,9298185943824139460677),(835,463924642991120452),(836,959370085729984564),(840,16711024712),(841,508960090381426753),(842,959367336212602932),(844,9408807857626910064692),(846,69824827531324),(847,1148557009375502524),(849,213856219611140),(850,53332018651161),(851,216055242866692),(852,218254266122244),(853,563009333223923732),(854,213858904293420),(855,222652312633348),(856,3318039),(857,224851335888900),(858,959351393092788276),(859,633902378470275654319527960798),(860,436899746692014148),(861,3350793),(862,16577388670),(863,3186967),(865,3252503),(866,20937612818534210665140840690178269188),(867,3320765255823988736044),(868,3350807),(869,563012082607030340),(870,10268852361),(872,3219749),(873,3252517),(875,3350821),(876,38386973769907787465433108),(878,3252519),(879,436896997912944662),(880,1139534415145738326),(881,3350823),(882,216057927548972),(883,14646976032994075500562),(884,217707194990636),(885,213861052039244),(886,222105241501740),(887,224854020571180),(890,2271810629665761341908344792809481),(892,167681563672652),(893,216060075294796),(894,220458121805900),(895,495452588758982663),(897,314474552378742799696000426038),(898,968374537145335961),(899,50583239294995),(901,3252549),(902,3318085),(903,123705326772311),(904,3187015),(906,14905478154053029838880),(907,3318087),(909,222657145061452),(910,508963389318815791),(911,217709342736460),(912,3394583758416736583686),(913,3318111),(914,495452590437032015),(915,68723436593172),(916,50583239565331),(917,1040437629076996246),(918,1035942826683719814),(919,453136229485999194528797089862),(920,34156213048132648741224464),(921,38388006967750691788636218),(922,6166050611981872510118567300399137),(923,69827377766453),(924,10201341985),(926,33853944789827131569438764),(928,4612122914325856264217),(929,2535568621801959056138523656634372),(930,9445881522747256512685),(931,963143042931192049318592937988),(932,633901773896676373164203933900),(933,1148555906574876724),(934,5639163528150468754710649362259974),(935,35737685065760),(938,563012081533165641),(942,4990022472863264961743147158880390),(961,508966136420245521),(974,2576138397605417973879515526840364),(975,68726725288027),(976,68725181480980),(977,4612194980716322758709),(978,4686036006802416959543),(979,88255274419400942658158596),(980,1842001386330562566),(981,633898146602546530435076145214),(982,563012082607030355),(983,9297843628468399939605),(984,77380661420850671200747726),(1051,69827377741886),(1052,44734867520721996592357428),(1053,9445881489757880590388),(1054,4686035998007196393489),(1055,140200686117036),(1056,69825297276990),(1057,382838957366747161),(1058,30225543850852327656562692),(1059,68725651185689),(1060,391843406298685460),(1061,572024230469492798),(1062,572017630178107414),(1063,69827377897573),(1064,34088551882774),(1065,9445881522748330311893),(1066,2361467000100808409132),(1067,84122639843380),(1068,391851654649405462),(1069,4169401060405856100425),(1070,60480052568134),(1071,65976335400984),(1072,51130982113313),(1073,67625804152854),(1074,72543961342588656793755713),(1075,9408979014206577369281),(1076,1148557007965921332),(1077,4686036006804967399511),(1078,84119082680392),(1079,572019281391910959),(1080,454914145604149284),(1081,2039880),(1082,136902083379264),(1083,864775246732394560),(1084,69827377872990),(1085,572017632325853206),(1086,1107986125593690175),(1087,4612194980716792684617),(1088,1646694),(1089,123152148201544),(1090,69827377872958),(1091,9076667379610039926836),(1092,132504573739080),(1093,15089819498398605377561),(1094,4686035998007800373303),(1095,9408979022453115945148),(1096,103364361756724),(1097,3172948079714691497988),(1098,4685981957011966451797),(1099,30240126828564),(1100,1148524020133584948),(1101,563005484463366196),(1102,631425591586592153365460287678),(1103,9445872508951536042172),(1104,37782732347146642385182745),(1105,117110606028852),(1106,117107988676660),(1107,46733808115765),(1108,2576175524018721153735848651767828),(1109,1148522370866495638),(1110,1148524020133937302),(1111,9408911456361728368806),(1112,37782510959200007860224032),(1113,1107986123714617407),(1114,463926291318824992),(1115,100062269603894),(1116,572019281996005438),(1117,2292093044105448341195183530106886),(1118,75566055071195379099189394),(1119,46730922041352),(1120,100617327526020),(1121,5172623587974540044265836049186988),(1122,9297843613625530097688),(1123,563003284903239712),(1124,1071983720075411639),(1125,69825498669118),(1126,116010759012502),(1127,1139534415481462938),(1128,1139541013222342862),(1129,240187571588602915924285325337),(1130,2292167330482734923580456246067206),(1131,2535548816272782953007241442533400),(1132,968374536339898420),(1133,100615582834820),(1134,572010484829126688),(1135,53332488618049),(1136,563017029805056045),(1137,563012082607030332),(1138,69827377725500),(1139,59927746158624),(1140,328793011515498503),(1141,33854018585810625662386222),(1142,25390246441303524520402950),(1143,9445881522749001547998),(1144,1098968479300739124),(1145,139100905914420),(1146,32989040255012),(1147,178676679950412),(1148,563012082741321796),(1149,68723033800729),(1150,572010484829143110),(1151,571992890495336480),(1152,56628540219439),(1153,34088551882790),(1154,572025879736934501),(1155,486444291267928132),(1156,631423173033954123608812273836),(1157,140200014872726),(1158,3800421139085892444185),(1159,69827377856604),(1160,571992890495377446),(1161,54431530385428),(1162,34155917900213722808369156),(1163,53332018872373),(1164,16712114228),(1165,8412616123095850721344),(1166,4685909894469454929945),(1167,8855464076159572877366),(1168,508960090381426720),(1169,140204578291884),(1170,4685909891719534927897),(1171,563017031214440493),(1172,68727060791341),(1173,83015275585544),(1174,454914145604223049),(1175,4612100396326712680473),(1176,4095636583414302564358),(1177,563009333559468052),(1178,38386900045993434027507756),(1179,414377898519330836),(1180,8855464086055177527368),(1181,1876040),(1182,1842034374364053553),(1183,38083524775852071021019158),(1184,8412616117598292582454),(1185,68727664648261),(1186,136901412388918),(1187,1098981675453677620),(1188,97926681115942210632744964),(1191,29140346839060),(1192,869299194304921745),(1193,68916151280405058473689108),(1194,4538191810746502094868),(1195,32989040254996),(1196,562985691240636436),(1197,454914145604149268),(1198,508960089106333764),(1199,37783101264013718066831385),(1200,4612194980716322824252),(1202,68725651431484),(1204,4169401060404647960601),(1205,454910296977907782),(1206,4612194980715517452305),(1207,74357940782199408342237236),(1208,2576175538527306917812122180821065),(1209,508960089911664672),(1211,69825297104947),(1212,14905541204448215752753),(1213,391858252256043033),(1215,53332622876704),(1216,572025879736918108),(1217,436896998315434009),(1218,81915763957782),(1219,633902378470275652120437309614),(1220,463924641380319239),(1221,30240126844950),(1222,139103053717710),(1223,47832446869511),(1224,30528513220562077840998425),(1225,391851654179504153),(1227,68725986730009),(1228,4612140935321771057205),(1229,117106310848599),(1230,68723033915417),(1231,68723168157721),(1232,609121813218970453612662358036),(1233,75566940623001156706558099),(1234,1148557008569901247),(1236,508960089911664705),(1237,46733271162933),(1240,563017031214342189),(1241,563003285574180917),(1242,1026890542418370613),(1243,131956697178221),(1244,131954817900625),(1245,508960090515800137),(1247,563012082338439233),(1248,62128917159968),(1249,562985691106377760),(1250,68723839205401),(1251,563009331411722260),(1252,83023128215684),(1254,495452589698629654),(1257,954846694020915332),(1258,4612194980716322824244),(1259,9408979014206107541697),(1260,508946894765105169),(1261,572024230469492830),(1262,2619698896935045136423),(1263,117657945956485),(1264,572019282331312175),(1265,454910296507842580),(1267,9408965501208202059959),(1268,328793011045695495),(1269,60480052568102),(1270,68727664713793),(1273,38387490413869084560539692),(1274,1148557009375387855),(1275,572019281996062758),(1276,2089231806845254059076751081005060),(1278,563017031214735420),(1280,4990044759106894406187790411268144),(1281,105011884302430),(1282,563012082606833700),(1283,16118796218247631296296920847959080966),(1284,83569729634328),(1286,436884902009765913),(1287,463922444504735766),(1288,109408319979558),(1289,490925348289355796),(1290,98531217821736868141146180),(1291,116556286443604),(1292,1139537163924217958),(1293,8855473099851636269140),(1294,8855401035659521876039),(1295,463918595878494230),(1297,8892344059559316553780),(1298,9445818439363969941556),(1299,495452589698654246),(1302,9445881522744773197999),(1303,1107986125392363572),(1304,572010485164662857),(1306,9408924967162288283820),(1308,4685981958108189401125),(1309,15101239320),(1310,508966136420106257),(1311,1148518521837371444),(1312,56631627399206),(1313,4685909879624235933721),(1314,9445872510601272983675),(1315,118209782268051),(1316,9445881522745175892020),(1317,250093508868991388305745813508),(1318,8855337958878606925848),(1319,68726255427657),(1320,35738289020960),(1321,5839167541),(1322,37480832969667857997201445),(1323,1135007166018068534),(1324,9408947495606255362220),(1325,1135033556780195901),(1326,1135017062092513341),(1327,56631627382820),(1328,633901773564567414845756317716),(1329,30226466255621552416792580),(1330,563005484463398985),(1331,436889297707253777),(1332,9371972920119111884869),(1333,14610393316862055751712),(1336,100616522317956),(1338,1148557009375371469),(1340,1098981675117879348),(1341,68725986951193),(1342,563009333827960868),(1343,3136320334185749331972),(1344,454914145604149273),(1345,508960089106317320),(1346,436901396831920160),(1347,72543961576791229438853144),(1348,549493036447866899),(1349,1035911484024823841),(1350,46733271146501),(1351,77380661434359821083853020),(1352,1787959290313760772),(1354,1837530776884428881),(1355,77078356160951921304854741),(1356,2089338270595290063989420543066116),(1359,3173083187703512612868),(1360,37480722248671019093557292),(1361,16710942792),(1362,34088551653395),(1363,53332421550148),(1364,69825498669088),(1365,572010485097603104),(1367,106115690905654),(1369,40135731388433),(1370,110621361578704934185582662),(1372,222652782518278),(1373,572019281996062790),(1374,69822679752751),(1375,9408979023552426025150),(1376,37782363340203724858834988),(1377,508960089911697440),(1378,563012082338439193),(1379,572025879736918076),(1380,5111781310923520682971924109066400),(1381,4612194980717128228900),(1382,4648867771589669011500),(1383,68725651284027),(1384,8389361723),(1385,9408965508355497582782),(1386,118209782145156),(1387,69827176046639),(1388,633902378359595188228338614447),(1390,1842020078028251140),(1391,2398355985746165424149),(1393,436896997912944672),(1394,9408924967160811806772),(1395,4685972942113311342617),(1396,563000535318634528),(1397,68726255427661),(1398,56631425687559),(1399,56631627227183),(1400,59380540940324),(1401,436900846203641888),(1402,463924644064911433),(1403,463924644199129120),(1404,1139516820878950452),(1405,59380540940356),(1406,563017027993190445),(1407,69827377741871),(1408,1148557007093506231),(1409,55531578957860),(1410,56629546852399),(1411,8322211925),(1412,572025875844210733),(1413,33853944789819433645621292),(1415,68725852823612),(1417,436895898267099168),(1418,9003002018100078477460),(1419,103908211408928),(1420,1117010369560707136),(1421,572024229395554336),(1422,68726255132717),(1423,572025876515348512),(1424,563009333827764284),(1427,1139533865389334624),(1428,74357129229057801099329671),(1429,1026867449788178452),(1431,76472860120800716390563846),(1433,382841706414252057),(1436,5172633490890096238072543470608551),(1438,1148557009375043636),(1439,83568588398613),(1441,9408839394920943370390),(1442,68725584339012),(1443,69827377619015),(1444,34088820334614),(1445,69827377856565),(1447,1824027674583752780),(1448,1783495277937418316),(1449,69827377635407),(1450,563012082606932016),(1451,56629546967087),(1452,1031441424938221620),(1453,563003286044188704),(1455,68725987065888),(1457,14942110415278106107910),(1458,74357129228998971589320742),(1459,4612194980717128228932),(1460,279803768539697356875224891396),(1461,563012080190726176),(1462,6752080344761731047497),(1463,633902378470248625024578281678),(1465,126452360945775),(1466,802222928558244474498941788230),(1467,436892599463739424),(1468,68725181661209),(1469,2576175538829759720132764454305838),(1470,563005485335814217),(1471,9408979023553701093565),(1473,463906499438460975),(1474,5192928284428276736205193574097084),(1475,2089231806845254059076751080964100),(1476,56631426162767),(1477,9799082121),(1478,959367336950964276),(1479,314470321470447071964445335577),(1480,100061396803607),(1481,10773353456489376153604),(1482,572013781216280623),(1483,563017030878896181),(1484,131405062922374),(1485,1139542655241158743),(1486,436900845800595473),(1487,53332622876737),(1488,255033179546553311831286497284),(1489,247615816287225004888133304345),(1490,572025879736934494),(1491,572024230469156911),(1492,1144030862041358423),(1493,1144031967324389497),(1495,139102583955577),(1496,14228070487),(1497,572025875709927444),(1498,508960090515644448),(1499,508963389319012425),(1502,1974374),(1503,30225359338372845508173830),(1504,314470925711986937148620578848),(1505,55313042283370591749333065),(1506,122602056712224),(1507,563005484463366169),(1508,232759931426677612220204130308),(1509,34088551882759),(1511,9445881505702342967468),(1514,10847365614963733708806),(1515,563003285842878496),(1516,52232909922324),(1518,29139205824534),(1519,53329870921750),(1520,436884899660742676),(1521,572010484829167681),(1522,2400521),(1523,562985691509088288),(1524,563003286044237904),(1525,53331481927712),(1526,3173222820734921252885),(1527,3689610048812018343940),(1528,4612122903329531928601),(1529,1819489987813892140),(1530,4686022496006085025847),(1531,14362312789),(1533,35737685082132),(1534,4095609582160590848076),(1535,572025879736934462),(1536,968358592548855860),(1538,9002970472558433034292),(1539,571992890495352854),(1540,4685864843627626668057),(1541,508967235931873297),(1542,32989040255001),(1543,53330676531260),(1545,7932955736241568268438),(1546,38387933104204405648506956),(1547,1139528367697559616),(1548,91816133935174),(1549,1148524020133838998),(1550,14646994047940528488452),(1551,35737819324441),(1552,77078356151939223887921345),(1553,98410317651988),(1554,125906363514932),(1555,132506252427473),(1556,423386197419933718),(1557,3726656680789191073817),(1558,1040435979809603750),(1559,30226466282644251840389124),(1560,1837528577726980174),(1561,38386715538020300621275180),(1562,2039920),(1563,563012082607079492),(1564,4612235519709502054470),(1566,83569393803297),(1567,6715263401312416636937),(1568,71636529450430094686429326),(1569,797199263834316873),(1571,16980295892),(1573,1148524020133707923),(1574,252566972018359216770139103300),(1575,131957436235919),(1576,328791911534084101),(1577,2140029502324100734982),(1579,1031424930250530868),(1580,1121528256127467544),(1581,423386199433338905),(1582,436896996301938708),(1583,77380661434346623454306356),(1584,572024230469304367),(1585,76473782561602588071436305),(1586,38388006967722100727685126),(1587,38387195238944507204976679),(1588,35737685041177),(1589,572025879535558743),(1590,68725986951200),(1591,1148557008704118973),(1594,562985691106353184),(1595,9445602264932789985425),(1597,135802303840308),(1598,6752080350259691896919),(1599,1148557009173881015),(1600,9445881518899099844731),(1601,454892702778163205),(1602,4612140935321771122740),(1603,633901773675279406685503455420),(1604,1148518521434718260),(1605,463918595274121235),(1606,38388006891177951707627582),(1607,572025877454987272),(1608,1067409743314329673),(1609,5192923331761572614705250539577417),(1610,495452590436966473),(1611,269899643983874461590041829422),(1612,3763527634444456501268),(1613,77078356151936474907336882),(1614,572025879736991852),(1616,139103322218702),(1617,54432000286740),(1619,98417969037364),(1620,4685981958109330333718),(1621,1148518522239320087),(1622,4649011904371877331020),(1623,508962289807368260),(1624,508962288800735305),(1625,1148538315932745878),(1626,2515298598248603998723620597235756),(1629,3763342978061292322820),(1632,1080917243191697440),(1634,64684910555972235048960032),(1636,1153061708313092311),(1637,2140065532221906542598),(1638,508967237542551600),(1639,572025328839942191),(1641,68725987065921),(1642,14905478154053365456928),(1643,14905478154053499658272),(1644,572013781216305199),(1645,901258132033129809411611992108),(1646,2535581002712844998079120905904132),(1647,572024230469533775),(1648,34156250045217882449068076),(1649,1148524020670701620),(1650,4169459592355054501933),(1651,69826370822199),(1652,35738087759892),(1653,8389304373),(1654,53332018855968),(1655,508967235394977837),(1656,382843355815747604),(1657,1157565307067269232),(1658,391847256133115929),(1659,508967238280945737),(1662,328780366661976081),(1665,572019281995890735),(1667,391843405828792327),(1668,508967237408383021),(1670,9408979019154983493822),(1671,121502545084448),(1673,572008833883758630),(1674,391851654649405465),(1676,1315079681447600149),(1677,55531914371117),(1678,968378385771577497),(1683,436884902143983641),(1686,1035941177416278183),(1687,508967235126427693),(1690,4686036006804967137335),(1694,495452590168531017),(1695,4685981954812607651913),(1696,382843355748802585),(1698,454910297112125460),(1699,17114986961677228093904426061900455940),(1703,572024229798355023),(1704,3726625148993857298457),(1706,563005484866117705),(1707,572013783632502857),(1709,436891499951816712),(1710,69826370871355),(1712,68726725271643),(1713,14462711280079942893574),(1715,68726724976693),(1716,1153060608667254845),(1719,4612194981816908292169),(1722,62129789599789),(1724,3763397025106856566790),(1726,563017031214809165),(1727,52232104517700),(1728,1819524072808636460),(1732,56631426015279),(1733,508950742452011053),(1734,53332018733109),(1736,508963389520404559),(1737,62128782958640),(1746,10847149437785721086006),(1747,68725584339004),(1748,563017030409134125),(1751,68726724984891),(1752,572024230267854903),(1755,62127776047141),(1759,6752310062980900307046),(1770,441397847553171511),(1772,9076667379610442629270),(1774,222105711386670),(1775,62129655373895),(1776,563000536124137532),(1778,222105442885678),(1780,900799092458987540),(1783,13429788191944442880044),(1784,292763115857379348),(1786,34155881069802362142638084),(1787,53332421566496),(1791,123314603001751481291939888),(1792,37480722248671019093499948),(1793,1148557008100139191),(1794,77078356079876674463203382),(1796,436884902144081945),(1803,1892424),(1804,869299194304921649),(1805,51131653275669),(1806,819738700769837077),(1808,1876070),(1809,106113677393944),(1810,69825095983126),(1812,237713202851774116047855476780),(1818,391843407708028953),(1819,1157565304919687264),(1821,1892452),(1822,6494001601646006837268),(1823,1837530776884461600),(1825,917576),(1827,572019281995980887),(1829,900775456986013778),(1831,1974372),(1840,1646704),(1845,1819489987679658030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a1c0c0fd1895 0x1a403781b311e2 0xbac2ca888480d3 0x1405880268367) (w 0x9e26c8334800b 0x78a19ac17b05f5 0x321c06589370772 0x12842ff85770fe2)) (q (w 0x184c5bf41e3913e 0x23cc1d98ad88773 0x18bc2bc83210ca6 0x1a7c28c43218c06) (w 0x122407f8cb28767 0x1a1c52a40ff8706 0x2ae28a80ab14be 0x1aa437481f70bf9))) (q (q (w 0x5cc1138707056a 0x145411e8897019a 0x33241d040cd8196 0xcc467182688aef) (w 0x18d407f88bc8af3 0x3fe1cf842f09e2 0x263427888d110a5 0x242a1cfc9d710ce)) (q (w 0x180470181d908b6 0xeec16880a08b3f 0x21a43a488530cae 0x3082050c6010c5e) (w 0x9c2168c6010b4e 0x60c479872118be 0x1284185847f0dfe 0x3812138c5ff151e)))) (q (q (q (w 0x1ed21ddc7d1027a 0x1eda2d3c13d003a 0x17f63e5813d003a 0x2984156833b1a81) (w 0x172a31ac0c5113e 0x35a46a842318462 0x18d412b87bd0abe 0x2e8a12bc7b50ed6)) (q (w 0x172e11382c71502 0xbd43624635817e 0x11345be82dd0726 0x2ad217ac51506d2) (w 0x226520885d0112 0x20ea03ac01f00e9 0x143419b465382d2 0x93c0e18677045a))) (q (q (w 0x184420b81a70be2 0x32443bb41a785fa 0x77c01f82308a1b 0xcdc17b82fb03c2) (w 0xfe0b484130466 0x77e11c8ab30eca 0x2a41988335128d 0xab44d041e18472)) (q (w 0x8c628484a10cb6 0x2ce2094c129093a 0x313c024843109e6 0x1b404a800f008e) (w 0x8c2023c1a1045e 0x6d402383ed02b2 0x18bc3098129045e 0x2b43c787871216))))) (q (q (q (q (w 0x6b4097857f02fe 0x184c3c281051216 0x187c350855d0bfe 0x1f042f68692808f) (w 0x1263dd87b30f6a 0x41403b8a2f11e5 0x184c2ae80470092 0x1172023c61f0d42)) (q (w 0x1c14338818f1422 0x17d42f985130bce 0x326a036c1050c26 0x24204ac2510862) (w 0x13cc1f382850e5a 0x3fc17083591156 0xab4327800f062e 0x8bc0da81e50342))) (q (q (w 0x4b40a681bf02de 0x5fc30f86a10afe 0xa601481051216 0x1f2c3e489730fa9) (w 0x1f3a014c14d0052 0xcec01487f1114e 0x15fc0bf80950a5e 0x187c350855d0bfe)) (q (w 0x1e4c03681051216 0x1a846238785008e 0x147451f40298c3e 0x180c3098105145e) (w 0x3f4067896e808f 0x322406a8a7080db 0x1b630a806d12de 0xa402480470909)))) (q (q (q (w 0xc5a014c61f0d42 0x1abc66b409190fa 0x2ed45ec85e0812b 0x1e240628b130f2a) (w 0x30f431d878b0ed2 0x187c350878f0f0e 0x57c03c40298052 0x180c16d84c881ab)) (q (w 0x29e44e4826c81fb 0xa2c0cd88f30342 0x180c07e890b0602 0x1e1430a80290492) (w 0x18b2014c61f0d42 0xb843c380ff82b2 0x41448581bd130e 0x1e3c01486130f0a))) (q (q (w 0x12c42b84129988e 0x187c3c487990aba 0x1e3c09487870f16 0x3f403b847c8253) (w 0x180c024812d9492 0xa609480290c5e 0x41403686070ab9 0x126094861f0f0a)) (q (w 0x1c2588cc51009 0x160409b878f0f16 0xa601487990092 0x12631786030259) (w 0x1222036c93d0731 0xa601481298c3e 0x10e42ba82af12ad 0x162413d8d090a2a)))))) (q (q (q (q (q (w 0x12341518af716ee 0x2c4c1ff8bb50a12 0x1e4c3ca823d1706 0x14dc4b5412d8f12) (w 0xc3c666890301f2 0x8f45c183ff0626 0x1cc21c84ae81f3 0x2a345f682e10622)) (q (w 0x1e4c1ff80f912ae 0x112409687950f12 0x444317863b0c26 0x7246c540f98f16) (w 0xa407c8786825b 0x266425888d681f3 0x1e2c22481110f32 0x1e3c01480f90f0e))) (q (q (w 0x5be6c6858081f3 0x1e0c0518c970639 0x121c0b0821d0786 0x1fbc2288b8307fe) (w 0x5bc3ee87f50fee 0x1e3c2c0823d0222 0x1572051c02901f2 0x2c5a07cc1b50306)) (q (w 0x157c2ba828305c6 0xf4c68483430b7a 0x123425084e516ee 0x2c4c5da82130a12) (w 0x5861ff80070c3e 0x180c32f816f82b2 0x1a4a0bfc7950f32 0x1e240bf87950962)))) (q (q (q (w 0x1e1c01480a30f16 0x2a9404a40298f1e 0x4c43a386ce812b 0x1b1c1e6885c8147) (w 0x16f46ba83af0aea 0xb8c173867d0b0a 0x4c624684d105c2 0xa630f80290911)) (q (w 0xc142fc82d30765 0xe84278842f18be 0x180c02386810642 0x11e309862f13ea) (w 0x7ea055caa70155 0x2cf4023856b1492 0xb14458417f8d02 0x1e640d6c4b10a0a))) (q (q (w 0xa46c6817f037b 0xd0c055417f82b2 0x200c3ef88011626 0x18ec2a8847f008e) (w 0x1e22023c0070b66 0x11c0de40ab990a 0x4a40ac817f0052 0x11e6f889f88053)) (q (w 0xc7418b81cb17e5 0x5fe1cc871b0566 0x1e3c3c380290f15 0x1c235878c8053) (w 0xb8422541bd8052 0x6fe3e2876b03ba 0x39c21f8419064d 0xd84092811f0716))))) (q (q (q (q (w 0x7ee04c877e83cb 0x77417083250c59 0x7ee01481bd03f6 0x1c0fd80990ee5) (w 0x2edc66d41fb837a 0x1b3c36b86eb0e7e 0x12ec0e885d502f2 0x271c31f826104ca)) (q (w 0x2a343b480c5125e 0x2a1a10ec2bf1b4e 0x87428d83431142 0x16442e0421d857e) (w 0x1bac35683f1042a 0x9940e881790d9e 0x1d540628b33138e 0x369c410877912c2))) (q (q (w 0xafc546821d057e 0x27210ec1bd03f6 0xeec44581e5073a 0xe642ff814d0dba) (w 0x12ac54785110e3e 0xf7431a84a1097a 0x1a0c206806b078a 0x3143e9861309da)) (q (w 0x26c45db8a62813b 0x98413285d10baa 0x7963aa8a8d1b4e 0x2edc13d86411945) (w 0xe24489853a8463 0xe9c2de81e9160a 0x12a43208ac119c2 0x79416482311746)))) (q (q (q (w 0x1f646b787550e4e 0x1f543b680c5013a 0x6f410e8b190fa6 0x1f7a04ec0290c3e) (w 0x1dba0dec00708d6 0xb843e481bd0896 0x1c3ef87eb03ba 0x276014809d19d6)) (q (w 0x1d4423e8c410ca9 0x23cc138814d0422 0x1dac18b83151816 0x1614627820b07ba) (w 0x180c02483c505c2 0x18bc20681dd00d6 0x184c276877f0d06 0x7961d181dc837b))) (q (q (w 0x1dea0dec1bd0f32 0x6f60de882b03ca 0x19543b582710a19 0x1241e285850416) (w 0x10340ee806b0c06 0x13b43bf86830c5e 0xdc42de41e58c26 0x128470e855f02a2)) (q (w 0x1241e285850caa 0x10340358603111e 0x26420f4c6830c5e 0x1f1403b881d0cf6) (w 0x2fc59741e983d2 0x180c44785850dfe 0x7a43cc820b80d6 0x11ac0de82ad03ca))))))) (q (q (q (q (q (q (w 0x12410587c083d3 0x7940f48cf31056 0x1e4c23581bd055a 0x6f60c687988093) (w 0x12604e80290092 0x37a04ec46b0051 0x17442e68b831312 0xc7c3b440df8192)) (q (w 0x1e1403b879083cb 0x27416281e483d3 0x1262378049013b 0x2fc4f482310e41) (w 0x1243c341e5897e 0x289a024c78b0f12 0x328432c420b831e 0x87634589f50af6))) (q (q (w 0xe840e182a7119d 0x27d4129821d0b46 0x7ea035c1dd00d6 0x154431c41fb99d6) (w 0x7ec02480290f32 0xa63c5846f013a 0x1e1a024c1f31995 0x81c68e40298052)) (q (w 0x2c0463f82fd0b5e 0x27601487990f0a 0x1074220898911a9 0x12cc06585d3083e) (w 0x8f43c78795122e 0xa404e87890012 0x276014819d0f26 0x187c05480770ab9)))) (q (q (q (w 0x27409441fb8c26 0x81e1dc83d4813b 0x87634685ed0bca 0x32c4d2895b0f79) (w 0x241ea83310f8a 0xee43cc42338d1a 0x27411c821d0466 0x81c3dd421d8052)) (q (w 0x1ed2119c68d1026 0x87434687eb040e 0x87604e80290466 0x154425980cd0f21) (w 0xb6419882e11796 0xf6c67642338d1a 0xb6419c814d0466 0x128406642338d1a))) (q (q (w 0x204c0f18133101a 0x58c5e58233101e 0xcc419c82e1107e 0x8e4004821d05b2) (w 0x276014809d0d1a 0x27604e819d0051 0x1a343bf82070ed5 0x27604e8128819b)) (q (w 0x1e62094c4230efd 0x33ac32f8aaf03ba 0x180c64983ba8267 0x18bc0ee89a50b8e) (w 0xc2c0fd87c50f7e 0x1c820b1c68f09da 0x4741188ca315da 0x17c18f84bf029e))))) (q (q (q (q (w 0x1dac3e087571c3a 0x194c0b181fb0f7e 0x476347846b0266 0x1102051c0a31085) (w 0x4f43cc413390c2 0x42c5cc832682c7 0x17dc126800d0ce6 0x184c13582690be2)) (q (w 0x32020cec60709da 0xab416a8647107e 0x12fc3bb8183033a 0x9d43bd87791ade) (w 0x11ac08e81630452 0x27430984ed0d1e 0x79418f419d8052 0x2d940c98b0a83bb))) (q (q (w 0xb345688b7903ba 0x110435583ad063e 0x1d820eec4bf017e 0x226c6f481dd029e) (w 0x8a4329819d017e 0x13b4309811d02c6 0x1e24014809d0d1e 0x33667580cc817f)) (q (w 0x1aa08ec1df0f89 0x33ac08e406b8772 0x2fc035868f019a 0x336014809d08d6) (w 0x11ac03582290efd 0x1e4c4508e4e823b 0x1ac066811d0f32 0x1ae014809d017e)))) (q (q (q (w 0x340d580750369 0x5ec32983310af2 0x1a3c0048ae505aa 0x1e22006c0290472) (w 0x2fc51a800d00d6 0x1e2c014809d09da 0x248c2c28ad2801b 0x8441168223199a)) (q (w 0x4444b4029865e 0x4600c8a830026 0x129425a86410b49 0x1e2c006846e80d7) (w 0x1e3c6c68786801b 0x1d63c5800d08ce 0x255c171821b1a8d 0x84c11e8e09141a))) (q (q (w 0x11ba04ec15f03fa 0x6ea03ac78b00ea 0x2fe393826107fa 0x1e6403a83550f09) (w 0x47609b81ac819b 0x1e3a0b1c2c5063d 0x3363c380cd023a 0x1bb20cec46d0019)) (q (w 0x29fc0598cd51baa 0x2bc41a6856501d2 0xe74109851514be 0x49400980e88357) (w 0x6b6352876881d3 0x1b5466a8d1b1a31 0xe740d580e90166 0xcac3b48ac315ee)))))) (q (q (q (q (q (w 0x341c383f50a2a 0x180c3178c63033a 0x1e3c3cc80cd00ea 0xd445a240e98f26) (w 0x59c1e4870b0d8e 0x2b0c2828b6b0a12 0xcac2588acf0426 0x292a0d5c46d070e)) (q (w 0x145461b801b0e3a 0x1b4c109816683bb 0xb0c3bc817702be 0x19240ee8b670036) (w 0x11b40d58acb0ac2 0x3a43c784b1159e 0x39840668075001a 0xd246574075801a))) (q (q (w 0x11bc03a8786819b 0x3a6233800c80eb 0x27b416280df0f41 0x3a403a40df897e) (w 0x1a943e2407588de 0x259404f40e99026 0x1d43c541678962 0x6ae0ac8df680eb)) (q (w 0x320ebc28703ad 0x6743c641dd8aaa 0x1a145c241df800e 0x1e3c0ef81ac83c7) (w 0x1c3ff41df8f0a 0x7ee675877e83cb 0x1c103c4670f19 0x308a0efc00d03be)))) (q (q (q (w 0x261c1008a2d055a 0x1854342862f1602 0x9dc40e420185fa 0x2cfc3b4820119d6) (w 0x1d40ee819d0f1e 0x11bc006846703be 0x77e2e381e2833b 0xefc43485eb0999)) (q (w 0x2b404f41e38d0a 0x1ef432188390b9e 0x3a435284b1123e 0x1d40ce87950c6e) (w 0x6740ee81e30f1e 0x1eb404f40e980ea 0x2b42f2879903d2 0x14942c589ea813f))) (q (q (w 0x203425f831f059a 0x27c40787751026 0x1dc0c0818f04d2 0x2a41aa86990516) (w 0x3a413a82fd0492 0x1d40ce80090f2a 0x1d600684670c26 0x27e30a80a900ed)) (q (w 0x1d63c5807508dd 0x225c39382c917dd 0x54c4e040e992ae 0x1d42ac800c833b) (w 0x35fc55384e4801b 0x1e243c88bb50686 0x3634259895280eb 0x343c785450196))))) (q (q (q (q (w 0x78e2a2800c83bb 0x1e620f4c6110101 0x11ac3b442018f46 0x6fa10ec1dd0437) (w 0x44423f87bd0f46 0x11fc3e041bf8a8a 0x774006821d037e 0x63410041bf8f0e)) (q (w 0x2c6440281e31002 0x774003861f037e 0x6fe1a188a6831b 0x11ac3b7846b0eee) (w 0x340d181e303d2 0x6363c381dd031a 0x1f7c0f181bf1001 0x187c003818d1632))) (q (q (w 0x342a4800d0a9a 0x31bc0ec8134831b 0x93c3cc86110d0a 0x68c20b84110be2) (w 0x634006878505fa 0x1dec0758776826b 0x26dc49941bf8ede 0x34742a281bf018a)) (q (w 0x343c282fd0346 0x4d63c78135031a 0x343419885851885 0x2caa0dfc68518de) (w 0x245205cc0b9083e 0x2e40ecc01107fe 0xb844d289031796 0x4d43cc8531037e)))) (q (q (q (w 0x1e243ca800d031a 0x33740f580728173 0x59c47a862117da 0x112401482ad0316) (w 0x30c2688011047a 0x12c41ff8509029a 0x198438381d88053 0xa2039c9031796)) (q (w 0x1844298807305c2 0x12c4224818d001a 0x1e2405c81350f2a 0x1ce1a184368053) (w 0x342a680290f1d 0x1f7a05ccbf70053 0x1514003880110fe 0x30c00388048187))) (q (q (w 0x34258854d001a 0x152405c802903ca 0x17c44f34029801a 0x157c20740b9882e) (w 0x381423386591282 0x13bc6378ca110ce 0x30e276868f0616 0x1f1209ac5450f79)) (q (w 0x2e43b580c319d6 0x634014846f08d6 0x2f540db40c3801a 0x29fc35383f10db6) (w 0x10fc641841f1962 0x1fac11e867b103a 0x6c09981fc82cf 0x27a40b3851b0146)))))))) (q (q (q (q (q (q (q (w 0x1ebc44b882b0fd6 0x1cc3bb40a38efe 0x1e42039c77b0ede 0x3143c4879506ba) (w 0x4f4051854500e6 0x18442a484ed0186 0x11bc235854d0a62 0xa6006818d0052)) (q (w 0xa43c283550f31 0x1ed464287bc80e7 0x9242d540a38f76 0x30c2a280a28187) (w 0x1f2407587d08147 0x58c3e740c3823a 0x30c0b187d4823b 0x28c2a28769023a))) (q (q (w 0x15340398029001a 0xc842bb4073801a 0x1ca051c9f50d02 0x1f8a039c00d0a92) (w 0x21c43c440c390ca 0x151406181710966 0x280208ec00d0a9a 0x9aa099c3ff0686)) (q (w 0x89447981c30496 0x8440998759045e 0x2242099c603036a 0x6940cf800f11e6) (w 0x318c08e88f10266 0x180c034862f0c22 0xa43cc85450186 0xdda034c00d0a9a)))) (q (q (q (w 0x5645f5843b16ee 0x4763f383430966 0x144c066815900e9 0x197c061811d00d2) (w 0x15342a284490a62 0x1392034c00d0052 0x140c4968d7f1962 0x246c1ff8aa70966)) (q (w 0x1a43ea87c90fa2 0x15342a284490cbe 0xd9c4b54069801a 0x335407b85bb0d5e) (w 0x50458184ab063a 0x14a406480b70292 0x1d61a189e310e2 0x3dc1bb81411a89))) (q (q (w 0x2de25e84ab0686 0x302c0bb8be500c1 0x377c1b383cf0aca 0xf1c1f8801312d6) (w 0x32c41bb40138686 0x1d400980b7125a 0x20443f0880d0686 0x112429880690f9e)) (q (w 0x1cc2a685450222 0x582009c00d0052 0x1f8c40c877702be 0x1e24301816e80c3) (w 0x2ddc46940698cbe 0x1dec1a1815f154e 0x197c03080690fce 0x1e3c3c386030a8a))))) (q (q (q (q (w 0xa403980130f32 0x4e006854d001a 0x12cc5cf8a8501ed 0x297432440619586) (w 0x30c642856100d3 0xdda039c4b10c76 0x299449683430d72 0x112403987e71032)) (q (w 0x14c42a2854d0962 0x1f42039c029001a 0x1f2203ac0eb0a8a 0x1cc3ea80750a9a) (w 0x4e3c78013001a 0x18442ce80a30f31 0x1514055879080e7 0x4c01480730a8e))) (q (q (w 0x2fdc009c78f001a 0x1d6623879880e7 0x1c3ef8c851001 0x153400680290a8a) (w 0x1e3c0398013001a 0x1ce12484168027 0x1cc3c286a50c6d 0x1e3c00680290026)) (q (w 0x1a0c30186b68027 0x4c3cc84ed0c22 0x1e52009c00d0052 0x15343c8878913aa) (w 0xa4006801303c6 0x342a480070f1a 0x135c283400d8f16 0x6ac4e080f707e6)))) (q (q (q (w 0x34740e0401382b2 0x2b32014c2fd0346 0x243b54073825a 0x41414840a38f66) (w 0xcc08a88928157 0x1f440048776816f 0x326232800c8187 0x2f82066c1591769)) (q (w 0x57c11e8b83008e 0x157c13d85de808f 0x4c418b82ad0506 0x2ed428484a1091a) (w 0x1804317863b0c3e 0xcac08ec3ff001a 0x4c6309877b0ef2 0x1abc36e8a910489))) (q (q (w 0x16146ba8bf30dd2 0xb8417182e70cfa 0x85410686ec8267 0x38246938a510d5e) (w 0x15c02e8133154a 0x184c1ff811d09c6 0x57c317800d0852 0xe344958b42823b)) (q (w 0x17c37a414186c2 0x4c408e879482c3 0x32430f86a10f0a 0x26e428341318f12) (w 0x32409884d10656 0x1da2098c7870f1e 0x1435741638192 0x3334672830d17e6)))))) (q (q (q (q (q (w 0x84c17086790b0a 0x2ed4268823d012a 0x12e43cc416782be 0xd9428a861c82df) (w 0x2fcc272870d176e 0x16142de8d75075e 0x123432f82e10cf2 0x85438a418b89a2)) (q (w 0x57c5528d270d5e 0x18720c6c05d00ae 0x2fcc2b083cd0e1a 0x231c49385bd09ca) (w 0x19e441286210b0a 0x634170818b0cee 0x13442718785023a 0x25a41ff8bb5091a))) (q (q (w 0x184c22484350cbe 0x57c098800d0852 0x24046ee413182c6 0x1e2409887948317) (w 0x3423087870f1e 0x63623287688263 0x58c09880d506a9 0xd942b0827c81ab)) (q (w 0x149c27280b104f6 0x1e4c3cc82bf118e 0x24841ff848d09c6 0x184c21a865f176a) (w 0x57c224800d0852 0x2294325419f8f12 0x92430484a7179e 0x1a843ca800d033e)))) (q (q (q (w 0x58c098861f01aa 0x13445da878881ab 0x58c06a879502be 0x3423087870f1e) (w 0x4c63098a9681ab 0xb1466984b91161 0x540028160833f 0x6961f78b7709c6)) (q (w 0x7f44ab82af008d 0x4c4006404782be 0x11720d5c0d50f32 0x2220dbcd2d0096) (w 0x2b3c2848ae90282 0x145457b817f094a 0x231c006865f116a 0x16cc3c48e4f02be))) (q (q (w 0x3540d587850f26 0x352044c78f02c6 0x2dba0a0c00d08be 0x11943b5417f8d0a) (w 0x255c393806a8357 0x88c41f88c280d7 0x10c07c41bf845a 0x3e2021c3831a5a)) (q (w 0x10c22e81b70082 0x333420a817483bb 0x10407c8211046e 0xdec22e804b008a) (w 0x3421486130c3e 0x2a453c8698808b 0x5fc3cc404b8492 0x267c3c240f98282))))) (q (q (q (q (w 0x23d46db8bbe82eb 0x1e4c1798073032a 0x262c0f7823d07fe 0x58c0ba80f882ff) (w 0x1174053825481f3 0x146417c83e10bf2 0x18043428abf11de 0x10a4309862f13ae)) (q (w 0x340a080f90f32 0x253c0358920814f 0xe4c2e18117022a 0x1174384836116ea) (w 0x10d430980e70a46 0x441ff800d0852 0x1ac0bf885080d7 0x58c185865f0f26))) (q (q (w 0x29c3c2878f0282 0x3422f87890f2a 0x29e701879880d7 0x58c05389970f1d) (w 0x3422f814100d6 0x2a3c22282d680d7 0x182430981df0d0a 0x340a0806b0f32)) (q (w 0x60c03d8790814f 0x228c13782ad02e2 0x3e630480d3049a 0x6fc02181dd0eb9) (w 0x3421486130c3e 0xb5441f8ad28087 0x117413485dd07c2 0x3c08580db0302)))) (q (q (q (w 0x184c07c8043008a 0x117c0b181110852 0x29c006814100d6 0x10e006845f0f1e) (w 0x1e52022c6130095 0x3430480450086 0x11843c4814100d6 0x4cc04a4043801a)) (q (w 0x441ff815f11d2 0x14c430987850f0e 0x3423087890c5e 0x11943b480430f2a) (w 0x67a022c78f001a 0x27f40dc404b82b2 0x17431081bb000a 0x138c44e821500ae))) (q (q (w 0x57c1708a0d18ea 0x1ecc1ff8bf1057e 0x197c3e087b50f8a 0x3423087690852) (w 0x11406486130086 0x57c4748166800b 0x2f2c0ec406b8022 0x1e1a04acaa51206)) (q (w 0x1ae30f86a100d6 0x231c17181a50d8d 0xafc0f581c70c66 0x130c0af85c917e2) (w 0x184c03587d51056 0x27f2035c00d0852 0x31d444e88450c42 0x25640af82e10182))))))) (q (q (q (q (q (q (w 0x1f242e48bf1057e 0x1403587e70fd6 0x10c00684610ed2 0x163c780450192) (w 0x35e2022c68505a1 0x20fc4818bcb038a 0x16140fb867d05c2 0x2ed2035cd670b7a)) (q (w 0xf4c6ef86f30e6a 0x16f40fb859b0dca 0xffc2b08b551ace 0x340228798814f) (w 0x299c10f40f98086 0xccc5df86f301da 0x16142e081eb00e6 0x1ac33e85690ac2))) (q (q (w 0xffc11e830b0cbe 0x10a035c09505c2 0x18844d880a71c76 0xc2c309865f00d6) (w 0x1e2407c80430a62 0x1da43ca800d08c2 0x1e3c06480050f0a 0x2302002c00d08be)) (q (w 0x2b5422e829306fa 0x202035c1a30c26 0x140b181a30c26 0xe42053c7870086) (w 0x84429940c9852e 0x1dfc471877681f3 0xab4091810b8ef6 0x12840b6804d1592)))) (q (q (q (w 0x2e2c00f8023162a 0x8b40be81b500a6 0x15142d480e71212 0x22bc14484110bea) (w 0x11420b806b148e 0x10a430f80a705fa 0x1423280430346 0x68c040401f801a)) (q (w 0x7c05c87870ed2 0x34021800508ca 0x4743c240058c26 0x11843c7878902c6) (w 0x7e3c38795001a 0x1e243ca816f12d1 0x22ec12d40238f1e 0x58c2308022809b))) (q (q (w 0x7e00f8787001a 0x8e1ff8a7b0f31 0x1e240068043008a 0x58c3c7800d08c2) (w 0x131c22f8795003e 0x160068043000a 0x3423080890f0d 0x11944cb8768803f)) (q (w 0x1400681310f32 0x152400240438f1e 0x206548898a80d7 0x19c2d081b70369) (w 0x36c2f8800f0ce6 0x228c2bc826b02da 0x296416a817b144a 0x184c00f82390d1a))))) (q (q (q (q (w 0x118423286090852 0x1ac0068043000a 0x19e5b181fe803f 0x25bc137818115a9) (w 0x129c1248609114a 0x3400f804315ca 0x3422f80050c26 0x1e3c1958cc0800b)) (q (w 0x13b426887870222 0x29d43cc401f800a 0x13cc27883a1003e 0x7e006800502c6) (w 0x1141cf85190141 0x184c53a84cb0d0a 0x3400f87990852 0x1427984f10742))) (q (q (w 0x49c3378744803f 0x304c2fa824f1192 0x132c0e7845908b6 0x180427984f10742) (w 0x29d42cf80d50346 0x13c41d084ed001a 0x7c3cc800509e6 0x13b4025878e803f)) (q (w 0x10e00f8787000a 0x11600284ed0f1d 0x7c022899702c5 0x1ae0a68b5e808b) (w 0x58c3ca81531769 0x23a044c00509a2 0x7c268808900d6 0x1e3c0228043000a)))) (q (q (q (w 0x1e22002c00509da 0x16002800d08c2 0x1cf200fcb4f1769 0x1e6a021c90f11c2) (w 0x36343fe4045800a 0x12cc3fe406b8fb6 0x11741f285428113 0x68c38288cd0bea)) (q (w 0x23e1bc8617020a 0x89a050c105025d 0x32c4ad89370056 0x29e39b87988057) (w 0x136c311825d0085 0x4015404389aa 0x1b5467684fd0c4a 0x136c589871b16a2))) (q (q (w 0x1e2c4bf804509aa 0x38642e0402b8f12 0xbbc0fb866c8173 0x22c19e8a8281ab) (w 0x35d42e087311866 0x2852045c2ed05de 0x15f44b8833d0e2e 0x10e518804304ba)) (q (w 0x2e617086650171 0x1b0422080190d4d 0x8f45e5849b17da 0xf5c6bc41178e52) (w 0x212c04d81d8823b 0xba431582af053e 0x8f460389110072 0xbb42c380948137)))))) (q (q (q (q (q (w 0x153c197412799ce 0x1d9c55782371a3a 0x55c41987810fb6 0x1f1c675815302b2) (w 0x19b2097c14d000a 0x2dca098c66712aa 0xcf43c8842d0a8a 0x8d4220895b0f2a)) (q (w 0x29c3c380cb19d6 0x1e1426a84db029a 0x4bc0ac84ff0a02 0x2102053c7890056) (w 0x9421e80e31166 0x1c40508097015a 0x1dea012c61b020a 0x8dc01281fb046a))) (q (q (w 0xfb40a68085069e 0x12cc28183ff0a06 0xac09780a70f0a 0x1d6411b8024810b) (w 0x2143b787c902ae 0x1e14259850307da 0x564097814d014e 0x9601581530056)) (q (w 0x2542042c1590055 0x45c3b382ad05c2 0x22403581571356 0x1ae0a680050892) (w 0x25e01588610049 0x10c3cc822b0f29 0x14040a684490116 0x199417084d509b6)))) (q (q (q (w 0x25c1a781170f12 0xac012808500d6 0x9403583cb0892 0x1e2c01581530056) (w 0xae0828768804b 0x4aa021caed01f5 0x1e3a035c79708c6 0x1e5c035808588d2)) (q (w 0x22e462877080d7 0x10aa04bc2170b81 0xd4a050c36506da 0x2a4409140a78036) (w 0x743e140cb852e 0xd9427040e3827a 0x4ae25f8770822f 0xbbc0f8837f03f1))) (q (q (w 0xadc16486e8825f 0xf601e83928267 0x1da201fc69b007d 0x1e2c3c887891856) (w 0x1e5c03584630aa6 0x3fe17480fe80d7 0x196018806500d5 0xda42c3820b0e5d)) (q (w 0x90405380c880d7 0x1c7c385899d11f6 0x1c9c17840a78982 0x20dc5e480c112ae) (w 0x32637e870115fe 0x2e1a0a0c68f034d 0x165433641639512 0x1aa435786e91b02))))) (q (q (q (q (w 0x23da02ac05500b2 0x170c2e08b750b12 0xaa4101879482cf 0x1943c6878f0f36) (w 0xb43ed416d8f2e 0xffc68785fa82df 0x1e5c1ff850709a2 0x5d639c879502da)) (q (w 0x18bc33f860b0b59 0x5d43c4417f86d2 0x59423d87ca82eb 0x1e5c032878d035e) (w 0x1ec423d839a832b 0x67e317867f0bf6 0x6540cf84d10199 0x31643cb817502da))) (q (q (w 0x1e340ba811102ca 0x5d4241879700ca 0x1e3c032878d02ca 0x196032878c819b) (w 0xb2c25c85530215 0x21d2085ce350efe 0x1f6416584b911c6 0x26fc3cc4165835e)) (q (w 0x1e5c085879702ca 0x1da40d7834e8217 0x334032810b02a6 0x1eca085c7950f2e) (w 0x2b143b581af11be 0x1f043e283ff0972 0x42e06687970216 0xffc0118c6d0efd)))) (q (q (q (w 0x26ec26881848047 0x1dfc3b684b905fa 0x8c0a6815302b2 0x42c3cb816d0f2a) (w 0x3343cc4023819a 0x6bc1a783ff18da 0x1e243ca87970046 0x432011c0310f1e)) (q (w 0x8c032879714a6 0xffc0af88dc8047 0x1ff44c188148063 0x8e2ab802280cb) (w 0x136443d8b8f1851 0x8e0118796819b 0x2fba085c1f30a79 0xf413f410d85de))) (q (q (w 0x1ba454882970d52 0x49c1ff809505de 0x3034504403d847a 0x76405b898a82cb) (w 0x2d4541895d006e 0x87c5a786f6806f 0x12842c783571376 0x14842238cf70b86)) (q (w 0x5c01b833b067e 0x10a40b983ff015a 0x43c3bf87730c02 0x1dd43c08165158e) (w 0x23d41308c0d0ef6 0xde21a8023047a 0x25400881270219 0x54c36c40b78f2a))))))))) (q (q (q (q (q (q (q (q (w 0x98c0e680b6821b 0x4b401e40b7847a 0x1e5405880c107fe 0x326205bc0b7007b) (w 0x2dc3cd41658c8a 0x35e404040b78f1e 0xadc24881330103 0xf408641338c46)) (q (w 0x7dc0f58ccc807b 0x20b41ff809500e6 0x204374403d807a 0x102c2b1866280e7) (w 0x35455e84951b26 0x73415a8073059e 0x98c64181cd0266 0x20611e8c9913d2))) (q (q (w 0xf44088815017a 0x4fc284403d816e 0x2fac00f40958292 0x26ec1d88b4e803f) (w 0x2de00f81450286 0x4be11e81f7025d 0x1da205bc0b71bc9 0x1fba01bc037007a)) (q (w 0xe1c01281650d4a 0x194405403d8046 0x8c1c38025007a 0x1dca01ec78f006e) (w 0x1dd43b88007004a 0xe1c0118037007a 0xb8c4748072806f 0x23d418b81c703d6)))) (q (q (q (w 0xfaa01ec1fd063a 0xba448888ff157a 0x84c039406582be 0xabc032882d11d2) (w 0x57c0fe803d0576 0x19656f8260807b 0x12546c983f90cc5 0xb3c55e80d506fe)) (q (w 0xf5c03282af1af2 0x3024488813b1796 0x204440a82e9180e 0x47201ec23d007a) (w 0x26c488812f1796 0x1dd43c083ff05d2 0xde01b803d0ef6 0x49c2c38ab30e61))) (q (q (w 0xf611e8b9507fe 0x1e52032c0bd0219 0x943c6403d807a 0x7dc4808ccc80e7) (w 0xf601e879a8137 0x39ac04e8a431059 0x30405888e90d5e 0xf40238b8302be)) (q (w 0x7442b9403d847a 0x98400b80b1170e 0x1092023c23d11ea 0x1b1c64185150c52) (w 0xfc41fc85bf0aea 0x1bfc5598731043e 0x2e5435686f10dd2 0x267c2c38ce7047a))))) (q (q (q (q (w 0x8f45ca86e90536 0x2762c38ce70dfe 0x27208ec1c91a5d 0x339c023811d183e) (w 0x204440a8587172a 0xf601b823d007a 0x11e11e80b504c1 0x8f413180b702f1)) (q (w 0x25437486d30022 0x339c1ff8d75008e 0x1bfc67386e90d52 0x442c3809b1aea) (w 0x1dec3ba878107fe 0x3ea008c037007a 0x1364090839309ba 0x9841208977052e))) (q (q (w 0x37fa01bc6c307fe 0x356c541815d043e 0x1c6c01b80b1052e 0x215437888cb01c2) (w 0x1ba437686ef0d5a 0x299c10f85c2806f 0xffc50a8a9f0a42 0xf635387130de6)) (q (w 0x13643e283951049 0x2efa023c02304b2 0x2c412f8017007a 0xcb4213403d84c2) (w 0x5e436785170bb2 0x87c19686f8812b 0x148428f85c30bb2 0xe4c01d8a67067e)))) (q (q (q (w 0x25401e80571506 0x97c13080170162 0xdc315823f0cba 0x136c333403b87fe) (w 0x12d4064403d8b1a 0x136469f804717d2 0xdc315803d0076 0xfec1cc403b87fe)) (q (w 0x97c00b86b3177e 0x380200bc2610162 0x5c02b8a830a42 0x136c2e8862304be) (w 0x21bc6308cf709aa 0xee1ff803b0b1e 0xec6db80bd04c9 0x54c00f403b87fe))) (q (q (w 0x6c541401f8dda 0xad400f409580ba 0x163c1ff803b025a 0x1b3c3888a148137) (w 0x2d65508179075a 0x2d41fd85211899 0x136c2e88263012a 0x7c4378c6109aa)) (q (w 0x33dc1ff812d008e 0x318442a4047852a 0xa540238623110a 0xffc01d812d0136) (w 0x5c471e403b817a 0xec3ca404784c6 0xeac50a403b8022 0x18145e084db0e2e)))))) (q (q (q (q (q (w 0xffc4b48031176a 0x1344271403182be 0xc43ca4095973a 0xe4a018c79b0076) (w 0x5a01dc36d00ae 0x8fc4ed8d4f09aa 0x35d468180370c56 0x5e1ff803b0b0e)) (q (w 0x35d400b8295003d 0x1e541ff85871a06 0x33dc1d78bc0802f 0x57c2c38969176a) (w 0xc43cd80170f2a 0x463b4878f0022 0x5e05e8cf11a81 0x7e50a850f0e31))) (q (q (w 0x8c0068005175d 0x1e32008c0110f32 0xde0118031800a 0x2092008c9970021) (w 0x443c7403b9432 0xda41048a0e8023 0x211c25680a68137 0x460088768814f)) (q (w 0x17a205ac4a510b5 0x1c2c57783d1163a 0x1c7c38d8167185e 0x4205bc393002a) (w 0x20442140c988be 0x1f6c01ac0c5006a 0x20627d813d0bfa 0x20441980350ff5)))) (q (q (q (w 0x1e1201ac4fb03fa 0x11a090c011003a 0x10fc3b285d7046e 0x1514062867b19fa) (w 0x20943e287fb0346 0xe1c01a87870242 0xd603c80c90022 0x17f40408019002d)) (q (w 0x5a00cc0110f32 0x1efc2a2801d1282 0x1e641c385fd003a 0x54400880190f0e) (w 0x663c680c9006a 0x149a01ac6e10f99 0x198a023c0bd0596 0x215443c8ad71b26))) (q (q (w 0x159c2568c8d0e66 0x2f45a588470e4e 0x188c4d880818c46 0x5443cd84fb133e) (w 0x30c443c4047808e 0xf442db86ef168e 0x2c7c0aa88e50e1a 0xafc1a58b971386)) (q (w 0x42064c6231362 0x22e200cc019008e 0xb3c1f883f9182a 0x14fa023cd03199e) (w 0x19c3988ccb071a 0x161c15a8de500f2 0x49402b852719fa 0x1e2c0628527023a))))) (q (q (q (q (w 0x161c27d804708be 0x253c51c826480f3 0x161c08e80bd0243 0x4403c878c824f) (w 0x17f43fd40798032 0x19745f78264825b 0x2e8c1f88730825f 0xd0c0978145052a)) (q (w 0x117c0968017068a 0x11c2c38ab302a2 0x18a408b401789f6 0x161c1748db107d2) (w 0x14e44ee853a808f 0x984187884a822f 0x11c08b85d50b9a 0x357409886ed0e46))) (q (q (w 0x4be22f878a808f 0x5e0938017018a 0x2522023c587008d 0x464357836d1576) (w 0x11c06280c10162 0x161c6ae86ed0e1a 0x4400b878c808f 0x202200bc0790032)) (q (w 0x4740904035806a 0x4f400e87c680f3 0x5e00b879a823b 0x2154681838d16ad) (w 0x49429382bf013a 0x188c4d88bff0e4e 0x2d4c13e83928243 0x35f45d286630142)))) (q (q (q (w 0x161c64e85610c46 0x48a050c0b1018a 0x2d5c1b6838d153e 0x2c3c15b88551a06) (w 0x2c4064809d0142 0x2ffc09080c50182 0x28631189b1174a 0x188c4d8809d0101)) (q (w 0x26c40d980468103 0x1e6c04080a10c46 0x64008801709f6 0x662c38078802f) (w 0x45a00bc037002d 0x2fc32882150b6e 0x31c3cd40378baa 0x2152023c3870046))) (q (q (w 0x1c9c5ff8bb316ae 0x11e023801680f3 0x32040c0dd1291 0x8c00b80471336) (w 0x2865598756813b 0x2840a08ab30ec1 0x8dc29a87848143 0x5c64c80a102d2)) (q (w 0x4600880470d1e 0x1f4a023c1350f7d 0x2343e840a1811a 0x17444fe80a10a8a) (w 0x982046c2cb04c2 0x271c3c340a18312 0x1e4c2a287910ac2 0x4605e809d0022))))))) (q (q (q (q (q (q (w 0x29a040c1150101 0x2842ea8561176e 0xda400380bd133a 0x27400b82cb0046) (w 0x2212008c7950022 0x2ecc4f986c716ae 0xda41b78d57048e 0x27605e80178e4e)) (q (w 0x29e094813d0efd 0x45a008c0110ed1 0x161c2e885d5059e 0x57420080948163) (w 0x2fe5de8010812b 0x8a043c0870f31 0x1f1a064c78d008a 0x1e3a06ec7b9000a))) (q (q (w 0x144014115804a 0x144044121904e 0x2acc3b241279066 0x1e32094c239007e) (w 0x143e64045808a 0x17c04a41318fb6 0x196032878e812b 0xbec334857b1489)) (q (w 0xad414689f305c2 0x149c07382ad058e 0x54c5ef8beb1552 0x1e1434b8601017a) (w 0xe1c03982390f32 0x1e1c01180bf0022 0x172a032c78f00ca 0x95c2508ca1078a)))) (q (q (q (w 0x7422f812d018a 0x1ce008814b070e 0x1cc062c1290f89 0x1943c68011010e) (w 0x1cdc032c0c90f0e 0x309c3d540738f1e 0x13842458d610abe 0x221441b87230b26)) (q (w 0x13ec31188550dda 0x36242ea899c810f 0x1a6c0438595110a 0x267c11c8bb30e4e) (w 0x2fc0088073017a 0x264064878700ca 0xdb41ce894880cb 0x1ba438686af052e))) (q (q (w 0x1abc1b6894880e7 0x36040b08a990e1a 0xc5c18e8ccf05ca 0x1ce03986ec810f) (w 0x1cc0f68ccf0635 0x54c0924073855e 0x65c47e85d3089a 0x16e4409409986d2)) (q (w 0x2c06287d88253 0x264062c129025a 0x8c0cb8007002e 0x283c2c98a068133) (w 0x322c26c80271a7a 0x31401140279aae 0x1c04c8027013a 0x1f1204cc023032e))))) (q (q (q (q (w 0x14ac3cc40c58ad6 0x8c00380170253 0x1ce0398086802f 0x2bc42eb8081143d) (w 0x239c18e81c704be 0x30464580730576 0xda40038027013a 0x137c1d240738046)) (q (w 0x46450783910726 0x9c039815b0226 0x16cc6ab8099002e 0x15c4a4401786d2) (w 0x1b3c36a86a30e1a 0x287c01c8048804f 0x17542eb8c950a7a 0xe61b4817904c6))) (q (q (w 0x255c62881cd1741 0x1c9c64580f1112e 0x3254024853c80af 0x99413182c90baa) (w 0x402e83910036 0x282024c72706d2 0xe402ec2c91426 0x15c17a8049004e)) (q (w 0x322c00383690e4e 0x1c2d981290046 0x24a013c0170046 0x27345ab842115ea) (w 0x33d4184897b141e 0xe6645836901e2 0x10841e9810b0125 0x283c50f89cd0ba6)))) (q (q (q (w 0x358a024cc8b06d2 0x1240778081077a 0x5c01380c10072 0x8c00383690b66) (w 0x4605f801100ca 0x2aa45a78af30e35 0x443b4401797d6 0x9e0ac80168023)) (q (w 0xfdc25a8de1071d 0x174c1da86788073 0xda4513853d0b0a 0x203400e881c8093) (w 0x19607d850a80af 0x1ce11f82b504c1 0x1bbc3768b4f1c7d 0x2f40a9819d00e6))) (q (q (w 0x1e4c0088e168103 0x2f740198124810f 0xd43ff4033817a 0x320c60e8b508127) (w 0x8f406a82ef0322 0x25e20280968133 0x174435d8c8300c5 0x18e0708ba70732)) (q (w 0x2a5435d86c90e99 0xcc03181eb0b82 0x54c5ef8aa9024a 0x163c1fd8099012e) (w 0x1408e88148067 0x2002031c1270126 0x19204bc81f000a 0x119c3c740038006)))))) (q (q (q (q (q (w 0x2014002882c80cb 0xcc65a840a8133 0x640408d0303da 0x2f40a989c11552) (w 0x447218011010e 0x8c1948023008a 0x1f7c58387dc8033 0x20600685ee8067)) (q (w 0x1943e485a70fc1 0x1c005812c80cb 0x19404ecb270126 0x18c09840658046) (w 0x154021811a80c7 0x20c08b86b10cca 0x90405881ed1b02 0x1d3c18b85d10baa))) (q (q (w 0x307c6348bfb00e6 0x10e05e82bd02a2 0x1e7433685cd0e49 0x10a02ac2e91b62) (w 0x21c00c80650892 0x115c01140438022 0x1f7a021c0190086 0x119c40a406581ea)) (q (w 0x192039c0050fda 0x1cc0408b2708e2 0x2c1c02240738046 0x6402180730046) (w 0x22a200cc7990022 0x143f640438e4e 0x343fe40738fbe 0x2c625a83228103)))) (q (q (q (w 0x1e2a05fc9970031 0x2d1c1b940c19582 0x142c38b82790a7e 0x2e54074857d0002) (w 0xc0bc4001847a 0x1c6413186d10d92 0x36241b985d50e26 0x1e40218b4709ba)) (q (w 0x15845ff805d0002 0x8c0228587193a 0x4404380bd1c86 0x31c01140018032) (w 0x5043da40039102 0x10e3f287c90fda 0x11c40b8141103d 0xb2c05085610aaa))) (q (q (w 0xc44180430f0e 0x405e8e431932 0xe0088019017e 0x2c24176850b02c5) (w 0x33d4078830919b2 0x1e9a021c623047a 0x362422785d50a16 0x1b4c3d486ef00f2)) (q (w 0x158438f839918ca 0x26c464e8d7d06be 0x2ffc7238587174a 0x10e021836f0c46) (w 0x11e4a1856d15f5 0x114a021c0431c85 0x13046558455195a 0x211c11d85d7095a))))) (q (q (q (q (w 0x1fb43da8079933a 0x207c03c891e810f 0x2842b080870aaa 0x10c4cf85b30596) (w 0x400180bd1c86 0x605f80190022 0x232001c5611695 0x982021c30b017a)) (q (w 0x271c674805d006e 0x10c26780bd057e 0x640008e43183e 0x81c3c440018022) (w 0x2fc3c780010022 0x46006879a8003 0x43a000c0010ed1 0x15243ca4019960e))) (q (q (w 0x2d1c5a9838e806f 0x1e3423580008087 0xdf40be800e80bb 0x1b3411688c9036a) (w 0x291c39585f50b62 0x41404787051a3a 0x401180050346 0x17602e878e80f3)) (q (w 0x1e62043c4750001 0x17400587910006 0x1c3c580370046 0x1e22001c02300ba) (w 0x1d4c3cc879112da 0xc23a8080806f 0x174000878f000e 0x31c3e040038046)))) (q (q (q (w 0x1514001405d8046 0x11943c640038f26 0x18f45aa408d8002 0xafc1ff807b00e2) (w 0x1e243c88795006e 0x15240d180010f32 0x2c29880030f0a 0x15342a28023011a)) (q (w 0x1c64d98002806f 0x8c298800b0f32 0x8c022803700f7 0x14c407f8002811b) (w 0x32201bc08d006e 0x1e1a046c0231336 0x1c4064408f806e 0x1e6a046c08d0a62))) (q (q (w 0x23404787850382 0x202a047c4490002 0x4c4014854900f2 0x8c046808f01ba) (w 0x1e62014c0370002 0xe5402e40379366 0xc01484d90a92 0x1e342a6807b0a62)) (q (w 0x92014c00108ca 0x14c4038405d8a9a 0x17401480750f1a 0x8c01485310006) (w 0xa40068baa80bb 0xe5431840718046 0x1c426c802300ba 0x1e3401485310006)))))))) (q (q (q (q (q (q (w 0x174236802480bb 0x8c29880030052 0x2c01b40038002 0x1e3400083970046) (w 0xa60018792804b 0x1e3a01bc04b0f0d 0x1e6401b805d810e 0x1e1201bc0230016)) (q (w 0x110c3b04025804a 0x12444440718fca 0xbf460d85b5031e 0x26c3c440498d1a) (w 0x31dc038804901ce 0x400182fd0d1a 0x11d43c7879b0472 0x1260008037004a))) (q (q (w 0x174c2c28c19115d 0x283c50f89cd09a2 0xbf4073878906d2 0xd6c01740718052) (w 0x242c2f385e30aba 0x1b340078071115a 0x4041c082fd01a2 0x400180230c3e)) (q (w 0x2dc2b38266805f 0x2d41ff845112ba 0x209c3f6882d06d2 0x10d40018049005e) (w 0xdc01284750f1e 0x8c00587990002 0x963c6800108f2 0xa8436d8d570df5)))) (q (q (q (w 0x21e41b48593048e 0x13644d987bf0f6a 0x1e64012805d0006 0x1e52001c0230016) (w 0x15540128559136a 0x8c00587990006 0x1745e187888007 0x11e400180250052)) (q (w 0x8c00587990002 0x55c00b40038f1a 0x8c0018bb0802f 0x966338d128007) (w 0x452001c0030f19 0x11ac011846508da 0x1e62000c0010006 0xe0278465175e))) (q (q (w 0x8e174815107c5 0x9c313818b0635 0xcac5f580f68053 0x1dec3ba80e11196) (w 0x143c0876d05d2 0x1dcc22f800b0ee6 0x5c398402f8016 0x340c6738d750dda)) (q (w 0x1de200bc3ff0b0e 0x29c3ba80170a8a 0x15443bd802f0616 0x15543b780050f02) (w 0xc3cc800b0ee6 0xde2538b58805f 0xc3b9802f0ed6 0xe00087990016))))) (q (q (q (q (w 0x1e6400580230089 0x7a017c0031276 0x2ec05784db185e 0x43400b8aa9176a) (w 0x1f541ff8153033a 0x43200fc00b086a 0x7c2e38269015a 0x7e00081830a36)) (q (w 0x1e3c024c13d0f0d 0x24ec3cc8551003e 0x6d200fc02f0006 0x2e2c26880e71652) (w 0x3c5da811f046e 0x2b406d81530ece 0x1a2463d8269012a 0x4c404c80630b8e))) (q (q (w 0x24ec2a8802f003e 0xc0c187990016 0xe00080050852 0x1e1400fc001006d) (w 0x13c3cc8baf0006 0xb601687ce8007 0x30ba017c0010c6d 0x121c01c839300b6)) (q (w 0xffc1b484510782 0x24ec13980b50f26 0xab43c684350a36 0x151423284750f1e) (w 0x8640c182690006 0x2dea01bc7690002 0x188c3f08c9d007a 0x2e9417682ef0aaa)))) (q (q (q (w 0xf60018bff0b0e 0x1554027c5450fc9 0xf602281d5007a 0xa02dc24d1809) (w 0x9cc01e878f158a 0x33406b403d806e 0x341c5b4405d81e2 0x317405d8123015e)) (q (w 0x18e0788153033a 0x1e3c1398037007a 0x90c1b58930807b 0x301c42c8afd0502) (w 0x188c0cb82e91b62 0x151452d407181e2 0x18ec17487a517fe 0x329a03ac0450006))) (q (q (w 0xcbc1358223045a 0xbfc7148b0f055a 0x1bcc0a6814f043e 0x15a437686e500ce) (w 0xbbc17682e1193a 0x19e00086231afa 0x161c5d286ff0f0e 0xc0c1860717fe)) (q (w 0x403a893b09f6 0x13a03ac0451c42 0x13e07880711952 0x13c3c483411c41) (w 0x13ec03a80030aaa 0x24ec0cb8e20809f 0x88c2c1407180ea 0x176c1db82df0cea)))))) (q (q (q (w 0x2b402982690bba 0x1d640a788490246 0x1fb43e4868f0ca6 0x32b2029c00101e2) (w 0x218c61c84210b12 0x283c0f38a1f02d6 0x194a03cc0f106d2 0x1f4c3b0807b8d1e)) (q (w 0x15142e28079104e 0x3c4027807100a6 0x13ec139855500ea 0xdc001863b007a) (w 0xde3cb80010306 0x1ea01ec00100b5 0x7c0d5404f8002 0x2e342aa876e80b7))) (w 0x40c1851b116e 0xe3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,15369674876),(2,17114521721),(3,8120885333),(4,12953264180),(5,139102516093015),(6,17114497145),(8,14228111481),(9,508960090045816887),(11,38387564200849227488165943),(12,684615321202122776),(14,139103321989303),(15,125908511531191),(16,103363288014900),(17,571997289212993561),(18,38387195238944507204976695),(19,1824027674583572545),(20,314467903397338815336366399520),(21,118209782145048),(22,594280740356652543638118260800),(23,1581080),(24,17113751638),(25,963886881912619080),(26,1013427572224737344),(27,136354811519031),(28,4612122909927340032060),(29,1035945570361876582),(30,134154714120339),(31,8892344059559316684945),(33,572025877454987332),(34,8456708182),(35,563017030543646797),(36,139103320932407),(37,8389402689),(38,279796514173028361962302676998),(39,140202833617041),(40,1040432129505288244),(41,41875245904611257944042979615285108761),(42,2576138397605417946854069002158124),(43,8412584592953274302560),(45,1031442526462459928),(46,38388006963239394103189529),(48,34155733477834273908514848),(49,508960090045734937),(50,9335016381576574042184),(51,1495860082612710066382334557188851781187312211118092656646),(52,76169705896360455050952769),(53,55313042283376089710125129),(54,34155475169369098644045873),(56,1031441417488482328),(57,900789202827526216),(59,125906699345972),(62,76775202215699644704063548),(63,9076766458802043297844),(64,116556689252436),(65,38387896282753508818911248),(66,16711868512),(68,1144030862041161821),(69,9298113859840010592280),(72,74355690216353873346920480),(73,963838496421363776),(75,1026889992394014806),(78,9335016339795132284992),(79,1148543812014366772),(81,819690320177823768),(82,7822320286348798533641),(84,1107991623890296884),(85,9076766462650870865972),(88,1837537373954220110),(89,1824004580007124998),(90,4612194978517702336585),(92,477901680581208796550788677695),(96,64077680544471423838961708),(97,1026875694917255192),(98,963870384137904182),(101,119988581069102280553414660),(103,84122639949876),(105,117107988783156),(108,959370087005102132),(109,117107988668468),(110,819724409534857270),(111,4612194981815834386487),(112,572019281593229374),(113,1139547060267655288),(114,17593863946245),(117,4612194980717128228937),(121,572010484829167648),(124,91270471360521),(126,139100503253044),(129,1026937271394009175),(131,100613635973172),(132,463918594066161671),(134,4685909884021946654740),(144,1035897191648772182),(149,954846692275626008),(151,15101255764),(152,864760405808562240),(155,532513),(156,69827377766487),(158,139103321989175),(163,1031441424602669108),(170,572025876515356719),(183,628946083992553156790731857984),(189,11611185204),(191,77078356174386844823789590),(192,11074052148),(193,15369281588),(195,139654687866992),(198,14430150680),(204,1148557009911996468),(212,16711360598),(214,83569393967159),(216,16711360596),(217,572025879065534511),(222,15101247612),(229,55531914272813),(233,55529901105197),(235,7047507517102942773384),(237,76171329511625752029855796),(240,77380329352431345463648308),(250,1139543209829204020),(258,1121499673590530100),(263,139104865656919),(268,117108257234996),(269,15101255704),(292,12282388532),(308,103365100077108),(309,1098981675118133300),(310,1098981675118002228),(311,1098976176620339252),(313,1876080),(324,104465886920854),(332,8322490455),(334,2398351474449956642822),(341,314474553042879642188718202902),(345,1842040971433844782),(352,572010483352526873),(363,77078356160944772532568116),(366,454903699236659205),(378,2555893128923655251886275522117657),(381,106115691372716),(384,140200551833772),(385,35735805804564),(387,1144019871287713966),(396,3800484178484686872608),(439,572025879065714767),(450,51682885181459),(458,1040432127760121943),(460,224306412503116),(461,123160135106767),(468,563017030140936269),(480,463918595744276548),(492,15101239382),(495,954868682508107837),(500,572019281995808830),(515,572013784303329327),(516,33853243727977340482420752),(534,307043285955912527111399260236),(537,139654687866952),(550,31133455808768451700531209),(552,508963389251969103),(554,47834259382294),(567,14362288213),(583,562985690569318417),(585,14363033721),(587,572025878663061551),(588,1008928926910283980),(589,84023517582450822507331602),(591,2292164853695851285129792976248857),(593,2555823798538430366061444473651232),(595,118209782014004),(610,609123930057148818479163039817),(617,15053106176229332672544),(627,292764215503224854),(628,77380660758732454326886425),(629,572019281995743270),(634,1148518521837396100),(635,1148557009912176828),(636,563003285440143392),(658,37783101282031963457568812),(662,19647332212725034982252566),(672,572017629976780822),(695,572025878931587117),(704,963886881375723584),(715,4685981958111478079561),(716,27203930345656096844718084),(717,38085258954455229361668140),(738,40133852315665),(739,139101174472756),(754,138552692973661),(758,954863183070994486),(769,16980549684),(771,16443547700),(772,16443416628),(774,631425893781194101271981383892),(792,963886880704634934),(805,1098976177224319028),(806,73751559406502081165688884),(840,16711024712),(841,508960090381426753),(842,959367336212602932),(846,69824827531324),(850,53332018651161),(851,216055242866692),(854,213858904293420),(858,959351393092788276),(862,16577388670),(863,3186967),(867,3320765255823988736044),(869,563012082607030340),(875,3350821),(879,436896997912944662),(881,3350823),(883,14646976032994075500562),(884,217707194990636),(886,222105241501740),(895,495452588758982663),(897,314474552378742799696000426038),(903,123705326772311),(910,508963389318815791),(928,4612122914325856264217),(929,2535568621801959056138523656634372),(933,1148555906574876724),(975,68726725288027),(984,77380661420850671200747726),(1054,4686035998007196393489),(1056,69825297276990),(1061,572024230469492798),(1062,572017630178107414),(1063,69827377897573),(1067,84122639843380),(1071,65976335400984),(1076,1148557007965921332),(1077,4686036006804967399511),(1078,84119082680392),(1080,454914145604149284),(1081,2039880),(1083,864775246732394560),(1084,69827377872990),(1091,9076667379610039926836),(1094,4686035998007800373303),(1096,103364361756724),(1098,4685981957011966451797),(1100,1148524020133584948),(1105,117110606028852),(1106,117107988676660),(1116,572019281996005438),(1119,46730922041352),(1125,69825498669118),(1132,968374536339898420),(1133,100615582834820),(1138,69827377725500),(1141,33854018585810625662386222),(1142,25390246441303524520402950),(1144,1098968479300739124),(1145,139100905914420),(1148,563012082741321796),(1151,571992890495336480),(1154,572025879736934501),(1155,486444291267928132),(1158,3800421139085892444185),(1164,16712114228),(1166,4685909894469454929945),(1168,508960090381426720),(1170,4685909891719534927897),(1171,563017031214440493),(1172,68727060791341),(1178,38386900045993434027507756),(1180,8855464086055177527368),(1183,38083524775852071021019158),(1186,136901412388918),(1187,1098981675453677620),(1199,37783101264013718066831385),(1204,4169401060404647960601),(1207,74357940782199408342237236),(1209,508960089911664672),(1212,14905541204448215752753),(1213,391858252256043033),(1216,572025879736918108),(1218,81915763957782),(1223,47832446869511),(1225,391851654179504153),(1229,117106310848599),(1233,75566940623001156706558099),(1236,508960089911664705),(1250,68723839205401),(1257,954846694020915332),(1258,4612194980716322824244),(1260,508946894765105169),(1263,117657945956485),(1264,572019282331312175),(1265,454910296507842580),(1275,572019281996062758),(1281,105011884302430),(1282,563012082606833700),(1291,116556286443604),(1293,8855473099851636269140),(1294,8855401035659521876039),(1297,8892344059559316553780),(1303,1107986125392363572),(1304,572010485164662857),(1309,15101239320),(1310,508966136420106257),(1318,8855337958878606925848),(1319,68726255427657),(1323,1135007166018068534),(1325,1135033556780195901),(1326,1135017062092513341),(1332,9371972920119111884869),(1333,14610393316862055751712),(1336,100616522317956),(1340,1098981675117879348),(1342,563009333827960868),(1349,1035911484024823841),(1352,1787959290313760772),(1361,16710942792),(1364,69825498669088),(1365,572010485097603104),(1372,222652782518278),(1374,69822679752751),(1378,563012082338439193),(1379,572025879736918076),(1386,118209782145156),(1390,1842020078028251140),(1393,436896997912944672),(1395,4685972942113311342617),(1397,68726255427661),(1400,59380540940324),(1404,1139516820878950452),(1405,59380540940356),(1409,55531578957860),(1411,8322211925),(1417,436895898267099168),(1421,572024229395554336),(1422,68726255132717),(1423,572025876515348512),(1424,563009333827764284),(1444,34088820334614),(1453,563003286044188704),(1462,6752080344761731047497),(1468,68725181661209),(1470,563005485335814217),(1475,2089231806845254059076751080964100),(1476,56631426162767),(1478,959367336950964276),(1480,100061396803607),(1481,10773353456489376153604),(1485,1139542655241158743),(1490,572025879736934494),(1492,1144030862041358423),(1498,508960090515644448),(1499,508963389319012425),(1502,1974374),(1505,55313042283370591749333065),(1506,122602056712224),(1507,563005484463366169),(1515,563003285842878496),(1521,572010484829167681),(1523,562985691509088288),(1525,53331481927712),(1530,4686022496006085025847),(1531,14362312789),(1534,4095609582160590848076),(1535,572025879736934462),(1536,968358592548855860),(1543,53330676531260),(1547,1139528367697559616),(1554,125906363514932),(1558,1040435979809603750),(1559,30226466282644251840389124),(1561,38386715538020300621275180),(1562,2039920),(1563,563012082607079492),(1567,6715263401312416636937),(1577,2140029502324100734982),(1579,1031424930250530868),(1581,423386199433338905),(1589,572025879535558743),(1598,6752080350259691896919),(1602,4612140935321771122740),(1605,463918595274121235),(1606,38388006891177951707627582),(1607,572025877454987272),(1614,572025879736991852),(1622,4649011904371877331020),(1629,3763342978061292322820),(1638,508967237542551600),(1641,68725987065921),(1647,572024230469533775),(1651,69826370822199),(1655,508967235394977837),(1674,391851654649405465),(1676,1315079681447600149),(1690,4686036006804967137335),(1698,454910297112125460),(1706,563005484866117705),(1707,572013783632502857),(1712,68726725271643),(1719,4612194981816908292169),(1736,508963389520404559),(1746,10847149437785721086006),(1748,563017030409134125),(1751,68726724984891),(1752,572024230267854903),(1759,6752310062980900307046),(1772,9076667379610442629270),(1783,13429788191944442880044),(1786,34155881069802362142638084),(1805,51131653275669),(1806,819738700769837077),(1809,106113677393944),(1810,69825095983126),(1819,1157565304919687264),(1825,917576),(1829,900775456986013778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x12943718da511d5 0x141457184970162 0x188c26c8c6b0752 0xe400a8c2e80eb) (w 0x2d41b483930782 0x1f043df83ff08a2 0x1e3c15685510a8a 0x86423a8b8d04d2)) (q (w 0x60c00184350a36 0x1e3403887690002 0x1e1200ac03700b6 0x2ed403a4037806e) (w 0x7c3c6403989b2 0x271407c8124803f 0x27c3cd405b826e 0x1e4c035805b0f0e))) (q (q (w 0x2b43c4801f0f2a 0x15140d08555184a 0xf400785510006 0x60c12481470c0e) (w 0x154c00a80370002 0x2c4159831c8007 0x12dc158806c802b 0x1424666831709aa)) (q (w 0xba40ac866d01c2 0x1fdc3db8a1b07fe 0x564030401f8fba 0xa202dc7e7006f) (w 0xa6174882102b2 0xba4465805b006e 0x2fac1ff842c806f 0x28c42c381591552)))) (q (q (q (w 0x17b43df87b50f82 0xc28d801f006e 0x20b40448692806f 0xde001803700e6) (w 0x1fe441489a90fd1 0xc2aa8545006e 0x37c41640378aa2 0xa202dc0dd0242)) (q (w 0x295c52d8a5d17ea 0xa631d862311ca 0x12e4014805b0ff9 0x34d441140298006) (w 0xa43e188311052 0x15442aa80370a8a 0xde00687968053 0xa6014805b8006))) (q (q (w 0x409880090f01 0x151400b87d280c3 0x28c2aa87c90faa 0x3403080010012) (w 0x1da401485510006 0x1df400487d6802f 0x4014801700c3 0x15142aa801e802f)) (q (w 0x18c200fc003160e 0x1124001801f111a 0x1544001800d1752 0x160200fc797002e) (w 0x400180090892 0x18400f80170ed2 0x1e2a00bc001003e 0x1e14352801f8006))))) (q (q (q (q (w 0x9aa00bc553002e 0x413740298002 0x1ae000826c80c3 0x33a038c00104d1) (w 0x406940738002 0x1e600080da80eb 0x246203dc00102ed 0x430140878002)) (q (w 0x23600086088113 0x922047c0010c0d 0x42e340958002 0x26e00089468133) (w 0x8204fc0010409 0x432540218002 0x28e00081da8143 0x28ba053c00111e5))) (q (q (w 0x43a540b18002 0x2de00086e6816b 0x21a205ec00115f1 0x453c40bf8002) (w 0x3260008c00818f 0x315a066c0010d69 0x464240cf8002 0x34e000864c81a3)) (q (w 0x66206ac0011445 0x445140d78002 0x37e000889881b7 0x2e4a070c00112dd) (w 0x445240e98002 0x3d6000888681df 0x7d207bc00111b1 0x442b40f98002)))) (q (q (q (w 0x3fe000821881f7 0x1492080c00113a9 0x40c141058002 0x2600080088217) (w 0x41a087c00105ad 0x402841078002 0x44e000818080a3 0x1fa08ac00102f5)) (q (w 0x4478407f8002 0x1de0008076822f 0x36208cc0011849 0x444840d98002) (w 0x3f600080fc8237 0x78208ec0011a31 0x425341218002 0x2a600080a8824f))) (q (q (w 0x30a094c0010d29 0x405540c38002 0x2ae00b878e8003 0x19aa096c5491045) (w 0x1e62098c629091a 0xc24940498092 0x123c64786c68267 0xd145c3413580be)) (q (w 0x110449485d7083e 0x2aa09dc4bf16f2 0xc3b8813f88d6 0x1124436876e8283) (w 0x16f46f7843a8287 0x1ab41fc833d0e76 0x18a41b281930d8e 0x212c1f484eb0b9e)))))) (q (q (q (q (q (w 0x161c67382e919de 0x146c0a18049028b 0x50413985550156 0x5062a28793002e) (w 0xcbc05c82371499 0x388c09588e5055a 0x21e43b68bff05c2 0x4fc3bc85871a6a)) (q (w 0x5042d980170006 0x2e62a2855504e6 0x1e2c0c9814500a9 0xba469a84eb19de) (w 0x9cc2c380030a36 0x15402480aa80ab 0x1bfc03340ab8892 0x5c04787cb0fba))) (q (q (w 0x2ffc2c388790216 0x4ea00bc2730006 0x1e2437686ff0166 0x161c6738c9d0ad2) (w 0x2ac00b8bff05de 0x1554139844900aa 0x4cc2a287930172 0x1fe200bc5530f2e)) (q (w 0xc00840558102 0x202a001c797002e 0xa00bc807001a 0x242001c7850aa6) (w 0xab404a811f01ce 0x4dc08c80ad00ee 0x45c00740678006 0xc085808f019e)))) (q (q (q (w 0x20600181270ed2 0x186c047c0a90f0d 0x29a048c00300ee 0x202015c02b0162) (w 0x11bc001861b00ce 0x19e2a98797003e 0x1a7441840818122 0xab402d846f100e)) (q (w 0x7c040800300ee 0x7c307808e803f 0xe001807700ce 0x7e3c5818d0f19) (w 0x7c3c382c10f09 0x25e418d401f8f1e 0xba40ac8027181e 0x88402c8124804f))) (q (q (w 0x3b454886f1053a 0xac429686e90d5a 0x23fc18b8abd0392 0x32c535405985d2) (w 0x2bc0868beb0176 0x31c007405b821a 0x182033c08d01b6 0x1de04680790226)) (q (w 0x2b54007807501c1 0x23404a812700ee 0x1e2c00f80758c36 0x9c3c4401f8f1a) (w 0x21045fe8db0804f 0x4c470d8d450b9e 0x1b3a03cc2e9097a 0x74408e849b0d7e))))) (q (q (q (q (w 0x241c43885d7083e 0x2061a1843b0882 0x23e6aa8aeb1919 0x1e143b4846d004d) (w 0x1a943c240278f1e 0x1e1c00f80270f1e 0xa9c08a81c2804f 0x3c03980c900e2)) (q (w 0x179403e40738236 0x1cc15680a70f32 0x1da4000807f08da 0x186c21a865f024e) (w 0x2d6c083407d8006 0x3442044091826e 0x1d0427c883d1302 0x136c08387910962))) (q (q (w 0xc09b8aab0122 0x1e3c013801f00fa 0x9e0688798803f 0x1ca00fc01f0f0d) (w 0x7c3c64073860e 0x8b408a81b4803f 0x3c089807080fb 0x19a038c0db01de)) (q (w 0x25430d81270152 0x1e240a9805a80cf 0xbc03384610f0a 0x274c6ec405b803e) (w 0x186c05e80fd018e 0x24604c8009012a 0x16e3c7805b0f15 0x7c02d80090359)))) (q (q (q (w 0x1e444c08798814f 0x10d42f28e430006 0xc01387908157 0x2443c240278156) (w 0x29c21a80270112 0x1e343c7801f00b6 0x9e0018790803f 0x1fcc3f1895f1031)) (q (w 0x1fc039405b8006 0x83c00f40018002 0x305c174802480e7 0x1cc00f84d90892) (w 0x4e400f40258f32 0x4b2012c02500e7 0x1fe00f80250016 0x9403f85490fe9))) (q (q (w 0x9600f8b070f32 0x1e640128b9b1051 0x22343c34025803e 0x96012807f803e) (w 0x2c1c5b6855900c9 0x19622480c51736 0xa3c030811311b5 0x1440d1861901f6)) (q (w 0x31404a80650076 0x1e6404484490032 0x66012801f0f2e 0x21da028c4d919a5) (w 0x1f4a032cbc3000e 0x1db43d98065072a 0xa22028c4d900a2 0x19626c819b1406))))))) (q (q (q (q (q (q (w 0xa9414480cd14e1 0x236c03281c301a6 0x3fc09480d90142 0x1fe2032c095011a) (w 0x4dc3be806501e6 0x6402887d70f86 0x1f6200cc025003e 0x2c1c3c5800b020e)) (q (w 0x943cb8449018a 0x12942044051803e 0x24742838039107a 0x13640af83a91636) (w 0x943c38623003e 0x6661a80510032 0x963eb800b0fb1 0x1e6201cc0c50f85))) (q (q (w 0x1cc028c01f041e 0x2c1c14c87f880cb 0x40a048c065003e 0xe543fa40a78006) (w 0x2f0c26c80a701a2 0x1e5c22486311c86 0x194048802f00ba 0x249202ec019003e)) (q (w 0xe1c2248821143a 0xbc348854b0aae 0x19600f801900ba 0x131404f811505f5) (w 0x208404a860f0152 0x152c2ab88190f82 0x17403280030d22 0x1f2a00cc01f0032)))) (q (q (q (w 0x2c1c00c80510026 0xe5401d4013803e 0x1124417805d98fa 0x24626c8c7c80cb) (w 0x2c04883951045 0xe400c84d900ca 0x19600f84490026 0x1943fc844900b9)) (q (w 0x112458380130072 0x4e00c801f09b2 0xea4381403980fe 0x136466f8ac70f3e) (w 0x9c02ec5610c46 0x4c00c801f0072 0xc081881a8027 0x7c26c88b88073))) (q (q (w 0x2a8a032c2e90032 0x13640328159176a 0xb2032c019003e 0x7c032802d8ab6) (w 0x4c2a580190b66 0x156c08387b480cb 0xb400f407f8b2e 0x41c3df402d8a96)) (q (w 0x16cc016807f0a96 0x7c00c801300ca 0x10d430f885e805b 0x165c23d877880cb) (w 0x1f92032c0650a96 0x57c435807f976a 0x136432f847702de 0xb4032854b0b66))))) (q (q (q (q (w 0xb60098019003e 0x1e2c2ad8be302dd 0x4c00f854b0cbe 0x4e00c85b3005a) (w 0x1fa016c59710e5 0x13640168a8b0ab6 0x7c028854b0012 0xb603980130032)) (q (w 0x285c2cb855b0065 0x112458382990ff2 0xce0168019003e 0xc2c061808b1301) (w 0x146001863b0012 0x1960018c5b0fe5 0x136403288950f15 0x19402e803880cb))) (q (q (w 0x4c016803300a2 0x205a009c01f0032 0x1fd201cc00310d6 0xe426c8895174a) (w 0xb401980130a96 0x4e3c7801f0032 0x4a00cc15100b1 0xf64009401f88d6)) (q (w 0x1e2403c8080805b 0xba427d85590f16 0x9c01687950026 0x119c4f1876e8067) (w 0x26c0358171015a 0xac04a87710112 0x7c3b5861b0026 0x1e643c68033004e)))) (q (q (q (w 0x293c3c4401f805a 0x1564013878b0057 0x7e3ca801f005a 0x7c016c0090f0d) (w 0x6600c801f8ed2 0xce00c81070f09 0x20c26084ad0269 0x27144728155163e)) (q (w 0x18ec3da8a5702a2 0xe601386231b52 0xc2c01c80750f15 0xbac02186c68073) (w 0x1e2404783431aaa 0x188c6d4801309f6 0xe409b8b1f15d6 0x6401980270ab2))) (q (q (w 0x4c0248019803e 0xe609780128067 0xcc01c802b004d 0x1d43d9402b8ab2) (w 0x19c3c240338f96 0xac00c80330f16 0x5a461f81248067 0x1f1407c8e1d029a)) (q (w 0x17c45f40398222 0xe400e803f0eca 0x4c72187870472 0x7c019802b0032) (w 0x645278e428033 0x1e543c68033004e 0x49c30d80008033 0x1c3c00940018012)))))) (q (q (q (q (q (w 0x1da200fc7690032 0x7c3cb402b805a 0xaac29b8d14803f 0xb642682e915ce) (w 0x345429b85490075 0x3c417485410502 0xb2019c449018a 0xb6013801901e2)) (q (w 0xce00c81070065 0x10841c280b70bb1 0xdbc36389350dd2 0x1e4c28a80470366) (w 0xb409b8549163e 0x9c00c86231b52 0x2743cc402d8066 0xe622484fb0067))) (q (q (w 0x101c3638c331691 0xdbc2b78785004e 0x38943118515008e 0x2e445de8019004e) (w 0x2b74091403b8032 0x355c0a682dd0732 0x390c06a844d06d2 0x9d400c80130f0e)) (q (w 0x11c1b780270a2a 0xfe00c80270c46 0x1e4c34d86190241 0xec009803f0f0e) (w 0xe43c5808d005a 0x640098007005a 0x662ab8797003e 0xe401280e30f31)))) (q (q (q (w 0x6600c8794803f 0xb6009821b0f19 0x1e2201cc4670025 0x1e1401680390046) (w 0x302016c1070047 0x15844c08cdf13c2 0x1d458f8927004e 0x8c09b80190616)) (q (w 0x8e3c6802d0c46 0x1f4402b813d0f79 0xb600184fb103a 0x1e1400980230091) (w 0x3d4010807c8073 0x3dc56a87870152 0x27dc00c40218c36 0x1e1c00e88248077))) (q (q (w 0x840c781a30076 0x4c01a802d0072 0x213c00c401d8046 0x7600e8021804e) (w 0x863cb80210532 0x7422481bd0025 0x7605480708027 0x1e4c00989050031)) (q (w 0x4e010854b004e 0x663b980050f01 0x62010c0130089 0x266c01040198026) (w 0x463cb80130022 0x57c4b48b130945 0x8e5db801307fe 0x843cb402d8a2a))))) (q (q (q (q (w 0x12c51d878e806b 0xd400380550022 0x72c62940398026 0x2714181831917ce) (w 0x42428a82c502a2 0x4401c878501e2 0x463cb8035004e 0x1dc05084f51015)) (q (w 0x254046807501fe 0x400b40358026 0xc2c00c8035001a 0x2d44d140018026) (w 0x38200bc0ef001e 0x1da407f88db0d7a 0x4c04a808d00ee 0xd40038054806b))) (q (q (w 0x4c008830b0002 0xd608380108003 0x5a01cc0130f35 0x28a00bc615011a) (w 0xa3c14580e7130a 0xe430a80170342 0x23403b80350c76 0x25429885190616)) (q (w 0xc0008011026e 0x15400380448003 0x26a000c0130002 0x104180811503ae) (w 0x5c0d0828f0516 0x185404a808d00ee 0x60008796800f 0x1e3c3b484750019)))) (q (q (q (w 0x8400587990096 0x32b2008c039001a 0x152440c40179ac2 0xe2c0748817009a) (w 0x175c4bd845506ea 0x1b54389827f0baa 0x263c55c86a71976 0x48c27380e5015e)) (q (w 0x407881510606 0x1e1400180110042 0x1c00640118f2e 0xc0098519104e) (w 0x75c02080ee806b 0x23408a802900c2 0x30b401c800d0602 0xc2c01a81a31b7e))) (q (q (w 0x4c00880950002 0x1bc0eb811a801b 0x2f1c3f4403591b6 0x1d401dca170a9a) (w 0x1df407e882f1036 0x20c41808115006a 0x208c0d18dbf185a 0xfe0018013012a)) (q (w 0xa4007804103ad 0x3e04a808d007a 0x1df401f89df0076 0x45407e882f006a) (w 0x68c6df8c2d0602 0x3440d88311046 0xc2c0008011012a 0x1ec2000c0030026)))))))) (q (q (q (q (q (q (w 0x195c27b839b0932 0x3633f862f010e 0x2008c1b10001 0x392c01340298352) (w 0x1e3c583841b0962 0x156c24080110052 0x21cc00040118002 0x4600887688053)) (q (w 0x1e4a00ac06d0029 0x1e342a58b9102fe 0x4401c879908c6 0xd63c580290002) (w 0xee3c684630001 0x57c5f3801512d1 0xda45be89930326 0x3c45eb86df0a2a))) (q (q (w 0x440af80350052 0x1e542a580270f26 0x1e1401d80010aae 0x54239878e802b) (w 0x20b200ac78b0002 0x207c28a85570046 0x2c1c008854b104e 0x4c0148001002a)) (q (w 0x30d400040238006 0x2094016881c806b 0x1832016c003160e 0xd41ff802d178a) (w 0x57c27d84350a96 0xa400a8bf70022 0x8e00080230aae 0xe1c21a80d100b5)))) (q (q (q (w 0x401185570052 0x2fda011c0150022 0x8c00a8001010a 0xee2ad8000805b) (w 0x2044234890d1009 0x25142a585571042 0xfe0808026807b 0x54011803d005a)) (q (w 0x4601480010022 0x5600984330001 0x15841ef85e50c91 0x1c3fd80238fe6) (w 0x1464185801501ae 0xd400080110a96 0x24e4034402d8006 0x35c2f2803b0fd6))) (q (q (w 0x16cc0168435002a 0xc0088001006a 0x1fec01187f6802b 0xe406b8557000e) (w 0x42a585190616 0x2011c0030022 0x4dc4b98013030e 0xd2016c023002a)) (q (w 0xb406b85e51242 0x4dc00a8023086a 0x1e2a00ac0010022 0x14641858039000e) (w 0xc00880010a96 0xb62ab80008047 0x8c000846917ed 0x29a4016882d11f2))))) (q (q (q (q (w 0x209c40f88150076 0x8c00a80010a96 0xd200ac0030026 0x35c3cc8029007e) (w 0x40088023002a 0x1ea008c7870003 0x24a453e86d70036 0x54c25c84d30d96)) (q (w 0x1e6401780270ac2 0x15400880210016 0x563cb80131c86 0x1e4a010c0010055) (w 0x1a342a4802389d2 0x4401587850f2a 0xe400080050f1a 0x2fc3cc40298f2e))) (q (q (w 0x54c28484a10972 0x1e1200cc0090032 0x4400c802f00c6 0x5401483ff0072) (w 0x13a440b40158f2e 0x1efa00cc0030f7a 0xac00c802305ea 0x4002878d0a92)) (q (w 0x6600980391c6e 0x3c402785c50ec5 0x643e088110ef6 0x390c00880090f32) (w 0xe4002878d0016 0x1e5c009801500aa 0x6649481048017 0x43e784710f91)))) (q (q (q (w 0x8e009801500aa 0x24a014c0150f1d 0x16242de401f803e 0x12b426085991712) (w 0x2bc438e801b0032 0x662b0851515f6 0x1f7c00c854d1005 0x4c002809701ba)) (q (w 0x11c43b740198006 0x263c47640098012 0x47c53e8a051606 0x14c0a781710246) (w 0x2407884710eb2 0x6401385610c76 0x1e140098001009e 0x40118029003e))) (q (q (w 0x14005801500aa 0x1d0a004c0130072 0x4241b48b7d068e 0x14546c88c8b15f6) (w 0x175449f40198ac2 0x15845908c3703a6 0xfc424f401b8026 0x7c19f8016803f)) (q (w 0x6400d83471bea 0x158423a876d01e2 0x1f343d987d1004a 0x5402a80010f9e) (w 0x2c0048039000a 0x1d7a00bc0030026 0x2034078804f0b8a 0x6600180c30f7a)))))) (q (q (q (q (w 0x1d4a00dc2b91b5d 0x3c42e2878f009e 0xda41b1859a803f 0x27642de8b1d042e) (w 0x13c3ab8403147a 0x8400f87bb0036 0xcc01880190ac2 0x40028009002e)) (q (w 0x4c00580150072 0x45400740018f2e 0x68c616828f0602 0x1604a80770c2a) (w 0x146400380df0039 0x1540008615000a 0x600980030072 0xe40008435006d))) (q (q (w 0x43a002c55b0003 0x430580bf088a 0x2003c0030022 0x143c44009986a) (w 0xe40038798800b 0x1c5628020800f 0x32003c78f000a 0x4401c85570132)) (q (w 0x1c3c5400b8002 0x2c3cc40078012 0x9c0758007086a 0x360028009000e) (w 0x20344078d6f0f31 0x2c0048005001a 0x42a58007086a 0x11cc3fb40038006)))) (q (q (w 0x1e00180010aae 0x1fbc20183690725 0x11cc052875b0fea 0x152c0038039009e) (w 0x4001855b08d2 0x1e01080050022 0x11a400488f917ed 0x9c1a180010006)) (w 0x152c3c98007000a 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h20 h28 h44 h58 h59 h64 h79 h92 h108 h116 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4125,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1159 85),Z2029,(R u121 Z2978 121)⟩,⟨Z333,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u108 Z2268 108),Z3292⟩,⟨Z546,Z1592,Z2444,Z3610⟩,⟨(R u84 Z923 84),(R Z1813 u97 97),(R Z2802 u117 117),Z3939⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4150,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1205 u20 20),(R u57 Z2076 57),Z3105⟩,⟨(R u65 Z440 65),(R u85 Z1475 85),Z2329,Z3316⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1636,Z2560,Z3666⟩,⟨(R u84 Z970 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2840,Z4038⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3178⟩,⟨Z473,(R u14 Z1514 14),(R u14 Z2349 14),Z3424⟩,⟨(R u14 Z684 14),Z1725,(R u116 Z2626 116),Z3820⟩,⟨(R u85 Z1066 85),(R u101 Z1940 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4061⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 Z2251 108),Z3226⟩,⟨(R Z508 u78 78),Z1553,(R Z2404 u15 15),Z3505⟩,⟨Z797,Z1765,Z2764,Z3911⟩,⟨(R u85 Z1111 85),(R u101 Z1996 101),(R u121 Z2933 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4131,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1169 85),Z2034,(R u121 Z2982 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1388 u92 92),(R u108 Z2275 108),Z3297⟩,⟨Z558,(R Z1605 u79 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨Z928,Z1819,Z2812,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4162,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1216,(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),Z2335,Z3321⟩,⟨(R u108 Z600 108),Z1646,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3690⟩,⟨Z982,(R u37 Z1908 37),Z2850,Z4042⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1265 121),Z2170,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z477 14),Z1518,Z2369,Z3430⟩,⟨(R u14 Z690 14),Z1729,(R u116 (R u84 Z2680 84) 116),Z3854⟩,⟨(R u21 Z1078 21),(R u37 Z1960 37),(R u116 Z2896 116),Z4067⟩⟩,⟨⟨(R u84 Z175 84),(R Z1335 u92 92),(R u108 Z2255 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z515,Z1560,Z2411,Z3521⟩,⟨Z823,Z1773,Z2768,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u21 Z1130 21),(R u101 Z2000 101),(R u121 Z2937 121),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4137,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,Z2051,(R u121 Z3036 121)⟩,⟨Z402,(R Z1392 u92 92),(R u37 Z2284 37),Z3302⟩,⟨Z565,Z1614,Z2485,Z3642⟩,⟨Z953,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2816,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z4166,Z88,Z88⟩,(R u84 Z1221 84),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨Z462,(R u14 Z1503 14),Z2341,Z3326⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1654 u92 92),Z2594,Z3755⟩,⟨(R u116 (R u84 Z1028 84) 116),(R Z1931 u166 166),(R Z2856 u117 117),Z4049⟩⟩,⟨⟨Z139,(R u121 Z1277 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3204⟩,⟨Z489,Z1530,Z2382,Z3489⟩,⟨(R u14 Z789 14),(R Z1735 u33 33),(R u116 (R u84 Z2686 84) 116),Z3895⟩,⟨(R u21 Z1083 21),(R u37 Z1971 37),(R u57 Z2925 57),Z4071⟩⟩,⟨⟨(R u84 Z184 84),Z1339,(R u108 Z2260 108),Z3247⟩,⟨Z522,(R Z1574 u15 15),Z2420,Z3545⟩,⟨Z883,Z1785,(R Z2776 u53 53),Z3929⟩,⟨(R u21 Z1141 21),Z2017,(R u121 Z2941 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4144,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1196,Z2064,(R u121 Z3040 121)⟩,⟨(R u1 Z408 1),(R u21 Z1456 21),(R u101 Z2304 101),Z3306⟩,⟨Z576,(R (R Z1630 u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3651⟩,⟨(R (R Z959 u17 17) u20 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2830 u53 53),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z102 1),(R u84 Z1226 84),Z2135,(R u121 Z3150 121)⟩,⟨Z469,(R u14 Z1510 14),(R u14 Z2345 14),Z3352⟩,⟨(R u14 Z674 14),(R Z1658 u92 92),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3774⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),Z2869,Z4055⟩⟩,⟨⟨Z152,Z1293,(R u108 Z2201 108),Z3208⟩,⟨Z501,Z1541,Z2388,Z3498⟩,⟨(R u14 Z793 14),Z1757,(R u116 (R u84 Z2692 84) 116),Z3906⟩,⟨(R u85 Z1106 85),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4077⟩⟩,⟨⟨Z285,Z1358,(R u108 Z2264 108),Z3261⟩,⟨(R Z534 u15 15),Z1583,(R Z2433 u79 79),Z3551⟩,⟨(R (R Z906 u17 17) u20 20),Z1808,Z2793,Z3933⟩,⟨(R Z1154 u151 151),Z2023,(R u121 Z2945 121),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4126,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1166 85),Z2030,(R u121 Z2979 121)⟩,⟨Z336,Z1379,(R u108 Z2269 108),Z3293⟩,⟨Z547,Z1597,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3611⟩,⟨(R u84 Z924 84),(R Z1814 u97 97),(R Z2804 u117 117),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4151,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1213 84),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨(R u65 Z441 65),(R u85 Z1478 85),Z2330,Z3317⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1640,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3668⟩,⟨(R u84 Z971 84),Z1905,Z2841,Z4039⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),(R u108 Z2154 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z474,Z1515,Z2358,Z3425⟩,⟨(R u14 Z685 14),Z1726,Z2646,Z3821⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1941 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4062⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2252 108),Z3227⟩,⟨(R Z510 u78 78),Z1554,(R Z2406 u15 15),Z3506⟩,⟨Z820,Z1770,Z2765,Z3914⟩,⟨(R u85 Z1112 85),(R u101 Z1997 101),(R u121 Z2934 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1170 85),Z2035,(R u121 Z3026 121)⟩,⟨Z370,(R Z1389 u92 92),Z2276,Z3298⟩,⟨(R Z559 u79 79),Z1606,(R u108 Z2462 108),Z3635⟩,⟨Z929,Z1822,Z2813,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4163,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1217,(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨Z455,Z1496,(R u14 Z2336 14),Z3322⟩,⟨(R u108 Z604 108),Z1647,(R u116 Z2579 116),Z3697⟩,⟨(R Z988 u81 81),(R u37 Z1910 37),Z2852,Z4043⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),Z2181,Z3192⟩,⟨(R u14 Z478 14),(R u14 Z1519 14),Z2372,Z3445⟩,⟨(R (R u14 Z692 14) u142 142),Z1730,(R u116 (R u84 Z2682 84) 116),Z3866⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),Z2909,Z4068⟩⟩,⟨⟨(R u84 Z177 84),(R Z1336 u92 92),(R u108 Z2256 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1562,Z2413,Z3522⟩,⟨(R (R Z824 u78 78) u79 79),Z1774,Z2769,Z3924⟩,⟨(R u21 Z1131 21),Z2009,(R u121 Z2938 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4139,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1190,Z2057,(R u121 Z3037 121)⟩,⟨Z403,Z1393,(R u37 Z2287 37),Z3303⟩,⟨Z566,Z1620,Z2488,Z3644⟩,⟨Z954,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2823,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4167,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1222,(R Z2112 u97 97),(R u121 Z3138 121)⟩,⟨Z463,Z1504,(R u14 Z2342 14),Z3327⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R Z1655 u92 92),Z2606,Z3756⟩,⟨(R u116 (R u84 Z1031 84) 116),(R u101 Z1933 101),Z2859,Z4050⟩⟩,⟨⟨Z141,(R u121 Z1280 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3205⟩,⟨Z495,Z1533,Z2383,Z3491⟩,⟨(R u14 Z790 14),(R Z1737 u33 33),(R u116 (R u84 Z2688 84) 116),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u21 Z1085 21),(R u37 Z1972 37),(R u57 Z2926 57),Z4072⟩⟩,⟨⟨(R u84 Z187 84),(R Z1340 u92 92),(R u108 Z2261 108),Z3258⟩,⟨Z528,(R Z1577 u15 15),Z2425,Z3546⟩,⟨Z901,(R Z1787 u33 33),(R Z2777 u53 53),Z3930⟩,⟨(R u21 Z1142 21),Z2019,(R u121 Z2942 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4145,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1197,(R u57 Z2067 57),(R u121 Z3041 121)⟩,⟨(R u1 Z417 1),(R u21 Z1458 21),(R u101 Z2311 101),Z3310⟩,⟨(R (R Z586 u28 28) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3661⟩,⟨(R u84 Z967 84),(R u101 Z1889 101),(R Z2832 u53 53),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),Z1235,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u14 Z470 14),Z1511,Z2346,Z3359⟩,⟨(R u14 Z678 14),Z1712,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3810⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1937 101),Z2875,Z4056⟩⟩,⟨⟨Z154,Z1296,(R u108 Z2203 108),Z3209⟩,⟨Z505,Z1544,Z2390,Z3500⟩,⟨Z794,Z1758,(R u116 (R u84 Z2693 84) 116),Z3907⟩,⟨(R u85 Z1107 85),(R u101 Z1986 101),(R u121 Z2930 121),Z4078⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 Z2265 108),Z3262⟩,⟨(R Z538 u15 15),Z1584,Z2435,Z3557⟩,⟨(R u84 Z920 84),Z1809,Z2794,Z3936⟩,⟨(R u85 Z1156 85),Z2025,(R u121 Z2973 121),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4129,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1167 85),Z2031,(R u121 Z2980 121)⟩,⟨Z345,Z1381,(R u108 Z2270 108),Z3294⟩,⟨Z548,(R Z1600 u79 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3612⟩,⟨Z926,(R Z1815 u97 97),Z2806,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4152,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1214 84),(R u57 Z2083 57),(R u57 Z3111 57)⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),Z2332,Z3318⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1641,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3670⟩,⟨(R u84 Z972 84),(R u37 Z1906 37),Z2842,Z4040⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1251 57),(R u108 Z2156 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z475,(R u14 Z1516 14),Z2361,Z3427⟩,⟨(R u14 Z687 14),Z1727,(R u116 (R u84 Z2677 84) 116),Z3823⟩,⟨Z1076,Z1958,(R u116 Z2886 116),Z4063⟩⟩,⟨⟨Z172,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 Z2253 108),Z3231⟩,⟨(R Z511 u78 78),Z1557,(R Z2408 u15 15),Z3517⟩,⟨Z821,Z1771,Z2766,Z3916⟩,⟨Z1128,(R u101 Z1998 101),(R u121 Z2935 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1171 85),Z2045,(R u121 Z3028 121)⟩,⟨Z372,(R Z1390 u92 92),(R u37 Z2278 37),Z3299⟩,⟨(R Z560 u79 79),Z1608,(R u108 Z2468 108),Z3639⟩,⟨(R Z934 u81 81),Z1825,Z2814,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4164,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1219 84),(R u121 Z2100 121),(R Z3129 u53 53)⟩,⟨Z459,Z1500,(R u14 Z2339 14),Z3323⟩,⟨(R u108 Z609 108),Z1648,(R u116 Z2580 116),Z3752⟩,⟨(R u116 (R u84 Z1025 84) 116),(R u37 Z1911 37),(R Z2853 u117 117),Z4046⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),Z2185,Z3199⟩,⟨Z479,(R u14 Z1520 14),(R Z2377 u78 78),Z3446⟩,⟨Z777,Z1732,(R u116 (R u84 Z2683 84) 116),Z3868⟩,⟨(R u21 Z1081 21),(R u37 Z1969 37),(R u57 Z2923 57),Z4069⟩⟩,⟨⟨(R u84 Z179 84),(R Z1337 u92 92),(R u108 Z2258 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1566,Z2414,Z3524⟩,⟨(R (R Z825 u78 78) u79 79),Z1775,Z2770,Z3925⟩,⟨(R u21 Z1133 21),Z2011,(R u121 Z2939 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1191,Z2062,(R u121 Z3038 121)⟩,⟨Z404,(R u21 Z1449 21),(R u37 Z2290 37),Z3304⟩,⟨Z567,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3645⟩,⟨Z956,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2824,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z91 1),Z1223,Z2117,(R u121 Z3143 121)⟩,⟨(R u14 Z465 14),(R u14 Z1506 14),Z2343,Z3328⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1656,Z2610,Z3765⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1934 101),Z2862,Z4053⟩⟩,⟨⟨Z146,(R Z1282 u81 81),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3206⟩,⟨Z499,Z1537,Z2385,Z3495⟩,⟨(R u14 Z791 14),Z1752,(R u116 (R u84 Z2689 84) 116),Z3901⟩,⟨(R u85 Z1103 85),(R u37 Z1974 37),(R u57 Z2927 57),Z4075⟩⟩,⟨⟨Z189,Z1341,(R u108 Z2262 108),Z3259⟩,⟨Z532,(R Z1579 u15 15),(R Z2430 u79 79),Z3547⟩,⟨Z903,(R Z1788 u33 33),(R Z2778 u53 53),Z3931⟩,⟨(R u21 Z1143 21),Z2020,(R u121 Z2943 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1202,(R u57 Z2070 57),Z3050⟩,⟨(R Z429 u137 137),(R u21 Z1462 21),(R u101 Z2322 101),Z3311⟩,⟨(R (R Z587 u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2547,Z3663⟩,⟨(R u84 Z968 84),(R u101 Z1891 101),Z2837,Z4034⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3166⟩,⟨(R u14 Z471 14),(R u14 Z1512 14),(R u14 Z2347 14),Z3375⟩,⟨(R u14 Z681 14),Z1723,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3816⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4057⟩⟩,⟨⟨Z156,Z1305,Z2222,Z3210⟩,⟨(R Z506 u78 78),(R Z1547 u78 78),Z2394,Z3501⟩,⟨Z795,(R Z1760 u97 97),(R u116 Z2694 116),Z3908⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z2931 121),Z4103⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u108 Z2266 108),Z3263⟩,⟨Z541,Z1586,Z2437,Z3560⟩,⟨(R u84 Z921 84),Z1811,Z2796,Z3937⟩,⟨(R u85 Z1157 85),Z2026,(R u121 Z2976 121),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4130,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1168 85),Z2033,(R u121 Z2981 121)⟩,⟨(R (R Z348 u69 69) u79 79),Z1384,(R u108 Z2271 108),Z3295⟩,⟨Z554,(R Z1603 u79 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨Z927,Z1818,Z2811,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1215 84),(R Z2086 u33 33),(R u57 Z3112 57)⟩,⟨(R u65 Z446 65),(R u85 Z1487 85),(R u14 Z2333 14),Z3319⟩,⟨(R u108 Z598 108),Z1642,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3689⟩,⟨Z980,(R u37 Z1907 37),Z2849,Z4041⟩⟩,⟨⟨(R u65 Z126 65),(R Z1256 u17 17),Z2168,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z476 14),(R u14 Z1517 14),Z2367,Z3428⟩,⟨(R u14 Z688 14),Z1728,(R u116 Z2679 116),Z3825⟩,⟨(R u21 Z1077 21),(R u37 Z1959 37),Z2889,Z4064⟩⟩,⟨⟨(R u84 Z173 84),Z1331,(R u108 Z2254 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1558,Z2409,Z3519⟩,⟨Z822,Z1772,Z2767,Z3917⟩,⟨Z1129,(R u101 Z1999 101),(R u121 Z2936 121),Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4134,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1180,Z2046,(R u121 Z3029 121)⟩,⟨Z400,(R Z1391 u92 92),(R u37 Z2281 37),Z3300⟩,⟨(R Z564 u79 79),Z1609,(R u108 Z2474 108),Z3641⟩,⟨Z936,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2815,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨Z87,Z4165,Z87,Z87⟩,(R u84 Z1220 84),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨(R u14 Z460 14),Z1501,Z2340,Z3325⟩,⟨(R Z612 u92 92),(R Z1653 u92 92),Z2592,Z3754⟩,⟨(R u84 Z1027 84),(R u37 Z1913 37),(R Z2855 u117 117),Z4048⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),Z2188,Z3200⟩,⟨Z488,Z1527,(R Z2379 u78 78),Z3488⟩,⟨(R u14 Z788 14),(R Z1734 u33 33),(R u116 Z2685 116),Z3872⟩,⟨(R u21 Z1082 21),(R u37 Z1970 37),(R u57 Z2924 57),Z4070⟩⟩,⟨⟨(R u84 Z181 84),(R Z1338 u92 92),(R u108 Z2259 108),Z3245⟩,⟨Z521,Z1571,Z2416,Z3525⟩,⟨(R (R Z827 u78 78) u79 79),Z1782,Z2771,Z3928⟩,⟨(R u21 Z1140 21),Z2016,(R u121 Z2940 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4141,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1192,Z2063,(R u121 Z3039 121)⟩,⟨Z405,(R u21 Z1452 21),(R Z2299 u173 173),Z3305⟩,⟨Z570,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3649⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1875 37),(R Z2829 u53 53),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u84 Z1225 84),Z2124,(R u121 Z3144 121)⟩,⟨(R u14 Z466 14),Z1507,(R u14 Z2344 14),Z3351⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1657 u92 92),Z2613,Z3773⟩,⟨(R u21 Z1044 21),(R u101 Z1935 101),Z2863,Z4054⟩⟩,⟨⟨Z150,Z1288,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3207⟩,⟨Z500,Z1539,Z2387,Z3496⟩,⟨(R u14 Z792 14),Z1756,(R u116 (R u84 Z2691 84) 116),Z3902⟩,⟨(R u85 Z1104 85),(R Z1983 u167 167),(R u57 Z2928 57),Z4076⟩⟩,⟨⟨(R Z270 u5 5),Z1353,(R u108 Z2263 108),Z3260⟩,⟨(R Z533 u15 15),Z1580,(R Z2431 u79 79),Z3550⟩,⟨(R (R Z904 u17 17) u20 20),(R Z1791 u33 33),Z2790,Z3932⟩,⟨(R u21 Z1144 21),Z2022,(R u121 Z2944 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1203 u20 20),(R u57 Z2074 57),Z3052⟩,⟨(R u65 Z434 65),(R Z1470 u157 157),Z2325,Z3315⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1635,Z2551,Z3665⟩,⟨(R u84 Z969 84),(R u101 Z1895 101),Z2839,Z4035⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1242 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3168⟩,⟨(R u14 Z472 14),Z1513,(R u14 Z2348 14),Z3422⟩,⟨(R u14 Z683 14),Z1724,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3817⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4058⟩⟩,⟨⟨Z159,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2250 108),Z3211⟩,⟨(R Z507 u78 78),(R Z1550 u78 78),Z2399,Z3503⟩,⟨Z796,(R Z1761 u97 97),Z2753,Z3910⟩,⟨(R u85 Z1110 85),(R u101 Z1995 101),(R u121 Z2932 121),Z4104⟩⟩,⟨⟨Z332,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 Z2267 108),Z3291⟩,⟨Z542,Z1588,Z2439,Z3608⟩,⟨(R u84 Z922 84),(R Z1812 u97 97),Z2797,Z3938⟩,⟨(R u85 Z1158 85),Z2028,(R u121 Z2977 121),Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
