import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2756143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158724870216) (lf 57349) (lf 57349)) (lf 35737416572945) (lf 5839151123) (lf 1007667)) (node (lf 44533509398537) (lf 1548349) (lf 14832853147) (lf 68727731888189)) (node (lf 10805797007) (lf 55531042086981) (lf 53332622835744) (lf 3162383)) (node (lf 26940786647049) (lf 1794255) (lf 128108608659625) (lf 3162479))) (node (node (node (lf 11074084997) (lf 136353804124246) (lf 11074084997) (lf 11074084997)) (lf 12953460881) (lf 121510330671253) (lf 2056371)) (node (lf 12013756563) (lf 8389107757) (lf 6510321741) (lf 2089087)) (node (lf 6509830161) (lf 1630279) (lf 1876069) (lf 3326247)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 136904835670185) (lf 125353990062096))) (node (node (node (lf 11208302727) (lf 139654620758136) (lf 11208302727) (lf 11208302727)) (lf 103916265447603) (lf 119311441649815) (lf 16712130791)) (node (lf 46732801122309) (lf 1432213954964701230) (lf 53332690034775) (lf 141304359002305)) (node (lf 55528088969221) (lf 127008023109831) (lf 9003056068993060733092) (lf 3277119)) (node (lf 7315365933) (lf 14027448463) (lf 69826438291535) (lf 1474612))) (node (node (lf 4899282953) (lf 136902151184553) (lf 136903762026697) (lf 2056315)) (node (lf 2147663892) (lf 106115691389105) (lf 140202833862863) (lf 17248821441)) (node (lf 1026915284316102788) (lf 119310502125765) (lf 9076843046387410583718) (lf 3342667)) (node (lf 4058562945784431820814) (lf 15101206735) (lf 16040960177) (lf 1867876)))) (node (node (node (node (lf 1204357) (lf 138551887888456) (lf 1204357) (lf 1204357)) (lf 11879702697) (lf 14698602707) (lf 67076786634802)) (node (lf 7674638256168252850312) (lf 4094124085) (lf 9224371956933029675162) (lf 68727664771132)) (node (lf 14966595727) (lf 11953940565911115702276) (lf 141302345474209) (lf 3244315)) (node (lf 468400752277356552) (lf 6241787981) (lf 136904835915977) (lf 3309935))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 3557187603) (lf 9002984002601856041108) (lf 9224480056518695862450)) (node (lf 3556941843) (lf 106115557138605) (lf 8389369941) (lf 69827176415294)) (node (lf 6510092321) (lf 47833655336967) (lf 59930430971973) (lf 3260715)) (node (lf 163831125229612) (lf 5436465223) (lf 1639370194458083372) (lf 98967321215016))) (node (node (lf 13355901063) (lf 103916265447573) (lf 9076798002144061571222) (lf 16577781975)) (node (lf 116560313360530) (lf 140200686117039) (lf 69825498701903) (lf 17249067233)) (node (lf 10773348923201055662084) (lf 1035941177416278150) (lf 61029808365639) (lf 3227973)) (node (lf 12684992677) (lf 16040845519) (lf 1648386740299874350) (lf 117659824472116))) (node (node (lf 92918464454789) (lf 4228358203) (lf 1117012018962530504) (lf 8523833435)) (node (lf 1270064576834265106) (lf 7121298999747529801888) (lf 14967070935) (lf 3227907)) (node (lf 56627600613383) (lf 119310502109321) (lf 57731273498697) (lf 3293521)) (node (lf 12819226791) (lf 15101206733) (lf 15906709713) (lf 2080894)))) (node (node (node (node (lf 872488965) (lf 125358553464916) (lf 872488965) (lf 872488965)) (lf 106114751766697) (lf 51132995510293) (lf 2007251)) (node (lf 3422724115) (lf 4362575925) (lf 6510321755) (lf 141304224522429)) (node (lf 999903581619568782) (lf 117111478853765) (lf 9445746397716005126304) (lf 3227941)) (node (lf 97318121824393) (lf 7315497029) (lf 15638241481) (lf 3219847))) (node (node (node (lf 1543577607) (lf 126459138850916) (lf 1543577607) (lf 1543577607)) (lf 12550824083) (lf 52232641470535) (lf 16712114357)) (node (lf 172037) (lf 864795044787683500) (lf 139103053766869) (lf 9445881521099734106302)) (node (lf 15101075617) (lf 12027664488512367419398) (lf 468429893160960036) (lf 3244337)) (node (lf 12483674284) (lf 7449731143) (lf 15906676909) (lf 116559507521576))) (node (node (lf 2751537159) (lf 9002857885867424759972) (lf 123709622509781) (lf 141303956283577)) (node (lf 1252047976952643590) (lf 1581121) (lf 12913288357932669026382) (lf 141304224751841)) (node (lf 125905692598437) (lf 44535120453641) (lf 468430992672604198) (lf 3211591)) (node (lf 8707709976289488437388) (lf 53331750412361) (lf 17114718415) (lf 136351522422836))) (node (node (lf 900799099506311300) (lf 12819341499) (lf 6376104027) (lf 16980598971)) (node (lf 4093911061) (lf 9445602264933327044768) (lf 17114587351) (lf 3326211)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 57731273269289) (lf 3293535)) (node (lf 8781505959783715618958) (lf 14027399313) (lf 1153052362330144976) (lf 123158187999296)))) (node (node (node (node (lf 4630683653) (lf 139652204838996) (lf 4630683653) (lf 4630683653)) (lf 12953460909) (lf 50583239688212) (lf 2023635)) (node (lf 12013707411) (lf 8389140541) (lf 53332555767885) (lf 9445872513900345000124)) (node (lf 270353) (lf 1026937276964864197) (lf 6913040483) (lf 3211559)) (node (lf 101716705222793) (lf 15906513101) (lf 128108474212521) (lf 109960827043856))) (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 32988906012708) (lf 47834259308566) (lf 16443547861)) (node (lf 5704425477) (lf 69823350956079) (lf 139103053717709) (lf 9408965512754617893054)) (node (lf 29140078370853) (lf 113812943986823) (lf 130307497435301) (lf 3309875)) (node (lf 7315267629) (lf 4058707078566841466894) (lf 139104127590573) (lf 126455112319016))) (node (node (lf 2751537157) (lf 9002857885867424645268) (lf 136904298930391) (lf 9445854497302812229816)) (node (lf 2214780949) (lf 35738289143840) (lf 15101321435) (lf 141304224555201)) (node (lf 125906229502117) (lf 468414498119122952) (lf 131407143297191) (lf 3162443)) (node (lf 7449485359) (lf 12396576851988690042896) (lf 140203773452463) (lf 1638472))) (node (node (lf 1216014781417381894) (lf 12819325083) (lf 8255168603) (lf 1144052860663316666)) (node (lf 414348759649124364) (lf 55530505183301) (lf 53332690051105) (lf 3178765)) (node (lf 1384489) (lf 745551) (lf 66527500509225) (lf 3178861)) (node (lf 35737416622097) (lf 5839167571) (lf 1153052362061512880) (lf 138551351017536))))) (node (node (node (node (node (lf 155655) (lf 125357748158536) (lf 155655) (lf 155655)) (lf 11215841098488869093392) (lf 14430150867) (lf 811091)) (node (lf 88520417992845) (lf 35738222026805) (lf 16846151899) (lf 68726792364093)) (node (lf 12819112091) (lf 55531042021381) (lf 53332488618016) (lf 3162391)) (node (lf 468400752277372964) (lf 14631420108) (lf 16712016103) (lf 3211631))) (node (node (node (lf 13221568645) (lf 138552827412566) (lf 13221568645) (lf 13221568645)) (lf 7084346957107568115856) (lf 9003002018649834406084) (lf 1859795)) (node (lf 7748434236364146507923) (lf 106115557187765) (lf 8389402717) (lf 69826438225983)) (node (lf 6510092321) (lf 47834058006599) (lf 59930162520133) (lf 3162411)) (node (lf 8560118009301034107016) (lf 14832738445) (lf 1941613) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 139654889193596) (lf 13355786375) (lf 13355786375)) (lf 101716973740197) (lf 135804653068487) (lf 16712130775)) (node (lf 117110136283283) (lf 12953575611) (lf 69825498701915) (lf 17249067257)) (node (lf 55528894341157) (lf 118211393151111) (lf 9003074083391570215076) (lf 3350935)) (node (lf 11879686309) (lf 14966972615) (lf 69826438291503) (lf 105565196386356))) (node (node (lf 79791760605864921497911300) (lf 105565532881064) (lf 136904298930377) (lf 8523849851)) (node (lf 1476558856) (lf 106115557171377) (lf 15101321423) (lf 3162371)) (node (lf 1026919682631049348) (lf 119311039013063) (lf 9076870068535266164902) (lf 3178833)) (node (lf 11879702695) (lf 14027448465) (lf 16040927409) (lf 1884262)))) (node (node (node (node (lf 1204359) (lf 139651399532616) (lf 1204359) (lf 1204359)) (lf 106114751783057) (lf 14430134419) (lf 2023669)) (node (lf 7674638256168252833928) (lf 68723570860085) (lf 1810525) (lf 68726725247036)) (node (lf 855771900466610318) (lf 117111747322053) (lf 9445746397716005191888) (lf 3277083)) (node (lf 97318121824421) (lf 7315529805) (lf 136904835915945) (lf 3342703))) (node (node (node (lf 13221666949) (lf 136354475212896) (lf 13221666949) (lf 13221666949)) (lf 1378133375302656018) (lf 9003002017000365523092) (lf 16980582645)) (node (lf 5704425491) (lf 139101174472885) (lf 8389369933) (lf 69826371108926)) (node (lf 53330676293649) (lf 56629748359175) (lf 59930162274341) (lf 3309867)) (node (lf 1433773) (lf 6376005711) (lf 1639378441399271468) (lf 1376296))) (node (node (lf 13356032135) (lf 101716973625493) (lf 9076770979996205891734) (lf 2039929)) (node (lf 1237015) (lf 17114341567) (lf 69825364451415) (lf 17249067201)) (node (lf 10773348927599370608644) (lf 1035945575865442438) (lf 61029808136231) (lf 3293509)) (node (lf 15906218149) (lf 16040714383) (lf 17114718439) (lf 123157382692916))) (node (node (lf 110512261111941) (lf 4094124083) (lf 1117015867454570696) (lf 8523833403)) (node (lf 14698111123) (lf 9445602264933595545776) (lf 17114587355) (lf 3252619)) (node (lf 1324083581899038726) (lf 119311039013001) (lf 57731273498665) (lf 3342673)) (node (lf 11745419407) (lf 14027432081) (lf 17248919761) (lf 109964048269376)))) (node (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (lf 97318390276241) (lf 50583239802948) (lf 2007219)) (node (lf 1812127763) (lf 68723839311925) (lf 68725718605909) (lf 139104127525053)) (node (lf 999903581619536014) (lf 125907571875973) (lf 9445746397715736690848) (lf 3309861)) (node (lf 101716168335497) (lf 7315628109) (lf 15638241449) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 136354743648356) (lf 2617319431) (lf 2617319431)) (lf 102266662445202) (lf 52232641372183) (lf 16980549861)) (node (lf 434197) (lf 1135012671898730668) (lf 123709890928845) (lf 9445881521099733975230)) (node (lf 123708011454609) (lf 12027736546106405347334) (lf 486445941139210276) (lf 3195187)) (node (lf 1417261) (lf 5302181903) (lf 16980484301) (lf 117659019165736))) (node (node (lf 4899020807) (lf 9002857885867424759956) (lf 119311441764553) (lf 141303956054201)) (node (lf 14429642899) (lf 35738356260897) (lf 12913288357382577635406) (lf 141304224751809)) (node (lf 99517145063557) (lf 44535120437257) (lf 495453140528185382) (lf 3227975)) (node (lf 1433647) (lf 53331750395977) (lf 17114718383) (lf 138550545711156))) (node (node (lf 9887797121270329483268) (lf 12685107355) (lf 6241869907) (lf 17114816731)) (node (lf 6241394709) (lf 9445602263833815416992) (lf 17114587343) (lf 3350935)) (node (lf 127004935774343) (lf 8560262138234951729288) (lf 66527500738633) (lf 3318163)) (node (lf 1450033) (lf 15101206673) (lf 1153052362330144944) (lf 125357211287616)))) (node (node (node (node (lf 4630814725) (lf 123159664394326) (lf 4630814725) (lf 4630814725)) (lf 11879686289) (lf 121510599237829) (lf 2023603)) (node (lf 14161191059) (lf 4094074925) (lf 68725987057749) (lf 9445872513899808129212)) (node (lf 532513) (lf 954875284611965060) (lf 194620404039779) (lf 3227943)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 16712016073) (lf 116557896908816))) (node (node (node (lf 4765048839) (lf 138553901154406) (lf 4765048839) (lf 4765048839)) (lf 32988906012692) (lf 51682885550102) (lf 16443547829)) (node (lf 5704687637) (lf 1432179870104240174) (lf 1008927827197329612) (lf 141304359002361)) (node (lf 55528357437477) (lf 127008023060679) (lf 9003074085041039229124) (lf 3162431)) (node (lf 4094009381) (lf 14027448519) (lf 130307497500845) (lf 136350717116456))) (node (node (lf 4899020805) (lf 106115288703145) (lf 136903762043081) (lf 9187586568371679461560)) (node (lf 1543675913) (lf 35738289045536) (lf 123710025162959) (lf 17249018081)) (node (lf 125906229436549) (lf 468418346611163144) (lf 9076870068535266394310) (lf 3195211)) (node (lf 4228243495) (lf 12396644407632502292496) (lf 1144045712428351662) (lf 1736788))) (node (node (lf 113809185431687) (lf 12550824091) (lf 6376087579) (lf 2072701)) (node (lf 414364153214615564) (lf 55531042054213) (lf 53332689952801) (lf 3195149)) (node (lf 26940786663461) (lf 181425459019852) (lf 15638257893) (lf 3195245)) (node (lf 35737416605737) (lf 6107603027) (lf 1153051262549885104) (lf 139650862661696))))) (node (node (node (node (node (lf 141838207991812) (lf 126457259802696) (lf 141838207991812) (lf 141838207991812)) (lf 11215908654132681342992) (lf 14698586323) (lf 811059)) (node (lf 7674638247921714299016) (lf 4362575931) (lf 14967070875) (lf 68727664902236)) (node (lf 12819112087) (lf 11953868503918762827780) (lf 123710025212065) (lf 3277079)) (node (lf 468396903785332744) (lf 1679437) (lf 15638257865) (lf 3244399))) (node (node (node (lf 10000375941) (lf 139652339056726) (lf 10000375941) (lf 10000375941)) (lf 1466419) (lf 8117540287063797563540) (lf 1859763)) (node (lf 1220629) (lf 139101174472891) (lf 68725718556749) (lf 69827176546398)) (node (lf 4362346513) (lf 56630151028807) (lf 59930162520101) (lf 3195179)) (node (lf 483373) (lf 8707854109071898083468) (lf 68726792429645) (lf 138548129792016))) (node (node (lf 13355835527) (lf 103915996995749) (lf 9076798002144061571270) (lf 17114783975)) (node (lf 117110136283269) (lf 140200686117051) (lf 53332690001999) (lf 141304358969569)) (node (lf 55528894275589) (lf 127008023044231) (lf 9003074085041038983332) (lf 3178821)) (node (lf 12685025453) (lf 16040714439) (lf 1648386740300070990) (lf 109963242962996))) (node (node (lf 92918464454791) (lf 136351858458792) (lf 1008925627905638600) (lf 8389615707)) (node (lf 2147663880) (lf 106115557171361) (lf 17114603743) (lf 3187075)) (node (lf 1368103) (lf 114912455614601) (lf 1908841) (lf 3211601)) (node (lf 12819243183) (lf 123709085556937) (lf 16040730801) (lf 2031736)))) (node (node (node (node (lf 9798992004) (lf 117661971955796) (lf 9798992004) (lf 9798992004)) (lf 12953460911) (lf 14698569875) (lf 2056437)) (node (lf 1204243) (lf 8389107771) (lf 53332555817045) (lf 139105067180253)) (node (lf 999887088542466190) (lf 125907840344261) (lf 8302034753247350751392) (lf 3326235)) (node (lf 101716168335525) (lf 5436448781) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 13221798021) (lf 138553498501216) (lf 13221798021) (lf 13221798021)) (lf 12550840499) (lf 9003002018649834291348) (lf 16712114405)) (node (lf 5704425491) (lf 139101174472877) (lf 123709890978005) (lf 140203773386943)) (node (lf 12953329809) (lf 56630687948871) (lf 486445941139456068) (lf 3326251)) (node (lf 1532077) (lf 7449747535) (lf 16980484325) (lf 105564391079976))) (node (node (lf 1122313) (lf 103915996881045) (lf 9076798002144061472918) (lf 141303956299961)) (node (lf 5838659603) (lf 17114325179) (lf 69825364418639) (lf 141304358772929)) (node (lf 99517413531813) (lf 1646665) (lf 495453140528414790) (lf 3342661)) (node (lf 12684992653) (lf 8781650092566125265038) (lf 16040911055) (lf 125356405981236))) (node (node (lf 110512261177481) (lf 4228341811) (lf 1117015867454554312) (lf 17114833147)) (node (lf 14698373275) (lf 9445602264933595545760) (lf 140202699579599) (lf 3260675)) (node (lf 1324114368627269638) (lf 8560262142083443769540) (lf 66527500755017) (lf 3162463)) (node (lf 16040452263) (lf 15101206729) (lf 17248919729) (lf 116561118134336)))) (node (node (node (node (lf 2483101701) (lf 136353669906516) (lf 2483101701) (lf 2483101701)) (lf 11879686313) (lf 50583239802900) (lf 2056439)) (node (lf 10134659219) (lf 4362575917) (lf 6241869909) (lf 9445872513900345131228)) (node (lf 999903581216882830) (lf 125908377247941) (lf 9445746396616225063072) (lf 3326245)) (node (lf 97318121808009) (lf 14027432133) (lf 136904835899593) (lf 1179664))) (node (node (node (lf 4764803079) (lf 138553766936676) (lf 4764803079) (lf 4764803079)) (lf 1482805) (lf 51682885648454) (lf 16980549845)) (node (lf 696341) (lf 1564735) (lf 139103322218709) (lf 9445881521099197104318)) (node (lf 123158188531856) (lf 118211393167559) (lf 130307766132933) (lf 3227955)) (node (lf 3288703013) (lf 7449862223) (lf 16980484269) (lf 123156577386536))) (node (node (lf 40134925950983) (lf 9002839869819446395028) (lf 136903762043093) (lf 9445854497302812360920)) (node (lf 14429642887) (lf 35738221944865) (lf 123710025195735) (lf 17249050849)) (node (lf 125906229469349) (lf 57729259970569) (lf 128108608413863) (lf 3293511)) (node (lf 3288719399) (lf 53331750395921) (lf 16040714415) (lf 139650057355316))) (node (node (lf 95117487743109) (lf 16845873339) (lf 8255152219) (lf 17114816699)) (node (lf 6241624097) (lf 1613893) (lf 1843297) (lf 3211529)) (node (lf 95668787273862) (lf 8560262142083443769480) (lf 66527500738601) (lf 3309923)) (node (lf 35737416622121) (lf 8265082710607389065360) (lf 1071986469257216176) (lf 126456722931776)))) (node (node (node (node (lf 9463472261) (lf 125358687682646) (lf 9463472261) (lf 9463472261)) (lf 12953460905) (lf 121510599237781) (lf 2056419)) (node (lf 10403111059) (lf 68723570810925) (lf 6510321749) (lf 9335178535360133824700)) (node (lf 794657) (lf 1026932878649892996) (lf 15504023779) (lf 3260711)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 16712016041) (lf 117657408552976))) (node (node (node (lf 9597689991) (lf 139653412798566) (lf 9597689991) (lf 9597689991)) (lf 29140413874196) (lf 119311441748167) (lf 16443416757)) (node (lf 5704425477) (lf 1432213955031851066) (lf 1135030266232520908) (lf 17249067261)) (node (lf 29139809902597) (lf 118210990497927) (lf 9003074085041039229092) (lf 3211583)) (node (lf 3020201997) (lf 14966989007) (lf 1135037413527748780) (lf 138549740404776))) (node (node (lf 2751602697) (lf 136902151184565) (lf 123709622493385) (lf 9445854497302006923448)) (node (lf 2214780937) (lf 35738154827808) (lf 140202833862871) (lf 17249018049)) (node (lf 810742502202318980) (lf 468418346611146760) (lf 9076870068535266394278) (lf 3244363)) (node (lf 7449468967) (lf 123709085573321) (lf 17248936173) (lf 1753174))) (node (node (lf 11745239183) (lf 16845856923) (lf 14967087323) (lf 68727732019293)) (node (lf 414364153214566412) (lf 46734143692805) (lf 53332622934096) (lf 3244301)) (node (lf 22542605918217) (lf 1695949) (lf 136904835916005) (lf 3309933)) (node (lf 26941055115281) (lf 5704933395) (lf 1007715) (lf 116561655005256))))) (node (node (node (node (node (lf 1106053) (lf 136352864600136) (lf 1106053) (lf 1106053)) (lf 106114751783081) (lf 14295916691) (lf 679987)) (node (lf 7674638256168252850316) (lf 68723839311931) (lf 16846119067) (lf 68727664902204)) (node (lf 12819112079) (lf 11953940561512800755716) (lf 123709890961569) (lf 3326231)) (node (lf 468400752277372936) (lf 5436448837) (lf 15638257833) (lf 3285391))) (node (node (node (lf 13221601413) (lf 125359358771296) (lf 13221601413) (lf 13221601413)) (lf 3959857203) (lf 9003002018649834406036) (lf 1728691)) (node (lf 172051) (lf 139100906021045) (lf 6241820749) (lf 69827176546366)) (node (lf 6509830161) (lf 56630687899719) (lf 55531981545509) (lf 3244331)) (node (lf 483375) (lf 1695823) (lf 68726792429613) (lf 139647641436176))) (node (node (lf 11208417415) (lf 103916265447589) (lf 8191327264458147414166) (lf 17114783959)) (node (lf 98966046916740) (lf 12953575599) (lf 69825498701911) (lf 141304358969537)) (node (lf 10773132750418941878276) (lf 963883583378350214) (lf 1892455) (lf 3195205)) (node (lf 15906250925) (lf 13893165199) (lf 1648378493358686254) (lf 116560312827956))) (node (node (lf 110512261111943) (lf 136352328261800) (lf 1117015867454570708) (lf 8389615675)) (node (lf 2147647496) (lf 106115557105825) (lf 140202699612375) (lf 3195139)) (node (lf 56628003282983) (lf 119311039013061) (lf 66527500755045) (lf 3244369)) (node (lf 16040468655) (lf 14027432137) (lf 17248919785) (lf 2064508)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 11879702673) (lf 1744981) (lf 2007267)) (node (lf 1543675923) (lf 35738221977645) (lf 68725987057755) (lf 139105067049149)) (node (lf 999903581619568790) (lf 125908377215173) (lf 9445746397716005191840) (lf 3178789)) (node (lf 101716705222823) (lf 6241755205) (lf 16712016101) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 139653010145376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148170899) (lf 1761367) (lf 16712114389)) (node (lf 46732801122323) (lf 139100905971885) (lf 139103322218715) (lf 9445881521099734106334)) (node (lf 15100813457) (lf 56630687883271) (lf 486445941139456036) (lf 3178801)) (node (lf 1532079) (lf 6375989319) (lf 15906676941) (lf 109962437656616))) (node (node (lf 1140924423) (lf 6936804533563976614036) (lf 9076798001593970114710) (lf 136905775325369)) (node (lf 5838659591) (lf 17114325167) (lf 12913153249393756520526) (lf 17249050873)) (node (lf 95119098552453) (lf 40136939708425) (lf 495453140528414758) (lf 3162439)) (node (lf 15906349229) (lf 1712209) (lf 16040911023) (lf 126455917625396))) (node (node (lf 756683911430455428) (lf 4228341787) (lf 1794139) (lf 16980599003)) (node (lf 119859250946194) (lf 9445602264933595480224) (lf 14967038159) (lf 3293443)) (node (lf 96218610196615) (lf 7969930299079227113608) (lf 66527500754985) (lf 3211615)) (node (lf 16040583343) (lf 123709085524113) (lf 15906513073) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (lf 106114751766673) (lf 46734747664404) (lf 2023651)) (node (lf 10403094675) (lf 68723839311917) (lf 8389369947) (lf 9445872513900345131196)) (node (lf 1318945) (lf 125908377182341) (lf 1859683) (lf 3162407)) (node (lf 101716168319113) (lf 14832771277) (lf 136904835899561) (lf 105562780467216))) (node (node (node (lf 2617434119) (lf 139653278580836) (lf 2617434119) (lf 2617434119)) (lf 29140480991253) (lf 51682885648406) (lf 16980549813)) (node (lf 3556941829) (lf 69823350956091) (lf 139103322218701) (lf 9445881518900173848766)) (node (lf 1351717) (lf 127007486189767) (lf 130307766132901) (lf 3277107)) (node (lf 4094042157) (lf 7449731087) (lf 15906480301) (lf 125355600674856))) (node (node (lf 1140924421) (lf 9002857884217955877012) (lf 123709622509769) (lf 9445854497302812360888)) (node (lf 117657878806662) (lf 35738289143856) (lf 140202833862875) (lf 17249050817)) (node (lf 125905424130181) (lf 468418346611163204) (lf 127008828350631) (lf 3342663)) (node (lf 4228259887) (lf 53331750363153) (lf 140203773452495) (lf 1572928))) (node (node (lf 112161729912964) (lf 12819325107) (lf 6376087635) (lf 16846119099)) (node (lf 270233571573268492) (lf 46734412161093) (lf 53332690051153) (lf 3326217)) (node (lf 126455515504774) (lf 8560262142083443753096) (lf 57731139051561) (lf 3342691)) (node (lf 26941189333009) (lf 1728595) (lf 1153052362329948336) (lf 136352327729216)))) (node (node (node (node (lf 10000343173) (lf 126458199326806) (lf 10000343173) (lf 10000343173)) (lf 11879653521) (lf 119311307415701) (lf 2056403)) (node (lf 12013723795) (lf 8389107765) (lf 68725987057741) (lf 9445872510601273245884)) (node (lf 4362346513) (lf 1026937276964839556) (lf 15436906723) (lf 3309863)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 15638012073) (lf 123154966773776))) (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (lf 32988905898004) (lf 122610110881991) (lf 17114800375)) (node (lf 5704687637) (lf 1432213955031851054) (lf 1826911) (lf 141304359002337)) (node (lf 55528894308389) (lf 127007083520135) (lf 8707908163813707907236) (lf 3244351)) (node (lf 7315234853) (lf 16040730831) (lf 1957999) (lf 139649252048936))) (node (node (lf 4899086345) (lf 136901614280873) (lf 136904298930389) (lf 9445854496202495295672)) (node (lf 17593662603272) (lf 106115691421881) (lf 15101321431) (lf 141303956119745)) (node (lf 1026919682631073957) (lf 114912455614661) (lf 8781695141208057757862) (lf 3293515)) (node (lf 7449600047) (lf 14027448521) (lf 16040960209) (lf 1835104))) (node (node (lf 13892968591) (lf 9224227824150620029082) (lf 16846135515) (lf 68727732019261)) (node (lf 10805797015) (lf 55530236715013) (lf 53332622934048) (lf 3326221)) (node (lf 26940786663433) (lf 1794253) (lf 128108608659657) (lf 3342701)) (node (lf 35737416605713) (lf 6107619411) (lf 1007699) (lf 117661166649416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x962422c3270869 0x1aa2127c24f0c26 0xfe421b48478cc6 0x1a142ff84129093) (w 0xb1416481b09097 0x21362ff86a8858b 0x1a6e34f860d0d35 0x111234fc0bb0475)) (q (w 0x10ea427c64709da 0x127c27f4851864e 0x14fc307854490a7 0x1dc03d80848a7f) (w 0x187c357407b8706 0xac18e45458c32 0x1a5421184270b5a 0x215620286350cde))) (q (q (w 0xe0a42bc05f01c9 0x216e271885989b2 0x109242ec607086d 0x109a212c42d0c22) (w 0x10b631a86950c3e 0x217e31a866d0d29 0x1122430c3f90829 0x186422648638c8e)) (q (w 0x136c19a8447888e 0x219e188842890cb 0x2cc11d4869818a 0x1c763c3871c90d7) (w 0x21b63e985ad0f99 0x21be40b85ad1021 0x21c63188637107d 0x21ce36986d10fe1)))) (q (q (q (w 0x21cc41686df0ff1 0x21de30a869490eb 0xb1e16182c70361 0x1a6243cc5190a99) (w 0x10d243dc66d0d82 0x1aec3fc487d87f2 0x1b4c3fd487f8d8e 0x197243fc87f1086)) (q (w 0x217a32fc65f0c16 0x1efc3de87b70b5a 0x1e443ad48818f62 0x22161f6850a9107) (w 0x21ea443c66d0d31 0x1952444c2ab0c6e 0xb3c0d8488b8c5e 0x223e16586b2911b))) (q (q (w 0x20fc42086c10fed 0x168432f487f90fe 0x224e30185309123 0x225618785ad0a75) (w 0x196244bc33b0895 0x137c22448998c56 0x22762ff86a49137 0xc2c211489f886a)) (q (w 0x228e33686969143 0x191c278833d0899 0x229619e8446889b 0x221a453c25f1121) (w 0x159c41348878d7e 0x22ae2cd865e9153 0x6c2456c14d0361 0xc2c21242118422))))) (q (q (q (q (w 0x22c610e82f2915f 0x22ce31f86431049 0x1a5a45ac5ad0d35 0x2052309c6130c42) (w 0x17ca45bc62b0c6a 0x1dcc3af48b9843a 0x22ee0d4837b0e56 0xab445ec5d30361)) (q (w 0x190c32c48bf854a 0x230e40387ff1183 0x231631b862b0fa1 0x231e40386310f89) (w 0x2326061822f04a5 0x227a465c0c30019 0xbaa1d9c3b3076e 0xcf400643b7843a))) (q (q (w 0x23362e985f2913f 0x18dc467c2ab0d31 0x6a4379872c91a3 0x234e30285308e5b) (w 0xdd246ac6710361 0x1c1a46bc373072a 0x70c0d847078de6 0x236e2d9869a91b3)) (q (w 0x195a46ec33d0895 0x195a46fc63f0d76 0x8740d148e184be 0x23962d1869a91c7) (w 0x1aa2473c3f9082d 0x16b42f848e98cd2 0x23b6337848891d7 0x105a477c4b70a15)))) (q (q (q (w 0x1cac0d448f18c0e 0x23ce1e285da8e57 0xe0a47ac39d0be1 0x23e623e88f78736) (w 0x23ee28985150786 0x23f62da82150bf5 0x167c0d181cb0be5 0x167c10e81a091ff)) (q (w 0x5d40d782329203 0x8ea481c26104ba 0xa7c34449058522 0x4fc11f49078946) (w 0x232e06288ca9213 0xacc1bb802104ad 0xc2c21284b9072e 0x10142038383001a))) (q (q (w 0x11fc314490b8c4e 0x341c1822f121b 0x10a421383110616 0x17d2485c8cb1216) (w 0x1341bb490f8b7a 0x1b743f74911879e 0x10a447c84269227 0x2456331868891f3)) (q (w 0x245248bc6dd0fd9 0xc3c2a049198526 0x247633b86289237 0x242a48fc0a5047d) (w 0x242e0ba81ab035e 0x242a490c6010d11 0x118432d825d04be 0x181c11d490b8c5e)))))) (q (q (q (q (q (w 0x249626384349247 0x32493c6cf0ca9 0x220c3c14929812a 0x98a495c5c706f6) (w 0xbd41ab492d8dba 0x24c63618654925f 0x1402499c29105b9 0x19b435749358256)) (q (w 0x24e60f185f8926f 0x1e34374493b82ea 0x24fe0028727127b 0x250615382af0361) (w 0xdec002893d0eb9 0x250e2d18686927b 0x1d72456c8ad04a9 0xbec20949458f1a))) (q (q (w 0x25261fc8924928f 0x14c24a5c22d0361 0x1bcc378494d827e 0x1bce11780a28de3) (w 0x55429e85ed0345 0x29420c494f84be 0x18a413a825092a3 0x68c10a81b1045a)) (q (w 0x25562d1868492a7 0x104c4abc6030a59 0x104c17a853a92b3 0x2576121826292b7) (w 0x10524afc13f0305 0x258e24e8961817e 0x259634285a30be5 0x16cc1c149678cc6)))) (q (q (q (w 0x1a224b5c66f12d3 0x15dc298496d8526 0xd8c2fc496f827e 0xd1a4b9c46512e3) (w 0x4a427f497592e2 0x97c13087c312ef 0x25e625f849b0cae 0x12fc190887d0f91)) (q (w 0x19044bc863109e2 0x12c0f481750aaa 0x1fcc17d87ea90fb 0x10541fc87dc92f7) (w 0x13c44bec0bb0936 0x16bc29d487d90fa 0x260624d897692ff 0x26043f782611275))) (q (q (w 0x260624d896107f2 0xd8c4c089791275 0x195432b843f08ca 0x12fc43e86b10c1a) (w 0x155402584f50c82 0xe0a43ec40f0ab2 0x17e42f983bb0b6e 0x6c44c0c18f12f3)) (q (w 0x7a432b81751307 0x1adc30686730cea 0x12c320887d0d5e 0x17c243ec5590aaa) (w 0x71c2f849858b6e 0x10fc35749878bf2 0x262632b865f0c1a 0x1ac421f860d0ca9))))) (q (q (q (q (w 0x115432a498b8d6e 0x261c2de498d8c5e 0x260432b498f8be2 0x5d430686730362) (w 0x25e40d849818096 0x6c44c283829323 0x26440c7865f06c6 0x1abc1e184eb068e)) (q (w 0x7a40ba82cd1302 0x5d24c0c42f0096 0x26460f18985831e 0xd1c32a865712e2) (w 0x1adc35883c30c1a 0x1904217804b1302 0x20324c0c5590aaa 0x264e32b89890c5e))) (q (q (w 0x18bc35784f11019 0x19d44c149958c1a 0x7a435781750ce6 0x260e025898b087e) (w 0x78c4cbc6750361 0xf0c2fc89870d5e 0x203423083470776 0x264c4ca86551306)) (q (w 0x12c320887d1302 0xb7243ec5590aaa 0x26142fc49818526 0xeec2fc49399272) (w 0x25c64b883471307 0x1954025817503c6 0x26162aa85590c82 0x5d24c9c0b301cd)))) (q (q (q (w 0x63c4b8499583c6 0x19542ac804b130a 0x1f6a4c2c5550c82 0x19044c28999931a) (w 0x198c48349858aaa 0x267627484489337 0x20624c0c1f31301 0x18c431787c71336)) (q (w 0x3924c2c87d130a 0x15dc0c2499f8196 0x18c44cd87c69343 0x155432086570c5e) (w 0x261432b862f1032 0x1f1e43e85550c82 0x140a4c2c6310f81 0x198c34249a3879e))) (q (q (w 0x63c4b387d4934b 0x19044c2865704be 0x259e24d85590aaa 0x23824d3c9550a79) (w 0x17fc20a48e18c62 0x198c24d896c9353 0x1bac37480049357 0x168c45c87d68dd3)) (q (w 0x155433189ab0d0a 0x259c3f4849b0ab2 0x20dc31689a68dd7 0x105245cc137027e) (w 0x26ae05d89678c0e 0x8f24d6c62d0a75 0x26a405d89ab1172 0x126c2ab85550f7e))))))) (q (q (q (q (q (q (w 0x1f1c05d887d0dd6 0x26a617d84189173 0x12c0ba81e312c9 0x1faa4b2c5590aaa) (w 0xbaa4d5c7f31352 0x25924d7c1e903c6 0x1bac45c849b0cc6 0x8f245cc7c710fa)) (q (w 0x126c4d4496592ce 0x121c05149678176 0x56c314800d0cf2 0x26c60d782430496) (w 0x18a433c84870229 0x98c0ae80091206 0x6bc0f581e91362 0x195c33d81750356))) (q (q (w 0x4a407344878c5a 0x17e41cc85bc9367 0x5d40d581e30be6 0x26de2bb8358936b) (w 0x26da4dcc67b1369 0x121c29e49b780c2 0x121e33186850b46 0x15042d182f51095)) (q (w 0x5d44d889bb8a7a 0x126c33d84870faa 0x119421e843f0882 0x155c27a86410caa) (w 0x22e44dc834d081e 0x156443e87c70dd6 0x26e4316804b0aaa 0x1bac2ac85550096)))) (q (q (q (w 0xd624d8c87d0f8e 0x1842bb89b985f6 0x18c431687a90f9a 0x190419089b10cae) (w 0x21f43e386eb0aaa 0x25243e449b19172 0x18c446387d50676 0x26d2463c3210c96)) (q (w 0x1bac33d85590096 0x25262aa887d0f8e 0x24ea4dac05d01c9 0x1564025880b06c6) (w 0x24ee2aa86410caa 0x25ce20784f512e5 0x10fc220843d090d 0x24ec0ba81e312e6))) (q (q (w 0x26c446386551292 0x1f1c24d86eb1172 0x1554025864110fa 0xc6a243c5570ab2) (w 0x17d40ad86eb872a 0x1f1e34285a30a7a 0x1f1c33189550a75 0x126c207866304c6)) (q (w 0xb437547c785a2 0x2472375c53d0bea 0x26543e3487d8812 0xbec3e646518ca2) (w 0xc844db47c78f8a 0x231e396878a9173 0x1f643d588b90fc1 0x24ee06580e09173))))) (q (q (q (q (w 0x25263f082fb0fb1 0x155402586511172 0x121c19d85570ab2 0x22e612f87c08ca3) (w 0x126c331896d0ca2 0x25ce1c886848ca3 0x26b24cac9a30be9 0x5d2375c62d0dd6)) (q (w 0x14f437581e30316 0x155402586850b46 0xcec33185570ab2 0x1bae316849b081e) (w 0x1f024d8c061030d 0x26f6331849b12da 0x62e0c5819112a5 0x26520c8c22f0019))) (q (q (w 0x4a40b8849b0316 0x5d40f189948317 0x18c432d843d0316 0x15540258641137a) (w 0x4a424d85570ab2 0x254e0b881b08317 0x198c32889550315 0x1b743e1418b8936)) (q (w 0x265605d84188ca3 0x26aa49fc93f0351 0xe7418d49ab8dba 0x14f42a08023137b) (w 0x26fe3188155129e 0x18a433c81af02e9 0xc6c205822f06fe 0x26b429e802d001a)))) (q (q (q (w 0x554361862d0096 0x1a124e0c62d0a7a 0x102c11786290cc2 0x18b4025815b001a) (w 0xf5c28149c38b46 0x202c04281290f4e 0x1b7436185eb0ff6 0x9c0ba81eb03c6)) (q (w 0x15041ce831b0046 0x12c4e089bf1386 0x8ea042c62d0cf6 0xa4c05d89bf8c02) (w 0x1b0c3fd496d92da 0x1f524e0c49b12da 0x21436e89c10d86 0x155c2aa86410dd6))) (q (q (w 0x121c24d833b081e 0x1bae39381a8810b 0x20da393c5fd0a59 0xcec361880b1352) (w 0x1841ac49c18936 0x126c19d89aa9387 0x271608b80e69357 0x6c23aec75d06f5)) (q (w 0x62c4d549c78546 0x2d404284871382 0x94c0a98190810b 0x9d4456418b84b2) (w 0xf5c3d341918c42 0x26ae2ff8688915b 0xbec4ca49c18826 0x27262d6853c932b)))))) (q (q (q (q (q (w 0x1a6c12381c902b9 0x26b4016831b0736 0x25760c6895c9397 0x57a4e6c3970be1) (w 0x240a0afc2470392 0x90c4ae815d0012 0x25ac3144903831a 0x190432b81cb1206)) (q (w 0x273425d49038c56 0x57c34b869b0cde 0x10f40c689031396 0x13d432086550cae) (w 0x155c2ac85550096 0x18ac1a0833b081e 0x636478823c82bf 0x57a481c1c904a5))) (q (q (w 0x2ec11e415f8d9e 0x43c041802e92bb 0x9dc00680c9022a 0x19bc07686290462) (w 0x16b418c83830362 0x17cc1cc83f50b6a 0x10f40c781931272 0x195432b843f0882)) (q (w 0x103c02584f50d9e 0x1b3c2fc402f8c56 0x5c40af802e8107 0x15642ab833b0682) (w 0x2382017c6410aaa 0x19042aa802f0d9e 0x2860508232805f 0x452064c5b90a79)))) (q (q (q (w 0x195a050c25d0142 0x10f4493410f8d9e 0x18ac320810e82bf 0x7ac0d780a08467) (w 0x286025817503d2 0x25240f5c0b50831 0x98c12086990916 0xe0c33786290142)) (q (w 0x194c2f985b30b5a 0x1564320843f0882 0x78c31583410676 0xbc119804b02ea) (w 0x1aa2017c5550aae 0xbc49340a18c02 0x57c31585550c82 0xbe2aa86410c56))) (q (q (w 0x120afc4990825 0x39a119c6e50dc6 0xbc3f342778176 0x127420a402f810a) (w 0xc6624e8860810b 0xbc41183f5816a 0x10fe36e87f8887b 0x13fa220c49d09fd)) (q (w 0x2ec43046e3823a 0x10524b5c49b0dcb 0x273624d89cb816a 0xa6448949cf87f2) (w 0x126c20a85ff0d12 0xbc21e8487139e 0x244e367843d816a 0x24e24e7c66d0d61))))) (q (q (q (q (w 0xd8c32b85590096 0x18ac489865508ca 0xbc2aa8641087a 0x10e2017c4f5081e) (w 0x11841a3436387f2 0x260c4cc880d087b 0x195401785590096 0x244e2aa86410c56)) (q (w 0x78c489842f12e1 0x190432a85590096 0x231a489c62b0aaa 0x1aa40ef85c7056e) (w 0x26644b848c78d4a 0xbc2ac804b031e 0x155432086570caa 0x12c48981750c56))) (q (q (w 0x24e609f89a09227 0x242a4b8c04d01c9 0x15540258641066e 0x1b3c489490b8aae) (w 0x10ac011800c9227 0x9540d18627045e 0x232c0c5814d038a 0x54c203800c9333)) (q (w 0x252c46582550c52 0xdf41c084bd1332 0x64422a8461068e 0x5c412f818b0cb6) (w 0x18c42ab85550c82 0x1eac0c5c04b1196 0x1ada0c8c91309ea 0x156432086790d86)))) (q (q (q (w 0xd1c1e183811226 0xc5c2a0494b8096 0x2686006890f1333 0x91c4a58629080e) (w 0x15642aa86410482 0x6ac48986310aae 0xdf40f181e9035e 0x12c48583470776)) (q (w 0x252e11789a08483 0xeec1be88cb04aa 0x243a4d0c631068e 0x2746006890f82b6) (w 0xeec1be8629080e 0x26841228631068e 0x6ac0f1890b0482 0x15542ac85571226))) (q (q (w 0x19e2122c6410096 0x90432b82450d86 0x244c31885550c82 0x242c1a38381035e) (w 0x97415942418096 0x190412084550cb6 0x6ac31889130aaa 0x4740724241835e)) (q (w 0x1f6422480610196 0xd0422a840311f2 0x12c46586310c82 0x260a0c8c90b0322) (w 0xd1c2ac85550ca6 0x8bc4e842458096 0x194e3188253049e 0x17d2121c2431295)))))))) (q (q (q (q (q (q (q (w 0x58420384290a72 0x90c12b890f001a 0x15642aa8653048a 0x62c46586310aae) (w 0x78c0d584f51226 0xd1c1dd837d0482 0x646025890b0322 0x5d2120c06101c9)) (q (w 0x12c27a818b0322 0x131c27f418b9226 0x1b0c48a88188323 0x205c14c84a3090e) (w 0x245c489802f0316 0xbc0c58817090e 0x2dc073418b9226 0x91614989428487))) (q (q (w 0x1f9a017c02f0fb5 0x8ea29cc9131336 0x1b0c3f445579242 0xf5c28045398a72) (w 0x1b744cd87fa8ca7 0x4744c946798d86 0x19e421f48f980c2 0xf5c49a46799226)) (q (w 0x243e03080e69217 0x1efa48bc0611271 0x249249ac7b3098e 0x128c0c8494387fe) (w 0x1f4c36187d51297 0x244c09485390f92 0x19423e4c3410316 0x19460c587c90cf2)))) (q (q (q (w 0x1f9a33cc2cd0d71 0x121e4898651090e 0x18bc32a898d0879 0x62c29c87c0887b) (w 0x19040258487087a 0xc62017c02f0aaa 0x1b3c40b418b817e 0x121e24d8688887b)) (q (w 0x18a229cc4030891 0x1dba13dc27d04f6 0x9f6269837b1106 0x271a328c6750cf1) (w 0x168c34546798552 0xf0c4ba86548f93 0x262c35886b70c1a 0x12c4c8817503d2))) (q (q (w 0x19cc4bc89969107 0x244c27286ae9227 0x15544c8888302e2 0x1f7c02585590c82) (w 0x118c3ef4883805e 0x1abc1e183471227 0x195c32e89890c1a 0x155402586411106)) (q (w 0x15563f4802f0ab2 0x156609f80bb047d 0x143232ec137047d 0xbd4212488389be) (w 0xbc36d882e92eb 0x100c21449838aaa 0xa6408d82dc9313 0x155436189829317))))) (q (q (q (q (w 0x260e25486888aab 0x18142974991853e 0x12a443049a1847a 0x17ca4e8c0bf138f) (w 0x196a4e9c5f90732 0x15324eac62f08aa 0x19e24ebc4390c06 0x276617882ed0416)) (q (w 0x9424edc0b5138d 0x185430d86970a6e 0x14de318865f0cb2 0xb124eec58f0cad) (w 0x277e17682f3042e 0x942460c4591181 0x71c34b86210386 0x278e10682f093c3))) (q (q (w 0x19624f2c4a90829 0x195a4f3c62f08be 0x19042c189e98db6 0x18c436f88c093d7) (w 0x102426a84449183 0x18402e879893db 0x27be27286b28f33 0x105a4f8c21905e5)) (q (w 0x1e443a349f392f6 0x260a4fac7650e8f 0x58412849838cc6 0x22ea0d6c1ad045a) (w 0x15424fbc5c10b86 0xfb41bb49f98c06 0x27f623188aa93f7 0x27c24ffc6db0cbd)))) (q (q (q (w 0xf9428a49f18552 0x1f82501c4b71403 0x8641634a058b1e 0x105a503c2ed05e6) (w 0x28261a683f90f8e 0x144a505c3e10a25 0x136c2894a0d89be 0xad44234a0f87c2)) (q (w 0x284e316865a9423 0xbc250ac6410afa 0xaa433c82c703c6 0xbcc10b82c6942f) (w 0x1f40f84a1985da 0x285c163820b1437 0x285e50c82a90cf2 0x14c229cc4510a71))) (q (q (w 0x15bc4024a1d85ea 0x16b434b4a1f8af2 0x288e19384389443 0x158246cc1e511b1) (w 0x8b446c4a258086 0x966179825304b2 0x278a46cc61d0d61 0x189412849e3858a)) (q (w 0x172c3574a278c1e 0x183c31282549453 0x16441f685f89457 0x1bc63788004945b) (w 0x15ec517c6490ac1 0xc9c2a94a318a3a 0x28d60d782b29467 0x95251bc5190a9d)))))) (q (q (q (q (q (w 0x137443149039206 0x28ee36a87f89473 0x154251ec6d50d31 0x29061938a3f8a32) (w 0xbc2521c9970d61 0xd8a522c131058e 0x12d42134a47864e 0xab415281b09493)) (q (w 0x293605f89e49497 0x1a9a527c51d0ab5 0xa643f34a518cc6 0x1acc2e9899694a7) (w 0xa6441d4a558d6e 0x296614c880894af 0xc1c1bd89450e91 0x19444468a54928b))) (q (q (w 0x150a52dc6450b96 0x297e34a8a5d8c3a 0x265c0d882cd0d65 0xaac12c82ec94c3) (w 0x1ad430a86b684b3 0x202417d88348d6b 0x219622b88648d6f 0x27524c6c6431319)) (q (w 0x1b6c4fe49d58c86 0x113606a844c93fb 0x32248dc6391235 0x18e44cc40c98c66) (w 0x29062b48a409333 0x278252fc63314bd 0x85447f49e1855e 0x28660968a1891ff)))) (q (q (q (w 0x285a1d9c4cd0765 0x18c44a74a17825a 0x1bbe3778004929f 0x12373c6e70009) (w 0x1c8c0d440058dda 0x1c8e39281a88ddb 0x8aa0d4c7290351 0x1cdc11547258e6a)) (q (w 0x1cce399822a8e53 0xdea115c7390455 0x1d6c1bd47358eb2 0x1ce63af837a8e6f) (w 0x146a1bdc76106f5 0x1dd428d47598eee 0x1cee3c7873a8a37 0x1c0a380c78f0e01))) (q (q (w 0x1e3c38b47038f1e 0x1d3e3c7874e8e2f 0x1e023adc78f0ed9 0x1e3c376475f8f1e) (w 0x1cd63c787348ddb 0x1dea37dc7910df5 0x1e4437347618f22 0x1c8e3c887228dcf)) (q (w 0x1cda399c7910e65 0x1e3438847378f22 0x1c6e3c6871a8e23 0x1d4a3a4c78d0e91) (w 0x1e3439247538f1a 0x163c380048e4b 0x1d2a0d4c7870351 0x1dcc3aa474b8ee6))))) (q (q (q (q (w 0x1da63b987688eab 0x1bba3b6c7730ee1 0x1dcc39c46ef8ee6 0x1c563a187148e73) (w 0x1c82386c7430e19 0x1d0c37b47218e86 0x1bfe3a186fe8def 0x21523a1c63713c1)) (q (w 0x165c4a7437f86fe 0x1ee003807a8ee3 0x26823b9c6050479 0x17441c14775827e) (w 0x1dee09f85328eef 0x1e0609f88d30471 0x323c3c4e10705 0x15d4401478d8622))) (q (q (w 0x89c49f478f8af2 0x8ec09e87918452 0xc3c1bb4855847e 0x17c24a7c3ed0b22) (w 0x1a624d0c5af07d2 0x167c1ba49e1839e 0xe4445d4a6387da 0x299629785310372)) (q (w 0x299e3e283270f9d 0x161c534c5cb0be5 0x100419486e894d7 0x1f62536c4370876) (w 0x1ff2537c7e10ae6 0x142a538c8110ae6 0x29d62708a7387c2 0x29de41a85731011)))) (q (q (q (w 0x1a9a53cc2f50855 0xa41284a7b8b7e 0x6b60d6822d14fb 0xbb43a181e50362) (w 0x1a1212cc25905e6 0x24f253fc52f0bfa 0x7aa540c3fd07f6 0x2d40734a83893a)) (q (w 0x93c09b8530950b 0x106420980a50c06 0x2a260288a80950f 0x2352545c8f10475) (w 0x71e34d8699038e 0x190c31784550cb1 0x59c0b4893e91ab 0x2a3e33686b2951b))) (q (q (w 0x966155863704b1 0x94c01481cb02c1 0x1a6c34c862104a2 0x8b40d682529523) (w 0x85c10581b0835b 0x23a626188e89527 0x28a54ac0b101cd 0x1c1254bc40b01a6)) (q (w 0x2a660688705800a 0x1645444a9b806e 0x127405a80e7082a 0x2a7629186089513) (w 0x104a49dc1171275 0x130c27f4a9f891a 0x2a3a551c48d1543 0x122c4724aa58c8e))))))) (q (q (q (q (q (q (w 0xaf40d382be954f 0xafe2938608857b 0x13fa554c2cb0fd1 0x139c1c14aab8916) (w 0x2abe3388698955b 0x13c4558c2cb1549 0x12445504ab38d82 0x29c0588a9a9543)) (q (w 0x2a6e07380e5030e 0x14b429781410609 0x3e255bc5fd156b 0xe8434c4ab9814e) (w 0x2af625c88a09577 0xe0a55fc0c5084d 0x1bba560c4ef09d2 0x32c2244ac3814e))) (q (q (w 0x18417d835c958b 0x2b2636082ee958f 0x1052565c6c1151d 0xb2c1774acd8916) (w 0x2aa456487e8959f 0x2b4609687949593 0x109a452c0d51149 0x199413e4ad388a6)) (q (w 0x237256ac9150d12 0x16418248dd81aa 0x1a2256bc1890a66 0x2b6e1468ad98cce) (w 0x21a256ec6470d71 0x35400648698c7a 0x7643534adf81a6 0x7643554ae183ae)))) (q (q (q (w 0x1b044514ae383ae 0x29ee3308a7a95cb 0x3940c280370465 0x17405c80ab0a56) (w 0xfec1ec84150826 0x1de43be87350ed2 0x13fc1c583ab0b56 0x16fc2fb47698a06)) (q (w 0xb145524ae78d4e 0x2ba636b8ae50b6a 0x1d92575c0a501cd 0x99c1274aed8e6e) (w 0x39401b818495df 0x1de42d54af180a2 0x6e41c58af38e6a 0x1da41fd894695eb))) (q (q (w 0x13fc1d581b915ea 0xc0454447698a06 0x256428184ff0756 0x6123b4c11d0ed2) (w 0xb1c1774a8980b2 0xc841ad4af58b6a 0x2be60dc8af295ef 0x1cba567c6cb159d)) (q (w 0x8161028afb8dda 0x17da57ec0190a65 0xb1c2da869714f6 0x29ee36b82ef056a) (w 0x29ea57fcaed07b1 0x18dc56883cf03e6 0xcec2224b018556 0x6e42d54b038c92))))) (q (q (q (q (w 0xaac0f98ac8960b 0x1e9c36b8ab09593 0x2c0425f8ac9025a 0x2b2619a83829563) (w 0x2af421384470962 0x18dc3ed840308a6 0xc14378874c960f 0x2c1a585c0191613)) (q (w 0x39c07280a50196 0x2ac4586c05d160f 0x2ac628184ff097e 0x2c3e20184530891) (w 0xe2c2998181160d 0x2c341a68aff070e 0x2c1e1d584bf0986 0x172c586c6bd126d))) (q (q (w 0x2c463f187e90c92 0x2c1455a8b138a32 0xf643b287470ec2 0x2c561a683ab097e) (w 0xe1c1c58b130a59 0x39a589c4bf162a 0x191c5874b158032 0x3943f687fb0196)) (q (w 0x2c1c589805d0402 0x12fc28187691562 0x29ea3b4c11d09fe 0x29ee155863715a2) (w 0x2ac658083d70fb1 0x12fc574cae90fd1 0x140c55882ab0c6e 0x1c1c1bd4ab189fe)))) (q (q (q (w 0x1cb2383caf101a2 0x7d416c837b056e 0x6d457782810fae 0x2940478707026e) (w 0x1841e980e701ca 0x130c1d581790fb2 0x2c061eb87ea8e0f 0x2bc401c852b136d)) (q (w 0x16ac3bc870301a2 0x394073808f0372 0x1af45524b0780c2 0x34417f87049627) (w 0x39c0478af10a66 0x1baa382c06101ca 0x26da392c26d0e4a 0x1c9454c8039057e))) (q (q (w 0x504577828105b2 0x11dc23c8705026e 0x1f5c0fa81fb04fa 0x394052808f160e) (w 0x1f6403083d301ce 0x1c1c1d58179046a 0x140c27f87691562 0x171c35342bf823a)) (q (w 0xafe15f87e68e0f 0x140c1d5828d1175 0x24540db8ae10986 0x1c9633186850b4a) (w 0x169c3b4c1b70d15 0x169418089589563 0x2b661438ad8960f 0x2c5e5588adb0409)))))) (q (q (q (q (q (w 0x2c663ec8b0f0fb5 0xf643b287330c11 0x149454c8039136e 0x61404781410a56) (w 0x1cce11a80e701ca 0x1bec37380731571 0x16402883d90eca 0x1a1439986fb80c2)) (q (w 0x9f4332847708f6 0x4b456747338756 0x1cce39985029573 0x16941c387270d09) (w 0x69c0ea87328e4f 0x140c3938ab1162e 0xa6434441a7823a 0x1c9c1d588bb0cca))) (q (q (w 0xf62399cad90a06 0x7d439949f593ea 0x69e08e8ab1034e 0x2bc439485250c11) (w 0x11dc34280b10dd2 0x1bac3b684d30cca 0x8d456d872b0352 0x7dc07380e5011e)) (q (w 0xeac39281a700ba 0xafc558811d0a06 0x6a609b8aee834f 0x1f9a0d3c1a70dc5) (w 0xe42a841f79622 0x16405c80e6857f 0x1c9628c852e8a4b 0x105420c83011501)))) (q (q (q (w 0x1cce1da854c8e53 0x16458a4ab1875e 0x39404786f0959f 0x2c460c0814101ce) (w 0x1aca15fc037057d 0x1ba43984b1589e2 0x2c5e1c383048e63 0x28ba58dc4f11085)) (q (w 0x202c41e85850676 0x2c762e585f8945f 0x2bf258fc5190a59 0x2c445444afd8282) (w 0x2a263bc877f0466 0x1f5a588c3d10eb9 0x2bca590c7e70dae 0xe4c2994b238726))) (q (q (w 0x29c3744b25871e 0x100c5694b278eba 0x2ad4208852c95a7 0x2ca62da82c6956b) (w 0xaac5688af50d35 0x122c0f987e70fae 0x2a6409b8af095a3 0x168c3108afd04ae)) (q (w 0x1a6c34c80a5011e 0x18dc15580e501ce 0x2b443f387d700ba 0x188434c4ad18916) (w 0x2b440d34af584ae 0x2be2568c11d1642 0x128445d4af98726 0xa0416c82b715fb))))) (q (q (q (q (w 0x60407380a515de 0x4a41688179026e 0x132423881fb03ea 0xadc3c187069657) (w 0x1c942fe88bb0e6e 0x2be45958b250a5e 0x7d40d384710992 0x1dfa383cad103f6)) (q (w 0x2cb65828b2b8e5a 0xeb455a85fd0d49 0x1d3424888bb07a2 0xb6415b8b2d0e5a) (w 0x39c0528aef0502 0xb440bc81370302 0x14041c481fb03ea 0xadc4744ab58252))) (q (q (w 0x231a57ccb2d15f2 0x2be429787250bfa 0x17f4596852e95f3 0xeb435586a5056e) (w 0x140455a838915f2 0x7d409481a70e0e 0x1aa2383cad103f6 0x1fea55ac2b70cd6)) (q (w 0x9f257cc6bd0dae 0x10445854b2f88e2 0x1fe436588429663 0xe4c2964af995f2) (w 0x2bd631b8af48727 0x205a599c5cb0d69 0x29c5984b358c7a 0x2cde31e8ad29663)))) (q (q (q (w 0x156a59cc809102e 0x2cee2e585850676 0x7da59ec519057d 0x2cf459fc7e909e2) (w 0x39c04781411532 0x1c1c094818101ca 0x2c945974b4195a2 0x2c140538a88965f)) (q (w 0x1840bf8b310a66 0x2c9457880e501c2 0x2c5c24687369513 0x1d1c3b08b050a66) (w 0x1d1e59283d90eca 0x2c143b0c72502d9 0x1bc4373877f0e32 0x2cc60c280e7011e))) (q (q (w 0x1d1e59787470a01 0x7da597c28105b1 0x7de25f83af147e 0x14041d48a3f167d) (w 0x1840bf874703ee 0x2a245928af11662 0x5fe094820103ea 0x14643bc871702d9)) (q (w 0x6142998531160a 0x2c940bf8059159e 0x1c1c0d38b4115e2 0x5fe56881f50252) (w 0xd6a0fbc5a30d29 0xeb4352470780c2 0xb6238bc4c90a02 0x13c43f44747856e))))))))) (q (q (q (q (q (q (q (q (w 0x2b3e1e8835a9513 0x14ca568c02d0019 0x2cdc3ec4b318d06 0x128c0bf4b378fb6) (w 0x16d40b0417f834e 0x5fe0bf87e0834f 0x1ae23b4c1b90ed1 0x2bc43b04b418b96)) (q (w 0x1c7409d81c10306 0x1c7639e87410e46 0x16ac0308ab70e2d 0x12442508a9b0e72) (w 0x1bb439587450ef2 0xb74134871d0582 0x1c843a642c185b6 0x1c143928ad702da))) (q (q (w 0x7040c18b2515e2 0xb0616e82c10276 0x1bb60a080590311 0x1c162018453112d) (w 0xae40ed8a37167d 0x128c16082db03be 0x1c762c283708583 0x18dc33686bd0d31)) (q (w 0x5fc24e82c08e83 0x1d8631b8b348583 0x1ee2da866f00f5 0x2af434d8699001a) (w 0x114c15580c50186 0x2cdc11083f10806 0x1e543ed87e70fb2 0x1743b087d71642)))) (q (q (q (w 0x128c54d804d00c2 0xb06160848b02fe 0x225e32385cb0ac5 0x39c0c480a50351) (w 0x47424e82c08353 0x109c22987d88583 0x2b441284ab78806 0x111c30d833d04ce)) (q (w 0x1f642298b0f0846 0x29406180e10196 0x5e427f84bf156e 0x12fc2234ab78806) (w 0x38427f80cb15a3 0x30c19ec00d067a 0x114c4348427014a 0x2adc14082dd0fd6))) (q (q (w 0x2a6a55bc7db0806 0x5e40d44a9b80c2 0x11ec03980fa8353 0x1ba4378837b0dfa) (w 0x4ec1e983d107ae 0x140c27f8037011e 0x39c3768189030e 0x6a4140806101ca)) (q (w 0x5fc55b80fb80c2 0xa6416e413b8582 0x4ec31e87610fda 0x191c58c413b82fe) (w 0x12fc39b84c30fd2 0x2cdc05280e10196 0xeac02e83d90eca 0x2cda55bc50309fe))))) (q (q (q (q (w 0x1c9c55b80e7014a 0x4dc2994ad78a06 0x1a641c2807a95e3 0x1b5c55b82210d36) (w 0xf3c3cc8809001a 0xcf203dc04d0a06 0x314061807b08a6 0x2bd203dcb37014a)) (q (w 0x29409b8b390dae 0x2b5c03d80e70312 0xcf656b8b3880f7 0x2ada1c2c07b0556) (w 0xe1405280fd071a 0x3f603d82810a06 0x3f407380a50679 0x2a6c3ed807b0556))) (q (q (w 0x1ee0bf82c10276 0x1f6a07ecac501c9 0x2b5203dc07b0c7a 0x256209dc1a90502) (w 0xf6219ec3870716 0x14402e86e90ece 0x2d420a80e707fa 0x140c27f83ab067a)) (q (w 0xc8456843858a4a 0x3941ac84ff0196 0xd3403082fb08da 0x103c16084f5070a) (w 0x223a03dc07b070b 0x1e523b3c8431636 0x47403d488f8442 0x2ade11087a680f7)))) (q (q (q (w 0x1cdc150847b0df5 0x1741ec876515aa 0x140c27f83ab0e4e 0xeac09d46fb8582) (w 0x4ee281872709fe 0x5fc09d80610df5 0xe1c4fa413b8582 0x1c6c0b646fb962e)) (q (w 0x14c40ed86eb0a32 0x1daa4fac2db0306 0xe3403983d90dfe 0x3a4002870a8dff) (w 0x1bfc07c809308f6 0x4dc57780a501c2 0x17437d829513ea 0xa0413481a900a2))) (q (q (w 0x1bb40bc82dd05b6 0x1628184ff0756 0x21a419a8adf088d 0x12e425884530706) (w 0x1fb43f587f90806 0x5fc27f84bf000a 0x3ec09d82c100f6 0x134a002c17f0582)) (q (w 0x1ee48a86890cca 0x28bc2c2833b112d 0x145c3ec87e30d4e 0x76c0b381dd0cfe) (w 0x60c53f853102ca 0xaf4550873681f7 0x4ee27f85030756 0x7842e28aa10e69)))))) (q (q (q (q (q (w 0x3ec0be8a3f0276 0x1ec56d82a10e46 0x1d6c3af80790662 0x1d8c39d87010e9e) (w 0x17437d83d90eca 0x13fc1d586ed00a2 0x1e6281872705a2 0x61c01b808f1531)) (q (w 0x1bb403c80e501ce 0x2ba41108a7a80f3 0x12fc1e787e70f2a 0x1f9a03dc05d0ec2) (w 0x1ee03d80fb8556 0x1d8412b861b1631 0x39c05280e50196 0x1ec07d8189026e))) (q (q (w 0x140c27f8079097e 0xb040bf80051536 0x10a41cd84bc800b 0x1ee2e8893680f3) (w 0x18dc15785b51145 0x4741c2800481f7 0xe2c42540058fc2 0x1df42d4413b870e)) (q (w 0x6a61c5817f8e72 0x245434284c30382 0x171a0f0c50309fe 0x15d43f042bd8f16) (w 0x17ea002c0050583 0x2a62198c2ef1652 0x1d1a1c2c3590072 0x7ec39543d9850e)))) (q (q (q (w 0xae416d447b83ea 0x1600287dc89a7 0xe0a2e2c6bd01f5 0xf4c281467f89e6) (w 0x1600287e48df7 0x13fa37fc06106b9 0x100c22747018946 0x1cee24e88148e17)) (q (w 0x104a3a3cab51175 0xe3407c474f87f6 0x1b2c1628a5481f3 0x8341628a42871b) (w 0xd623adc6cb0432 0x1464298475f85fe 0x1d8e1c586848ec3 0x1dae110812d05dd))) (q (q (w 0x8841f8812d0661 0x100c58143318dae 0xc84223489788a6 0x156c0f681b093eb) (w 0x16d430e86710ac2 0xe0a517c69b0d32 0xcec1ba4a438b9a 0xf9c1c14a7b8b0a)) (q (w 0x2aac34d4a9b87be 0x10a41cd831c958b 0xe0425e4ad1884e 0x2b5e338869695ab) (w 0x13fa294c5290d09 0x7bc5304ae98756 0x2a9607d8aa5126e 0x1a5a577c0610fb1))))) (q (q (q (q (w 0x2c0e0d889410b6a 0x190c201845501f9 0x2b1e2bb8ac681fb 0x3f458cca850fb5) (w 0x1f9a07ec00515de 0x23dc2144b258e02 0x12e446d48f7884e 0x235447b82490706)) (q (w 0x13a42778b250d9e 0x12fc318840308aa 0x2bbc00280fd1632 0x1abc30e855c81fb) (w 0x2bbe2c186c30b96 0x2c66357861d0ab5 0x160c57785cb005e 0xb3c52a4aef8d86))) (q (q (w 0x13242618738964b 0x1324261875c966b 0x2ce61e88500966f 0x1bea54fc3fb153d) (w 0x115421346fb8932 0x1b0c4c64b3f8806 0x2d1624d84fe9687 0x19e25a3c6bb1145)) (q (w 0x286450b89d903de 0xb2c1754a17825a 0x2d2e1ea85029693 0x2d3610c820d0361) (w 0xb125a7c0611509 0xc8422740fb81f6 0x126c3f34b518196 0x2a1c14089c096a7)))) (q (q (q (w 0x3f608e80fc950f 0x125aac40310d1 0xc2c5644b578d86 0x10a4587844b090a) (w 0x8bc06180d30146 0x237400640a38806 0x28e2018b550146 0x121646b831f06e5)) (q (w 0x12743f38a531229 0x1fa405187db0d9e 0x116c32186310fae 0x28e5ab800501fa) (w 0x15842ad81ed02e9 0xdd4011836c91bb 0x2d5e18f836c8047 0x94a5acc0c30851))) (q (q (w 0x2aec5a34a7d94fa 0x2d6e2cd86549577 0x116c32186310146 0x32051c00501fa) (w 0x198c3524b5d8816 0x97436e865896bf 0x116c32186310146 0x263a002c00501fa)) (q (w 0x12e442f40a38ba2 0x143ee40fd8b66 0x174c16786b0800b 0x24c631f893096c3) (w 0x11925b1c42104ad 0x69c1284b658b36 0x185430d869714fa 0xd5c1d78500834f))))))) (q (q (q (q (q (q (w 0x14c0724a7d87a2 0x2da614b82dc96cf 0x14b25b5c3250e65 0xc725b6c2f90b4a) (w 0xc941ab4b6f873a 0x2ac6558850096e3 0x212e2d283011095 0x1532574cae90a05)) (q (w 0x2ac45b9c3ad0752 0x2dd63c185c89563 0x11120ffc1ff05b9 0x6fc0a34b7789ce) (w 0x2cee3238b3a96f3 0x2dee18180b90831 0x156c2aac5550ab9 0x1a1a5bec63f0d42))) (q (q (w 0xf141a44b7f8526 0x166c36e865e9703 0x22ae23088aa9707 0x1da5c2c1270ca5) (w 0x760438089003a 0x144a03bc1230881 0x2e1e271808987ba 0xd2a44cc6d11131)) (q (w 0x18bc2144b898786 0x2e3636a86949717 0x2e3e31985ad0d29 0x172c3ad4b918cde) (w 0xc9c4dc4b938c8a 0x28960208a24972b 0x14b25cbc6cf0cb1 0x2b925ccc5190b46)))) (q (q (q (w 0x174c52582eb0bc2 0x16d434d4ae5939e 0x2e7636089ce9737 0x2e7e31586d30cb1) (w 0xd225cbc62b172d 0x197a5d0c4490786 0x190c5cb4ba38b1e 0x27c416282ec972f)) (q (w 0x1ebc2b687b8974b 0x2ea636b87ac974f 0xc1a5d5ca2b0a81 0x10aa3a2c2330e8a) (w 0x27e44224bad880a 0x16c40ac853c93f3 0x2ec63208656975f 0x2ece32085830cad))) (q (q (w 0x2ed62ad802f0ab9 0x27725dbc51d0a79 0xfe44224bb98d86 0x15f428e89ac9777) (w 0x2efe201844a977b 0x2b925e0c6cf13b9 0xbec0f54bc381f6 0x18fc3168bb8978b)) (q (w 0x15f428e8bb49773 0x6fc5794bc78c82 0x33406786f09793 0x1d741bd8a6d1797) (w 0xece1d983b8979b 0x195c32f862f08c9 0x277631689dc8773 0x18b42d688771781))))) (q (q (q (q (w 0x2f3e388875c90ef 0x108a5e8c32706b5 0x18fc5474bd38806 0x2f5e17d853097ab) (w 0x108a5ecc6c70d65 0x1a6a5edc45d061e 0xfb42fd4bdd896a 0x2f8626084fe97bf)) (q (w 0x1da416e4be3891e 0xfb42894769852e 0x10525f3c45717cb 0x105a5f4c47108ee) (w 0x96c4584beb8176 0x108c015842697db 0x2a125f8c62f17df 0xa644c14a85823a))) (q (q (w 0x2fd608e850297e7 0x4745fbc0b301c1 0x2fee09480e097f3 0x1da5fec6db0a15) (w 0x174c35a4077898e 0xfb422b850a97ff 0x300e1f985109803 0xfb42864c058daa)) (q (w 0x2d063228b408a1b 0x175c603c3370ab5 0x19145144c098c8a 0x302e27086b49453) (w 0x2fc4824c0d8ba2 0x28863198a20920b 0x112a607c57906b1 0x72c0ae4c118c92)))) (q (q (q (w 0x305637085109827 0x1ad260bc30f0851 0x13cc35a4c1989ca 0x8c5ab4c1b8ba2) (w 0xfb422b85b316af 0xa4416c4c1d97be 0x30863368b60983f 0x18fc33682cf13dd)) (q (w 0x17c0734c238da2 0x11241e1844a984b 0x190c22a8448984f 0x30ae2cd89309853) (w 0x94a44dc4591135 0x1aec5ea4c2d84ba 0x30be320865497ab 0x30c6315845f1491))) (q (q (w 0x109a435c29f10d5 0x80416d407980f2 0x19042c186549867 0x30be2be8c2e986b) (w 0x144a61bc58f0ca9 0x35451c4c39825e 0x111402484489877 0x3541a18446987b)) (q (w 0x100c22a8c3c8687 0x190c4934c3f8c86 0x10241c149278c56 0x235c2258447077a) (w 0x11c321845b06ea 0x35422748d78082 0x116436d86549883 0x112c3088c438c86)))))) (q (q (q (q (q (w 0xd142b0804708b2 0x11c2254c458c86 0x31261f48514988f 0x2bba2ddc5bb02b9) (w 0x28942424aef8c82 0x1954307862f0c5a 0x19040038589067e 0x2df62e58b7c890b)) (q (w 0x91c29e4c4b8c1e 0x30b63188c2c989b 0x80a60bc639182d 0x18d455e472f8e5e) (w 0x313e2018453157b 0x314630a861f1879 0x314e14c811b05b1 0x2f9a62ac4df1149))) (q (q (w 0x8742fd4c5789ba 0x316e1558bec98b3 0x39a62ec1e70be1 0x1040384c5f80ba) (w 0x318e26e850a98c3 0x2b5a632c11f05b9 0x7942fb4ad78b5a 0x31a62038c1698cf)) (q (w 0x233a476c4d511d9 0x19cc24448cf8db2 0xefc35a4c6b89ae 0x1b242894c6d877a) (w 0x108c30f869498df 0xe6631a83950732 0x30f261cc4e51871 0x116c32c4c718812)))) (q (q (q (w 0x235c2b04c738c86 0x162419d864311ba 0x25b263ac51d11af 0x97432b4c778936) (w 0xf7c2fc4c798c62 0x308635e8c2098f7 0x140a552c6bd1549 0xdb2488c0e71222)) (q (w 0xf7c2c88c7d861e 0x17542f94c7f866a 0x320e09182d89903 0x1112642c5d10bf1) (w 0x31b42fb4c878692 0x2f4e1878bd298db 0x26725e0c62d1781 0x1024224499d8812))) (q (q (w 0x322e311853a9913 0x188c2a08c130a75 0x16c429f4c8d8c22 0x324636a88b4991f) (w 0x19b42d686bd0d29 0x7742e44c938c66 0x14b424581f6992b 0x43e315810e83ef)) (q (w 0x108a625cc4b0cad 0x43a64bc4b50c6a 0x138403d4c998b06 0x326e2d8853c80f7) (w 0x150244ac51d1129 0xa4c16c441f883e 0x8c1ce831e993b 0xf840514c9f86da))))) (q (q (q (q (w 0x2d72051c6c906fa 0x19242238449068a 0x846103821096bb 0x32860b882090341) (w 0xddc1e280430695 0x108418f4ca386da 0x19142ad4ca58056 0x1c163248704994f)) (q (w 0x572445c45f1115 0x26b40e48ca9805a 0x22d434a861d0a7a 0x5aa655c6cf0b5a) (w 0x32b62a6855103ba 0x1bc2639c63118e5 0x2702657c0af0182 0x30c3794cb18936))) (q (q (w 0x102447646f3880e 0x9c40d848ed895e 0x32ce34c8695039e 0x2f4a3c8c7910475) (w 0x10245bb4bd38c72 0xa743444b778c8e 0x228625988a0996b 0xa7411c81bf0d15)) (q (w 0x32e61d48332996f 0x245265dc2b505b1 0x114c5aa4cbd8916 0x32fe091870096ab) (w 0xdda660c11b01c1 0x168c2974cc387e2 0x227644e8436998b 0x228a663c51d1675)))) (q (q (q (w 0x189c12a4cc98b66 0x33360ac80c89997 0x333e2018453182d 0x33462e58645139d) (w 0x1ad2669c39106ad 0x195a66ac5bf097e 0x167432d4cd78d86 0x198c26386a499b3)) (q (w 0x33763638c7899b7 0x2a1a66fc4a30a05 0x113a670c2fb0ae6 0x4640734ce38196) (w 0x27c44f1867899cb 0x36421d49e3974a 0x18e4187842a974b 0x31ee2e88c7a99cf))) (q (q (w 0x118431f86c70ca9 0x118c32a4ce98c5e 0x239614088e499d7 0x25d248fc281123d) (w 0xef428a4975814a 0x33be334860899db 0x14524bbc4c712ed 0x2492678c3ed08ba)) (q (w 0x33ce38b83a90bfe 0x312e36185831895 0x2df267ac12905b9 0xb418d4b7d8b06) (w 0x16cc1f485fa99ef 0x18d42288a4899f3 0x19843594a498806 0x32961cd8ca499f7)))))))) (q (q (q (q (q (q (q (w 0x2cfa5a3c62b168d 0x100c6144b3f8c5e 0x315622b8c549853 0x2f4a668c6bd19a1) (w 0x18fc66e4bd388a6 0x312e3228c4a99bb 0x29d24a7c45d129d 0x159c51f4a758d92)) (q (w 0x33f62b38a36947f 0x2ae259ec5671679 0x19045da4ab98442 0x2f6e31c8bda976b) (w 0x226a1ccc3970731 0x18fc5ec489b8c86 0x2b5e3198ad697b3 0x233a43bc6cf10ed))) (q (q (w 0x18f455f48cf8c6e 0x32862c38ca0957f 0xdfa63fc45318fd 0x159c392437f8962) (w 0x212e252884a99ff 0x69a55dc66d1575 0x18dc54841a78c16 0x278e36589e29523)) (q (w 0x32aa07dc6cb01f5 0x18dc5814cab8c5a 0x2b561be8ad49607 0x2b925e1c6cb1785) (w 0x1b5460e4ae58d82 0x157c30b8562983b 0x158e35d8aba8abf 0xcf255dc4a5160d)))) (q (q (q (w 0x163c655433d8712 0x1c9e1c48726960f 0x2a9209dc4a50275 0x18dc5e14aa58c8e) (w 0x15bc2ba88309787 0x123424c837a9957 0x253628c894c9a03 0x2e9a561c0b11585)) (q (w 0x159c4a64a1f943e 0x340e3c285c8974f 0x251a682c1450479 0x1440c24d0787f2) (w 0x1afc49b4d0982d2 0x300e3648c029a17 0x34362da821b0bf5 0x43a687cacd0d29))) (q (q (w 0x21843f74d118b3a 0x34561ce869a9a27 0x145268bc06101c5 0x1845424d1987de) (w 0x346e1cd8cf6950b 0x16b443b853b0a7a 0x100406684389a3b 0xfb42344d1f864e)) (q (w 0x80a690c50f0a22 0xc9c2a64d238e62 0x1a6a693c5191a4b 0x142a157c5b5055e) (w 0x2c2a694c3ed08ba 0x34ae07380e5011e 0x1efa696c0cd086d 0xcb449e4d2f8aea))))) (q (q (q (q (w 0x34c64248435019a 0x134639b876f09a1 0x232c2158361084d 0x12944b9841286c3) (w 0xf5c09085028edf 0x128c3d241218946 0x34d62ec86b89a67 0x14c429681bf0b55)) (q (w 0x33b42874d378c06 0x34e635d893699db 0x27ba69dc451192d 0x2ec3ba4d3d8596) (w 0x7fe09281fe9a7f 0x350601f8043088d 0x2426f80d316b9 0x19a426586a49a87))) (q (q (w 0x351e3ab83329a8b 0x1a7a6a4c57306ad 0x188c215469f844e 0xe2427f4d4b8c1e) (w 0xf4445d4d4d8a02 0x354632087e29a9f 0x1f846a9c5670fc5 0x1bbc38f816a9aab)) (q (w 0x17d26abc08f057e 0x1c4a6acc1cb0386 0x1fa26adc1490dde 0x357e32b8d5d8c7e) (w 0x5ae375871b02d5 0x1f9c69cc63f1a71 0x13343554d618fd2 0x226622c88989ac7)))) (q (q (q (w 0x20f25ebc51917ad 0x17c26b2c63f0c82 0x17ea6b3c5b307ce 0x34526b4c3ed0b5a) (w 0x4fc11e4d158736 0x35b645f8b9c9ad7 0x35be0d080210339 0x10d26b8c9530abd)) (q (w 0xac26b9c4cd0646 0x1d726bac1ab035e 0x155a6bbc4c50982 0x24f26bcc4a9017e) (w 0x18144b74d7b85ee 0x10c1a3496f847a 0x35fe2bd855c9afb 0x36063ae87530665))) (q (q (w 0x1ac2620c3451881 0x1452363c6c70c7e 0x2cc11f4d838266 0x361e32286b09b0b) (w 0xaf26a3c6f11a8d 0xac18d42bd8e5a 0x14f4654853a9b13 0x2e763228b9c9b17)) (q (w 0x363601580970019 0xd1a6c7c12905b5 0x34ea6c8c45908c6 0x100c5f74d3b8806) (w 0x10aa6c9c4b50c6a 0x7042974a1d943a 0x21344224d958376 0x89c1148a8c9b2f)))))) (q (q (q (q (q (w 0x366e37887569b33 0x1a124fcc32713f1 0x30626cec6650926 0x186c1284d9f856a) (w 0x1840c44da18c16 0x311e0258c469b47 0xd226d2c45d14c5 0xa4c6584da78096)) (q (w 0x36ae33186869b53 0x1c7a6d6c3031a61 0x36be656871f8dde 0x34926d8c13f0471) (w 0x2a2a6d9c8450c06 0xbfc2984db58176 0x89411c4db78282 0xbec20b42258c52))) (q (q (w 0x5726ddc0bb1b73 0x126c6704dbd8052 0x14c45bc852c99c3 0x36fe113823896f3) (w 0x370626485c10d49 0x370e05d82fb1515 0x1d3a6e2c713028d 0x372617d8dc78926)) (q (w 0xc9c1ff84cb0869 0x37361148a989b97 0x32b2576caed07b5 0x373e28c8b3d0866) (w 0x374606680ab01c5 0x5060a083030a61 0x374e0b4832f147d 0x140a6eac4cd06f5)))) (q (q (q (w 0x375e1e9835d071e 0x140a569c63515a5 0x37661e982f90726 0x80c02d80530e61) (w 0x376e0ee872c8e63 0x1a12441c4571105 0x1643774ddd894a 0x10043744ddf81ce)) (q (w 0x199423886849bc3 0x3796140869a9bc7 0x1b8a64ec1291939 0x7fc0314de78946) (w 0xae415b872a9bd3 0x1dbe1fc876e9bd7 0x153a6f6c3b106f5 0x127c5a54def8bfa))) (q (q (w 0x76c0ef854e9697 0x4fc17d896e8a9f 0x37c61e7836e92df 0x224e4a382fb1125) (w 0x258a4a3c12b1865 0x432619c9050c0e 0x33c0714df3808a 0xa546f54df580a2)) (q (w 0x6c0c44df785ba 0x366e6cd8cb89bf3 0x10e26fdc6bf151d 0x37f65e586f1065e) (w 0x8ac136826b05ad 0xc041c9841284d7 0x34c419687328603 0xfe46fe839386f6))))) (q (q (q (q (w 0x3845e583928e67 0x14646e9811b092a 0x105c1818415071e 0xec45af439387f2) (w 0xe4e1c987e29bff 0x373a700c12500c5 0x33469886e70e32 0x46c24a80e1167a)) (q (w 0x10541c783930f72 0xe4e1fc84170606 0xdcc1b883ed08cd 0x1b246f588429b9f) (w 0x191449b4e038daa 0x1e9c3d28e058b96 0x380c690812f1bd6 0x192c16d82dd052a))) (q (q (w 0x1e7a701c42f081e 0x17470184671986 0x12fc08d86ef01ce 0x10e421a80cd019e) (w 0x103c3258dcf0642 0xbd420a848b085e 0x330e2c283f9082e 0x134701c11b01cd)) (q (w 0xb5a661ccc31c0f 0x5b430481db0d02 0x1b9c377871904d6 0x61c0c480cf0a4e) (w 0xc0c1fc8dd101c6 0x1cac0ed81829c13 0x1a0414b86090a4e 0xb6c16e826b04d2)))) (q (q (q (w 0x10e406680dd0dde 0x1340288dcf0642 0x192c2c28cc31c12 0xbd420a842f081e) (w 0x151c1fc84170606 0x381c6e740dd846a 0x3da0c1c42f0642 0x1cac14282d904de)) (q (w 0x1bbc11986f900e6 0x10e406680cf0236 0xbd4207864b0306 0x105c1818415071e) (w 0x7d40fd820107f2 0x3761c980dd0b0a 0x1e641f9812f0a29 0x105c35b8e030daa))) (q (q (w 0x20041fc84150916 0x10bc2348521138e 0x105c17d840f0c96 0x10d206ec0dd07f2) (w 0xc6406e426b9972 0x9be2728c0281bb 0x2e5206ec0dd0f55 0x2d406e439380c2)) (q (w 0xea4246875c81bb 0x140421a8d4d09fe 0x169c343446987f2 0xfe424a84148a4f) (w 0x5041808733016a 0x33c06683f90a32 0x21ec3f446819092 0x1be631b87d70556))))))) (q (q (q (q (q (q (w 0xaec0e989411479 0x1e6631b87f10d56 0x19ac3cc88cf0fbd 0x127437c86a50cc2) (w 0x1cf420a848b01ba 0xc0c6a383b10dce 0x334067841705f6 0xfe421a86811092)) (q (w 0x1e664e387e68d03 0x7540b646818d02 0x1a020b6c1850312 0x30143f84681816a) (w 0xfbc2884a3d8f2e 0x1f643ca87df0db2 0x28f62458a3d172b 0x3052601c9c70ff1))) (q (q (w 0x20243d2882d07de 0x13e451e8c0313ca 0x3744070805d022e 0x2fa42458733019a) (w 0x1a0425f80dd082a 0xc040a083931ba6 0x50605a83f90a32 0x13140708bcb1a01)) (q (w 0xc061fc841509f2 0x2f2c378805101c5 0x10e400183328727 0x1cdc5e583930ea2) (w 0x133437c473386f6 0xe3c2458be90e66 0x105c18182fb082a 0x61237cc79907f2)))) (q (q (q (w 0x33c02884390076 0x50405a86f88e67 0x3763d580dd0d02 0x18240a581a50455) (w 0x1c64389847502da 0x1d640308323179a 0x2f2c3a286e70dde 0xe3c21a80cf019a)) (q (w 0x1a7433086a48283 0x1a0608d8524834b 0x50237cc3270e8a 0x10d411a86f90d02) (w 0xe3c06780cd07f2 0x199e33386868d03 0x105420b86810fad 0x37405a884907f2))) (q (q (w 0x6942d687e08d03 0x1fa415586370916 0x6142a5848b1112 0xc9c3a280170036) (w 0x10d442480cf019a 0xfe420a8417071e 0x147430a8560834b 0x1f7c3f1857f119e)) (q (w 0x59424e87e10fb2 0xbf400b801b030a 0x212411a81a50282 0x105c24584350642) (w 0x2d43cc83f9082a 0xdea0a0c0dd0d02 0x2f2c3a287070756 0x1e5a0d2c433019a))))) (q (q (q (q (w 0x4643f887f9180a 0x122c25f811b13ca 0x69429284f9022e 0x105c5f48df5071e) (w 0x5041fc841501ba 0x4645ca87e68d03 0x45c27c868113ca 0x3740d282fd0a4a)) (q (w 0x37d40a08be9097e 0x105420b838f0916 0x1644a2468187f2 0x10e407183af00c2) (w 0x105c5f4838f0d02 0x50406e83f9082a 0xd3c3a240dd816a 0xd3c4a24141802e))) (q (q (w 0x10e407183af002e 0x1be600b80e68d03 0x105c20a830109f2 0x2fa4340430187f2) (w 0x105420b838f1092 0x3743d544f987f2 0x11ec6fb82da81bb 0x4fc148823e8ea3)) (q (w 0x2f323ccc7d70f82 0x10d4444c323092a 0x3343cc874507f2 0x105c1c78849019e) (w 0x1f023ccc3f9082a 0x8fa467c2d5047e 0x233c3e1894581ea 0x14940c483f9082a)))) (q (q (q (w 0x105c3cc80170036 0x2ec3e0479987f2 0x1e6606e8799119f 0x8842c28cf90705) (w 0x1e4c1f7851109b2 0x1b6409880e70232 0xfbc38e42218f9e 0x884026805d0f26)) (q (w 0x34c41bd87cf074e 0x1f2c3e987c7092a 0x21240678bcb0642 0xe3c17a848b086a) (w 0xfe420b8521082a 0x8fc0e085aa8443 0x1dfc1108d3f027e 0x105c1c788491796))) (q (q (w 0x1d12110c3f9082a 0x10d406682211112 0x105c1c78849019e 0x2d44e383f9082a) (w 0x6c4a287c08443 0x2e42928415082e 0x3741fc87990442 0x37d40d286808443)) (q (w 0x105420b838f17d2 0x1dfc2d541a587f2 0x8fc1148d950726 0x34fc09f852312ba) (w 0x105420b838f0f82 0x3744e381a507f2 0x1bbc11541a58442 0x69605a81a48457)))))) (q (q (q (q (q (w 0x5b206ec0dd0f81 0x1c8c1da87190a9a 0x6140c481d51176 0x8fc3028227036e) (w 0x10cc0c480dd12ba 0x2fa4071838f0036 0x2e402c8415082e 0xfe411081a50002)) (q (w 0x1ba406c846881bb 0x33406783190172 0xc8c1bd41a59092 0x33c0668bcb0e8a) (w 0xc6609485028443 0x8fa06ec3f501b9 0x37b21c9c28f0286 0x37ac35486ab08ea))) (q (q (w 0xe4c5e584698dde 0x3341c780bb0606 0x16146e74475819e 0x38401a8e008a47) (w 0x1bdc5e5843901c6 0x16ae06e87aa8a4b 0x38401a811900c5 0x1bdc5e5843901c6)) (q (w 0x10541c784cd06f6 0x105c17d830317d2 0x149a340c3f90176 0xb3c4e74527852e) (w 0x348237bc6450bb2 0x16442fd471d8d92 0xc8c49e47998b5a 0x1bc423447c785fa)))) (q (q (q (w 0x222600b8df888d3 0x1a6c57a85a315e1 0x1254253893c92bb 0x1c640b649c7817a) (w 0x4e4147823e82db 0xec4334837a93cb 0x1aa251ec6ab0d52 0x329a134c66b04d2)) (q (w 0x19ae2bd85cb0a3a 0x2bc625284930eb9 0x2bd62d685910a7d 0x1d125cac28b1b7d) (w 0x2fa620a8417071e 0x1f543e68c930fa5 0x300e1558a208fa7 0xa0432ec65d14bd))) (q (q (w 0x16b464886d5182b 0x16b460a88b49987 0xbdc19487c6982b 0x24dc13888bc8f8f) (w 0x14ec0e4861714aa 0x16b4319859115ea 0x1fc252ac66d1442 0x8fa680c6d50dae)) (q (w 0x361a69fc1390536 0x132c6ea4d878b96 0x373e1c885a89b7f 0x191428e85cb1afd) (w 0x6260df81889aff 0x14ea6e8c74b0e25 0x185c29d4dd58c3a 0x37de36a87de9bdb))))) (q (q (q (q (w 0x342a056c0ad138d 0x14ea6fcc6450bb2 0x2942700c51d0af6 0x2a72703c1dd03b6) (w 0x1804343467d8cfa 0x3826254868a953b 0x3012056c0ad082d 0x30143ca4e0b825e)) (q (w 0x3760bc80dc980b 0x842706c3f91395 0x1b3417882ed0546 0x27c45224e0f8596) (w 0xb12708c6e1043a 0x2944304e138552 0x164c0a88c9a9c2b 0x164c0a88c8e9937))) (q (q (w 0xaac07d83b6991f 0x2d8453040fb8d82 0x1b061678bfe876f 0x22f435c4e179282) (w 0x32b235cc621045a 0x14ac0a448bd857e 0x386e149868a9c33 0x263a70ec6010471)) (q (w 0x16645d54e1f8b96 0xa0c147872a9757 0x388e05d87ca9c43 0x1a22712c77f0b51) (w 0x389e2958e1d9c3a 0x38a643c8c95147d 0x38ae2c985ad0a7d 0x34d252ac6bd14a9)))) (q (q (q (w 0x2f7a69ac645059e 0x385c3a04e2d8b3e 0x12a43f347418d7a 0x1d02717ce0d1c2f) (w 0x38342458e2f097e 0x13c0724e318f82 0x82410a81b09c67 0x38c405d83009c6b)) (q (w 0x4c43eb43018fbe 0x7e4499471d8e3a 0x3dc0de879100e6 0x1ba437e870901d2) (w 0x46c34f823f0036 0x33c066871d0522 0x105c26883af0872 0x192c1fc842f081e))) (q (q (w 0x13d4238848b097e 0x129c71880bf0602 0x146465640739c1a 0x1ce03987e8837b) (w 0xc063e0825b0fad 0x37c20d2c0730349 0x1a7e0738501009a 0x1aba37ec7190379)) (q (w 0x1c261a583c3078a 0x1a5c2fd81e71281 0x18dc2d983e71ace 0x19fe275867e8e33) (w 0x383a656c1c90d35 0x1f7c3eb87c10262 0xc062d581a50602 0x1f8a5d5c1551755)))))))))) (q (q (q (q (q (w 0x250400b8df91a62 0x1a64272841701ce 0x129c24a80b50236 0x1f9c33686370d7e) (w 0xfe421a80390916 0x38343ef88490952 0x1f0418081a500e6 0x37c61e7835c8603)) (q (w 0x38361f6859f0bf1 0x2b2707c4e50e81 0x12541fc83230f8e 0x38c600d8be8815b) (w 0x1c720d2c1a50fbd 0x1054245842f09ca 0x2ec32583f9081e 0xc020d2c301034a))) (q (q (w 0x148c3f1471d8176 0x39c00d804d1a62 0x2b408d823f0fb2 0x10bc2078291092a) (w 0x10d401c83210c96 0x105c17a8415071e 0x1c7442480cd07f2 0x1fa40398301034a)) (q (w 0x2f2c1d4837a80e7 0x2e42808aa31a9a 0x131c42484c701b2 0x2b61fc8073124a) (w 0x16643f18dad0fc1 0x331206cc3730b1a 0x2b404241a5826e 0x4c43ef40ad87f2)))) (q (q (q (w 0x148e36c8c5a8603 0x8742cf8ca31c19 0x1f7c29187e68e3b 0x16ac05689db0602) (w 0x146a056c7c10fae 0x9b433e86090a92 0x198c35282690cce 0xa941088a4484db)) (q (w 0xbf46bd451b855a 0x104418185248a47 0x13e22a4c0dd07f2 0xdea333c41705f6) (w 0x105c27c838f0a92 0x133426580b510c2 0x199a2a4c3f900e6 0x15261fc8549016a))) (q (q (w 0x2b2333c1b505b9 0x46c37c45498a92 0xe3c1bd85250cfb 0x2d443084170a46) (w 0x3741fc80cd019e 0x1cc26684cb015a 0x77c2e345258a92 0x104c04789c68a93)) (q (w 0x10d44248039082e 0x271e03983f91ae6 0x2f2c115875919dd 0x33417e82fb0f8e) (w 0xe455a8327138e 0x149442483f9086a 0x105a115c073015a 0x380a4e3c3f9016a))))) (q (q (q (w 0x11a437a82951bd2 0xfe421a80390dce 0x2d4430838f0cfa 0x2b429288490456) (w 0x3344e380dd00e6 0x2faa056c5251092 0x11a6056822b87f2 0x149636a83e10a21)) (q (w 0xb5a33ec6e11475 0x6c70c4a3b95c2 0xa4c343823f037e 0x6c4a282429547) (w 0x1a0427c8bcb002e 0xdec20880ad01ba 0x1cc26684cb071e 0x11a405683f912c2))) (q (q (w 0x3043748af08d03 0x251620b8413015e 0x1cf41368aa30575 0x2bc439b87390e22) (w 0x198c3b784110926 0x2d7c1d8894503be 0x9b61fc84350072 0x9a405780c1127d)) (q (w 0x9b448a8415196a 0x10d45af803903be 0xfe433188471092 0x1a04056807301ba) (w 0x1bb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(14,62871669684270893737582734),(17,8560262142083443769477),(23,1121523314164293729),(57,567520080482197589),(59,572010484829167681),(60,623995532539951399431013286036),(61,9445881522749001441487),(65,9335174028461703037104),(66,53332018872340),(68,77379554490087314904653984),(80,69825297104947),(81,9408974512256620175567),(86,544992735355641908),(100,9335097462319832473764),(108,161648751398058769110789605000237433679359305744687110),(110,563016480854827093),(124,3394565743465719873556),(125,9408978994412817653929),(126,1153061709319676109),(135,1139547611433074872),(144,68725986893841),(157,68725181653069),(160,30225949715258441121996806),(175,436895898602676292),(181,2140029502325107515398),(182,118478567704390695104086022),(191,4021840617514677665836),(193,5030612049964327595032809497436180),(196,4021858608821228085256),(197,53332153114677),(198,382843355278901268),(200,572010485164728352),(210,1067443828376248418),(211,633901773785923822537653264552),(212,4021840617514879008812),(214,73752887558569537844977832),(222,88859885128368867581952006),(227,77380587606836832189685934),(240,314474553411805514266443366432),(245,6174711876),(251,5192923331761572236401782127566916),(255,35738154803217),(258,2361444477154332344336),(264,106115355779241),(272,247615211898093165570691358724),(274,619044377583625474082601345060),(277,47834460618805),(281,213856219611140),(288,40134926139414),(289,29139205685253),(290,1067421839351357493),(295,846777897163456660),(300,633901773084789919550507647136),(309,807167736690847856388574085126),(311,1148541614802862225),(315,46732801212424),(317,9076897086833086128283),(318,4649007398023202455628),(343,1153060607593193645),(350,4095636594410358423596),(351,468430992672219143),(352,125352446599209),(354,140200686117036),(355,12953575596),(384,12953329760),(396,53332488618049),(408,9335097446924455215249),(414,468429892288651341),(417,999917878962151559),(432,604181237950603220591672991878),(433,47834460635158),(445,224306412503116),(447,9445872496856035664072),(450,257517522770011703888121495556),(454,1148553159809441964),(457,454899300049461268),(460,9445872495206566863053),(473,38387453479846891496267846),(475,9445881521099733975212),(476,633900564823228753952791658680),(492,572025876515348512),(506,6510272597),(527,604184865318429941228973097109),(530,990910679573102740),(534,77380587570808037050065044),(542,1157562007659970644),(543,1157563659410440256),(544,53332622876704),(547,999917878962077846),(550,1148536666665328775),(564,544992735355641924),(570,172880225806060309890126654625873379368983),(573,1819489987478298665),(578,9445854489054595850375),(579,563017030140862524),(616,4649011904371877331020),(617,571992890025566240),(636,450407797197291540),(646,8302034753247350694048),(653,77380587521253595929837737),(657,27203967239142594794635270),(658,9335065933273747808416),(659,563017030409134125),(660,4612235515313066311749),(667,633901773859715317825550090421),(668,9076811516241478590614),(671,1062977070777794724),(674,1153061708313116883),(676,1648378493358686271),(679,468430992672546863),(682,616568497283720817802066059390),(683,563000534983155732),(684,454910295635566633),(687,1071984270166769830),(689,9408979025203169960124),(725,756671264831758421),(733,71637304344289428509073540),(738,140204712566957),(777,1153060608666992819),(808,1148553160883421371),(809,436900845800652817),(814,5192923327529778987898149756379156),(815,1153058409375531192),(819,292766964148117536),(821,140203236565190),(828,106115557138606),(830,141302344679488),(831,17114587340),(832,544992735892529237),(845,1153060608667254972),(847,534850852799513325921020149780),(858,1153061708313116862),(859,9298185943824139460677),(860,77078097798420458015973548),(864,140754602934447),(867,9408965514403885097150),(881,6510329948),(882,50583374045237),(883,216055242866692),(884,218254266122244),(885,217707194990636),(886,468429889805295621),(887,222652312633348),(888,224851335888900),(889,959366236768223379),(891,1153061709319823535),(892,37935298805765),(893,436895898267099168),(894,118478567708927282362253318),(895,468418346611146793),(896,68725987065888),(897,3186967),(898,1040449725718405270),(899,468418346611163177),(900,633902378359595182179548192902),(901,9076798001594171441302),(902,3350811),(904,3252517),(906,3350821),(907,572024229395554336),(908,77380587633865028164722869),(909,3252519),(910,42539961376464455385942970261061509289),(911,162179173105668),(912,3350823),(913,216057927548972),(914,486445941273698340),(915,563007134804615245),(916,30528771529027799841030148),(917,222105241501740),(918,224854020571180),(919,14314894102872073764880),(920,180754056774254434498985984009),(921,3837314625581896466439),(922,213861052039244),(923,216060075294796),(924,222657145061452),(925,1117009263874285661),(928,1148557008100360373),(929,9445872477612233072813),(930,30225949719762040749342724),(931,314465183056012789434441646124),(932,3252549),(933,3318085),(935,50583642480708),(936,14905541204448014311456),(937,3252551),(938,3318087),(940,224307217989731),(941,1148553160883183793),(942,217709342736460),(943,3837377671030823256069),(944,468430992873914404),(945,563017029805285453),(947,633901471665230462959920070780),(948,563000535318634528),(949,1153027620231151761),(950,3318111),(952,77682671420237203461447816),(953,54429382639636),(954,3984965149811403989012),(955,140203773345996),(957,3984965149812410720297),(960,3837377668281373466665),(963,1148541615004664012),(966,959377234770149510),(967,1026930674324283433),(968,18135842856281024290144260),(972,9445872502353056833712),(995,27204041057644087159070738),(996,130300517253180),(1001,8117378109642684268596),(1058,463922444504809545),(1059,69827377741886),(1060,51682885672982),(1061,68726255427661),(1062,69825297276990),(1063,9408812373322977894598),(1064,463922444504735766),(1065,563003286044123168),(1066,18135842856281025699545094),(1067,40134322077713),(1068,123710025089228),(1069,15101321420),(1070,51682885394454),(1071,9445881522748330311893),(1072,50583374045204),(1073,9408839395470833500310),(1074,1013428127551529110),(1075,73752444949314405024301189),(1076,7969952822025367494789),(1077,8389042226),(1078,1067452076055625780),(1079,1067469668241670228),(1080,134702322122872),(1081,1157564209166024768),(1082,1157562001754161216),(1083,1139547610292125880),(1084,495453140528439366),(1085,9408979022452780179644),(1086,74357940935341591244529842),(1087,1157494381789249600),(1088,633891797232867035848850964520),(1089,8302025743298780012704),(1090,9445746397716005191881),(1091,9408979022453115945148),(1092,468412297619251205),(1093,9445854497302006997205),(1094,140200551858348),(1095,12953460752),(1096,9445854480807251869865),(1097,3837377681477190885412),(1098,76473561146695388073992393),(1099,1040453574143418569),(1100,9335174032859279843512),(1101,1121520016703504534),(1102,572017632124526614),(1103,968384434159108228),(1104,73752777004220180550230217),(1105,9445881522748867313852),(1106,999917878962102407),(1107,9445854480807251845289),(1108,8412724170455587283040),(1109,1153058408100339896),(1110,9371594577066536345673),(1111,8117540287063462060180),(1112,9445602263833815359648),(1113,136905774579798),(1114,1153060608197492924),(1115,139104663568468),(1116,136901614182452),(1117,3320765255823988736044),(1118,88859885128367218314510359),(1119,1148557009240989885),(1120,9187491976833968570549),(1121,633899052559005454059132600392),(1122,139104663568436),(1123,38387896237737305700835372),(1124,9002970478057333629075),(1125,117110136283270),(1126,9445881513402212679855),(1127,12080291861),(1128,9445872513898734166197),(1129,468429891147554852),(1130,1153058408234655928),(1131,9187519004480523280552),(1132,9445881518900173889726),(1133,1153060607593390268),(1134,74357498236005667501834374),(1135,9408979025203170181304),(1136,9445854497302006636713),(1137,8560158546095726952584),(1138,1153060607592603709),(1139,47834460618772),(1140,69825498669118),(1141,9445872507302470000848),(1142,1139534415481462938),(1143,77380587521269540660576461),(1144,46733808001044),(1145,1144045712428294318),(1146,9445804950007913750725),(1147,73752518749803148616515732),(1148,53331213328425),(1149,77379554463061318557016224),(1150,9445872504002324045993),(1151,77380034010840044710207624),(1152,7416460413525734768776),(1153,9002839869819446468756),(1154,46733606690866),(1155,68727664812085),(1156,454896551270359060),(1157,436900845800923153),(1158,74357940935342691024781490),(1159,40134926139412),(1160,574469467639149514019320365076),(1161,136903761928288),(1162,69827377725500),(1163,454903698095939622),(1164,572025878327337013),(1165,8560320698775009566884),(1166,74357940935341590908985522),(1167,103913848479780),(1168,68725651243059),(1169,45633759518740),(1170,572010484829143110),(1171,1139547610493419735),(1172,83023128215684),(1173,4095636601008770613294),(1174,1157562005848490152),(1175,887266306565939270),(1176,1148554810553598168),(1177,35737685065760),(1178,9371909852130196578344),(1179,9445881522749001547998),(1180,3726571094801937383432),(1181,10805764116),(1182,3320765255821304053764),(1184,139100905971886),(1185,572010485097619526),(1187,436884902143926289),(1188,125357748035653),(1189,572025878663061536),(1190,3837386693623106936873),(1191,1031448024021803144),(1192,81919790981188),(1193,1040433780048076967),(1194,130300517498972),(1195,486445941139333188),(1196,3984965149814021595204),(1197,604186074354943536038968729682),(1198,5192923322692562900758818080989252),(1199,3837377660034230853670),(1200,50583239802933),(1201,53332018872373),(1202,414377898519330836),(1203,4612140935321771122741),(1204,139104127500494),(1205,563003285574426677),(1206,563000536660975669),(1207,3726625148993387438100),(1208,9194176534),(1209,563017029805252677),(1210,990910679572062229),(1211,572010485164728385),(1212,77380034150470326601253037),(1213,8412616123095850721344),(1214,963839046244278325),(1215,9003056068993060806852),(1216,797205857883824160),(1217,69827377668156),(1218,16712114228),(1219,1153052362061512877),(1220,9002984003701568995476),(1221,8389140528),(1222,1153058409375523029),(1223,77380550686333686760734924),(1224,68727664713781),(1225,3557031944),(1226,454914145604149301),(1227,140204578291884),(1228,8560320698775009263749),(1229,69827377766453),(1230,1108005919353659542),(1231,10133700616),(1232,9445804950009323200717),(1233,114905475416096),(1234,69827377856604),(1235,604184865318429912086009036892),(1236,454914145604149268),(1237,68725651431484),(1238,9187541525778134745284),(1239,9445602263833815408807),(1240,468414496642506790),(1241,53330676187144),(1242,22542136033297),(1243,454903699237011497),(1244,3837377677628094857224),(1245,604184865318429912086008791125),(1246,1067469673342738564),(1247,67623992074260),(1248,563000536661000252),(1249,468414498119122985),(1250,10804690952),(1251,5839167556),(1252,9335151507164830122148),(1253,6174711890),(1254,68725986992210),(1255,9445881522749001547966),(1256,68725315903541),(1257,1153052362061488304),(1258,1121523864994226360),(1259,4058752127208035762198),(1260,77378373754333815486283921),(1261,8389320789),(1262,1153058410315161784),(1263,77380661164111953577377937),(1264,77380587633871627382128813),(1265,1148524020201070752),(1266,292763115857453076),(1267,9445854497301537136824),(1268,9187586568371679535288),(1269,1121530463137833144),(1270,9076811514592278274246),(1271,9445881521099733999806),(1272,9445602261634590810272),(1273,68916151280401209981665300),(1274,999917878961684551),(1275,38387490413869084560539692),(1276,3837386689776091471910),(1277,8560302678878136598664),(1278,136904298799288),(1279,1121523865665339576),(1280,77379554481080115515695264),(1281,77380587521266241387438240),(1282,16712015972),(1283,1153027620096901280),(1284,68915412937760300121620500),(1285,9445746397715736682656),(1286,9445746394417134698656),(1287,9445746394417134690464),(1288,105011884302430),(1289,9187586561774408368312),(1290,1121523316177961144),(1291,1153027619828441233),(1292,1153027620096901265),(1293,8781505959783715618961),(1294,4949452701291341344343972727504932),(1295,1035937876733272169),(1296,1153060609606852796),(1297,463918595878494230),(1298,9076843046387410083975),(1299,1022420481855627428),(1300,1153061709118496990),(1301,1022418282630906004),(1302,9445804948359787126960),(1303,5192923330552646993319381700231356),(1304,1040457422433992870),(1305,4058752127208035786790),(1306,1135012671898640556),(1307,495453140528439334),(1308,9408852906269715611798),(1309,4686022469615054454831),(1310,15053115172981817532478),(1311,544992186539229222),(1312,463926292795432998),(1313,131407143452876),(1314,9445746381770670342316),(1315,463918596079820822),(1316,1139534415213011092),(1317,139101174472878),(1318,68725181661237),(1319,9076870068535266418886),(1320,69827377872958),(1321,16911966269),(1322,9408979014206577254596),(1323,1135033556780195901),(1324,1135017062092513341),(1325,1153061707843354796),(1326,9261364533069014925476),(1327,77380587570812985120686244),(1328,9445881518899099713708),(1329,8302007721203017785480),(1330,2109620692289712716710386317246500),(1331,8486403092793753395252),(1332,9445881513402213130416),(1333,9445881513402145570985),(1334,14647138180724011745284),(1335,125357748330601),(1336,8412670170691841892436),(1337,9445746397716005191887),(1338,1148541614803321039),(1339,9298185943824139755625),(1340,9003002017000365129797),(1341,8523368657784785150088),(1342,3837359659931050475552),(1343,4612172464368527310884),(1344,3136320334185749331972),(1345,6510256196),(1346,53332018798633),(1347,455616642962511951453179519044),(1348,14967038078),(1349,382843355748802580),(1350,31131979875570177766735876),(1351,9445881522749001416894),(1352,633901773084911518939671339176),(1353,106115355779217),(1354,2147549189),(1355,968371786755506323),(1356,387322213545590788),(1357,14631444681),(1358,68726724984883),(1359,53332421550148),(1360,69825498669088),(1362,1148557008100319413),(1363,1153060605445120093),(1364,12953575550),(1365,121502545199136),(1366,1148540514956067020),(1367,9445872510600199241915),(1368,3837386691975785865248),(1369,140204712845505),(1370,69825297129531),(1371,1144020420103487504),(1372,140200686092433),(1373,563007134804648013),(1374,9335025395928628043977),(1375,8117540287063797440645),(1376,14967038156),(1377,27179261958),(1378,77380587570790436877090848),(1379,454910296977907753),(1380,981902929958609095),(1381,9408979023552426025150),(1382,121501739794452),(1383,3837359659931050491912),(1384,604183655912936430039030988932),(1385,9335043411426850447508),(1386,138553499295951),(1387,1153060608197230779),(1388,68725651284027),(1389,8389361723),(1390,9408965508355497582782),(1391,14429642884),(1392,69827176046639),(1393,69825296998447),(1394,77078356160953568625934520),(1395,77379960255384546129690686),(1396,53332488609824),(1397,9999482888),(1398,3542180230654153293840),(1399,1148554809681100897),(1401,4575283472122610548780),(1402,1139536613296603300),(1403,896273505820680200),(1404,141295700901952),(1405,167679415926828),(1406,29319882625419318772744236),(1407,3320778767723590647824),(1408,7379562373944026071057),(1409,9445872513896452366510),(1410,1639378441399271473),(1411,9335174023513095176360),(1412,25390246441303524050518020),(1413,25390246441303524251942918),(1414,1148557009711120606),(1415,9076798001594171465878),(1416,14610258205025279508553),(1417,1148557008100319422),(1418,9445881521099733917886),(1419,11953868506667541897220),(1420,633902378211985201893505482950),(1421,1135029716073300092),(1422,9445881511203122577584),(1423,486445941273698372),(1424,17247993920),(1425,4575283473772683313196),(1426,9445881518899099721900),(1427,3320765255821505380356),(1428,139104127295679),(1429,200664764760108),(1430,37480722140567033904218156),(1431,103908211408928),(1432,37782769240639187515318308),(1433,1153061707843354814),(1434,1824027674583752780),(1435,1783495277937418316),(1436,436900846203641888),(1437,1148544913740849353),(1438,544992186538844167),(1439,1121517267924459668),(1440,1148555359436914878),(1441,1148554809748152533),(1442,563003286044188704),(1443,1148557009912430780),(1444,9445881489759759958192),(1445,563003284902903825),(1446,12953534641),(1447,46734143463456),(1448,9076798001593969074199),(1449,138544975421525),(1450,968391031363379333),(1451,574473094970082798742581878982),(1452,73752444949314404689027219),(1453,9445854497302812229833),(1454,8523395679932774531204),(1455,69827377872990),(1456,1153061709118619823),(1457,604181540181999570305777287332),(1458,9187528010580400718036),(1459,40134322077703),(1460,562985690770808864),(1461,3837386691975651647561),(1462,4612154448320548937801),(1463,1067478469435760772),(1464,3837386682078973206596),(1465,468430992672694351),(1466,1765480330611507246),(1467,1148538315999994054),(1468,722988418740655753939327975428),(1469,55531511914501),(1470,140204444541154),(1471,563017030878896181),(1472,1076486768202145926),(1473,1121515067961516216),(1474,53332622778385),(1475,9445746394416597770400),(1476,1035950524204638342),(1477,9187451443338951557268),(1478,9335178535360133865692),(1479,1153060609606852828),(1480,1153060608197492955),(1481,140203236270257),(1482,68723436593188),(1483,1139547609419669688),(1484,1067410293204492356),(1485,1153060607593250989),(1486,9408979019154983493822),(1487,9335174032858675683512),(1488,4990042280206309504225034221305990),(1489,1153058409174204600),(1490,423386198426525717),(1491,4464575992129231691817),(1492,1157564203729944616),(1493,604183957590912435996446761108),(1494,9003002020299101733012),(1495,9003056068993060610221),(1496,9445854496202495418552),(1497,1153058410180960440),(1498,9187550532977523703905),(1499,9003074085041173471396),(1500,140204444524728),(1501,463922444504834121),(1502,1121526065091354820),(1503,9076770979996407218326),(1504,1139547611433050296),(1505,9408979023550479794357),(1506,55531511914569),(1507,1121527164602982497),(1508,4575283472122610548773),(1509,224855966539780),(1510,28413077566733106960474116),(1511,161084493905996),(1512,3837386685927331012616),(1513,1031445275377049801),(1514,1148557009912316094),(1515,3837386693624247951396),(1516,9408965514402811355326),(1517,8449622216635707965641),(1518,9445872506202488479932),(1519,9445795942809799827632),(1520,436899747497435168),(1521,563003285842878496),(1522,9445746397715736633504),(1523,9445746397715669524640),(1524,247613700556333164107648778244),(1526,9445602263833614033056),(1527,9003002018649834406021),(1528,9187469459386929922181),(1529,69827377668161),(1530,6510313552),(1531,3557031958),(1532,6509994006),(1533,53330676203540),(1534,9187491980684071469264),(1535,1153061707239112879),(1536,9445746397716005183689),(1537,9445872513899338145973),(1538,9335065933273747423248),(1539,74357719601440902302261449),(1540,9408884439714182586569),(1541,9445881514501254799550),(1542,1153061707440578750),(1543,4464440867097980248072),(1544,8523368657784919343254),(1545,1067452079008948356),(1546,77380587539282838314983444),(1547,8449581680390569533588),(1548,1153061708313141438),(1549,140754602811582),(1550,5132024102819174754963721633185968),(1551,35738289086496),(1552,140204713099439),(1553,1148557009912340655),(1554,40134322061329),(1555,9076770979996205965462),(1556,1121518367436087446),(1557,1148554810553467081),(1558,9187347846801680384148),(1559,9445854496202428293336),(1560,9335174021313602404500),(1561,53332018733109),(1562,1153058410180960472),(1563,9445854497302812336344),(1564,9445881507353825247377),(1565,9408852906269715611783),(1566,9076798002144061571207),(1567,1121518367436087431),(1568,9076838537839242788999),(1569,1121530463204942039),(1570,75264192600716641195188359),(1571,9076770979996205637767),(1572,9445746396616225038496),(1573,140204444541112),(1574,604186074354943536045479108789),(1575,1139528917520589001),(1576,1130525566757953671),(1577,8389140542),(1578,123709488177287),(1579,9445881507353758081184),(1580,9445795942808658911401),(1582,9445795942808658780335),(1583,22542136016913),(1584,900811744359817348),(1585,77380661308244735987212496),(1586,35738154827793),(1587,9445804952206936891567),(1588,8449581680389965119635),(1589,9408852908469007302810),(1590,77380661366800326631866544),(1591,9408852909568317587616),(1592,9076798003793396162695),(1593,9445854480257496055989),(1594,9187519006129790722216),(1595,563003285440045109),(1596,9445854497302006735029),(1597,9445881511201511907504),(1598,70126147119328882568274118),(1599,1031442526463713481),(1600,9445795942808591663279),(1601,53330676531260),(1602,9445881511201579065520),(1603,4990042282019735149658621567631494),(1604,9076798003793396162710),(1605,9003074085041039106244),(1606,70126147096801536703266948),(1607,125907236135081),(1608,1139536614907412668),(1609,140204712960220),(1610,1648386740299874343),(1611,9335065929974743187652),(1612,1139547611433066680),(1613,1099004218327802025),(1614,563003284097843253),(1615,586853704731496090487578239174),(1616,1040432680737775752),(1617,591805464962424588981524570308),(1618,125359158239381),(1619,9408911461862038323398),(1620,887308094182588581),(1621,1035953266741813289),(1622,9445872506202152607909),(1623,1842018980395655174),(1624,563003285440069692),(1625,77380587633871626241040558),(1627,563000534513369133),(1628,12027736547755672788998),(1629,105007723020320),(1630,121504558719036),(1631,68725987065921),(1632,4362256404),(1633,76473007712841929865994260),(1634,1067410293070250020),(1635,1148544913942175945),(1636,9445881522748867059900),(1637,9002961468658854166676),(1638,9335097462319832539309),(1639,1031442526463664276),(1640,140204712976574),(1641,4021858626415561875526),(1642,1153061705090981983),(1643,9408961009155393257656),(1644,9187586568370605457577),(1645,572025879535558743),(1646,1148554809747972277),(1647,68725986951200),(1648,455616642962588512647180361801),(1649,9076798001593970114583),(1650,1342316552),(1651,8449599694789079015572),(1652,9408961001456731234497),(1653,77380440041904638860730569),(1654,9445746396616225054880),(1656,9445746396616023679136),(1657,4685909891720273322016),(1658,53330676514864),(1659,954875284611965093),(1660,9445872504003465158832),(1661,9445881518899099844731),(1662,544996034964398118),(1663,544994935452770340),(1664,141304223498304),(1665,1783494729120989230),(1666,454892702778163205),(1667,454914145738465353),(1668,468430988847120391),(1669,9408979023553500029150),(1670,9445872504002324045969),(1671,633901773896676370955582980116),(1672,1139547611432681641),(1673,7896071205259382882324),(1674,1153060606586691772),(1675,40134926057492),(1676,77379554481080115246923921),(1677,995412079304810661),(1678,5132066197616472053826708938752184),(1679,56630687899667),(1680,633900261816965561004399952032),(1681,121332028120386467543837097988),(1682,4058752127208774099017),(1683,4058752127208975425609),(1684,9445746397716005167305),(1685,25390246441303524990058502),(1686,51682885648403),(1687,9371702663459204046949),(1689,1134986277444886544),(1690,1148555359436914863),(1691,110016824845891427021455428),(1692,1148557009912447198),(1693,1139534415213011140),(1694,9445881521099733999809),(1695,29140078370836),(1696,999917878961578119),(1697,1040455223477985427),(1698,69826371084375),(1699,30830486416546749686530052),(1700,4464566973385440542788),(1701,1022438075987951764),(1702,53332622811168),(1703,240187571441019956135555612716),(1704,16712130662),(1705,126451958227045),(1706,126459139006569),(1707,2109625644048246373605766527623172),(1708,1071984268623061157),(1709,30224768984008543076139012),(1710,16712130686),(1711,9445854496202495033470),(1712,1121527163998158972),(1713,572017631654699070),(1714,136905774579814),(1715,9445872507302469804233),(1716,77380587552798586946789552),(1717,454892702778335252),(1718,9408979023550479843517),(1719,8560118009301034123397),(1720,71939646596761015184359593),(1722,105565801316527),(1723,1783478785128718412),(1724,68725181481013),(1726,963883583378350217),(1727,140203236565158),(1728,30830929165428868883472390),(1729,77379554481080115716956305),(1730,4026966052),(1731,1153061709118496958),(1732,954875284611965077),(1733,604186074354943536044875022504),(1734,108312298430598),(1735,53330676531248),(1736,9187491977934352736390),(1737,9335065929974877429893),(1738,468429893160902701),(1739,4685936917166730846270),(1740,31131795439656287464644612),(1741,30830597097011191943839748),(1742,68726725238869),(1743,1153061708313141311),(1744,1112492474403037348),(1745,468414496642506788),(1746,8301994210404135673992),(1747,1035941177416278183),(1748,4612122914325050957877),(1749,69827377856572),(1751,257522661627091286292695138308),(1752,454896551270432809),(1753,4058752127208505663561),(1754,46733808074805),(1755,3837377684774920200197),(1756,454910297112125460),(1757,454910297112125493),(1758,810742502202318997),(1759,1837538473331581004),(1760,572024229798355023),(1761,454910296508039221),(1762,14905203422929881440260),(1763,68725584339012),(1764,563005484866117705),(1765,572013783632502857),(1766,3173078699497383575556),(1767,1639370194458026028),(1768,2662693),(1769,4464575992130506661895),(1770,9261364533069216522436),(1771,3837359658831538552840),(1772,31435797993689342836023328),(1773,1842033274382549031),(1774,563017030879060045),(1775,14942047364882987368454),(1776,1787976886391980036),(1777,68726725271643),(1778,1153060608667254845),(1779,8389402718),(1781,1819524072808636460),(1782,9113790580479540109508),(1783,554003234286264358),(1784,941309501624582152),(1785,8191250673024153862279),(1786,47831507435527),(1787,17249050720),(1788,9408979015306290380975),(1789,9408979023552627589310),(1790,15089900570890291265540),(1791,572025878461669447),(1792,1099008066954502340),(1793,4362240008),(1794,1153061709319823582),(1795,69827377356839),(1796,68726725189692),(1797,1139534415682830481),(1798,9445804946159153053865),(1799,1148557008301686965),(1800,8301904129064598577312),(1801,1148524020670898357),(1802,81919790997589),(1803,16912195669),(1805,563009333223759925),(1806,563000534983155748),(1807,633902378433319108630298624204),(1808,1819489987679658030),(1809,1008905279020638229),(1810,1837528578062385196),(1811,37782953708079374922121269),(1812,906210194384796718875747663942),(1813,1139536612960837796),(1814,9445795938959898312873),(1815,16912146517),(1816,2028451434957481501056686832631814),(1817,17593662578695),(1818,12483698857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c2d686331ba9 0x12541104269971e 0x10d417d82fd071e 0x886340884907f2) (w 0x39c00d82d3047d 0x11d4066814117d2 0xe41c7841107f2 0x1cc11089050142)) (q (w 0x21241fc8435015a 0x89c15d40a18d02 0x1d6439f860903be 0x1ba43348d45147a) (w 0xbec3e383271796 0x33c06683f905fa 0x88627183828283 0x167c6908cf910b5))) (q (q (w 0x1f6409886d9043a 0x103c05087d70282 0x122c039864b085e 0x3743f38469071e) (w 0xfe405684351092 0x1b406c40738d02 0x1f6434f81270f2a 0x1f7c233848d0f8e)) (q (w 0x33c21a832100e6 0x10441c78849019a 0x10bc207846905ea 0x1b94340864b07f2) (w 0xf7c2ed406d815a 0x1b603685aa80e7 0xd5a050c1bb0291 0x2d3417740ad8712)))) (q (q (q (w 0x96c0988e1081b3 0x506231889081bb 0xdc2136c46519b1 0x1b0c35887090bca) (w 0xe26245886085fb 0x322208c58b1761 0x122c683446982a2 0x124e2e7855c88eb)) (q (w 0x17da2d5c4e30a49 0x1a4c10485e58baa 0x13ac1c146819282 0x1cfe03687e48dcb) (w 0x14f23acc6d5171d 0x27fa3b7c5ad0b26 0x126c54347c78b3a 0x24fe25f884490c3))) (q (q (w 0x36e24a2cbd70fc5 0x167447049ff87f2 0x27a251ec73f0db6 0x28f413649e98b3a) (w 0x1cfc318842f081e 0x1f844ff87d884db 0x186c12a80a5150f 0x9b639f863104da)) (q (w 0x251632081371289 0x1cfc51e826d0fb2 0x251466c4a3d8fc2 0x1194136873f0c62) (w 0x1f64207842f147a 0x186c4f4426d8fc2 0x25160aa863104aa 0x150429e802b1379))))) (q (q (q (q (w 0xac30b89e88057 0x5542cb8631128a 0xac12a4945881e 0x11924dec6170c36) (w 0x5544de865b128a 0x10bc207826d0b2e 0x27f4136c73f0c62 0x1aec47049458e7e)) (q (w 0x27343ef49e98c7e 0x27364a283f90fce 0x27a43f480770fbd 0x69434b4a3d8b42) (w 0x20a430a8da10a32 0x1fc420886570556 0x696318882710e6 0x2fb424581170321))) (q (q (w 0x1b4c32b86150d32 0x168431887d70556 0x53416382ea9547 0xaac32b8da1043a) (w 0x69455187fb10fe 0x273433d89e9147a 0x1684318806d128a 0x1dc20d2c73f04da)) (q (w 0x5545d58a2b06d2 0x168447086310cb6 0x55431882550c36 0x1f7c24e8e1486d3) (w 0x1cfc13689fd06d2 0x1dc3f441a5834a 0xda624d8d0684db 0x237a3b8c2cb17b1)))) (q (q (q (w 0x7dc209487f8c56 0x6960d287c083ef 0x37ca46fc48b1395 0x49442b49458092) (w 0x69412f87e49397 0x168467541a580da 0x6960d287c0939b 0x2d1a4f4cb2514c1)) (q (w 0xf843404a3d8b6a 0x5544de88e08d03 0xc3429f4aa38b2e 0x14743b74af18b5e) (w 0x2d1e1668e34964b 0x2a8e318825f1545 0x2ca61758b290d2d 0x124a5d5c51d16f9))) (q (q (w 0x19c45ebc1b112a6 0xd9c4d64bd98c3a 0x12dc1c14be98bf6 0x8dc2984beb895e) (w 0x28ea11bc609082e 0x14c07146098572 0xeec1a54a3b819e 0x24f262dc37306ee)) (q (w 0x6c54543298652 0x182c30b8540996b 0x162c2d0880499b3 0x284e2cb8a1299df) (w 0x13f2595cb2b0b51 0x27440d2426b84d6 0x34c61f385fa9a43 0x2f7a6b9c46317c9)))))) (q (q (q (q (q (w 0xc841b84c9f993e 0x348669087e69af7 0x195a6d6c0bb13fd 0x1f7a6f4c5970c5a) (w 0x50c45d4df398ee 0x1f8c62587e89c23 0x3866232865e9c2b 0x1f7c71bc1410fb1)) (q (w 0x38ee3078b7c9c73 0x1a7a71ec6d70fed 0xefc1c1469f8642 0x39061e783569c7f) (w 0x19fa721c5b50361 0x28a4722c5cb1ace 0x18743b74e478cda 0x2582724c6330eb2))) (q (q (w 0x16e445149618916 0x39361f483829c97 0x38c411f4e4f87c2 0x5411f4e319516) (w 0x3484367873e9ca3 0x395605d81a49ca7 0xbd44a4848b1985 0x1f7c661c417082a)) (q (w 0xd3472a8d2107f2 0x33e418f4e57834a 0xdb40cb81990ede 0x39661f68a630046) (w 0xfe425f8acd0a15 0xc8421a846307da 0x118c32a86171cb2 0x1f7c71c87d90b3a)))) (q (q (q (w 0x38e631583f9081e 0x1cfc72a8e531cae 0x7da72ac0771a42 0x1fa20fbc2370cc2) (w 0x32ca11bc7e31c0a 0x2a3c2eb8df917d6 0x1f7c6b087e30cda 0x3594315867b0fd2)) (q (w 0x37e625f82369ac3 0xfe417d851903ed 0x18fc03d8bea83ef 0x1f843f487df1926) (w 0x39546fc862b03ee 0x694690873f1ca6 0x1fa427287de9bf3 0x13946b04e05846e))) (q (q (w 0x37e442287e90fbe 0x394c690873f07f2 0x162c3f14d619caa 0x103c6b284650caa) (w 0x13d41a6862b085e 0x1f842cb86548b17 0x11943f481f70c7e 0xd346b084f50b16)) (q (w 0x18ac0d2842f081e 0x39547298d210e7e 0x1f6431f89cc83ef 0x162e31587e90fbe) (w 0x1f8c3f48e45046d 0x39540fb8cef0fb2 0x8de690873f1ca6 0x27365478acd1965))))) (q (q (q (q (w 0x2d844e64cef897e 0x11408549cd8cda 0xbf4139813506e2 0xac410f81990736) (w 0x23f42fd86950d5a 0x158c1f385b31ace 0x38406589cd0cfe 0xb4411a83f9085e)) (q (w 0x162c2a3812909ea 0x357c3f4866d0c7e 0x2ec11b87d90b42 0x18ac72981f7034a) (w 0x42e72a8d210e7e 0x1f7c098851b1161 0x1f5c72981a50316 0x4d413087d6826b))) (q (q (w 0x6960f281c6826b 0x71e34d85a30ef5 0x1e020fbc61d1441 0x2ec43f142378502) (w 0x160c2c7883085fb 0x158e2f1875a8a37 0x162e1fc8acd0d31 0x2a422f1ca21034d)) (q (w 0x96615582590a0e 0x49c62f45079782 0x1cfe09389b48d5b 0xd9c65482190bf5) (w 0x16b428e89ad0a7a 0xd9e2c486d30c56 0x1e523adc3f10bf5 0x1962198c3310d5a)))) (q (q (q (w 0x22c612e8c7916ca 0x13d4217840f0f82 0x26d60c586d30c56 0x2d963f08db90fb1) (w 0x2ef429e84b719ed 0x348628e85ad160e 0x119469080bb150d 0x18ac217840f1226)) (q (w 0x160c32a8583046a 0x33aa489c6d30c56 0x12bc1c14a878b12 0xc04501850f170e) (w 0x2d6e2318b5a9ac3 0x359e3ef86d30c56 0x148a5ddcbbb0fb1 0x2eec6fcc4cd0996))) (q (q (w 0x288c06780cd06b2 0x39163ec832700c2 0x244c1fc8d670fc6 0xa0411f49138f56) (w 0x103c45887ca9acf 0x2d6c31586d3085e 0x22c648986d30c56 0x1f2c232825d173d)) (q (w 0x19642be825896b7 0x18ac3e0825d18f2 0x141c32c42598da6 0x22c45ad87c104ba) (w 0x1b4c315842f081e 0x141e09a89b51226 0x26b429e82ad1951 0x22c63f085ad1442))))))) (q (q (q (q (q (q (w 0x1f0412e82ab0bc5 0x141c09a86150da6 0xc045c345e38316 0x244c42c8d609227) (w 0xfe472249139406 0xc042318912936b 0x1b4c3ef87e3136a 0x1eac2f185070c82)) (q (w 0xaac0d34135826a 0x21520d3c6d304ba 0x34f43ef45079a7e 0x4d43f4866d0da6) (w 0x9743e045e387ea 0x4d46ae85e2936b 0x8fc4728774826b 0x23962ca8cea8bc7))) (q (q (w 0xb3c4a08e4b14c1 0x4d43eb4a03951e 0x4fc6b38330826b 0x119413087ab0fc2) (w 0x13d4217840f0caa 0x159431586d30cae 0x1f8a198c0bb026a 0x98463c833106ce)) (q (w 0x10bc207865508ca 0x18ac369865709ea 0x2c1a198c1350aca 0x1eac2b587e1159a) (w 0x31e41fc80bb0662 0x18ac369865704c2 0x195c4da81350aca 0x4d42b2862b0da6)))) (q (q (q (w 0xd9e2da82c48663 0x1f62198c3310fad 0x2d6e3ef8a8f88c6 0x36e43d74b9f8aee) (w 0x2ec5cf87b508c6 0x9643e74b9f87f2 0x118c69042598f96 0x103c3ef87e30fc2)) (q (w 0x9645cf85650c56 0x195c1308c790caa 0x1594315833110e6 0x15c45ad4259826a) (w 0x98432a82590f56 0x18ac19888730cae 0x9663eb81350aca 0x2fa2198c62b1a39))) (q (q (w 0x21ce36985ad043a 0x1eaa5cfcd5104b1 0xfd45ad4be984c2 0x15a42b58be90cbe) (w 0x1b4c09a8565173e 0x185431588b087eb 0x98412e86d30c2e 0x8d44584b9f8aca)) (q (w 0x5e436985650c56 0x1f0460187e09163 0x1b4c30b86151162 0x197c43983309163) (w 0x103c3d587e10da6 0x22c42b28b9f0c2e 0x1f5c09a825907ea 0x33441b388a2826b))))) (q (q (q (q (w 0xc6c1568d1484b3 0x14ec29e802d1952 0x147431985ad0af6 0x21ce0f1855e87eb) (w 0x172c66883670be5 0x56c2a043679726 0x11c2b048b18626 0x2e7e68a831a808f)) (q (w 0xab41634c0382b6 0x9ac65787569953 0x156a135c3f9082a 0x1a642f0860b0c1e) (w 0xad4330811705de 0xea46b186a50a02 0x123434d8d810762 0xe4135848b0932))) (q (q (w 0x131c49288490642 0xf7c2fd426b87f2 0x19bc5a6830d0706 0xfd43c7448d8a76) (w 0x15d441344998f5e 0x17cc1f685ad0f6a 0x27223abc5650bf2 0x187424649c98c66)) (q (w 0x16b43198a2115ae 0x2f7c4b18828891b 0x16b424682a5169a 0x32be2b287b91956) (w 0x12341b38d2f106d 0x20da675c5650932 0x173c2ba85f30b5a 0x2d341b38a4b0f7e)))) (q (q (q (w 0x2e7268ec2a50aca 0x34746754b9d8bb2 0x17662ec855c99d7 0xa945258b4d1199) (w 0x159465585ad1442 0x55459248cd8cda 0x23343dc4b258c76 0xaac60148cd907a)) (q (w 0x16b41fa853d0a76 0x287c3db86330a3a 0x2e7c29d43f58aca 0x14743b785ad02ae) (w 0xe46cd4b9f8c66 0x212427e808f017a 0x131c1fc8415124a 0x35a43da40bd893a))) (q (q (w 0x256a424c7af0f6e 0x22d4510848b0c3a 0x1dd24adc6330b5a 0xd9a553c415154e) (w 0x4d43f24c038b0a 0x347602e8ce4826b 0x292c15682c51739 0x12362c8848c973b)) (q (w 0x1e6207dc25b01f5 0x12343f0479987da 0x12644024d218fb2 0x348224cc56f02f2) (w 0x362697c06d0aea 0x173c3ab40d9858e 0xfe46578757969a 0x2f4207849902f2)))))) (q (q (q (q (q (w 0x1f3a657c06d0ade 0x5e405e8caf0eae 0x103c03684990ade 0x126467588cc8933) (w 0x34bc15282ab1496 0x1b420781790ade 0x159413587e28933 0x159c690426b80da)) (q (w 0x2f2135c06d04d6 0x12343e688cd8ace 0x9ae036826b0f8a 0xb1a657c4990f55) (w 0x1f7c17783ed11fa 0x1594675c21d0602 0x1b42908a6f00da 0xf841c14d2f9a42))) (q (q (w 0x9ac6978cae9a7f 0x122c15782c684d7 0xbac5f6811709fe 0x34be3d5821d04b6) (w 0x34bc657830117d9 0x1d12135c49904d6 0x105237cc8e70df2 0x129e1fc86f9094e)) (q (w 0x1fa43ec8c030fc5 0x34845f6c06d0ace 0x2b34288426b84d6 0x1ebc3da83ed0262) (w 0x300e26384bf07f2 0x15946018ceb0fb1 0x131c05a849900da 0x334253426b84d6)))) (q (q (q (w 0x2fb2253c0e1019e 0x9ae690813504d6 0x1ea43dc89630ead 0x38323abc5670f5e) (w 0x23340364c038b9e 0x1f7c60187e2919b 0x159c4668c0394de 0x1d5c108806d0a42)) (q (w 0x21223abc06d07f2 0xfe43d48963169a 0x9a2424c06d0aca 0xfe447382f5159a) (w 0x1d5c42487e1016a 0x126415582a51496 0x1e64042882e8eaf 0x16b42f985d31016))) (q (q (w 0x1eac10887e1016a 0x15941fc8a4b17da 0x1d5c152849900da 0x84636b813504d6) (w 0x292a135c1d30a0d 0x16b45cf85f30b9e 0x103c10e87e10fc6 0xfd42b6806d0aca)) (q (w 0xd3403685730af2 0x1b5c1088135081e 0x84656b8b4c826b 0x28842f9866f1485) (w 0x14ec0e481c31a2a 0x16b428e853d1b16 0x15bc3f987f50c66 0xfd62b281790aea))))) (q (q (q (q (w 0x176209ac1350fad 0x126632281b112a6 0x17c22ecc5b30bf5 0x6c41c185cf07be) (w 0x16b45108ad70cde 0x17cc1af88728eaf 0x1d5c4a085cf0be2 0x1474666853b061a)) (q (w 0x15e42b787eb0fea 0xd7e2d686370aca 0x28ba3abc2631761 0x19bc3468383066e) (w 0x391c420468d8c2a 0x2ed42e781b09093 0x21ce2da861d0ce2 0x4a44398aab0d31))) (q (q (w 0x131c0948ac5026a 0xcdc1c14873826a 0x2b3434c8a2f0cde 0x2b3434d43378b66) (w 0x2a1c4398e23066e 0x1a6219bc3f90c82 0x1a362d9868d11be 0x12dc439c4af1485)) (q (w 0xfb4346869b0be2 0xcdc3e8818b1056 0xb443ab433787f2 0xcdc424868d826a) (w 0x21261688262866f 0x201a466c2cd0361 0x201a19bc3370d1a 0xcdc46fc5830b0a)))) (q (q (q (w 0x1a3646f868c866f 0xa0434685590fa1 0x1a343ab88328d1b 0x237c09a82d1066e) (w 0x11ec6f582da866f 0x33420b83030dde 0x3841478283019e 0xfe405d85590252)) (q (w 0x1f44419882b1082 0xcdc36786d50d7a 0x17346034337826a 0x1d5e14885588d1b) (w 0x17ca462c8c5026a 0x231441948df83c6 0x1c9219bc3370c56 0x2ec55347258ad6))) (q (q (w 0x258e1318656918b 0x1b3c31589610d31 0x1f642cd89630c2a 0x18ac09a82d107f2) (w 0x38c24b0c7c10d9e 0x17542f84a2f819a 0x237e0f688de9487 0x1f82484c2811211)) (q (w 0x1f044b082810ab2 0x15ac1fc88c492c3 0x2a9e114823c918b 0x2a34377847b12bd) (w 0xa3c14180cf019a 0xc0c094855901c2 0x15ac28c813f0a62 0x1b5441580bb026a)))))))) (q (q (q (q (q (q (q (w 0xa0c48488c48507 0x1f4441983371072 0x25843e880bb12c2 0x362c0e4853c8507) (w 0x18cc30a86171442 0xcde2c786cf0b5a 0xb4419b82631781 0x14f2141c283026a)) (q (w 0x1f920e1cd8b0386 0x24e2141c7ab0506 0xb34446455982ca 0x1f846d68282911b) (w 0x231405a8a08918b 0x345467b48c58506 0x288430e89ad0a7a 0x163c2d686cf0c56))) (q (q (w 0xfe405a8d0e9213 0x1a3c367862b0b5a 0xd34583840f1212 0xa0e3f28283118a) (w 0x10d2347c57b176d 0x190454348c59af6 0x2586271850a9273 0x49407343dd87ba)) (q (w 0x18746c54a0980ba 0x1440724a878d2a 0x2b16094890e951b 0x322566c2710561) (w 0x61a064c5b9195a 0x190c44c405580aa 0x22662288d928b73 0x30ba578c59115e1)))) (q (q (q (w 0x1afc03d4b9f8c5a 0x25362b5894c80f7 0x33e25d8c6cd1a79 0x4bc1374bb78daa) (w 0x239631688e484df 0x35ca3b7c6330edd 0x18ec4584bed8db6 0x1e6636a87989163)) (q (w 0x2a92346c5850d19 0x6e45964aa589e2 0xd9e3658366965b 0x1ae21b0c63d06c1) (w 0x182c4de46b98c36 0xcc62c78330937b 0x1a02603c7991839 0xd7c1fa46818daa))) (q (q (w 0xfd636a8e5886bf 0x14d45f888ab0639 0x1864211839d0cbe 0x185425a869508be) (w 0x14d6368862b13ce 0x35e24f3c5691a4d 0x167c1fa4c1d853e 0x30be3208c9887eb)) (q (w 0x326631586d11271 0xcc65e086170661 0x1c641dbc67f076d 0x19b431f859b0b8a) (w 0xa0c3f487d90d76 0x32be1668b02995b 0x11946838a050ca9 0x10bc20784f5093a))))) (q (q (q (q (w 0x1f82502c34d0c56 0x27bc5018cb308ea 0x28143ef84e51846 0x1aec336863f0c56) (w 0x11d61418cad0fd2 0x142a4f7c0770269 0xe0a501c3dd10b2 0x280c25786931486)) (q (w 0x185438c858b1282 0x18ac2cd83ed0caa 0x27bc3ef8b5b0da2 0x12bc285458b8fb2) (w 0x162c23a4a0589b2 0x380c09a42838506 0xa0e14187ab00c2 0x1a540cc839b1189))) (q (q (w 0x19fc1f385b30bf6 0x18fc31583f9139a 0x33bc2d086bb0cda 0x18fc31583f916c2) (w 0x1fa43ec86bb0cda 0x16743678d5e88eb 0x11d614184750c56 0x390a2c5c5650215)) (q (w 0x231634c869b0ce2 0x27bc3ef86d11c71 0x381223ac4750506 0x273609a810b0ad2) (w 0x1f8403d8beb1925 0x119427a89cd1847 0x1aec08585650caa 0x10bc20787e90c7e)))) (q (q (q (w 0x11d41a681350c56 0x494612410b8506 0x32b63688464939b 0x27bc3ef834d1985) (w 0x11d408583f90f82 0x26f4656865a8217 0x97c31581551546 0x27bc4ff87e093df)) (q (w 0x11d41a6858b0216 0x10bc20781350506 0x31ec5a386b48217 0x375434e42838ba2) (w 0x1f9223ac48b05ea 0x173c4a0410b8216 0xc6c1f48d150be2 0x1474347853b02b6))) (q (q (w 0x16b436a86370af6 0x1bdc6578cd08b17 0x8f237bc6bd0cda 0x25c41b849ef827a) (w 0x42e05a810a92e3 0x6b631b82a70359 0x12ec0f2847d0d69 0x16b42c887190be6)) (q (w 0x28844a085d3171e 0x1f5225dc6bd0cda 0x1b3c61a4719817e 0x1edc2b387b893ff) (w 0x11d420a4aa39956 0x1b42b283f911ce 0x15bc41444758216 0x4a434f4b478f6a)))))) (q (q (q (q (q (w 0x2d1a34fc4c7124a 0x15bc41e407780ee 0xb4c4df4cab8f7e 0x32b65028382937f) (w 0x14ec17a871911cd 0x1474085806d0aca 0xe0a38cc6330b5a 0x18543378cc38d1a)) (q (w 0x12bc26c850e999b 0x1b416087aa99d7 0x29a438c42c18216 0x42c03685650386) (w 0xb0428e85ad0c66 0x1c6616087190d7a 0x2e3c534c6150925 0x104c4a0848b11be))) (q (q (w 0x147429d82f512b6 0x2002677c5ad0c66 0x1ed425d8cf98af2 0x127420944bb905e) (w 0x14ec17a87190976 0x15941fc840f0a3a 0x16b4319810b00da 0xe1c3a244bb8582)) (q (w 0x13f404780390e8b 0x295425f8437086a 0x1054209801905ea 0x32ac1a68c930916) (w 0xfe425d8a1f168e 0xb04290810b00da 0x2f62a380bc8977 0x2d1e25d834d0fbe)))) (q (q (q (w 0x1b405e85790f55 0x33e43da40bd8216 0x42c0368b47017a 0x12ec03680770976) (w 0x1dda03bc10b026a 0x324c2f884af096e 0x159450f8cab07da 0x2e3205ec6d50b5a)) (q (w 0xfb466685f110e6 0x1c6429d858b061a 0x159420780bd0a3a 0x16b4319810b00da) (w 0x2f603b86d50582 0x147434781c91b15 0x45c13981108977 0xb740d883c9056a))) (q (q (w 0x79c2ed83cb05ae 0x1e642f881f3038a 0x159425d8a1f07da 0x1a8436a85ad0c66) (w 0x31743cc43cb8502 0x33bc4a08a1f07da 0x1b5405e895b0796 0xfe416085ad00ee)) (q (w 0x42c03681350aca 0x38d44bc849880ef 0x28a41668ca709d6 0x19b435e8cd10b96) (w 0x1b42b287e9017b 0x29aa160c0770216 0xb3471a81b10b6a 0x1fa435e8cd11842))))) (q (q (q (q (w 0xb06160861700ee 0xf2e3e685670f9d 0x1b224cc8a91051 0xb043f0810b1aa6) (w 0x10d45e58dbe8583 0xe3c181818306c6 0x2ec473841505ea 0x159432583f9081e)) (q (w 0x29bc085813500da 0x1f0408582c100da 0xbd411541838fc2 0x147431985ad0a76) (w 0x1f04085806d0aca 0xd54517422b8306 0x39c07082810062 0x2ec09488e708ea))) (q (q (w 0x18cc290806d07f2 0x1f7a181c10b026a 0x2d4253418b8316 0x7cc4d185fa86ab) (w 0xa04091836385ba 0x1f2c35e88a30916 0x19ec0c587d50fa6 0x42c0368565026a)) (q (w 0x60c2d686330a42 0x3341408e308317 0x2ec27c8475019e 0x129e319852107f2) (w 0xbd411f81371c55 0xfe423a84170502 0x11d62d6863300ee 0xc0c414856d094d)))) (q (q (q (w 0x60c2d6810b00da 0x353437c43038456 0xe409480b5019a 0xfe42638437124a) (w 0x14843e5806d0ada 0x8ac3e781350316 0x62e0c183030216 0xc0e0c180bb08e9)) (q (w 0x87c3c9811f06a9 0x1f3c2b687c50f32 0x1484115818b0606 0x42c09a806d0306) (w 0x1a7c4a4411f80ee 0x10bc23388e705ea 0x1f7c32583f9081e 0x2d408581350582))) (q (q (w 0x38ac17a89c6826b 0x1dc09a811f02aa 0x250455781b0826b 0x159c40241838c6e) (w 0x15b4418418b8ae6 0x300a0c5c18b1006 0x1b40c185470412 0x122c15784f500ee)) (q (w 0x47c08583f9082a 0x355405a81350daa 0x35c2115c10b00da 0x6bc2e78ca11afa) (w 0x288434083828583 0x1dbc25784b70c3a 0x1b5411581551c92 0x1de03b811f026a))))))) (q (q (q (q (q (q (w 0x47e30e860f0d31 0x1b3c09ac4610ca9 0xc0e56288068457 0x178a1aac6d51115) (w 0x98c6174467827e 0x231a23ac2d10fca 0x37aa253c6010e2e 0x2a9c6c786ef13ca)) (q (w 0x38227cc05900a2 0x33c070458b819a 0x8fc0a287908bc7 0x11cc21a46818726) (w 0x11ce3aa87391972 0xe0a34fcdeb05b1 0x1454676839919d6 0x1be625a81170733))) (q (q (w 0x15ec2d684bb1921 0x12c425c83828e33 0x1dc11587da8eab 0x1dc45b86410b12) (w 0x1dbe48787d88457 0x1f7a115c22b023a 0x21d432087db1116 0x1dc11585830cf6)) (q (w 0x21ea115c7ab08ea 0x173c2fc4475973a 0x1e4e01484248eef 0x1f923e9c3171332) (w 0x60411f422b8456 0x39c0c0c29105ba 0x278442f48738f82 0x1eaa43ac6350cda)))) (q (q (q (w 0x250c5e6487390e6 0x22a602d83d106a2 0x9ae140826b1495 0x1ab46fa87951432) (w 0x1f5c3d587c104ca 0x474115864b10e6 0x1f040c087aa90e7 0x19ec0738b210303)) (q (w 0xec46a3487390e6 0x21ce08e8872916f 0x1f5a463c1f509a5 0x34620c0c0e70302) (w 0x1c643f048e788ba 0x239c3ec857908ce 0x1eac3e084b50c6a 0x1f5c09287951bee))) (q (q (w 0x60408b87db0fbe 0x60603b822b10e6 0x1c6628e857f1235 0x69617681a505e5) (w 0x12d436c826b0602 0x9943ef8df50c6a 0x6043d587c10fb6 0x21cc115864b00ee)) (q (w 0x35bc0e581628303 0x7940d8422b833a 0x9ae1e88bcc83cb 0x21ce13086d30821) (w 0x6c2473c61d1965 0x388434049438392 0xa1414a872a92b7 0xa2414d872a938f))))) (q (q (q (q (w 0x341417f88d293c3 0xe5418e48d3828a 0x28be25c867e93cb 0x2aa432284751596) (w 0x2edc1c144758fd2 0x30142d5821f09b2 0x12d44e68795025e 0x14c2535c0770fb6)) (q (w 0x187c5c64acb802e 0x280c5a3c5b3157a 0x1f6422e86d507da 0x1f6c25a863514d6) (w 0x29ae3eb858700ee 0x37ac03181f91b1d 0x1b9c37786f512b6 0x129c68241f98726))) (q (q (w 0x7e6094839303f2 0x1f640fc88950fc1 0x131c2808d4d1152 0x1dc3ed86350a8e) (w 0x38406780cd01ce 0x28bc47341f98252 0x2f46688b611452 0x1fa433686450d7a)) (q (w 0x1f5c53587df03f2 0x1dc3ed863502f2 0x2f60c087c10b0e 0x1b6427a845d1225) (w 0x301408c8c2483f3 0x16ac5db838309b2 0xc040fc87d9043a 0x1dc3ed84f5096a)))) (q (q (q (w 0x18d423a41f98b0e 0x7e408e87de8727 0x6c45258aae88eb 0x8742fc88fd0b9e) (w 0x13fc1e7848b1642 0xe4c26384750a02 0x2f416881f90fbe 0x19ec3ed86350b0e)) (q (w 0x8ea05ec18100ee 0x199c11f4181844e 0x98420841f9851e 0xe4e1528b4c851f) (w 0x4d212ccb9d04b1 0x2f2208c6410b12 0xc541c140bd8166 0xd6c17c832888eb))) (q (q (w 0x1b9c0b6432986ba 0x129e1c3835882db 0x22740308051116d 0x2a32333c0e50876) (w 0x33c5b34895819e 0xec41ff8afe916f 0x10ec39f8437113a 0x2f43e043b1898e)) (q (w 0xa945a68a44817b 0x69609881a5055a 0x1cfe315845f13fd 0xb6444ec2b708f5) (w 0xf4459348e785ba 0x2d845178cb291fb 0x19b435e8cd11452 0xffc21b49138c8a)))))) (q (q (q (q (q (w 0x2a84588495b8996 0x29e2517cd4d0a02 0x18d42338781014a 0x1e044ba823e94d7) (w 0x16d406c4975827e 0x36634c869b0ce2 0x1a3a18ec31d192d 0x322c60b4a8d8c66)) (q (w 0x18d42d6830f0b22 0x8fc1148b0a955f 0x12c420284229623 0x22fc35a4b218c6a) (w 0xe0c3aa84eb10f6 0xb2c60d80fd0c6a 0x22fe258838290f7 0x21d434c80ed0561))) (q (q (w 0xe0c30c84b10912 0x19fc31a8c1b0d66 0x1f5a5b3c66d01fa 0x2cc4874b9d90f6) (w 0x16b42bd84ba9807 0x301630184348977 0x141e05980cf0a0d 0x30be3d383e30bed)) (q (w 0x141e059850701c1 0x1ab4554876b0f4d 0x4742834c5d8166 0x322e1408a4b03a6) (w 0x28761fb86031439 0x328610e825b05d5 0x32e612d814d04a1 0x32e25b1cb630a85)))) (q (q (q (w 0x328459482c70c42 0x3286155821d04b6 0xe0c166c2cd1835 0xb340d84cb99606) (w 0x19fc3a086c10eaa 0x333607e82cd8b8a 0x33ae15682c51ad9 0x18fc6758a3d0589)) (q (w 0x16d40e285f6947b 0x33be14887d699db 0x1b9267cc2611bd1 0x18d46598bd51836) (w 0x18fc61080fd0cda 0xe0c2e88d3897ab 0x3f45ea84b10cfe 0x19b41678cb297ab))) (q (q (w 0x2fc45b78422859f 0x4d2610c6350d2a 0x2cc6b34d058b36 0x1a5c2d187749a0f) (w 0x18d430a80b31a0e 0x1dba683c56b027e 0x1dbe682811d0166 0x1f843d58d070c6a)) (q (w 0x341c6a8876e9a0f 0x17ca3b7c7ab0c6a 0x288417185fb1c7e 0x195420d853b0c3a) (w 0xcdc5e084b10972 0x18d458385ad0b1e 0x106c4d642e38ede 0x308219bc5ad10ee))))) (q (q (q (q (w 0x193e30a86190c9e 0x11d23b7c0b317f5 0x9a65c782690cde 0x173420d8b9108e9) (w 0x27fc2d68bc7177a 0x1184448441b8c6a 0x18fc33683b69723 0x1bdc3f143b78b8a)) (q (w 0xede07e83b6977b 0x97432c8537034d 0x188459441a78556 0x2a445a6841d185a) (w 0xaac12e81a7035a 0x185c19b41ad8c6a 0x69c0d6858f1782 0x69e31a87d704ba))) (q (q (w 0x10ac0d6c2f50ef5 0x1e4229bc61f0b46 0x33145c646599476 0x29ac6d8861f0c0a) (w 0x1dee09f84b50c6a 0xa045ee85370d31 0x18d423380a50ef6 0xb941cc4537896a)) (q (w 0x18d40d24399896a 0x29460a41a5896a 0x10aa3bdc6350856 0x17922a1c5431b7a) (w 0x17961528a4b169a 0x28a2158c2730561 0xbd44e14a3b89ae 0x1b02535c3270ef6)))) (q (q (q (w 0x4c42d54b2989e6 0x16ae468866f0706 0xaac31a8a7912b9 0x16aa4aec8d10c3e) (w 0x12d41558bdd0b66 0x1fa425a8e0e8b57 0x15de2bb8db694f3 0x306a462ca4b1189)) (q (w 0x32040d84bc18596 0x187433884691c6a 0x292a5e3c5930b5a 0x215a60ac21d1902) (w 0x234c32c48578232 0x1f6232cc23f0286 0x364140865919e2 0x23140e980b30602))) (q (q (w 0x1f043f08635096a 0xdfc4b4842c8cb3 0x9cc36081b092d3 0x221c20284d718d6) (w 0xe0c25a88750c6a 0xac4244427381fa 0x2e3434c85b509b2 0x12d431a866f080a)) (q (w 0x16fc4f3883c8563 0x38d45db85f70b0e 0x16cc1f48b8d0ce2 0x20dc40582b10706) (w 0x9ce25a863504e6 0x21d42708acd0d69 0x12d431a88870ba2 0x1e9c05989cc8563))))))))) (q (q (q (q (q (q (q (q (w 0x1f542718525025e 0x12d43eb82b11016 0x37f423b8a6c8563 0x1e2c3c287371796) (w 0xbfc17c85c90f06 0xc9c2968d1f10f2 0x20dc405883d0a32 0x168c2b285871c1e)) (q (w 0x8242ea85f70bf2 0xf841d3818303a6 0xac625a82b1055e 0x12d4158845d07b9) (w 0x18d45f7831c8563 0x2f1c134431d896a 0x44404e80ee88ef 0x25406341118226))) (q (q (w 0x11741f2850a8227 0x1e9e08d89928a4b 0x22d4583861d1899 0x163c2d68b8f10ee) (w 0x221e29b87c290ef 0x1a642d9861f0639 0x18d41cc831d97ba 0x187c64b4399896a)) (q (w 0x3145ee869916de 0x212429a49938492 0xf8449f850a9093 0x12d4618896907ee) (w 0xf844b0493f88be 0x25a625a896912c3 0x264e25a86351325 0x1be40308aeb127d)))) (q (q (q (w 0x193c32a851b0df3 0x117c31a8535096a 0xd5249fc7b71006 0x12d42c78b8f0c2a) (w 0x60e157818286ab 0x21140ee8b6b1a05 0x2c2c37489e71482 0x8fc30380910032)) (q (w 0x2332048c2811b62 0x228a466cc1b1652 0x33fc1c885a30122 0x1dc09f8dd3174e) (w 0x1eac048c5190d42 0x18d43f08547143e 0x11ec39986ee94db 0x181c11382290032))) (q (q (w 0x4fc6d88781047e 0xb5c3d58acd8aea 0x1f8c66882b519de 0x1f845ce8a6d10f6) (w 0x1ad43608cae85af 0x1b042588cb894db 0x19b43e7867f0e82 0x244e4898b0781fa)) (q (w 0x29b2166c2cd0f99 0x1f62536c66d0cfe 0x2dae53685bf13ce 0x244c16b80fd0f82) (w 0xb5e3f082d70c6a 0x244e3fd8c8b18b9 0x48c1488acd1265 0x2e9e24586e2959b))))) (q (q (q (q (w 0x2a8405880cf11f9 0x39c07285011a9a 0x131c3d58061023a 0x1f7c3ec82d70fd2) (w 0x23f6250850285af 0x1ce43a84bc787a6 0x35341e887519542 0x4a42638ab50a02)) (q (w 0x30b60588bca9843 0xdec030890f01ca 0x1d4262ec4c1189b 0x35343a8c50119e6) (w 0x325e4e382dc9903 0x32e63d6887b0f7d 0xdec57f80570de1 0x2cc073858b0bc6))) (q (q (w 0x131c2808d4d1542 0x2c2c24581c68bc7 0x71e03b8d4d09fe 0x1f5a662c87b0fe9) (w 0x18d40488cc504b2 0x2c2c11b42598aea 0x10dc399808f038e 0x122c23380a5143a)) (q (w 0x18d403b8d4d09fe 0xbba0e3c13f0aea 0x322c0938aa9156e 0x9643fd81c7022e) (w 0x28a43f14237869a 0x244c2ba866d0122 0x24631a8237097e 0x8de3f4887b0f85)))) (q (q (q (w 0x1d02048c7ab0122 0x1fa212cc0fd0cfe 0xb5c048867f999a 0x131c08e81c68123) (w 0x30b43564733869a 0x2ac457f837b143b 0xec43e785191542 0x131c2808d4d017a)) (q (w 0x2a8457f4ab78aea 0x198405287170d5a 0x122c55b88d112ba 0xd346a6850109fe) (w 0x1ccc08e84c70aea 0xb5c04887d70f56 0x71a048c7df0fc2 0x2b343d541c78252))) (q (q (w 0x2ca465747338122 0x29b24aec66d1836 0x1c940bd8a370b7e 0xb7415a8cd1160e) (w 0x217c2d1857505b2 0x18d434c87c10502 0x217e09480fd0cda 0x12c43e0895d0705)) (q (w 0x33f242fc0fd10be 0x153c4e3417b82f6 0x2bfc100894705ba 0x1fa24a3c1230e72) (w 0x24439987ab10be 0x33fc5588e108e67 0x2f455187b90a32 0xb6416e82b9165a)))))) (q (q (q (q (q (w 0x2ad433d82911542 0x4a42638d4d046a 0x71e1a684c7038e 0x2bfc45d829503fd) (w 0x74c4aeccf310bf 0x13fc6a6848b0306 0x1ea40918aa10a02 0x29b62638ab5069a)) (q (w 0x29b42638ab51901 0xb5c3998129038e 0x7d428341c78122 0x1cce148850785ba) (w 0xb3404881c70f6e 0x2440e3812901fa 0xb741008afe859b 0x353467982911542))) (q (q (w 0x4a43db834d0a02 0x2a844ae4a6d898e 0x131c55a85011a9a 0x4a40c181d312bb) (w 0x2aac53687cd069a 0x4a41668837098e 0x1f7c04882d7038e 0x2b0c2c58dde8123)) (q (w 0xb3623d8c96838f 0x46e980cf0ccd 0x2ad416681c70006 0x1a8c0bd8a64838f) (w 0x146416e82d9056e 0x10cc0be8a3e82f7 0x168c07080e719fe 0xa044e3869b1586)))) (q (q (q (w 0x132c2668dd302f6 0xc9c720417b838e 0x11d42b287af0bca 0x2a1c3dc82f5061e) (w 0xab415584bb0a86 0x22d430e861f0cde 0x2e9c2d68635171e 0x2443d68cb9098e)) (q (w 0x8dc5ce891282fb 0x45c08841c78cfe 0xf3c1e083bd0a02 0x1dec23a87d70bca) (w 0x19bc338861f0b5a 0x198435482b5116a 0x4460e384c7171e 0x17dc3e28a671c81))) (q (q (w 0x150c5a6859105ea 0xaac15684bb150e 0x187445a85ad0c6a 0x8de5c786710c3e) (w 0x83c2c88b010f2d 0x14041e785f70be2 0x8dc3e18183023a 0x198435285bf0222)) (q (w 0x71c26385ad171e 0x21c0e6801c8223 0x131c5d38110803b 0xaac6c54111838e) (w 0x2e3c45a861d055a 0x131c37141cd8b5a 0xd7c0e6848b046f 0x5f40e381110aca))))) (q (q (q (q (w 0x270a088c0910c6a 0x20f4405817d864e 0xf3c0f985f6838f 0x16fc094850105ba) (w 0x71c26381cd8d4a 0xbd41878a1f0f56 0x18d411a84bb0ef6 0x198430f85ad1926)) (q (w 0x71e45a8281171e 0x18d452f824d0855 0x7cc1008c2e849b 0x93423a85d505ba) (w 0x22043ea81830246 0x324c2d685210cf6 0xa045c7866f0c3e 0x16b40e642cd916a))) (q (q (w 0x22d41408b8f0cc2 0x1dc0e382cd098e 0x48c65d8c1a838f 0x141a0e6c7bf0eaa) (w 0xa040e681230502 0x48c39941cd838e 0x18d40e688a30f7e 0x71c24589770b5a)) (q (w 0x7cc15a8c6c839b 0xe0c2e882dd05b2 0xb3614085ad0faa 0x17da16bc5d51281) (w 0xd7e16e81f31346 0x16b4166838305ae 0xa0425c84b10916 0x202a166c1c7039a)))) (q (q (q (w 0x22ec2f883d30b22 0x13fc28184c1079e 0x17541af8295050a 0xe9c0ac81b103a6) (w 0x18841c187d516c6 0x288456b88a30c3a 0x16b431a8123059a 0x71c25c84b10916)) (q (w 0x71c2458977039a 0x2463ef80910222 0x242088c20f0361 0x2f320e3c4f51752) (w 0x363a0e6c8a9152a 0x83e4ae82b915c6 0x35342808cf3039a 0x1efc49a82859542))) (q (q (w 0xb36091842f0d7a 0x2c4073801101ed 0x13d416680908023 0x16fc4f340f7838e) (w 0xec450e8afe838f 0x140467981cd06f6 0x131c08e8aa11a9a 0x13d4048867b15f2)) (q (w 0x2c443c041cd81ee 0x2f2a16bc13f1b62 0x144593435f80b2 0xec65e580e101ca) (w 0x90a1dec0591529 0x33cc28043c180b2 0x12e655a87508857 0x34da1d8c3b106f5))))))) (q (q (q (q (q (q (w 0x2f2c3a6877f162e 0xea41e884350876 0x140424883bd0762 0x48c2ba8d4d09fe) (w 0xec426387e88763 0x24403b867b0d7a 0xec60e680f709ea 0x12e2283c1291a99)) (q (w 0x217a25cc123098e 0x80416d82b70572 0x131c550850115fe 0x131c21545438252) (w 0x73425c80f68bcb 0x13d404886bd106e 0x7ec16e46678762 0x131c2834295852a))) (q (q (w 0x131c28386668cff 0x13d404886bd106e 0x1a921d8c3b1039a 0x17fc42685078a92) (w 0x10dc01c8d808a93 0x37f46a34039886a 0x38407280a700a2 0x1461de8bcb0872)) (q (w 0x59c2e4443786f6 0x180c45e843a8873 0x13fa333c845064e 0x1cce26086e38922) (w 0x353425c86bd1015 0x1ccc16683bd04d6 0x251a135cd4d0a02 0x145c28e883d1562)))) (q (q (q (w 0x1644166853b0972 0xd3418786bd0b5a 0x18d42808d4d04d6 0x1ccc1d884f50122) (w 0x2f1c626426b839a 0x1ccc35e82cd1016 0x35da25cc4c5098e 0xef426284371bc2)) (q (w 0x15443c58438886f 0x100421886f10a9a 0xc8421989708ea3 0x153421c85508ef7) (w 0x1d44028878b0ef6 0x10dc2508503079e 0x145c28e883d1a12 0xb3429d8137077a))) (q (q (w 0x1af42d6859115ea 0xd3426284c70e66 0x9ac25c830f0972 0xec427a80910c6a) (w 0x1460e68129039a 0x9ae33f85e50a85 0x9ac65542cd9016 0xb34187853b0a3a)) (q (w 0x3dc09485790aca 0x1af402881cd0c6a 0xec42d684f50122 0x17e42e788c480a3) (w 0x140427f83cf0916 0x1b5c43d40f78dae 0x1c6c6e0875c839b 0x211433385ff07fe))))) (q (q (q (q (w 0xb3636b8c5884d7 0x18d435e82cf16cd 0x1cdc0ee8b74859f 0xd8a1d8c9e71482) (w 0xd8e510848b0502 0x16b43368c930d7a 0xd5c00b8308886f 0x1af45ce435786b6)) (q (w 0x12862c984368873 0x122407688750361 0xa0c1c184b1080a 0x1af407e859f0d82) (w 0x2a437842838cda 0xd4421d44b9816e 0x150e5e38d770a02 0x10ec1d48491164d))) (q (q (w 0x19fe28084ff1a9a 0x19fc6bb83d511f9 0x1b9c37a854300c6 0x4e00980a70dd2) (w 0x1532031c6d71941 0xb3a1eac6030862 0xb3e27f848b039a 0x1440bc826b0fd1)) (q (w 0x1fa421585e28a87 0x1f041678d4d0a86 0xb3c05e87e2859f 0x10ae2df8d24859f) (w 0x38421d80350025 0x17942f1401381ca 0x2b2a2a1c7e9006b 0x83a0a2c243028a)))) (q (q (q (w 0xae42e3420f84d6 0x22f2121c8e91a8a 0x10cc5e580150ee6 0x153639080e101ce) (w 0x153405b80a91bf9 0x131c21c87e88a9b 0x546914439859e 0x75c11480cf0102)) (q (w 0x8ec07080e703f2 0xa440598c83047e 0x32542a840819266 0x1534301843107aa) (w 0xf5639b837b0f06 0x5e41ea808111f9 0x130426284c700a2 0x1f8c3e08439059e))) (q (q (w 0x3ec3eb4081817a 0x20435e825881f7 0x1f5a12cc4ff0916 0xb3e028863500c6) (w 0x83c3f443d58102 0x5e412c83d51a9a 0x3ec3f4420f80a2 0xa0c5b587e081f7)) (q (w 0x12fc35e80fd0942 0x14404084c701f6 0x83c26387e9041e 0x1f8c37b808081f7) (w 0x161c07b420f81f6 0x1f8c0288635043a 0xa143eb40f781f6 0x3de10787e901ee)))))) (q (q (q (q (q (w 0x3dc26386f70fd1 0x47407d80810fc6 0x3de46f89008103 0x30541f388bf04d1) (w 0x21b43e2848d059a 0x159c2b2867b0796 0x1fa401a86d70ada 0x2042b680bd00a2)) (q (w 0x1f5c05e87e3039a 0x16b41b18c92806b 0x10dc3f040fb8cda 0x2042b380350aca) (w 0x2042b68542806b 0x2f43f187c1006a 0x5541878e2a806b 0x151c2b68d550fb2))) (q (q (w 0x73601a808100a2 0xd2107c2cf0069 0xe212cc1cd177a 0x11cc3c485490486) (w 0x4c2808d4d019e 0x1794263857312ee 0x4c59287e08027 0x83c3f182590fd2)) (q (w 0x2040288179039a 0x159c3f94013806a 0x47400940358fea 0x1fd42b687ea8027) (w 0x60c10487768073 0x352c48f869c80a3 0x356a040c61d0c6a 0x7e411f8229019e)))) (q (q (q (w 0xa44059823b01c2 0x83e72880e6839b 0x73614880b3039a 0x242040c1370101) (w 0x9940098d01034a 0x221c3f941a58c96 0x340404881a50f5a 0x1f5a0d2caa30026)) (q (w 0x2440d282438b56 0x1f82048c0131a02 0x1b543e087ab0a6e 0x69655180130fbe) (w 0x1f8212cc0130fbd 0x1eac3f1811b02f6 0x96436a84b514f2 0x60c0e981a51546))) (q (q (w 0x69412c84b50daa 0x1b5412140918122 0x1f6453587c082f7 0x287c36a87ab0fc6) (w 0x16b45c6861f17b6 0x96425a80910c6a 0x1f8c0be87d8834b 0x69412682f50f56)) (q (w 0x2e3430f8bdb143e 0x96425a86d517ba 0x24631a80910b5a 0xb6416e8ac31139) (w 0x1bba0d2c11b01ce 0xadc23d8ac30b16 0x74e08d82d905ba 0x117425a8635168d))))) (q (q (q (q (w 0x93609785108487 0x9961bb804306d9 0x1962134c13119e1 0x1f02141c2350026) (w 0x2440c5828301ba 0x9a40098d0104b2 0x96425a80131a02 0xf741c140dd8fae)) (q (w 0x90c1f6845d140a 0x1a8c4284269896a 0xc9c45e828393ce 0x46c60f42858a32) (w 0x90c1f68cac859b 0xac411a827308ba 0xb4453c87c10daa 0x90e04880dd04b2))) (q (q (w 0x17c4e68d5701c9 0x2cf438f4273824a 0xa0e68f8283050a 0xa0c142c05b0ebd) (w 0x1b541344283864e 0x5e414187d904d3 0x9cc00c83588507 0x382c3ca805f139a)) (q (w 0x365c52085c3097e 0x12d43ec832713ce 0x90c0bc82830a32 0x9ce04880dd04b2) (w 0xb6c2df81f31c19 0x33c425f81170d56 0x12d414182731a52 0x90c04882590daa)))) (q (q (q (w 0x62a06ec7e101ba 0x4c06e849904d2 0x33c197843a8027 0x90e2008d2c81bb) (w 0x9ce1938d1f1b5d 0x1d620e6c11b0399 0x96436a84b508ee 0xdda009c0910026)) (q (w 0x4c3f14091832e 0x9620cbc0bd0027 0x9620bdc19702f6 0x33c072428394f2) (w 0x18408d8281034a 0x99c3d587d91522 0x5ec14182d10c96 0x65c12c84b50daa))) (q (q (w 0x69608d890e82f7 0x5ee12c826902f5 0x142134c1af0305 0xa0e2c686d507da) (w 0xb046be8247033d 0x38d42e783e10abe 0x254c2c3818300a2 0x14636a82af04d2)) (q (w 0x1a6408f86150ab9 0x254c0c180510b9e 0x161c36a82af04d2 0x12d40098635085e) (w 0x1460bd819704b2 0x5ec02884b50505 0x14612c8013032e 0x15ec2d688df14d1)))))))) (q (q (q (q (q (q (q (w 0x250436a851d0eb2 0x65c25a80510026 0x96425a8c9104b2 0x1b3c71e401380a2) (w 0x1eec17187ac80a3 0x47e00980510f6a 0x1f920bdca3d15c9 0x23e408f41838026)) (q (w 0xb8c3f5411f8fbe 0x14408f88071002 0x60a08fc7c10026 0x2bec101419797aa) (w 0x14041e9826a8407 0x24d43df85690252 0x91e21787b90f6e 0x300a12cc0610f4d))) (q (q (w 0x91e123826b8252 0x65c12382590f69 0x300c3dd4197823e 0x47c00981290d9e) (w 0x1b3c4154247832e 0x65e0098197048e 0x7ec3778e210d3d 0x2cc27c8aa703ea)) (q (w 0x4a409f87a700b2 0x2f5444a88011016 0x20040948013100e 0x47c0cb88030f5e) (w 0x4c0cb88070d9e 0x65e3678bd480b3 0x2c45e586e306f5 0x3941e883d301ce)))) (q (q (q (w 0x65c3ea84c70a02 0x18409480130fa2 0x1643e587c50f52 0xe643d64059823e) (w 0x1eec22f85351092 0x20ca08fc6d50026 0x15c436a80130a6e 0x1b5429b893e832f)) (q (w 0x16408f81970ae2 0xe6442487f4823f 0x20e4368845f0a6a 0x47e02c8013023e) (w 0x14d41cc88490fd5 0x47c40386d108be 0x1be208fc0590026 0x1f143d486d108be))) (q (q (w 0x16408f87d10f9e 0xedc3f440598026 0x1f7c02c8c21023f 0x1640c181a70f56) (w 0x1eec6108840832f 0x14436786bd1056 0x65e3ec8013032e 0x117c29a899312d1)) (q (w 0x1b540cb80590306 0x8d405e4059832e 0x91e61087d8832f 0x2f408f87df0f56) (w 0x47e02c81830d9e 0x47c36781a70179 0x16208fc0590306 0x1660c1811f0e7e))))) (q (q (q (q (w 0x47e19d858d0ac1 0x60e71d85831261 0x11120d3c0bb1589 0x293a141c40308a2) (w 0x184422242af8b9a 0xb0649184148563 0x1b3c20d42cf8502 0xf9c2ed8d5885c7)) (q (w 0x3012197c1ab06fa 0x2d321b1cb730756 0x281c52282a38546 0xfb41bf439993e2) (w 0xf2e2578884876f 0x2e621dbc3b71029 0x1a5441c82fb0ad2 0x1d6430586491066))) (q (q (w 0xf2c07f88071912 0xedc03b882111da 0x12bc287850b0cde 0xbec2b48b1e876f) (w 0x1ffc40f881d07ab 0x27fc3ac85e9124e 0x12bc31586950b46 0xdfc40643dd8cde)) (q (w 0xfb41ee85e9124e 0x19bc257862b0d2a 0x204c2b48bd087bb 0x27fc3cd805f10de) (w 0xf3c33d837f0ffa 0xf7408583ed0c56 0x19bc1db862b0d2a 0x12bc287812f0a16)))) (q (q (q (w 0xd6c19183288217 0x29c407380a70162 0x1ff43ac805f1022 0x1dc009879b07da) (w 0xf3c257866f08de 0x3fc57b84468163 0x203402f8a7111da 0xdfc3fe87590f36)) (q (w 0x42c05883cf0cde 0x142c2878117025e 0x12bc28583ed095e 0x1ffc05a8c248653) (w 0x369c0f881b0876f 0xe0464484470c92 0xf741db879c87bb 0x4041e585ef0bbe))) (q (q (w 0x2c407680ff0206 0x4bc19481170216 0x1a640e7850b0a1e 0x40633784af0d2a) (w 0xede3ce83ed076d 0x42c058810111da 0x143c0978329022e 0xeda080c4af0a16)) (q (w 0x184424480ff0892 0x2c419481010c16 0x142c337812f0216 0x2c6257850f022e) (w 0x4060728b5106b5 0x8ec018805b1b99 0x39a085c0e101ce 0xab45cd43298062)))))) (q (q (q (q (q (w 0x115c19a8444876f 0xbd432e43cb89b6 0x16b434d82811b6a 0x115c26d808887bb) (w 0x106e3238d0a8113 0xac2218c4d50161 0x4c45f342b18c16 0x10e636c843789be)) (q (w 0x10ee044893b10c9 0x11ce2eb8341194d 0x11de09481fb16d1 0x11ee32384dd1bf5) (w 0x38407380310e51 0x15f42ad44a196f6 0x35fa27cc6410a3a 0x2f6229bc66b0096))) (q (q (w 0x28ac4cc45438b0e 0x123c1bd415b82b6 0xc400b8a808a93 0x3840738419082a) (w 0x1f7403b87da8a9b 0x162e2be85408ac3 0x16ae5da85bf19b5 0x171e059829f047d)) (q (w 0x4dc30082450a7d 0x916149823f0476 0x203a2f1c0b31981 0x238a2f4c0770026) (w 0x304c4d646598b3a 0x19762c7862d0a82 0x2452337c5ad1519 0x11c421a467f8532)))) (q (q (q (w 0xe3c056469f87fe 0x106e26e841a815b 0x2882351cb7316e1 0x22ea36cc66d0d7a) (w 0xff420a46e3875e 0x226a057c0af0de3 0xd2422746f58c22 0x1acc35a861f0ba2)) (q (w 0x12cc50046f78c8e 0x1c7e4d584148df3 0x3272399c0bb12dd 0x190c32a473f856a) (w 0x1b7c13081408ea3 0x1d7e26e85388283 0x47a3b9c4ad0a1d 0xfbc441411f8c92))) (q (q (w 0x2ac05c86ee8eef 0x1dee22a8b8a8157 0x10d23c0c63d0845 0x30f23d3c3ff1bc6) (w 0x135461e47a989b6 0x1ede31e8bac8f5b 0x9c40d582c90565 0x1b841f98d828593)) (q (w 0x7f40c486868f73 0x2fc47841898542 0x2a437341fd920a 0x1eee4908db08dcf) (w 0x1efe24b84ab1175 0x9ce02d805304e5 0x140a3e1cd7709fd 0xaba3e2c3d3093e))))) (q (q (q (q (w 0x18bc68242af8682 0x1e4e01687928f97 0x5f23e6c30f1919 0x1b744ee417d8ae2) (w 0x1f462c7897e8f9f 0xdda3e6c7cd182d 0xa43bd47d59536 0x11d23bdc403005a)) (q (w 0x2d74225847d0786 0x1112424c6490806 0x156e324855b0792 0x2d62023c04711b9) (w 0x12cc624484d8c7a 0x7040dc82dc90bf 0x2136203884c90db 0xc22437c5791b45))) (q (q (w 0xa646324875870e 0x220636d8ba290f7 0x162a441c3e117f9 0x109a2c5c62d0a3a) (w 0x221631e84070186 0x221e22d859b124d 0x226e0db81b5047d 0x14746b2855509f1)) (q (w 0x15563648b1c89f3 0x4ee24d813b0a05 0x31f244ec5b71a61 0x12b41c145958b2a) (w 0x22a60f781b09147 0x22aa45ec6cf1a09 0x216c69448c58d9e 0xfac2ec485b957a)))) (q (q (q (w 0x17661308d1087d7 0x2d7246fc0d30019 0x1c06348e395be 0x23c626f850e91d3) (w 0x17ec2fc81cf1151 0x217c45148a984e2 0x1144451c8f1141e 0x17c410685da91e3)) (q (w 0x241617d8a8291fb 0x2ed2489c12d05e1 0x30aa46cc63f11b2 0x18bc208491f88b6) (w 0x248e22d88908823 0x17ea499c6dd186d 0x18b449948fd91fa 0x24d625182369267))) (q (q (w 0x8361068a4b0421 0x26422484830c51 0x27c3144099812a 0x109c214847f1092) (w 0x192431c84030132 0x1924157409f8a3a 0xabe2d78e008423 0x31c41a4447f88ea)) (q (w 0x48c597448396ee 0x16c02986e88c53 0x19ac29b83469093 0x19ae1cb84bc868f) (w 0x213a49dc6cb1451 0xeee1df83bb0a8a 0x190c22a84030889 0x110426484a0877f))))))) (q (q (q (q (q (w 0x83636b820c909f 0x82c096807d0039 0xfbe1f78c38803b 0x174427686471619) (w 0x57e17b815e927f 0x1aa2108c57b0421 0x2a0420945078a0e 0x191c1c644138172)) (q (w 0x251e1a28c108d53 0x24a661f89291851 0x14ca4a9c4b30705 0x1b8442f41bb8376) (w 0x23a600588e88a67 0x25762118d8d0911 0x37a4b4c60d0911 0x6dc16d40df99c6))) (q (q (w 0x25be4248a2e836f 0x3f24b8c6cb1665 0x7bc49b40fd8d7a 0x25fe33686b31966) (w 0x254a4c9c6350d7a 0x16042344953895a 0xe7c18d44698a3a 0x2dc3734027804e)) (q (w 0x1abc33a8e34873f 0xea41b146e78bf2 0x9c40e281e486c7 0x79600b8304838b) (w 0x2472182c40d1219 0xa643f6440d881a 0x247631d8bae921b 0x1fe24d1c061181d)))) (q (q (q (w 0x11d429d49ab853e 0x1dc41049c38c72 0x23a42144a01902a 0x16ec2c54a05880a) (w 0x15f428e84751386 0x806100887a8b17 0x1a2c0eb838b1175 0x1da456c82dd05b2)) (q (w 0x1da60598ce48b77 0x21ee1de88950dd1 0x16b47008d1b0cdd 0x13e62be84f8943b) (w 0x353a3afc6470ebd 0x353427f8501091e 0x2ac1fe8db8943f 0x16c38787130466))) (q (q (w 0x104c20c4a2b80a6 0x26941c58cd28827 0x77c5af40ad815a 0x18ac439438b908e) (w 0x27fe31589fe90e7 0x13e251ec6cb1781 0x97446044f98a8e 0x232631e88c89183)) (q (w 0x149209ac62f0269 0x3140ad45258966 0x228622e88a082b7 0x1eb232cc2610cb1) (w 0x4bc3bb47ad8812 0x1f4631687d08eef 0x22f22cac4610b29 0x13b41dd48bd8c56))))) (q (q (w 0x123636b848c8777 0x21da25dc6330975 0x15cc4dc48778c5a 0x150e30a85429373) (w 0x22a21a0c3410ab5 0x1934327455b838a 0x5ee315817a8c9b 0x2d8a1ccc6e10731)) (w 0x2a4553464f8c76 0x9ce03082729153 0x2916404856d1075 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026920227353051177),(8,32987496529925),(9,139102516093015),(14,7674764375102714142865),(17,8560262142083443769477),(19,116561655931021),(21,604184865318429938479321612437),(23,1121523314164293729),(26,8486529200182671515712),(28,8486403099393105141824),(35,74357498236005667501834391),(40,141304223694912),(42,3837251556495415623687),(44,9335079439123485098071),(49,1139544859096817833),(54,66527433515093),(57,9372022476213258363054),(59,16979255381),(60,623995532539951399431013286036),(61,1148557009711014095),(64,626468994877572400713565511733),(65,9335174028461703037104),(66,53332018872340),(68,9445746393866841956512),(72,574469467897426503481458761893),(76,4990076945549871644891738849583251),(79,571997517233665424539738333316),(80,10773348932546904498180),(81,9408974512256620175567),(85,222656809050118),(86,4686036001855420047430),(87,50583239565331),(88,9445872500154973249752),(94,139103724535895),(100,77380587552798587014054061),(108,77380587606836832525320352),(110,56631157776391),(111,609133602644441523640219107336),(123,5192881236358484326082266986258568),(124,3394565743465719873556),(125,633902378470212595669413666848),(126,140204712829133),(128,4990022472863264538348701790502920),(133,3173168776439746789396),(135,1139547611433074872),(136,102266461061265),(137,98966181159044),(143,8523413693780588830886),(144,68725986893841),(154,9445854497302006898889),(157,563003285440143392),(160,1121520015763841193),(162,3837377684773577949189),(173,8560320691626237665413),(175,436895898602676297),(181,2140029502325107515398),(182,257522357292554423749882986500),(189,9408979025203304079544),(190,463918595274473513),(191,4021840617514677665836),(192,32989308690452),(193,140204444541144),(196,37783433336910249849921544),(197,1035953272043544681),(198,382843355278901268),(200,572010485164728352),(203,139103723774005),(210,40136536825876),(211,3579051196404516429865),(212,4021840617514879008812),(214,7268503610982702424105),(219,292768064733552672),(221,3984965149812410785837),(222,88859885128368867581952006),(225,604186074354943536044875063464),(226,12819341489),(227,1076416942569087049),(230,450407795855368232),(233,38386604799000265638330372),(240,314474553411805514266443366432),(242,11953868503918762827785),(245,6174711876),(251,1153060608197550268),(252,292763115857379348),(254,46733808115765),(255,35738154803217),(256,68723839148049),(257,2140043014223769698320),(258,2361444477154332344336),(262,139103590424753),(263,270245116848013317),(264,127008962699471),(272,123710025187532),(274,619044377583625474082601345060),(277,586853704731351957705168593062),(281,213856219611140),(283,69825498677335),(288,40134926139414),(289,6308945939),(290,70126147029208501911461908),(291,7379269639968649650217),(294,9445746397716005126289),(295,846777897163456660),(300,40136536924201),(306,8560262142083443753095),(308,1153060607593242805),(309,436889300391862313),(310,1143967637505220673),(311,140202833838225),(313,3837386691975114727433),(315,46732801212424),(317,9076897086833086128283),(318,4649007398023202455628),(321,9076811516241478590662),(322,468429891483254789),(327,9445854496202427998377),(330,35737148137504),(337,106115557138609),(343,1099005318041018564),(344,1103503968993730758),(350,4095636594410358423596),(351,468430992672219143),(352,414377898989232148),(354,140200686117036),(355,12953575596),(356,1148556456263917743),(358,4362584117),(359,851230912812589076),(363,2109620688057955812204622354128902),(369,9335174024613211054177),(382,9445854496202495033446),(384,12953329760),(385,74960780054221778613248020),(386,74357940935342691024519315),(396,53332488618049),(398,42540427918930688050548436446148624572),(404,17593729712135),(407,76775349870719781553152165),(408,9335174023512558469304),(411,626472924070994128540360417464),(414,468429892288651341),(416,70126220951342823417462991),(417,999917878962151559),(419,9408879935014238273736),(426,9445872513349582594261),(427,802216581217963559589350285382),(431,1842020079101992969),(432,66498779337646440900370566),(433,468430991934496847),(435,1148557008771539137),(436,4612140935321905438793),(445,224306412503116),(447,9445872496856035664072),(450,257517522770011703888121495556),(452,121501874036756),(453,69827377741871),(454,1148553159809441964),(457,139101174472881),(460,1013416031379955872),(463,216057591799814),(472,311992023466418580665611681865),(473,38387453479846891496267846),(475,1153060607593291949),(476,633900564823228753952791658680),(477,9445881502405955821775),(478,2751725573),(479,1121518367436087494),(480,29139809861637),(485,9076811512392852299977),(490,486445391383535689),(492,572025876515348512),(494,77380587539282830865899540),(501,9445872504002122743953),(503,9445881507353825190033),(506,42041784834258163292459862033897562281),(518,74357940935341589365407891),(520,1153058409308397769),(521,3394583758416938303494),(525,1148557009174143191),(527,604184865318429941228973097109),(530,990910679573102740),(533,8818012098225838415945),(534,77380587570808037050065044),(536,9445872500154771898583),(539,1153045214095024321),(540,1139534415212912833),(541,9445746393866841956372),(542,1157562007659970644),(543,1157563659410440256),(544,53332622876704),(547,999917878962077846),(550,1148536666665328775),(563,633901772789241148365995319316),(564,1139537714687090857),(569,9408884439714182652111),(570,1031444175731146949),(571,563003284097703977),(573,1148557008301646014),(575,73752998423698609201070285),(577,5172623584951930333818784113606856),(578,9445854489054595850375),(579,563017030140862524),(582,1139536613296578748),(585,9076843046387410395302),(588,8486529217774857560160),(592,3726656680789526446100),(595,3837287601237500936200),(604,224853684822022),(605,9335092958717722132648),(616,4649011904371877331020),(617,571992890025566240),(636,1121527164602982526),(643,13503588686185123004494),(646,8302034753247350694048),(653,136904834859108),(657,27203967239142594794635270),(658,9445746397715535339721),(659,563017030409134125),(660,4612235515313066311749),(665,8302007727800557510816),(666,1139547610023633080),(667,140203236565127),(668,9076811516241478590614),(671,1062977070777794724),(673,1139548709937578153),(674,1153061708313116883),(676,15053106167432971141196),(678,3394583758416938008596),(679,468430992672546863),(682,9408884439714115485872),(683,563000534983155732),(684,6161667424317086179336),(685,1153049061915877565),(687,1071984270166769830),(688,16980295892),(689,1148553160547639473),(699,454917443333464069),(709,41376907172466382389112919395623305348),(714,9187509990133973196998),(725,616564265785070670788873166935),(732,1139547610023649464),(733,309512818435974972918651650080),(738,140204712566957),(739,8389042212),(748,1139547611432755369),(753,4362510358),(754,572010484829118496),(756,1139533859148005463),(772,572024227247915055),(777,1153060608666992819),(788,103910358917182),(806,626472924624391943853216170169),(807,4787215711312250152694669966196900),(808,1148553160883421371),(809,436900845800652817),(812,1121502421430075528),(814,75264081897717705106325636),(815,1153058409375531192),(819,88859885128365020432375848),(821,1135030266232520913),(823,139103724937380),(828,106115557138606),(830,141302344679488),(831,69827377725505),(832,30527775292244086690578438),(838,1108012517094449353),(839,1099008066954502308),(845,1153060608667254972),(847,51133398310982),(849,3837386691974577856580),(852,1148539965200146604),(854,53329065574417),(858,1153061708313116862),(859,9298185943824139460677),(860,9408839381174900383916),(864,140754602934447),(867,9408965514403885097150),(876,140204712960188),(881,28715308972093318854197292),(882,140202699505868),(883,633902378211985201892901388457),(884,218254266122244),(885,217707194990636),(886,468429889805295621),(887,222652312633348),(888,50583239294995),(889,959366236768223379),(890,1121531012490911894),(891,5192928277476289123064483268444294),(892,77379554463064067738771616),(893,436895898267099168),(894,118478567708927282362253318),(895,468418346611146793),(896,68725987065888),(897,3186967),(898,1040449725718405270),(899,468418346611163177),(900,633902378359595182179548192902),(901,9076798001594171441302),(902,3350811),(904,3252517),(906,3350821),(907,572024229395554336),(908,1040457422299799716),(909,3252519),(910,42539961376464455385942970261061509289),(911,563000536660934676),(912,3350823),(913,216057927548972),(914,486445391383175204),(915,563007134804615245),(916,30528771529027799841030148),(917,222105241501740),(918,224854020571180),(919,14314894102872073764880),(920,180754056774254434498985984009),(921,454910296507981865),(922,213861052039244),(923,216060075294796),(924,222657145061452),(925,1117009263874285661),(927,860256254814593077),(928,1148557008100360373),(929,9445872477612233072813),(930,30226134187202777844858884),(931,314465183056012789434441646124),(932,3252549),(933,3318085),(935,50583642480708),(936,9445854496202495295703),(937,3252551),(938,139103053717710),(939,454910295971110953),(940,1139548160047980764),(941,9445795942808189010065),(942,217709342736460),(943,1148541614467752086),(944,468430992873914404),(945,563017029805285453),(947,633901471665230462959920070780),(948,3556909064),(949,1153027620231151761),(950,3318111),(951,53330676457494),(952,1148555360644874433),(953,77379554490088964776173728),(954,3984965149811403989012),(955,1013430876867469457),(957,1121514519010779269),(960,8117540287063797563573),(963,1148541615004664012),(966,959377234770149510),(967,1026930674324283433),(968,18135842856281024290144260),(969,990910679572848773),(972,1139536614907257008),(979,563009333156831302),(980,74357239914028594649227399),(982,9076811514592278274183),(987,8117553797861740028052),(988,1013430876934512785),(989,4612140932571314167849),(991,4612104896077579534380),(993,14610258206125193789472),(994,563003284903239712),(995,1121520016770400425),(996,130300517253180),(997,1153058410315030729),(998,4706086069875033720009534223843460),(999,1121531562514981048),(1000,1121522216464916676),(1001,70126147164368727669645445),(1002,8560271153680745005192),(1058,463922444504809545),(1059,69827377741886),(1060,218257957208073),(1061,68726255427661),(1062,972894630655205523),(1063,38387121451967112720678932),(1064,463922444504735766),(1065,563003286044123168),(1066,18135842856281025699545094),(1067,4899127313),(1068,123710025089228),(1069,633901772974231069892523213001),(1070,51682885394454),(1071,9445746394417000456352),(1072,455616642962511951453515063364),(1073,9408839395470833500310),(1074,1013428127551529110),(1075,73752444949314405024301189),(1076,7969952822025367494789),(1077,8389042226),(1078,59927746158624),(1079,544975690307805220),(1080,134702322122872),(1081,1139547610426122409),(1082,11953940565911451246596),(1083,9445872513349582553256),(1084,495453140528439366),(1085,1787976883573620754),(1086,74357940935341591244529842),(1087,1148557009912398008),(1088,1121522216397897912),(1089,9187491980684071469263),(1090,990910679572979859),(1091,139104932782281),(1092,468412297619251205),(1093,9445854497302006997205),(1094,17114325164),(1095,12953460752),(1096,9445854480807251869865),(1097,3837377681477190885412),(1098,47831507533831),(1099,1040453574143418569),(1100,1139534415213011077),(1101,29140346839060),(1102,9445777913566272553133),(1103,968384434159108228),(1104,9003024534998502449353),(1105,9445746394417134739616),(1106,999917878962102407),(1107,9445854480807251845289),(1108,3557064723),(1109,1153058408100339896),(1110,9371594577066536345673),(1111,8117540287063462060180),(1112,8560320698774204096645),(1113,136905774579798),(1114,1153060608197492924),(1115,47833655017479),(1116,136901614182452),(1117,3320765255823988736044),(1118,1139547611432919241),(1119,1139532216055480524),(1120,1121520016703365301),(1121,633899052559005454059132600392),(1122,1139547609218228408),(1123,571992889958408224),(1124,959370087072440467),(1125,117110136283270),(1126,140754602811564),(1127,12080291861),(1128,9445872513898734166197),(1129,3837377671029682503685),(1130,1153058408234655928),(1131,9187519004480523280552),(1132,633902378322665666335762530401),(1133,1153060607593390268),(1134,74357498236005667501834374),(1135,118207634522244),(1136,9445854497302006636713),(1137,1040453574210543748),(1138,9445854497301805670601),(1139,14905541204448148529184),(1140,12080816263),(1141,9445872507302470000848),(1142,1139534415481462938),(1143,77380587521269540660576461),(1144,1153045214095122592),(1145,1144045712428294318),(1146,9445804950007913750725),(1147,73752518749803148616515732),(1148,53331213328425),(1149,77379554463061318557016224),(1150,633902075611568394063201288385),(1151,77380034010840044710207624),(1152,7416460413525734768776),(1153,9002839869819446468756),(1154,55531847458889),(1155,68727664812085),(1156,9335174023512558469308),(1157,436900845800923153),(1158,954868682508107837),(1159,40134926139412),(1160,574469467639149514019320365076),(1161,9445602264933327044753),(1162,69827377725500),(1163,454903698095939622),(1164,572025878327337013),(1165,8560320698775009566884),(1166,1044961022799421613),(1167,1148554810553458889),(1168,68725651243059),(1169,9445854480257496055977),(1170,572010484829143110),(1171,1139547610493419735),(1172,9187478466036428349572),(1173,4095636601008770613294),(1174,1157562005848490152),(1175,887266306565939270),(1176,1148554810553598168),(1177,1121531562515169473),(1178,69827377766487),(1179,9445881522749001547998),(1180,9445854496202428260553),(1181,1148555359436914881),(1182,3320765255821304053764),(1183,140204712845519),(1184,139100905971886),(1185,103916332499109),(1186,999908529421893767),(1187,8523368657784918950023),(1188,125357748035653),(1189,572025878663061536),(1190,463926291520200745),(1191,1031448024021803144),(1192,81919790981188),(1193,123709890928846),(1194,130300517498972),(1195,486445941139333188),(1196,3984965149814021595204),(1197,69825095983126),(1198,41543324325933788479261859339272626310),(1199,3837377660034230853670),(1200,1153045214430691535),(1201,633900564823282801544890056872),(1202,414377898519330836),(1203,4612140935321771122741),(1204,9039904516195934159002),(1205,563003285574426677),(1206,563000536660975669),(1207,38386973864493275244806153),(1208,1148544913472233662),(1209,563017029805252677),(1210,544758907138607916221928480809),(1211,572010485164728385),(1212,77380034150470326601253037),(1213,8412616123095850721344),(1214,963839046244278325),(1215,77380661434359821083853020),(1216,797205857883824160),(1217,69827377668156),(1218,16712114228),(1219,1153052362061512877),(1220,9002984003701568995476),(1221,8389140528),(1222,1153058409375523029),(1223,77380550686333686760734924),(1224,68727664713781),(1225,9408979023552426246357),(1226,454914145604149301),(1227,140204578291884),(1228,8560320698775009263749),(1229,69827377766453),(1230,1108005919353659542),(1231,10133700616),(1232,9445804950009323200717),(1233,544975691784421417),(1234,69827377856604),(1235,604184865318429912086009036892),(1236,454914145604149268),(1237,1135012663509098549),(1238,9187541525778134745284),(1239,9445602263833815408807),(1240,468414496642506790),(1241,53330676187144),(1242,136902151184436),(1243,454903699237011497),(1244,4464566976134219612168),(1245,604184865318429912086008791125),(1246,611612505554079163135789801636),(1247,4538191810746502094868),(1248,563000536661000252),(1249,71335183677961896652873934),(1250,10804690952),(1251,222105711386670),(1252,1139538264443338916),(1253,40136536670225),(1254,40136536653841),(1255,9445881522749001547966),(1256,68725315903541),(1257,1153052362061488304),(1258,1121523864994226360),(1259,4058752127208035762198),(1260,77378373754333815486283921),(1261,8389320789),(1262,1153058410315161784),(1263,77380661164111953577377937),(1264,222105442885678),(1265,1148524020201070752),(1266,1026935627428962436),(1267,495452590638293065),(1268,1153061708849987756),(1269,1121530463137833144),(1270,9076811514592278274246),(1271,238718270792957957),(1272,9445602261634590810272),(1273,68916151280401209981665300),(1274,999917878961684551),(1275,38387490413869084560539692),(1276,3837386689776091471910),(1277,8560302678878136598664),(1278,136904298799288),(1279,139104932913368),(1280,1139547059529613432),(1281,77379554481080115717046473),(1282,73752555643291295095881863),(1283,1153027620096901280),(1284,35736879530001),(1285,9445746397715736682656),(1286,9445746394417134698656),(1287,9445746394417134690464),(1288,105011884302430),(1289,9187586560124268249257),(1290,1121523316177961144),(1291,1153027619828441233),(1292,1153027620096901265),(1293,8781505959783715618961),(1294,76473561142190688398115016),(1295,309514329740787404001386004512),(1296,1153060609606852796),(1297,463918595878494230),(1298,9076843046387410083975),(1299,1022420481855627428),(1300,1153061709118496990),(1301,1319610221861609481),(1302,9445804948359787126960),(1303,14610393316863263711264),(1304,1040457422433992870),(1305,4058752127208035786790),(1306,1135012671898640556),(1307,495453140528439334),(1308,9408852906269715611798),(1309,9445881521098727366875),(1310,17114456257),(1311,544992186539229222),(1312,463926292795432998),(1313,9445795942808659026095),(1314,9298194951023394496617),(1315,463918596079820822),(1316,1139534415213011092),(1317,139101174472878),(1318,68725181661237),(1320,69827377872958),(1321,16911966269),(1322,9408979014206577254596),(1323,1135033556780195901),(1324,1135017062092513341),(1325,1153061707843354796),(1326,9261364533069014925476),(1328,9445881518899099713708),(1329,8302007721203017785480),(1335,125357748330601),(1337,9445746397716005191887),(1338,1148541614803321039),(1339,9298185943824139755625),(1341,8523368657784785150088),(1342,3837359659931050475552),(1343,4612172464368527310884),(1344,3136320334185749331972),(1345,6510256196),(1346,53332018798633),(1348,14967038078),(1349,382843355748802580),(1351,136904298930248),(1353,106115355779217),(1355,968371786755506323),(1356,387322213545590788),(1357,14631444681),(1358,68726724984883),(1359,53332421550148),(1360,69825498669088),(1362,140204712845493),(1364,12953575550),(1366,1148540514956067020),(1367,9335083944373252595860),(1368,3837386691975785865248),(1369,140204712845505),(1372,140200686092433),(1373,563007134804648013),(1375,8117540287063797440645),(1376,14967038156),(1377,27179261958),(1379,454910296977907753),(1380,981902929958609095),(1383,3837359659931050491912),(1384,604183655912936430039030988932),(1385,9335043411426850447508),(1386,138553499295951),(1387,1153060608197230779),(1389,8389361723),(1390,9408965508355497582782),(1392,69827176046639),(1395,77379960255384546129690686),(1396,53332488609824),(1397,9999482888),(1398,3542180230654153293840),(1399,1148554809681100897),(1400,125907840344228),(1401,4575283472122610548780),(1402,1139536613296603300),(1406,29319882625419318772744236),(1407,3320778767723590647824),(1409,9445872513896452366510),(1410,1639378441399271473),(1412,25390246441303524050518020),(1413,25390246441303524251942918),(1415,9076798001594171465878),(1417,1148557008100319422),(1418,9445881521099733917886),(1420,633902378211985201893505482950),(1421,1135029716073300092),(1422,9445881511203122577584),(1423,486445941273698372),(1424,1139531116745236676),(1425,4575283473772683313196),(1429,4021840609816753848364),(1432,37782769240639187515318308),(1434,1824027674583752780),(1435,1783495277937418316),(1436,436900846203641888),(1437,1148544913740849353),(1438,544992186538844167),(1439,1121517267924459668),(1440,1148555359436914878),(1441,1148554809748152533),(1442,563003286044188704),(1444,9445881489759759958192),(1445,563003284902903825),(1446,12953534641),(1447,46734143463456),(1449,138544975421525),(1450,968391031363379333),(1451,574473094970082798742581878982),(1453,136903761068104),(1455,69827377872990),(1456,1153061709118619823),(1458,1026930671908175892),(1462,4612154448320548937801),(1463,1067478469435760772),(1468,722988418740655753939327975428),(1469,55531511914501),(1470,140204444541154),(1471,563017030878896181),(1472,1076486768202145926),(1473,1121515067961516216),(1474,53332622778385),(1475,9445746394416597770400),(1476,1035950524204638342),(1477,9187451443338951557268),(1478,9335178535360133865692),(1479,1153060609606852828),(1480,9445854479157984428201),(1481,140203236270257),(1482,68723436593188),(1483,1139547609419669688),(1487,1153058409308528856),(1488,4990042280206309504225034221305990),(1490,423386198426525717),(1493,140204444541157),(1496,1148555360443572417),(1497,1153058410180960440),(1498,9187550532977523703905),(1499,1139538264174731440),(1500,140204444524728),(1501,900776556631875669),(1503,9076770979996407218326),(1505,9408979023550479794357),(1506,55531511914569),(1507,53331481927712),(1508,4575283472122610548773),(1509,224855966539780),(1510,28413077566733106960474116),(1511,161084493905996),(1513,1031445275377049801),(1514,1153061709319971029),(1515,74357498236005666696560809),(1517,8449622216635707965641),(1519,9445795942809799827632),(1520,436899747497435168),(1521,563003285842878496),(1522,9445746397715736633504),(1523,9445746397715669524640),(1524,136902151184424),(1525,139103322218702),(1526,1121520017173192864),(1527,9003002018649834406021),(1528,9187469459386929922181),(1529,69827377668161),(1530,6510313552),(1531,3557031958),(1532,6509994006),(1533,53330676203540),(1535,1153061707239112879),(1536,9445746397716005183689),(1539,626467785877943291241995747504),(1540,9408884439714182586569),(1541,9445881514501254799550),(1542,1153061707440578750),(1547,8449581680390569533588),(1548,1153061708313141438),(1550,8389304373),(1553,1148557009711013988),(1554,40134322061329),(1555,9076770979996205965462),(1557,1148554810553467081),(1560,9335174021313602404500),(1561,53332018733109),(1562,1153058410180960472),(1565,9408852906269715611783),(1566,9076798002144061571207),(1567,1121518367436087431),(1568,9076838537839242788999),(1569,1121530463204942039),(1570,75264192600716641195188359),(1571,9076770979996205637767),(1573,140204444541112),(1574,27204041026120539168907296),(1575,1139528917520589001),(1576,1130525566757953671),(1577,8389140542),(1578,123709488177287),(1579,9445881507353758081184),(1581,574473699433001609407595872390),(1582,240189082819664412156067389472),(1583,22542136016913),(1584,900811744359817348),(1585,77380661308244735987212496),(1587,9445804952206936891567),(1588,8449581680389965119635),(1589,9408852908469007302810),(1591,9408852909568317587616),(1593,9445854480257496055989),(1594,9187519006129790722216),(1595,563003285440045109),(1596,9445854497302006735029),(1597,9445881511201511907504),(1599,1031442526463713481),(1601,53330676531260),(1602,9445881511201579065520),(1603,4990042282019735149658621567631494),(1604,9076798003793396162710),(1606,70126147096801536703266948),(1607,125907236135081),(1609,140204712960220),(1612,1139547610426384585),(1613,1099004218327802025),(1614,563003284097843253),(1615,42540001948714023081895227262575886512),(1617,591805464962424588981524570308),(1618,125359158239381),(1620,139101174489277),(1624,563003285440069692),(1626,3136216737647807332357),(1627,563000534513369133),(1630,121504558719036),(1631,68725987065921),(1633,9076838540038467322057),(1635,1148544913942175945),(1636,9445881522748867059900),(1637,9002961468658854166676),(1639,1031442526463664276),(1642,1153061705090981983),(1643,9408961009155393257656),(1644,1112516666678870180),(1645,572025879535558743),(1646,1148554809747972277),(1647,68725986951200),(1648,455616642962588512647180361801),(1650,1342316552),(1651,8449599694789079015572),(1652,9408961001456731234497),(1653,1148557009710751933),(1654,9445872507300859060397),(1658,53330676514864),(1659,954875284611965093),(1660,9445854497301805408425),(1661,9445881518899099844731),(1668,468430988847120391),(1670,9445872504002324045969),(1672,1139547611432681641),(1673,7896071205259382882324),(1675,40134926057492),(1678,2751627281),(1679,56630687899667),(1682,4058752127208774099017),(1684,9445746397716005167305),(1685,25390246441303524990058502),(1689,1134986277444886544),(1690,1148555359436914863),(1692,1148557009912447198),(1693,1139534415213011140),(1695,123709689569484),(1696,999917878961578119),(1697,1040455223477985427),(1700,4464566973385440542788),(1701,1022438075987951764),(1704,16712130662),(1706,126459139006569),(1708,1071984268623061157),(1717,454892702778335252),(1722,105565801316527),(1723,1783478785128718412),(1727,140203236565158),(1730,4026966052),(1731,1153061709118496958),(1732,954875284611965077),(1735,53330676531248),(1736,9187491977934352736390),(1738,468429893160902701),(1740,31131795439656287464644612),(1742,68726725238869),(1743,1153061708313141311),(1744,1112492474403037348),(1745,468414496642506788),(1746,8301994210404135673992),(1748,4612122914325050957877),(1749,69827377856572),(1753,4058752127208505663561),(1754,46733808074805),(1756,454910297112125460),(1757,454910297112125493),(1760,572024229798355023),(1761,454910296508039221),(1762,14905203422929881440260),(1763,68725584339012),(1764,563005484866117705),(1765,572013783632502857),(1767,1639370194458026028),(1768,2662693),(1769,4464575992130506661895),(1771,3837359658831538552840),(1772,31435797993689342836023328),(1773,1842033274382549031),(1774,563017030879060045),(1777,68726725271643),(1778,1153060608667254845),(1779,8389402718),(1781,1819524072808636460),(1782,9113790580479540109508),(1783,554003234286264358),(1784,941309501624582152),(1785,1008875041712513077),(1786,47831507435527),(1787,17249050720),(1788,314465485176818752197870370822),(1790,15089900570890291265540),(1791,572025878461669447),(1792,1099008066954502340),(1793,4362240008),(1795,69827377356839),(1796,68726725189692),(1798,9445804946159153053865),(1801,1148524020670898357),(1802,136901546721382),(1803,16912195669),(1804,633900564306683885594212892856),(1805,563009333223759925),(1806,563000534983155748),(1807,633902378433319108630298624204),(1808,1819489987679658030),(1809,1008905279020638229),(1810,1837528578062385196),(1811,37782953708079374922121269),(1812,906210194384796718875747663942),(1814,9445795938959898312873),(1815,16912146517),(1817,17593662578695),(1819,9445854485753913221192),(1821,140204444655847),(1830,123709689569486),(1831,15101280465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293e41d85671069 0x1f8a52fc3ed0aa9 0x1f9a532c7d90ada 0xaba533c077183a) (w 0x19cc51d42af861a 0x1dc7174a3b8d92 0x7fe14b81fe94d3 0x155247ac8f5131d)) (q (w 0x78c2ae4a6b9726 0x78e322861d132e 0x28d22aec3e10799 0x1b7463c49978356) (w 0x1a22536c59d146b 0x2042238c66508e2 0x6d42974a7180ee 0x1fb453487ee836b))) (q (q (w 0x15fc189854094f3 0x16b452e8a208627 0x310a2bfc6330dae 0x4c4094a5d8b1e) (w 0x136c4414a8780ee 0x29ce26d8a729107 0x24521d7c3af1bfd 0x2d7a078c0f101e6)) (q (w 0x154a079c3ad0756 0xd620edc1db03be 0x1dca0efc35b10ea 0x6ac2ed43ad89b2) (w 0x263c71683c90b7a 0x30d46d285950332 0x18bc45083ed08be 0x16562ce888b0c32)))) (q (q (q (w 0x28e23b9c59b1885 0xe5c2894875820a 0xe6c5ab450f8a1e 0x1ccc41a4a3986da) (w 0x10142568bda951b 0x2a5609387a49523 0x236636185cb11b1 0x2a8e33984eb0d65)) (q (w 0x2c72043c3a3010d 0xff429143a38d96 0xff620c841507f6 0x380a291c567163d) (w 0x1f0a553c061016a 0x39a3e1c8950dd2 0x30aa1afc0e106be 0x1b8421b4aab8c5e))) (q (q (w 0x2ad6263838a886f 0xd6a55bcddb0f15 0x1e1439b8849094e 0x34a2253c5c90f06) (w 0x1d340f247838d92 0x22545858d2b06be 0x2af62d28ddc83cb 0xbe617c872706b9)) (q (w 0xe0a191c323159d 0x6647164ac5913a 0x44610d81109597 0xe6c1d08acb13f5) (w 0x2b3626f850a9597 0x246a52ec62d14b9 0x2b3e3118c8d0042 0x2b66316858f1261))))) (q (q (q (q (w 0x1d1a56fc12319bd 0xf442814ae39672 0x2bde2628b3895cb 0x1a3a57cc86d1b55) (w 0x15e4383468f8c72 0x28ac3018b7895f7 0x2c060738db900b6 0x742583c4a317e9)) (q (w 0x16ec2814b0d804e 0x2c5e25182991623 0x264e4c9893f0ea9 0xb6c0ea81d90aa5) (w 0x1d8c27e455383b6 0x45c5a74763893e 0x2c5e0918b16963b 0x22d24c9c6471325))) (q (q (w 0x46c58044bb8976 0x2c9602081769603 0x183433b8c9b17ad 0x2a0420b46778a3a) (w 0xbb415182f0882f 0x1b5447542a38dba 0x2c9e106879891d7 0xf8435a81c50bed)) (q (w 0x12dc1c184e10ba2 0x1d642d68a21095e 0x19e43e047598cda 0xfb42c28a6a8cf3) (w 0x1c761f6871c94d7 0x25ca155c2ab0f81 0x2d438f438f871e 0x4c3f349738952)))) (q (q (q (w 0x14bc1c881e49653 0x1ea41c141e58a62 0x15ec48e45318f5a 0x173c50d47a98a3a) (w 0xaa410b82ee8b9f 0x289c20f824e842f 0x1b54477441f8c7a 0x24760098a7091df)) (q (w 0x1eba50dcbef0019 0x190c53689dd000a 0x9744008465085e 0x29a440b47af8dba) (w 0xb1c1514a6d9046 0x1f0412e86dd13e2 0xcec30788dc8547 0x5042c484851272))) (q (q (w 0x121632184630dbe 0x25322c4c2611245 0x7a44a146df85ea 0x156c1b589010cb2) (w 0x224417882f304e2 0x166c36e8261043a 0x1aac26387dc84e3 0x17cc2df8aa9056a)) (q (w 0xbc417982c7039e 0x2e0c22d86dd0b36 0x29b44be87da839f 0x2d3416182ed054a) (w 0x116c36e88ab039e 0x158453641cf9706 0xbce3ed897d0587 0x305c48d80290cb9)))))) (q (q (q (q (q (w 0x156e230859b061e 0x1f2c30b86190fc2 0x10a232ec2350dba 0x21746b580a50dbe) (w 0x223c3ad485d898e 0x7942d181270f2a 0x4fc28c856b0e4a 0x18bc207885d019a)) (q (w 0x1fa432e861908c2 0x166c36e8ce90f96 0x3544151827105e6 0xa8c17986dd0f96) (w 0x7963ee82710f56 0x17cc2fd81ef00e5 0x1ab444741ef85c2 0x1a142d181ef05de))) (q (q (w 0x126c33185570502 0x1a843ed87e70176 0x19543068b1483df 0x116c321859b0dba) (w 0x221c0f787e90596 0x195430788d7131a 0x190c2cd86dd08b6 0x1dc20e7c271039e)) (q (w 0x73c3d541ef89e2 0x73e151827103ca 0x1f620f2c5cb09f1 0xe8447e41cf839e) (w 0x2e2402189fa84e3 0x1fa2151c3ed11f6 0xb863ec859b19d2 0x145426e82a31471)))) (q (q (q (w 0xfb45f68a6b11ca 0x1b7431f87df16b6 0xb843ec87e90b36 0x4fc2e342e1839e) (w 0xbce1c4851485df 0x22424282710705 0x11f41f6859b0dba 0x2d4179408997da)) (q (w 0x9c628a84b30fb6 0x1f741388b870705 0x2fb428a847d0112 0x1b743ef8b5b07da) (w 0x1f640e782e10d42 0x4fc39287e28113 0x1eac36e84110cba 0xb9430a86970b46))) (q (q (w 0x1b742b088ab0f96 0x1ec20e7c62b110e 0x9c63da87b312d6 0x1f2c170c96b0fb5) (w 0x1b7447287df0dba 0x1ab4096879c85cb 0xb94406881b0176 0x195422d8a6d04e2)) (q (w 0x166c36e87cb11ca 0x190c3ee42718c5a 0x2744098880e85cb 0x156c53682e505c2) (w 0x9c430b86190c86 0x2243ec81cf046a 0x1f8417787e684e3 0x9c404487d9039e))))) (q (q (q (q (w 0xbbc3f041cf8f56 0x206c4ed880e84e3 0x1cc2f942e19336 0x23fc2de40738bf6) (w 0xb961f3836b0bbe 0x16245c8814105c1 0x1962170c6dd04c2 0x58e003806702c6)) (q (w 0xdac32c81371b09 0x26bc0f682810bf2 0x8ac2da816302ee 0x224410e859b046a) (w 0xbce13086dd10e6 0x17ec039836b01ed 0x16b41794073843a 0xb84536887300e6))) (q (q (w 0x16245c8859b0d42 0x1f640e782611122 0x1dc40c40f78dba 0xb86688887f1166) (w 0x209440c896b105d 0x166c1708a6d0282 0x1b742c482611722 0xe26033817685e7)) (q (w 0x58c5c4839d06e1 0x19640e5838d0b7a 0x8ac2fc81ed0712 0x16242cd821d05ca) (w 0x2ee431f86dd1122 0x2a6a0b1c2611896 0x2d220f6c2c51546 0xdac32c81ed0392)))) (q (q (q (w 0xbcc31f81630bf6 0x2e4444880f705c2 0x166c0e78261043a 0x3de11a86dd0fb2) (w 0x1b7445589db14d9 0x203a0b1c42f04ba 0x29b44fe8163126a 0x10bc12e86dd1156)) (q (w 0x58c4ed881882c7 0x3374455842f14da 0x58e36e859b04ba 0x122c40c8191101d) (w 0x18540b188d100ee 0x22ac4fe8cdd18f2 0x1f0412e86dd0b36 0x22407b87d9022e))) (q (q (w 0x230446a87ae8113 0x18c432587ff1186 0x1ab20b1c25d0dba 0x97450b879d016a) (w 0x26920e4c6dd101a 0x20340318a6d093a 0x7243d980730b46 0x27f466e881b104a)) (q (w 0x166c63988ab1706 0x18c45d9808902c6 0x1b7407b87c104ba 0x1a0c0d6842480c7) (w 0x12cc45740738916 0x3de19c836c8113 0x24820b1cae90941 0x6b6435829f0946))))))) (q (q (q (q (q (q (w 0x8e2c2833b0045 0x1da20e4c29f1b55 0x2ec4b241cf80ba 0x8ae26a8c0083db) (w 0x204a044c45d0111 0x1f02162c81f14d2 0x1cf415d42e19606 0xb960df823e8577)) (q (w 0x7b2179c29d1b56 0x7c006436b827e 0xe86543881e8713 0x38a208c5e91035) (w 0x247440e40d181a2 0xaee39182ba890b 0x4dc33b84050449 0x17343ed853d1386))) (q (q (w 0xa4c5da8c770bba 0x1b3c36d87e70fbe 0x97c13087c10fae 0x15f428e862d0c82) (w 0x1fa2112ca15173e 0x2ed42df86c319b6 0x2e7c2be851d0fbe 0x2e7c36d87e70fba)) (q (w 0xd1402389468943 0x11d4426858a868b 0xd04006809f0706 0x15f41128403068a) (w 0x266204fc6410a3a 0x15f428e809f0ef6 0x1f7c54287aa813f 0x1f6404f87db0db6)))) (q (q (q (w 0x8945cf84a118ea 0x12ea04fcb9f0d9e 0x1b4c67c8c79143a 0xb8c2be862d0c82) (w 0x150c50e8b8e844b 0x18b4320896308d2 0x1b3c17182250afa 0x238450e8876844b)) (q (w 0x190417182250d9e 0x1582112c57d0c5a 0x1582171c46108b6 0x8943ef845f08b2) (w 0x2d6a112c09f05c6 0x1f6c3eb87ab154e 0xd0604f87df08be 0xfe44f58a4d1369))) (q (q (w 0x117c3ed84590fba 0x18b404f82250fce 0x1f021a0c7df0682 0x1b6c4708345983a) (w 0x1f7c22f87db0682 0x1f9c04f857d0c82 0x31dc3eb4341844a 0x19044708cf90f82)) (q (w 0xd0411287e70afa 0x5546d487c088d3 0x1f5c4d6853d05ea 0x1f9c31686dd0bba) (w 0x14741a08bb5044a 0x11a63ed84690afa 0x1f7466d81e50fd1 0x27c23481e588aa))))) (q (q (q (q (w 0x2ed42df82250fce 0x11a62be851d0682 0xd042be851d0b55 0x8943f38bab0fd2) (w 0xe5436e85fa8943 0x26b40e1802d0636 0x269c3eb89550c5a 0x11543ed849b18ee)) (q (w 0x198c25087dd08b6 0x18b43e08bab0fd2 0xd0411287e7013e 0x70e234857d0a3a) (w 0x11543ec8a850fb5 0x1eac1a0809f08b6 0x6443f4431b88d2 0x1f5c0948b7d0323))) (q (q (w 0xc6c3ee851d0682 0x70c2be8641146a 0x126c0f287da8387 0x8943f3809f0386) (w 0x14741a08bb50b7e 0x3884473409f8afa 0xe0a0e1c6ef118e 0x116421841e5881a)) (q (w 0x18045bf42258da2 0xd061e28d908637 0x255c206c8cf16c9 0x1ca234c7e11292) (w 0x4fc53f8775014a 0x131c3b887e880e7 0xa5c39644a1897e 0xc6e18d823a8977)))) (q (q (q (w 0x1fcc3f687330fd5 0x25d424587ba89f3 0x1600287c08a87 0x263a2adcbf3101d) (w 0xd046c8837d07c2 0x310c06b43418db6 0x1c004863101af 0x242c180d68afb)) (q (w 0x1ccc0314009800e 0x35e3e0817904c6 0x1f022c4c62b0011 0x198c3ed857d1322) (w 0x1b6c44585890fce 0x1fa22bec6410b06 0x262be80091c76 0x1eaa024c0490681))) (q (q (w 0x35e130825d01ae 0x1eaa130c3f90819 0x98412f8341954e 0x24e45ad80d70fae) (w 0x1f843078bb3186a 0x222c3ed87dd013e 0x1f7c32085830db6 0x98412f804681af)) (q (w 0x27c61a89390092 0x160c36d888b0fb6 0x18c41a240498c82 0x1b6c44587db0092) (w 0x1263f386410b06 0x27ac4fe86310819 0x1f6c1fc809f0092 0x19042c186db1116)))))) (q (q (q (q (q (w 0x222c3ee856101ae 0x19043ef85830db6 0x183c62288de8093 0x160c00480491886) (w 0x1bd462140098fbe 0x1f0414989828093 0x60c31887d70fd2 0x118c49c80630fce)) (q (w 0x222c3ed834d1932 0x19043ef85830db6 0x1f6c13087dc81af 0x2436d888b0092) (w 0x35c32087df0b06 0xd043eb4009813e 0x1f640048c7911c2 0x1b6c44587db01ae))) (q (q (w 0x2632087df0b06 0x12024c3690fb5 0x1f8402487e10e66 0x12600487db013e) (w 0x385446c8aa904c5 0x5e42c185470fd2 0x157a06bc009046a 0x249403083210ab2)) (q (w 0x35c04f87e10b06 0x2466d85bf0012 0xa4c2a1418381ae 0x2754496898c84c3) (w 0x8d40c183418fba 0x60e02481790b06 0x214c24787170e8d 0x131c4bb88c70a4e)))) (q (q (q (w 0x1c021a2c1290cc6 0xd143f48aef097e 0x27c00287e10252 0x60c3e08a350fae) (w 0x60e00486410b06 0x131c463885315c5 0x12fc65f43458a4e 0xd143f48aef06d3)) (q (w 0x28d41ff87d70252 0x160c32087c1000a 0x17fc04f87e10012 0x2dc49e43458306) (w 0x39c42988b71672 0x28443b5440d80c2 0x1b7420681270f2a 0x8e414082930fae))) (q (q (w 0x35c20083ff098e 0x4fc0c186070012 0xd041a2809f0fc2 0x8d402481790b06) (w 0x259c3ed4049868a 0xa3c51a862f0f82 0x1f842c186410dba 0x2402487ab013e)) (q (w 0xb6415c868081af 0x327211cc2930307 0x2dc05486ef1bd6 0x149c09488b70472) (w 0x126c52986888473 0x198c33d89d50fb6 0x2406b87d71c2a 0x32fa147c5470b06))))) (q (q (q (q (w 0xa3c3ee8341898e 0x1f5c00485471c2a 0x1cfc46c428f81ae 0x160c11c83458fd2) (w 0x1f04004809f0fc2 0x1243d5828f04be 0xd1211cc0d70fae 0x242c182390cc6)) (q (w 0x1eac147825f0f82 0x8e606b87d70092 0x67a1a2c36911c5 0x1e54017821f00d2) (w 0x140c25f83d7077e 0x2fbc3bd848b09fe 0x1f7422a8403068a 0x31dc3ed862f0472))) (q (q (w 0x4a4147825f0f82 0x1243d580d70fae 0x237a017c0090b06 0x28940064049807e) (w 0x12422586230816 0x13a454d8a7b0046 0x116c19d85830c82 0x8e01787d90fba)) (q (w 0x47c54d819314f5 0x196c3118409008e 0x8c22382b1088a 0x19043ee845b0676) (w 0x8e01787d90b06 0x11e0318cbf0fad 0x8c57787e9098e 0x22011c02f0012)))) (q (q (q (w 0xbc01184bf008e 0x16412f80bc8047 0x43c04f842f0ac2 0x27fc17186410b06) (w 0x1f82017c0230fce 0x2417187d9120a 0x1f7422a87db013e 0x8c3f389ff005e)) (q (w 0x8e4e687948013 0x20da017cc250f29 0x30c12b4047932a 0x11542114049845e) (w 0x302a02cc62f0806 0x384c4ec409f8bae 0x1aec4bf40bd93be 0x3143c98cca81af))) (q (q (w 0xa643f7411f957e 0x1fb403b87ee8327 0x47424e81628473 0x79611881e482c7) (w 0x1a1a118c0630fd5 0x21d4359428f853e 0x184430684dd17ce 0xc7c003870885c7)) (q (w 0x142c6518a391596 0xb8c27283ed0dce 0x2d6c47289310c1a 0x222c27a80090fb2) (w 0x1b1471b86c50c7e 0x138c2ed42e38b3a 0x2e246d281991c1a 0x109c34c88e91aea)))))))) (q (q (q (q (q (q (q (w 0x16cc18f4345896a 0x19c5c68b8f13f6 0xa8c1a58505000e 0x18641a283f50786) (w 0x249c32a86150c2e 0x27f42ce80090c56 0xa8e36d8463114e 0x23d42fd81e711e5)) (q (w 0x298c42c830d073a 0x1674004806713f6 0xa8c1f684630db6 0x216218fc2e300c6) (w 0xdb40cc8bdf073a 0x2418f8b8914c6 0x1b6c62189fd07da 0x28b218fc4630b3a))) (q (q (w 0xf245ab8a630332 0xd161f6837d0786 0x1b6c23189fd063e 0x16f45ef431f8b3a) (w 0x23cc1b4c1e70356 0xefe1f68b57131e 0x2f7c1ce84df1945 0x18b41df88f303ce)) (q (w 0x1b6c03182a3063e 0x118c2ce800905c6 0x6644fd43f587da 0x6661f685f911ea) (w 0x176c0f383f5193d 0xd1418f862d0332 0x118c36d859d0012 0x18c15183ed13fa)))) (q (q (q (w 0xda42ed431f85c6 0x2284033894f0332 0x165430c8b890786 0xc7c3178135131a) (w 0x2423189fd0546 0x18c36d859d05c6 0x97c3e341358fb2 0xb8c3f441998f82)) (q (w 0xefc565850a84bf 0x2436d87c707da 0x18b4151c4630b42 0x102c0698448863f) (w 0x122c09b89a6868b 0x2394285823f0c2e 0xc7c36d83ed0546 0xb8c3f386630526))) (q (q (w 0x1f6423185a1026a 0x158218fc0bb04be 0x168436886550c86 0x1f6418f84630c56) (w 0x1b443a88238863f 0x122c68942398c56 0xfb4151850b14ba 0x2ec18f82390db6)) (q (w 0x5042d0813505c6 0x118c0cc87d908c6 0x1f5a0ccc7db0fb2 0x1b6c694848b0cfe) (w 0x1f640cc825f0282 0x12d46944141826a 0x6640a087e70da2 0x2bc209ac7d9026a))))) (q (q (q (q (w 0x2461f3830d0122 0x1f020a0c64313d9 0x18340f74199954a 0x8e612e89e283df) (w 0xd2a12ec4750845 0xe4c176425f928a 0x34c22342a385e2 0xc7e57c8dea85c7)) (q (w 0x23ba1b4c58514bd 0x319c358439387d2 0x13c44f443f58ba6 0x103614985568803) (w 0x111e1c084e70905 0x2aaa117c22f0f81 0x123c27f444988c2 0x11fe31c847e8897))) (q (q (w 0x24921dbc6d7076d 0x2cc0fc44838a96 0x92c0d041f98236 0x5343e041a1833e) (w 0x94612887c0829b 0x1f0212ac2550f81 0xaa43e0425384a6 0x95e12b87c08553)) (q (w 0x31a127c24f0f81 0x30c3e040c7846a 0x92612487c08187 0x1f02062c0c50f81) (w 0x18dc3e0424b8496 0x156631e87c089d3 0x1f022bec63b0f81 0x54c3e0425b84b6)))) (q (q (q (w 0x8b611687c082a7 0x1f02153c2a70f81 0x5643e0415582aa 0x98e11a826282b3) (w 0x1f020aec23502b9 0x1d0c3e0458390e2 0x162e48187c08b13 0x1f022cac9410f81)) (q (w 0x17143e045a1944e 0x16f643487c08b57 0x1f022e2cbc30f81 0x1bcc3e045cd93c6) (w 0x17a65aa87c08baf 0x1f021b0c3610f81 0x33743e0460f9196 0x18de6d087c08c63))) (q (q (w 0x1f0231dc2351ae9 0x8d4711463d99c2 0x195635c87c08c83 0x1f0232cc7410f81) (w 0x22c43e0465d937a 0x193e32787c08cef 0x1f02134c2690f81 0xe643e0415b82b6)) (q (w 0x44e11a81128733 0x1f0233fc8850f81 0x23043e046818f02 0x1ac642687c08d0f) (w 0x1f0235cc8c90f81 0x8d450246c58f6e 0x1b9e11a88e88da7 0x1f02379c235159d)))))) (q (q (q (q (q (w 0x85c3e046f5946a 0x107e20f87c0842f 0x1f32024c0490f81 0x1ea43e04701846a) (w 0x8d611a84688e13 0x1f0205ec0bd0f81 0x47c3e0446990c2 0x8e611c87c0823f)) (q (w 0x6320d0c1a10f81 0x204a0c6c017002a 0xc4a391c8150012 0xebc1ad43138a3a) (w 0x32d411f472d81e6 0x12a438f473d8182 0x1cfe02f87688e3f 0x16bc2fd83950a7d))) (q (q (w 0x1d0605b89ee872b 0x1de3918077103d 0x1144201863904b9 0x7600e867884bb) (w 0xacc16482e703e1 0x191c38541af835e 0xace14384ba83e3 0xe92173c4e50f05)) (q (w 0x7c01283770bce 0x137c29285390226 0x100c450860b0d02 0x22422b83e50616) (w 0x2fbc4b48382804b 0xf2c29c811301fe 0x226012840308ae 0x44c432895d0705)))) (q (q (q (w 0x115c305861517de 0x143207fc0250806 0x3fc64440898112 0x254432838309aa) (w 0x9422b800b0cfe 0x115c3058a1a81ff 0x3fe07f8c550806 0xa0c2018c5506c1)) (q (w 0x137c07f808909be 0x1e34212408988ae 0x224213860b0a62 0x3fe22b80250806) (w 0x1354644809d0911 0x18341e580ff0706 0x9404484270c16 0x155a012c40308ae))) (q (q (w 0x2192044c0b3053e 0x12cc256838301a6 0x35041c4409d804a 0x3207fc42106de) (w 0xac420180ff10ce 0x9422b8c55066a 0xe0c26d83ed013a 0x9601284ad0966)) (q (w 0x27625784b71591 0x80424587770f35 0x6e40da40ff922a 0x19cc27386ae836b) (w 0x362412b42b18c8e 0x12342bf839b0c42 0xaac36b88b51442 0x4c2b043358afa))))) (q (q (q (q (w 0x1f9c1c4c42f06df 0x3e627d80f88737 0xe9617d8b311125 0xc342d785910a75) (w 0x3e607c8502861b 0x2e2c01481cb02b9 0x185c30c8cd9135a 0xf9659a8a1e8797)) (q (w 0x14fa257c7171175 0x1f5225dc59902aa 0x32a450344e78b22 0x17ca151c6d70546) (w 0x36ea0e2c9cf038a 0x4c41cc450d9502 0x12462488afc8733 0x97e281811704bd))) (q (q (w 0x1e7a292c7690f49 0x6b429245318ed2 0xe0c2588531009a 0xe5c1f683f107be) (w 0xc3c1b9836d009a 0x2c841c145258b22 0x14c663f830f189e 0xc3c059811d1221)) (q (w 0x104229cc48b0b22 0x4dc2e3457f896a 0x2b541a587190b33 0x14e42bf8525105a) (w 0x1426284810c8aff 0xf0c1e383c50bf2 0x57404b8383032a 0x840e580c70226)))) (q (q (q (w 0x186466c853b182e 0x164418786390c2e 0x253c2598a9107da 0xf0e370871c8397) (w 0x4cc60b801f00dd 0x2e241e185130de6 0x253c1f68591061e 0x1474661406f8dc2)) (q (w 0x14244e285128787 0x254052804d07da 0x2e240068c69012e 0x72c1e1834b078e) (w 0x15fc4a78a910966 0x1bcc60b41cb8a4a 0xf0e187806b003e 0x16442bf894f0396))) (q (q (w 0x198c2d1828e8397 0x218c30b882f0a76 0x100c1878639161e 0x6540ae428f804a) (w 0x12f42cc8af0832b 0x44c147857f88fa 0x20b466785910786 0x14e40e580250a62)) (q (w 0x333c04a828e8bcf 0xac40e4882e812b 0x14fc2d185df0bd6 0x11f404a800d0052) (w 0x20b42f383770cd6 0x72c66780250a62 0x2562c8830f0a72 0xac441f81c91081))))))) (q (q (q (q (q (q (w 0x168c2ef85eb131a 0xa427383770a7e 0x333c2c8830f003e 0x20ac4cd8840803f) (w 0x44c4948863107e 0x100c0128ccf003e 0x94298857e803f 0xcbc048815c8393)) (q (w 0x2bc42c88c2b0cb6 0x2440e4883e8123 0x19ac57883770042 0x7c23e8443097a) (w 0x18e4012833b0a62 0x2542928591061e 0x2542cc883e803f 0x35640ca85f48043))) (q (q (w 0x2a6c01483c518b6 0x2abc2d68755032e 0x164418780211642 0x7c04a88210a4a) (w 0x14244c085f88043 0x44c04b87f70236 0xf1460b800d00de 0xd941e183c715aa)) (q (w 0x2e241a5883f0c46 0x1c6457a891b18b6 0x14942c8830f0042 0x1f2a010c01f012a) (w 0xd3409a86db0796 0x17c2014c591061e 0xa456a85ad0d9e 0x316c1a58365078a)))) (q (q (q (w 0x149400f80210012 0x12f200fc591061e 0x188c033830d129e 0x1b4c60b8aaf0e02) (w 0x18e400f80070dce 0x31a003c591061e 0x109431184070fa6 0xc3c31c80070846)) (q (w 0xf7c07b40078b22 0x1ac4006401f8706 0x992010c30f000e 0x16f200fc01f07ce) (w 0x82014c6770c46 0x1c014830f003e 0x34743da40218b22 0xf3c12f806f8f3e))) (q (q (w 0x305c0528a910702 0x9941f884810916 0x3430b8c3d0a3a 0x11f435885910052) (w 0x101418780070d02 0x17bc0d040918042 0x10c02580910976 0x1ac4014800d04ca)) (q (w 0x1c0108405182e 0x432025c30f0b22 0xfc01e80e7022e 0x2940258373009a) (w 0x1a04240847d182e 0xa4010800d080a 0xc3c2c880070d62 0x5545fa806e807b))))) (q (q (q (q (w 0xf3c1f8803d1236 0x1a04052848b04ca 0x2a44202800d182e 0x1c35880290042) (w 0x1ef2003c591061e 0x6b43d2802198be 0x122c2028ce7014a 0xf3c1f88bf5023a)) (q (w 0xa61ef83e70706 0x29469984a30041 0x4740148a9b0d8a 0xf3c1878bf50916) (w 0x2bac673402187e2 0x188c02e84b1024e 0x14ec3d983830f3a 0x18e401085ad0026))) (q (q (w 0x1c2298591061e 0x861ef83e707e2 0x1ad41c685df1bd9 0xf3c58340298d96) (w 0x4c093879c807b 0x20429d404b952a 0x18e42d68af50976 0x12ea037c591061e)) (q (w 0x6c40e68bff0bd6 0x122401480ed0ff2 0x131c4218673111a 0x12fc03788230706) (w 0x148428185010916 0xf9c1e785910c72 0x84647817907be 0xfc401e804b061e)))) (q (q (q (w 0xe0a010c00708a6 0x843ef4029880a 0x11741f383df0052 0x1fc0d84021800e) (w 0x174427983cd0ca2 0x1c22e87de807b 0x16c40ac853e8097 0x17c41e488be80df)) (q (w 0x3f452a86bd1926 0x1fe2c8830f0b5a 0x1f9a040c7c90a7d 0x114c3ee8013035a) (w 0x1fa2048c0070096 0x12c22987dd046e 0x99a04ac0070916 0xa0412b825302aa))) (q (q (w 0x131426086550b76 0x223427f8503097e 0x12f204bc7d70252 0x19e4186827f01da) (w 0x1b0430a86170362 0x117431c838d0caa 0xc3c2c8806f000e 0x12fc6f340f78d96)) (q (w 0x25c16580f7021b 0x1f74010807f0fce 0x12c245841d08a6 0x1bc31c800708c2) (w 0x25418785910122 0x92c2f082ea80ff 0x185c66c86790a76 0xb2c1c686b50d82)))))) (q (q (q (q (q (w 0x2c5c3f487d70d96 0x12fc26284c1098e 0x1f9c03786391bce 0x120c66d40918026) (w 0x15bc02687e9030a 0x1eac3f18371007a 0x4dc0aa868d0672 0xfdc2038029001a)) (q (w 0x246c18686770c32 0x1bc0488d4b19ce 0x842c8830f0c72 0x1f7400987e700fe) (w 0x6b4025800708a6 0x114c3ee80130fce 0x1f92010c04b000e 0x1e003802108c2))) (q (q (w 0x863488a430b29 0x21a01ec2930635 0x19e400e820b00fa 0x29c1af401d825a) (w 0xc7c16c404b90f6 0x1fe23f838280fb 0x12ba043c6c91819 0x127c24781b907b2)) (q (w 0x2dfc094860905ba 0x2463318293122a 0x32fa04ac4c30895 0x19942818b170756) (w 0x18fc06b40978d12 0x3de1f9824c81af 0x28ec36489a10705 0xd2209ac57b0b96)))) (q (q (q (w 0x190c22c81410f5a 0x6560db82d88283 0x37ba0d0c0bf0581 0x30020dbcae103aa) (w 0x229400641b98daa 0x241c081408393 0x72e2e18a508283 0x5241fd82f7179d)) (q (w 0x7b420a84190036 0x1c5471241cd8176 0x38740af8e1b0292 0xa4c29084870bfe) (w 0x32da060c40d0182 0xa4c24380c10c02 0x2fc14882c08183 0x10641c3854c817f))) (q (q (w 0x7564a8825682bf 0xa4c70d8e271961 0x7040dd41ed8936 0x2e40558dc48377) (w 0x82e4e589cd167a 0x8de1ae83a91371 0x1062125ca2b028d 0x2d4580424d8d06)) (q (w 0x15e402a41fd83fa 0x94e25b88da80ab 0x1a9c3558479099d 0xa3e05a8ce484bf) (w 0xce019803b1371 0xee31a84b50639 0x70a186c6470801 0x1d241ab41c38782))))) (q (q (q (q (w 0xeca187c75d15da 0xc6e07985c1099a 0x1f6a18ecb530fb5 0x29a43ee431f893a) (w 0x70a1a4c7db065f 0x2a4c489435f9a12 0xacc57084d286cb 0x25439c837b00fa)) (q (w 0x1f6331812b1696 0x1eaa04ac1a30f55 0x5543d5412b843a 0x68e24e87fc82ab) (w 0x1eaa10eca130f55 0x329400f43718b3a 0x24043d5401f8962 0x11cc30e893a86e7))) (q (q (w 0x8640e8437789da 0x8661da82bc83a3 0xb640fc81d70f21 0x39c07082dd0062) (w 0x23aa0fcc0b30522 0x94a15ec3ed0b22 0xdbc3ee42538daa 0x35dc025837a85bb)) (q (w 0xe063648c6286df 0x1b242c7863f1115 0xece238844a8753 0x1eaa1e0c59f0f55) (w 0x156402443c38bb2 0xd0e27783428093 0x1be203bc3a100ed 0x191c22343a188ba)))) (q (q (q (w 0x47e2ac811e878f 0x5ea06bc62b01ad 0x18cc50e417b8c7e 0xf3635f87588797) (w 0x2621f3c025180d 0x7640db40998136 0x6de2b38e288137 0x7120ecc6630c11)) (q (w 0x1a4c01041c58d7a 0x6ae0d581ae8043 0xc6a0d7c573046d 0x15cc17c4237865a) (w 0xc6e202895c85f3 0x150a05cc0b90319 0x84c3d5407380e6 0x84e10a87aa831b))) (q (q (w 0x1eaa0a7c14f0f55 0x81c3d5414d829a 0x8562cb87aa840f 0x1eaa196c5930f55) (w 0x161c3d543f18b02 0x10162c687aa8803 0x1eaa12dc25b0f55 0x8243d5421f843e)) (q (w 0x63e0c787aa8413 0x1eaa034c0690f55 0x19c3d5406580ca 0x54e0a987aa80cf) (w 0x1eaa0b7c16f0f55 0x5cc3d5417182e2 0x5460a887aa82e7 0x1eaa0abc1570f55))))))))) (q (q (q (q (q (q (q (q (w 0x22e43d5406b80d6 0x6760ce87aa880f 0x1eaa0cdc19b0f55 0x5e40ba419f833e) (w 0x5860bc816082eb 0x88a0aec17902b9 0x5e4133422382f2 0x5e60bc826284cf)) (q (w 0x15020b1c0b502c5 0x51a131c57d02aa 0x26a438a80bb000a 0xdec1d281bb16f6) (w 0x371c55d8cb10936 0x5d21d2c5730a42 0xcb4131417583d2 0xf541268dc283d3))) (q (q (w 0x155a126c0bb05f6 0xbcc15d440d8916 0xdc45f483b8884b 0x18fc66b43b98dba) (w 0x70e44a81c28887 0x111e16589710ded 0x2c42101cae10405 0xa6428183ab08e2)) (q (w 0x1e2a225c4a309fe 0xec40db83ff1bfa 0x24f2238cd1f064e 0x22a23ccdcb0aee) (w 0x1a603a818d00d2 0x7e203ac55904ad 0x22e0598291041e 0x1bc4377418d8236)))) (q (q (q (w 0xcb42fa40ab8156 0x1fbc44387ea83f3 0xbaa107c0630ff2 0x8240d8425784b6) (w 0x5041c1447d8426 0x1b6c2878a0f17ce 0x1164441447f88b2 0x120e26f880c8903)) (q (w 0xc562d783150a7d 0x1da243c74d03bd 0x1de21781970026 0x8a46cc803702d9) (w 0x4fc6b588d301c6 0x2c220cbc91700c2 0x12262ba886f0dda 0x157a130c57504c1))) (q (q (w 0x5da19fc33f02e6 0x2e845df4177988e 0x14740ab8998895f 0x2fbc089415787e2) (w 0x12ee18b8988896f 0x2e5c25ec17906e1 0x100c25744d3924e 0xfc0218bbe895f)) (q (w 0x10e0038800807f 0x602273c57512bd 0xdc408741818516 0x13b61b88442821f) (w 0x1e420e5c2b90395 0x1b8a001c0030152 0x1a9c43c8b5f0a9e 0x2a6331851913ee))))) (q (q (q (q (w 0x10a06ec4c701b9 0x10e41484990ada 0x33aa02ec05d051d 0xb2c12b44998c8e) (w 0x16541cb83f489e7 0x19b42d98cc90d2a 0x174c158439789d2 0x191c1cb85950706)) (q (w 0x53c0cf43f5927e 0x1d843518bc8829f 0xcfa284c51907aa 0x45219fc3c10b96) (w 0x19d40f880ef008a 0x2c6c1658aa301aa 0x2e323800b0ece 0x111a022c2b10705))) (q (q (w 0xeea06ac0cb1636 0x274c1c18c7b08da 0x172c20083a30562 0x2912077ca6d0256) (w 0x66a08aca4f000e 0xb840b7841d007e 0x1884116800d0d32 0x18dc1278251018a)) (q (w 0x18d4155825b0092 0x5c4249403f8256 0x2edc67b419b8802 0x187423e853b1392) (w 0x16b445a8b8f04ea 0x17da127c32d0c66 0x88e2ed8ced0446 0x2c8a13ac0bb07b9)))) (q (q (q (w 0x10641fd86a30376 0x27cc28c8dc307aa 0x2ec13a87f312f6 0x6ee3f5856d0cf6) (w 0x1f842d18de51b85 0x8d63ec8275046a 0x7320fbc1f71391 0x7361608bc50536)) (q (w 0x17ea016c02d02b9 0x57619685b10426 0x102402f81250201 0xfa41f983830f4a) (w 0xd72092c3e1079e 0x142419e86ff0496 0x25645bd874f037e 0x202441a86b71126))) (q (q (w 0xcb40aa853e8497 0x137461d8c8684eb 0xcac51f42e18c8e 0x2aec35184130066) (w 0x15b44bd87f30a32 0xd8c23840338fd6 0x9cc5b6828506b6 0x9ce28c856d064e)) (q (w 0x28fc43c8ab7036d 0x78e4c381e2836f 0x205a142c5cb0aaa 0x4cc05e435b951a) (w 0x85e0998216817b 0xa0c35a83c505c1 0xb8626e840308a2 0x1f821aec1730339)))))) (q (q (q (q (q (w 0x9363ed87e3049a 0x9c545828103a1 0x5442d8853f05ea 0x1f6c05d824d065a) (w 0x1c60b78070804f 0x74625684d70a21 0x4ac1d189d31a7d 0xeee2e58a3b0802)) (q (w 0xf161f485b70bed 0xf7622881311145 0x181c1ff87411799 0xeb41104409908a) (w 0x5442d8868e8443 0x7443c38512883b 0x74622e83a107da 0x1e52223c45d17c9))) (q (q (w 0x124e3ed80b518be 0x135e29982210a25 0x143e3ed806d0fb9 0x187c6288b810889) (w 0x144632386b30d6a 0x1f82284ca9f0a11 0xc743f380c103da 0xcb407d40c18fb2)) (q (w 0xbec28440fb8d7a 0x168c17a827483db 0x144e1cb83828a13 0x1af4323893f078e) (w 0x1bec0f684848a4b 0x207c3ff812901f6 0x11b433d8c330a4a 0x3040f6c06d0c96)))) (q (q (q (w 0x367428487e08183 0x1b413e8dc91b8e 0x140c27f83ab0276 0x4a43ec86a10936) (w 0x177456e413b8fce 0x1bc30e830d111a 0xcb4278826304ea 0x7b4060813a84c7)) (q (w 0x243404b40c194ca 0x1a7c5f040978946 0x247428c8dd90762 0xc9c35080fb15ee) (w 0x22c29240fb8ada 0x25c40b413b8252 0x4a4325846d0276 0x13dc1ab40978182))) (q (q (w 0xacc3a48db31622 0xec41bd875d094e 0x205c2a987c517c6 0xc9c68f80fb15ee) (w 0x15b40948097101a 0x1a8406087fd1026 0xb3204bc7df0fae 0x3063f3847b056a)) (q (w 0x2faa07dc3930705 0x30404b413b80f6 0x291409d824e8183 0x191c04b86c90316) (w 0x29a406087dc8277 0x16d45f5869a8183 0x23b20f6c6c9127e 0x174c1c181b104f2))))) (q (q (q (q (w 0x106c49f825303da 0xcb412241ed88f6 0x2ec6da824d05ea 0x3063ec80c10526) (w 0xe0a122c1990fcd 0x93636480871546 0x1d84137820b0f49 0x92c41a86b70916)) (q (w 0x191c26e812502ba 0x2024364830d0366 0x25c09d81991076 0x294c38f41258182) (w 0xe0c1f08c848277 0x1b241968155072a 0x16c458682628417 0x104a125c14d0426))) (q (q (w 0x1a8c34181b70656 0x2524425851907aa 0xa1c186824b0fc2 0x1f8c4b98281052e) (w 0x49406086c90d42 0x29644b940c1812e 0x2994092867b0182 0x5aa060c7db0692)) (q (w 0x2fac0dd412583ba 0x29e4364893f0332 0x92c019416b8fda 0xc344b984a90502) (w 0x1fd40b587f9183a 0x1b2406087ed14f2 0x13c42884033812e 0x192c23680978596)))) (q (q (q (w 0x33ea060c0330d96 0x5ae14086890596 0x1f9a0ddc49903d9 0x6ec26e86a9004e) (w 0x13ca013c0330182 0x4ac366824b8552 0x9c3ec426f8066 0x30426e86a904de)) (q (w 0x9e3ed832f0066 0x1f7a019ca690fb5 0x30cc3eb40c19866 0x37440a4426f8fbe) (w 0x12940df852b060e 0xf439e823f1516 0xf605d829312da 0xb020dfc93f17d5))) (q (q (w 0x300424581bf1356 0x9c0c680bb0d92 0x22a137c26f09ba 0x9bc40787ed0252) (w 0x205c245808884f3 0x115c1f68381037e 0x9be013826f04f2 0x30cc208803d1059)) (q (w 0x9e61378027069a 0x20741e6803d14d9 0xb14534850f0ace 0x9bc013834d04f2) (w 0xf63ed826f14f2 0x752137c29912e5 0x14fc29e82f50c4a 0x2d409d41d58afa))))))) (q (q (q (q (q (q (w 0x7562d181d48277 0x91213cc03d0331 0xf413c87d70276 0x4ee0c98e08807b) (w 0x2064e082f50101 0x67a01ec03d065d 0xf43ed419382ca 0x75614081d4807b)) (q (w 0xb2c1868aa31589 0xf0432386cb18f6 0xd2401e812b004e 0x2ffc4e986e4804f) (w 0x31ec33c82c90ba6 0x1f9a01ec2ab0d96 0x2a2449b42799be6 0x191435087e70d7a))) (q (q (w 0x1f5c6f980270b96 0x11cc7264287865e 0x1374514861d050a 0xcbc14bca3b0d92) (w 0xa1e0138401050e 0x1b2c15883770705 0x12fc49d42c18b96 0x126c34284fd0cc2)) (q (w 0xf3c2d182c114da 0xe8c2f989d306ce 0x1b2c2e584010fbe 0xb2614380270256) (w 0xb24166c6cd0775 0x26ea143c027050e 0xb2628e81550afa 0x24fc35e83970089)))) (q (q (q (w 0x6c41168254808b 0x5542be819b0056 0xae200851d0e12 0x1f8418c83d10749) (w 0x1f6418e82c91292 0x314a164c7d70fbe 0x2d1425f8b41056a 0xb240948b3b0c3a)) (q (w 0x1143f387d70fbe 0x9c32285cb0802 0x2c62022c42f050e 0x187469a42c98c8a) (w 0x32183c6450336 0x66c60481b103ca 0x5542be82af0626 0x1004322851d0e12))) (q (q (w 0x11419741e5867e 0x10044e982c0808b 0xabe09586cb0b96 0x126c345828109e5) (w 0x17142f980ef0b46 0x1b2c2e584010fbe 0x192c022825b0256 0x11614380270c8a)) (q (w 0x3be364807b0a25 0x82c0f2818f0055 0xae51d86451afe 0x17c42d18a690275) (w 0x28c1c186c907d2 0xa5c0778a6d0056 0x19142e584011476 0xb340228287004e))))) (q (q (q (q (w 0x9e3ed8027008a 0x296c164847d12f1 0x172c32284e50ca2 0xae3648a3b0802) (w 0x21f2022c16900a9 0x29c43d4055845a 0x1f5c55987e6814f 0x1f8c66387e081df)) (q (w 0x2ae4249413b8fb2 0x2a24365816b023a 0x191c01386a10fae 0x24fc1cb8aac82d3) (w 0x5ae32386bd1626 0x361c1b4858503c5 0x63e1f686c90b96 0x5d20b4c49b02d1))) (q (q (w 0x1a120bacd7f0a6e 0x3ea0f1c6890382 0x191c364807b0162 0x19cc1c1407b89ba) (w 0x191c36480870d66 0x13e41fa40b189ba 0x6fc0f68c931802 0x1f9c26e86c90376)) (q (w 0x6ee60e80fb804e 0x796013856f0fc5 0x306060816b0fcd 0xad43f386290db1) (w 0x30613787df0182 0x1f7c060816901dd 0x1f7c61980048183 0x5a6060806d004e)))) (q (q (q (w 0x1b40138c1d0009 0x3040b480ef0fbe 0x3be0f280c18a1e 0x15d42bc85470275) (w 0x29a409dc7dd004e 0x1f9a060c0c101de 0x1f7406086471846 0x1d5c12240ef94d2)) (q (w 0x3be28780ef004e 0x30453480fb0fb9 0x20c40df8c9281f7 0x15d409d883b058a) (w 0x9c07d80ef0ade 0x3be13780c114d2 0x3ee0138061051d 0x1f5c3548aa9042d))) (q (q (w 0x3ec3ca86c90d42 0x29a43ee84dd0376 0x124a07dc0ef0182 0x1f6462b81170266) (w 0x1f7401386c90fae 0x3ec0608a6901de 0xb2c60c40278fb6 0x267c0f840c18d96)) (q (w 0x1cc2077c32106a2 0x40400b800300be 0x9a001c3d114fa 0x67a00bc7e71326) (w 0x5a07dc155065a 0x4ee3ef81290896 0x1f7a0b4c18d0ff1 0x21e441a416b835a)))))) (q (q (q (q (q (w 0x22c3eb419f9076 0x6ee091844a8117 0x1fc2045c11b0115 0x6b43fc41bf8276) (w 0x9c4c981bf0276 0x2c06a8bf883cb 0x241c36580270d42 0x264c16586b30cc2)) (q (w 0x2e32386cb004e 0xac42df816b033d 0x22742228ac90642 0x2c1e08453000e) (w 0x4ac365838d0fbe 0x264c201864703ca 0x264c0b4400b804e 0x242c39740d5804e))) (q (q (w 0x75c001827d0e6a 0x327467a83b30f8a 0x1f643eb82930252 0x100c32386a1085e) (w 0x225c15780d5004e 0x19440d881b3004e 0x2c18385cb0c8e 0xc1403c40038fbe)) (q (w 0x227c3078361045e 0x17a461e84450a3e 0x191c229800b800e 0x3562ac89930806) (w 0x98c0fc85d108e9 0x78c2d181b70fe6 0x9f423786651bc6 0xf3c1e880ef043e)))) (q (q (q (w 0x2c1c6f38adb0f2e 0x4742518121178e 0x4ec3fa87f90fd6 0x264c350842f037e) (w 0x3be001802701aa 0x4ac365824b0719 0xe001864701de 0x1f9c077c1bb0fad)) (q (w 0x9c4c98003055e 0x6b408a40038fbe 0xc01380431326 0xc09d8038822b) (w 0xe608a802701aa 0x96c04b82a9083d 0x55401c86cb071a 0x9c08a80d50316))) (q (q (w 0xe600185650c8e 0x19440d8841d14dd 0xc18385cb0c8e 0xe0138039112e) (w 0xa5a01cc10505c1 0x1d7c47880390802 0x191c00186c9004a 0x18e425d4003804e)) (q (w 0x25e33988f68073 0x9c4c9816b0fcd 0x456389814a81ab 0xaa455c81210f29) (w 0x3540778647071a 0x2a077c7d9002e 0x100c3238453112e 0x5c33d80ef0ab2))))) (q (q (q (q (w 0x2e3ef80d5004e 0x2bec08b83cf18dd 0x1144001806101ca 0xa0c190875f0196) (w 0x1f6401386470016 0x13c4013800b004a 0x2e24e88188007 0x1c4442480a11151)) (q (w 0x2e42648b370a1a 0xd4c20b401780a6 0x42a050c50107a2 0x39c37d842f002e) (w 0xff200bc0a10176 0x1bec00b800b15ca 0x2cc073805b00a6 0x2e3ec87db0006))) (q (q (w 0x1aaa00bc3e30705 0x2a050c6a5137e 0x604212400b823a 0x35e27880d681ab) (w 0x262077c371124d 0x2f4c04cc3830a3e 0x31c2578c27189e 0x4ee20181130dce)) (q (w 0x1f9418f845501dd 0x5a61f8853c8297 0x62e31682150cad 0x52e0a584a30fcd) (w 0x1c120cfc0b30605 0x67c5698453096e 0x108a0cfc6350806 0x1c22988330dbe)))) (q (q (q (w 0x2cc0cf88390606 0x52c24584030c6a 0x67e39d84a3107e 0x2942b284670a35) (w 0x6de3678b3f131a 0x20ec0db849d0e45 0x24251814b0916 0xb429d41b7833e)) (q (w 0xb65c7861d1392 0x6fe40b86df00b1 0x4ea0ebc58f124d 0x100c22a8b3f17e2) (w 0x4ee31586430012 0x187433880c90361 0x24242c78b8f0c76 0x1b3c443813b1022))) (q (q (w 0x1b9c08984ae83cb 0x115459f8bf1000e 0x79440b88350806 0x79616886430012) (w 0x221c09d82590345 0x122c0f281bf0916 0x6dc0cf84a30296 0x163c2d6802c8277)) (q (w 0x68a016c6cf0c56 0x103c18e8887034e 0x4ee0a5819f0276 0x50636d822b0281) (w 0xb40a5c733104d 0x2f4c1858098833f 0x44c06384af184e 0x2cfc5f8862f0dce)))))))) (q (q (q (q (q (q (q (w 0x24201805908aa 0x120c28540598c86 0x1b6c0a0838307d2 0x203c22c842f0902) (w 0x1874064409980b2 0x16d441386950b1e 0x221c400819f0e66 0xf12063c62b0d9e)) (q (w 0x19c40d885db0222 0x94c5c6863b0446 0x12041c185b307d2 0x1b4406b862b0012) (w 0x122c3f380c9844a 0x35e25487df05a2 0x1f7c22c80ef0fcd 0x122c04c84a901ae))) (q (q (w 0xfa456640998276 0x120436d81410706 0x26604c87e481af 0xe4c2188a730705) (w 0x4ee26f81138daa 0xfa41c18a3b078d 0x5061c08a7507da 0x67a0d1c8f9101d)) (q (w 0x13e41db81a3093a 0x249c107858f00b2 0x10bc33d888701de 0x30920cfc0990916) (w 0xc7440741a3824e 0x1660cf848b00b2 0x69e3f8849b0ff1 0x1b741b88be90cbd)))) (q (q (q (w 0xd6c24d814a836f 0x69c4998063036e 0x2640cf8059081e 0x12743f640598c86) (w 0x15c4233414b8fe2 0x127439188110166 0x83c0288455005a 0xedc21780990cf6)) (q (w 0x31c407402d8916 0x122c0a583c3005a 0x16422a86430132 0xc7470b880e805b) (w 0xb602c8455005a 0x1f92028c01b0611 0x55c006402d805a 0x16620186491882))) (q (q (w 0x97204cc6491881 0x3ba063c4d509b6 0x35a064c4590192 0x122c01687e508b2) (w 0x102c069844e805b 0x35e035814e81a7 0x52e145829d0dd5 0x1a141fd82f702fd)) (q (w 0xf720a7c4150832 0x31c089417f8dc2 0x4ea063c451096a 0xf9a09dc451096a) (w 0x1b542188bb71592 0x27451c419f88ae 0x59c04d8186813b 0xd1401c800c834f))))) (q (q (q (q (w 0x19044d44039987e 0x25b43fd41bf901e 0x2fa43e741e59032 0x242405d82ce83db) (w 0x7b407784550fda 0x266c3fc41f18c86 0x1fec32181ed03e2 0x7b43f8864303da)) (q (w 0x1f6a0f6c64314ba 0x27540f8c7e1132a 0x1f5c1b88be900c6 0x7b601687e503da) (w 0x7e60ce8b250129 0xdc45f481ef0885 0x7b63f281ed0fae 0x7b43f288f900c5))) (q (q (w 0x1f7c36e83dc83df 0x1f6c39987e0842f 0x163c10b80630447 0x88c52e87de842f) (w 0x85c36e898d00c6 0x7be0f687e503de 0x7bc3f588f903d9 0x32625a80c8842f)) (q (w 0x4fc06485c70fcd 0x1fc452e87f309f2 0x7b43f281ef042e 0x12fc05280388193) (w 0x1f9c14984ff0aae 0xe609484550c86 0x1f9a0f6c9191011 0x85e41781ef9232)))) (q (q (q (w 0x297422a80ef0072 0xa040d087da8073 0x7920d0c0391212 0x6843f38293122a) (w 0x1f9a01cc03905a2 0x5e44ea41a192da 0x79601c858f05a2 0x1ff201cc26b0071)) (q (w 0xe60f28039017e 0x297440782cf1211 0xe440786410342 0x1fa201cca5d03ca) (w 0x68622a80ef03de 0x200c3fe80bb109d 0xe40d0812903e2 0x202c023881883cb))) (q (q (w 0xe40d081e5008f 0x79613c87da8343 0x18bc0778c43042d 0x20020f7c37108aa) (w 0x3bc22c8827037e 0x3be0d081ef0072 0x3bc3f38919008d 0x11e01c81a103de)) (q (w 0x1f9422a82d109a5 0x9640f640ef8192 0xb43f2804701de 0x96440540ef8192) (w 0xb43f2804701de 0xe411140ef8192 0x324077802d008e 0xdac3fe41a18fca)))))) (q (q (q (q (q (w 0x11c01c81a11006 0x324077802d0fca 0x2d0c25e88d48073 0x1f6a023c6c305a2) (w 0x32401c8047017e 0x83a016c7e5005a 0x18c3fd842f1336 0xe601687e5069a)) (q (w 0x1fb42178c1d041d 0x1fc41a68063004a 0xb41a680630072 0x35a01cc18d0fca) (w 0x5dc0bc800d0426 0x13c42268b61068a 0x18c3218009061a 0x166c361865f069a))) (q (q (w 0x116c61586110c1a 0xb63f2802d0072 0x2f2a01cc0b31a2d 0xe62e38039027a) (w 0x132c423838b0575 0x147431c8168808f 0x212425c89b2817f 0x2f8c2628d7706f6)) (q (w 0x117426b40c98252 0x39a06bc6e107da 0x2cc09484c712de 0x322077c5e3019a) (w 0xa440c140c98f8a 0x15e02b86ee827b 0x292a0b4c57113f1 0x5de17682f1040e)))) (q (q (q (w 0x1f8a076c0ed0361 0x32a450c41838012 0x6420bbcbe902ee 0x19c00641918946) (w 0xb43ee406b80d6 0x5de09681768343 0x1f5c0bb81a30f29 0x2cc3f287e70fbe)) (q (w 0x6fe367843e82ef 0x1f5a0bbc7e502ee 0x1f940bb81ed80c6 0x2e3c42d864c82ef) (w 0x222c25a86150c32 0x1f6c0f7c53508be 0xdc40df81770fce 0x12846f341778fca))) (q (q (w 0x6841dc86150fbe 0x1f5c01687e5069a 0x5de0bb87e503da 0x1f940db845f0fb5) (w 0x6820bbc1770fae 0x27220bbc17714d2 0x5da0dbcb8f0c3a 0x3be0d087df01de)) (q (w 0x2cc3b780cf0279 0x3bc3ec80070fc2 0x5dc3ef81290342 0x25fc2e888be81df) (w 0x3f431f862f1a72 0x3bc5ea87e8827b 0x3be3f287db0fce 0x5dc094894b0341))))) (q (q (q (q (w 0x33406780c8837f 0x684059812917f6 0x18fc3e587d902ee 0x32fc3f281bf0fd2) (w 0x5dc3ef87db01de 0x1f941b881ee8193 0x1454097802281df 0x136418d40238166)) (q (w 0x8c37383e90706 0x2464245842712c2 0x22842068a028047 0x2cc01187d907da) (w 0x5dc07787e70526 0x186431789310fd2 0x117c1b8888b0c2a 0x299c06487db0fca))) (q (q (w 0x6443ef40238342 0x1b3c36d87e70d86 0x3263f281a10046 0x5dc06481290fbd) (w 0x8e3f280230db6 0x8a064c1830fc9 0x7b408e80b3121e 0x282c1c140ef8fca)) (q (w 0x117c42f83ad0442 0x5dc13b87da82ef 0x8c3ef80610602 0x5da0c1c7e50dba) (w 0x37e44224191822e 0x291c0be8df5019a 0x6443ed83f90176 0x1f5c3ef86dd0306)))) (q (q (q (w 0x1f940d080230192 0x27f43f8418381de 0x60c03187eb02f2 0x3be01187e501de) (w 0x1f6a0c1c02304b2 0x6fe53487e70a6a 0x4fc2b588a906bd 0x1f643ed80070fc2)) (q (w 0x3240d0812914d2 0x7be01180ef0306 0x1f7c0f8c9fd0fb1 0xb440bc818303de) (w 0x3be3f2802301de 0x60e3f380fd0585 0x187428b842b0d8d 0xe0c23a87d083df))) (q (q (w 0x60c2b881ef04e2 0x1b7431f8aa30706 0x3bc3f48a3d1552 0xb43f281a10046) (w 0x119456c82228307 0x3243eb87e90306 0x8c3f2802d09ea 0x5da0c1c34d01de)) (q (w 0x7be36e87df0602 0x2ec4126861d0fa1 0x88c0be82f51552 0x1f7c3f4863f03de) (w 0x1f940c180c90fae 0x96401180ef0342 0x1f940f680c98046 0x202c00388368307))))))) (q (q (q (q (w 0x2ee445588028343 0x110a0d0c1a10d86 0x18bc3f487d90b36 0x324031817901de) (w 0x792077c0230fca 0x3bc0c1802d0ac2 0x324031817903e2 0x2152011c0230fca)) (q (w 0x2f2c243402d83b2 0x3be0ee85508193 0x277430b83370cbd 0xf3c497853e82f3) (w 0xc9c0ae81510b62 0x57636d835482a3 0x60e1b682650695 0x4065c284bf0201))) (q (q (w 0xa9415682c706c9 0x19243f141dd9432 0x32c1908bbe83cb 0x29417a80e31346) (w 0x1842288a491a76 0x1cfc3ca41ed8c92 0x1f8c05f87e083df 0x7c654e823a817f)) (q (w 0x322045c08b0fad 0x86452840c981b6 0x294206dc2bb108e 0xbcc4fb88bb03b6) (w 0x15b411b8dcb015a 0x2cc0118181064e 0x12c400b8d0c83b7 0x4b43b580d9058e)))) (q (q (w 0x40200bc6d70c6a 0x173a06cc12707ae 0x77452582df02e2 0x4ac36b83eb002e) (w 0x68c3ca808b0802 0x2cc011834d0016 0x1f7c3ee87e70fc6 0x7bc3dc808a8017)) (q (w 0x106200bc451096a 0x8d424583cb1292 0x37dc00b87db0176 0x13d43ee87e70fc6) (w 0x45c34d0016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17114521721),(2,1026874047126208553),(3,15369674953),(4,2040039),(5,67704421150363959643512872),(8,32987496529925),(9,139102516093015),(11,9335065929424986251317),(14,8154397735417671721012),(15,5132024102819027185515281339555975),(16,76473118375285377283366964),(17,983093),(18,123709488275657),(19,17114497145),(20,117112150016204),(21,140203236532264),(22,2576175524320841905651567187623942),(23,79169736409108),(25,1736791),(26,8486529200182671515712),(28,15089999650081489723433),(29,633901773084934052332917293244),(30,77077581195012451778035764),(31,633901772605264650573267238952),(33,8486511197329034125408),(34,4464575976734726627335),(35,38388006868658302826790956),(36,959370085729984564),(37,1842190506491453472),(40,11953940565911115702309),(42,74357940935341591244529716),(43,1823967745830625286),(44,69823915691447922885541928),(46,5704589329),(49,16711688264),(50,79723788034088),(51,110510113611816),(52,7674624745369370665000),(53,110510717607976),(54,66527433515093),(55,1044961020786090036),(56,60452748093337568881442856),(57,534854476883351222128501760041),(58,7859159749997756579892),(59,1139477233024032821),(60,623995532539951399431013286036),(61,1148557008301654231),(62,4686035998007196393489),(63,1040457422635442382),(64,70126146885093315647807548),(65,9335174028461703037104),(66,53332018872340),(67,140202833731774),(68,8389361717),(69,37480537790235281893793832),(72,572025878662881333),(74,8560118009300698333224),(75,631425289133708760781122289812),(76,1040453574143393927),(77,572014334193311791),(78,42041541450294679814041758599604732105),(79,9445881510652964102334),(80,38387453479834795056046100),(81,9408974512256620175567),(83,1787976883573620757),(84,2576175536109455283082613892792364),(85,1824008432324231172),(86,4686036001855420047430),(87,50583239565331),(88,1148541614467678398),(92,46732801024005),(94,77380661308229890432180276),(95,8707822559678337679400),(96,140203706294465),(97,117107988783156),(98,117107988668468),(99,1139536614907371733),(100,2109618213084866758569318961815556),(104,10256777025546788864006),(105,1108007568553853075),(106,38388006747047918009958420),(107,1013427027637182624),(108,609131486839312320218980818952),(109,38388006918185253941395500),(110,572013784035155975),(111,609133602644441523640219107336),(118,120408201592987),(119,4095645615356193062959),(120,69827377242133),(121,69827377635407),(123,1153045214564941969),(124,29319956421402261364883476),(125,8449401510561984184360),(126,140204712829133),(127,37388898624462873900033584762167197737),(133,3173168776439746789396),(134,14966300769),(135,1139547611432681512),(136,12483698833),(137,9335065933273747882199),(138,14905419600110310170628),(143,8117540287062052216884),(144,68725986893841),(146,4095438417333848432646),(149,12953460776),(154,1148544913942257870),(157,139103322169557),(158,9445881522749202743509),(160,1148541614803321047),(162,3837377684773577949189),(165,1783494176009527342),(166,95118829191208),(167,2535603288052584509904627901497364),(168,5192871331930442259796065214079016),(169,90718635196456),(170,125905154768936),(171,1040457422299242536),(172,125905692565556),(173,8560320691626237272116),(174,1139547610292166869),(175,3394583760066339667988),(176,1026915284114505769),(177,6778789973),(180,3800452665382795550758),(181,15033409589),(182,257522357292554423749882986500),(183,96218475716648),(185,127004801294376),(186,1148544913941979177),(187,1153058408905744544),(188,77380587629361430148063416),(189,1148557009912078520),(190,463918595274473513),(191,123709488275649),(192,68723436593172),(193,574473699433001613256558190788),(196,37783433336910249849921544),(197,9445854497301805334568),(198,532533),(199,1148544913673625790),(200,1153058408905744417),(201,8560081973904729767975),(202,35738289020960),(203,31435797881075160681095188),(204,140204712845364),(205,1108012517094187048),(206,8560118009300832780328),(207,9335097460120071250096),(208,9187437916591512911944),(210,40136536825876),(211,4685941425711475925000),(212,4021840617514879008812),(213,631425591143681117470288257166),(214,8389402677),(215,36573732668494825799581704),(218,468429893160804397),(219,9445872504003733717156),(220,9335065933273747873993),(221,8389402689),(222,88859885128368867581952006),(223,1121520014622425175),(225,38386604798996417347846162),(226,77078356160950272977076413),(227,1076416942569087049),(228,8191327264457543008388),(229,572025879065534511),(230,27808430148949908308426772),(231,3557105681),(232,9445881507353623863456),(233,38386604799000265638330372),(234,574473395282612384192801513524),(235,1139547610292093143),(236,572025876515356719),(237,4686036001306335322165),(238,1153060605781278865),(239,802216581217963555740656402436),(240,314474553411805514266443366432),(241,68727664771117),(242,16577650790),(244,1031448572635545640),(245,6174711876),(246,626467483646488388129088151593),(247,9664274485),(248,563009331076177940),(251,9445872504003733455012),(252,70126183868681498664402984),(254,31435797935129352936628264),(255,68723839180817),(256,68723839148049),(257,38387896039554180803002384),(258,2361444477154332344336),(260,11879702568),(261,77077470622648143599534120),(262,139103590424753),(264,127008962699471),(266,136904835899432),(270,9187586560124268249128),(271,11879456808),(272,77379554494590914934702240),(273,1026937268172398633),(278,12550823988),(279,12013690932),(280,136902620020800),(281,213856219611140),(282,77380587498739440378617909),(284,1148554807130456116),(288,40134926139414),(289,6308945939),(291,7379269639968649650217),(292,103916265185332),(295,633901773121827542679292543016),(296,9002857885867223318580),(298,9002839868169239298100),(299,77378373754336014173110312),(301,106115287646248),(303,105785695184723516353790014),(304,534854476883409767271974215721),(307,136352328261673),(308,1153060607593242676),(310,1143967637505220673),(311,8389304385),(313,38085775548871432930517065),(314,1062975419294580776),(317,9076897086833086128283),(322,77380661425344924375326928),(327,5704392712),(330,35737148137504),(337,139101174431904),(339,139100906020916),(340,106115557072948),(341,139101174472756),(345,1842040971433844782),(349,288265014660677676),(350,1139541562978214089),(351,468430992672219143),(353,14363033724),(355,12953575596),(363,2109620688057955812204622354128902),(366,16980295801),(369,999917878962077843),(370,490925348289355796),(371,1148541614803296457),(375,68726255165481),(377,572025875709927444),(380,4612231009512804917256),(382,9445854496202495033446),(384,12953329760),(390,140754602877100),(391,17281992423875962987930555386316767248),(394,1044961021927202980),(398,138552692973661),(399,14227873885),(401,3837359664329499680776),(404,17593729712135),(406,15638241320),(407,1753173),(408,9335174023512558469304),(410,9335083942172886859828),(414,468429892288651341),(416,572025878663061569),(417,118761685901447),(419,9408879935014238273736),(420,1753300),(430,70126220762169645412180008),(433,468430991934496847),(439,240189082930385410094683988000),(440,16712015912),(441,7416460413525533196328),(445,224306412503116),(447,9445872496856035664072),(450,257517522770011703888121495556),(452,16979533911),(453,69827377741871),(455,68727664648261),(460,123708011642932),(461,8322490455),(463,216057591799814),(464,9445746392767196111008),(468,1148554809546907861),(471,69827377619015),(472,311992023466418580665611681865),(478,2751725573),(479,348491351827648851485557013734021811241161),(480,15638011944),(485,9335092958719869878472),(492,572025876515348512),(498,67294743462145358904603691075447914528),(503,9445881507353825190033),(512,15638257704),(514,128108608430120),(515,136901613223976),(516,255044061059634071797563301929),(527,574473397238435683150463270964),(534,77380587570808037050065044),(539,123709488177345),(540,1139534415212912833),(541,9445746393866841956372),(542,1157562007659970644),(544,53332622876704),(547,9445746397715535306912),(548,140204444393673),(564,455599717226260582550557196340),(568,2555883222683184024679523463798788),(570,1031444175731146949),(571,563003284097703977),(572,172880558255048502744791195451181815185414),(574,12483698728),(575,1121520017173307552),(580,20106622167613720132766342092928729094),(582,1139536613296578748),(584,3579087227949844643884),(595,2555858464184223903072915336577042),(604,224853684822022),(616,4649011904371877331020),(627,4464566958540355608614),(628,16980549684),(630,1148554810553204776),(643,13503588686185123004494),(657,544994935452770372),(659,563017030409134125),(660,4612235515313066311749),(666,1139547610023633080),(674,1153061708313116883),(676,15053106167432971141196),(679,468430992672546863),(683,563000534983155732),(684,16443416628),(685,8265096177970259427393),(686,8781663611061588770958),(688,16980295892),(689,1148553160547639473),(702,16443547700),(705,134698496884788),(708,9445872477611964604468),(709,9002839868169843277876),(714,139100905914420),(720,1022420481855488052),(725,140204712501300),(732,1139547610023649464),(734,7969952822025367101492),(742,1148524020200898612),(747,959351393092788276),(754,572010484829118496),(756,968391031362986036),(777,1153060608666992819),(792,1148554809747972148),(795,1112492474402897972),(798,455599717853449881056681992244),(807,4787215711312250152694669764755508),(809,436900845800652817),(812,1148557008100360244),(814,611612505554079163135789662260),(815,1153058409375531192),(819,88859885128365020432375848),(823,139103724937380),(828,106115557081140),(830,141302344679488),(835,1121520016703365172),(845,1153060608667254972),(849,3837386691974577856580),(854,53329065574417),(859,9298185943824139460677),(860,959370087072161844),(864,140754602934447),(876,140204712960188),(884,218254266122244),(890,1121531562716307508),(894,118478567708927282362253318),(897,3186967),(899,468418346611163177),(900,127008962355252),(902,3350811),(904,3252517),(906,3350821),(907,572024229395554336),(909,3252519),(912,3350823),(914,486445391383175204),(915,563007134804615245),(916,30528771529027799841030148),(917,222105241501740),(918,4686036001855554265096),(923,216060075294796),(924,222657145061452),(927,4899381265),(930,30226134187202777844858884),(933,3318085),(937,3252551),(938,139103053717710),(942,217709342736460),(943,1148541614467752086),(945,563017030140936269),(948,3556909064),(949,1153027620231151761),(950,3318111),(953,1121530462735098057),(954,3984965149811403989012),(961,9408852909568586064073),(967,1026930674324283433),(972,1139536614907257008),(979,563009333156831302),(991,4612104896077579534380),(993,240188176125290674740726480900),(994,563003284903239712),(997,1153058410315030729),(1059,69827377741886),(1060,218257957208073),(1064,463922444504735766),(1066,18135842856281025699545094),(1067,4899127313),(1077,8389042226),(1078,59927746158624),(1079,544975690307805220),(1084,495453140528439366),(1085,1787976883573620754),(1088,1121522216397897912),(1091,139104932782281),(1092,468412297619251205),(1095,12953460752),(1098,47831507533831),(1099,1040453574143418569),(1100,1139534415213011077),(1101,29140346839060),(1104,9003024534998502449353),(1106,999917878962102407),(1108,3557064723),(1109,1153058408100339896),(1110,9371594577066536345673),(1117,3320765255823988736044),(1118,1139547611432919241),(1122,1139547609218228408),(1123,571992889958408224),(1126,140754602811564),(1144,1153045214095122592),(1146,77380550686333686760734917),(1148,53331213328425),(1158,954868682508107837),(1159,40134926139412),(1162,69827377725500),(1167,1148554810553458889),(1173,4095636601008770613294),(1177,1121531562515169473),(1178,69827377766487),(1188,125357748035653),(1190,463926291520200745),(1193,123709890928846),(1197,69825095983126),(1202,414377898519330836),(1209,8389304380),(1218,16712114228),(1220,9002984003701568995476),(1221,8389140528),(1227,138551351550127),(1230,1108005919353659542),(1233,544975691784421417),(1234,69827377856604),(1235,604184865318429912086009036892),(1240,468414496642506790),(1242,136902151184436),(1243,454903699237011497),(1251,222105711386670),(1252,1139538264443338916),(1257,1153052362061488304),(1258,1121523864994226360),(1259,4058752127208035762198),(1264,222105442885678),(1266,1026935627428962436),(1267,495452590638293065),(1274,999917878961684551),(1275,38387490413869084560539692),(1278,136904298799288),(1280,1139547059529613432),(1281,77379554481080115717046473),(1284,35736879530001),(1286,9445746394417134698656),(1296,1153060609606852796),(1297,463918595878494230),(1300,1153061709118496990),(1303,14610393316863263711264),(1304,1040457422433992870),(1305,4058752127208035786790),(1307,495453140528439334),(1309,140203236532443),(1312,463926292795432998),(1315,463918596079820822),(1319,9298194966416557285481),(1320,69827377872958),(1321,16911966269),(1323,1135033556780195901),(1326,136904567431383),(1328,9445881518899099713708),(1330,126457259958377),(1332,712789),(1335,125357748330601),(1339,9298185943824139755625),(1345,6510256196),(1346,53332018798633),(1351,136904298930248),(1355,968371786755506323),(1356,387322213545590788),(1360,69825498669088),(1363,46734143660073),(1364,12953575550),(1368,3837386691975785865248),(1370,572025878663061551),(1373,563007134804648013),(1374,563017030409297997),(1376,14967038156),(1377,27179261958),(1379,454910296977907753),(1380,981902929958609095),(1384,604183655912936430039030988932),(1385,9335043411426850447508),(1387,1153060608197230779),(1388,140204444524760),(1389,8389361723),(1391,68725986951233),(1392,69827176046639),(1395,77379960255384546129690686),(1398,3542180230654153293840),(1401,4575283472122610548780),(1403,436896997912944672),(1405,544979540276461609),(1407,3320778767723590647824),(1410,1639378441399271473),(1411,8389402704),(1413,25390246441303524251942918),(1422,88516390887465),(1423,486445941273698372),(1427,1139536614907257025),(1428,117106310848599),(1429,4021840609816753848364),(1434,1824027674583752780),(1435,1783495277937418316),(1436,436900846203641888),(1447,46734143463456),(1453,136903761068104),(1462,4612154448320548937801),(1463,1067478469435760772),(1469,55531511914501),(1474,53332622778385),(1478,9335178535360133865692),(1482,68723436593188),(1490,423386198426525717),(1500,140204444524728),(1501,900776556631875669),(1506,55531511914569),(1507,53331481927712),(1519,9445795942809799827632),(1521,563003285842878496),(1525,139103322218702),(1529,69827377668161),(1531,3557031958),(1532,6509994006),(1535,1153061707239112879),(1536,9445746397716005183689),(1550,8389304373),(1560,9335174021313602404500),(1574,27204041026120539168907296),(1575,1139528917520589001),(1577,8389140542),(1582,240189082819664412156067389472),(1584,900811744359817348),(1589,9408852908469007302810),(1601,53330676531260),(1609,140204712960220),(1615,42540001948714023081895227262575886512),(1630,121504558719036),(1631,68725987065921),(1642,1153061705090981983),(1645,572025879535558743),(1658,53330676514864),(1668,468430988847120391),(1679,56630687899667),(1682,4058752127208774099017),(1693,1139534415213011140),(1697,1040455223477985427),(1700,4464566973385440542788),(1704,16712130662),(1706,126459139006569),(1717,454892702778335252),(1723,1783478785128718412),(1735,53330676531248),(1738,468429893160902701),(1743,1153061708313141311),(1745,468414496642506788),(1749,69827377856572),(1760,572024229798355023),(1765,572013783632502857),(1767,1639370194458026028),(1769,4464575992130506661895),(1771,3837359658831538552840),(1777,68726725271643),(1779,8389402718),(1781,1819524072808636460),(1784,941309501624582152),(1786,47831507435527),(1792,1099008066954502340),(1795,69827377356839),(1804,633900564306683885594212892856),(1807,633902378433319108630298624204),(1808,1819489987679658030),(1817,17593662578695),(1831,15101280465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x40641e8003103d 0x49e3ee80030fd1 0xe1407241718046 0x17ec338847c8347) (w 0x31c5b789e5171a 0x1b5469d84b51132 0x15941a687dd0c6a 0x137c6a18058840f)) (q (w 0x81c4118a7708a2 0x93a02cc023069a 0xd3453786d50796 0x2c02c87e70046) (w 0x208a005c08b0fc6 0x1f9a02cc8430006 0x8c005807780ee 0x5941908a308017))) (q (q (w 0x4dc17a81851346 0x18cc2d6866f1c02 0x1f7a045c0610af2 0x88a0c2c00b11f2) (w 0x1f7401181ed0116 0x1f9c00587e3030a 0x36aa005c02300ee 0x141a03bc29d0b4e)) (q (w 0x2a045c785166e 0x5fc3eb418582d6 0xbcc0c080da82ff 0x245424580f683db) (w 0xe2c25f829f03de 0x1f5c37080b303da 0x2e0c6800b030a 0x7be3fd80030fdd)))) (q (q (q (w 0x20ba06cc05f01b1 0x1f5a103c81b0006 0x1fa4107c5cb0182 0x63400581850fc6) (w 0x61619681f68017 0x2ac41a78af30a45 0x7de2b6851910f2 0x1c4c3888b35145d)) (q (w 0x27dc45481f70292 0x16c14d82891532 0x2a84073810b00a6 0x4740598bf9178e) (w 0x42e3ef80230016 0x122c5f583a70399 0x5c3ed80bb046a 0x8c005856d069a))) (q (q (w 0x42c3ee87e70cfa 0x114425a8112802f 0x8c00b81268217 0x2b9a089c16b002f) (w 0x11bc6f185a31c9e 0x211c3b685c1099e 0x198c15d872b14a2 0x181443541cd89ea)) (q (w 0x7342e18a510a9e 0x15b417981810dc2 0x44c059812b0046 0x5c43eb80170016) (w 0x1c6c0de4017831a 0x8c59487da8227 0x15b403681db02e3 0xb743f341bd8046))))) (q (q (q (q (w 0x1d2c02981de839b 0x14e38787130466 0x154451180370249 0x8f430286071a4a) (w 0x8c193856d0292 0x15b40368170806f 0x4942a841718046 0x8f414e86051a4a)) (q (w 0x16c1ac801b047e 0x604193856d0002 0xb940f8405b8046 0x14c01b8125853a) (w 0xc9c0c0827300b6 0x8c68f856d00da 0x129a01bc1bd02e2 0x180c1ff83b501de))) (q (q (w 0x15b44288a2313ae 0x14e0118d1f064e 0x33c064839f0df9 0x6f401b80b700a6) (w 0x8c2b6806d064e 0x368a00bc00b002e 0x133a01bc1391136 0x152c12f405b8cd2)) (q (w 0x81415d876d030e 0x23e439f828913c2 0xdc1958855064a 0x8c2b68061034e) (w 0x28402d86a681df 0xb543b689b10a96 0x21540778e2105a6 0xdc487832b064a)))) (q (q (q (w 0x8c2b68061034e 0x181415f405b91f2 0x142050c8550476 0x21bc02288890156) (w 0x278407a82050e96 0x284487873f0512 0x15b403080e3006e 0x8c4d18afb070e)) (q (w 0x18401b81a7032e 0x634011805b0ada 0x5c0058023024e 0x1da457640458166) (w 0x10240308dcb098e 0x2bec1b1817d070e 0x14601183270ada 0x1e9c6e780390efd))) (q (q (w 0x134401b80230736 0x243c01b84fb032e 0xd8c0be83870812 0x144193856d15f6) (w 0x11c406440378046 0x1440298037016e 0x1b457d8363070e 0x5c022832702fa)) (q (w 0x2e011800b0ada 0x2a8459a8b390e71 0x139a00bc123178e 0x198c0118ae11c0e) (w 0xd1c0ba809e806f 0x33540b440398d92 0x5406840459466 0x8ec0a482290002)))))) (q (q (q (q (q (w 0x8ea000c0b3047e 0x2fda00ac2270512 0x382028c0b30652 0x102c03540538652) (w 0xfb426f844506ea 0xcec202864908ae 0x2bc00d874480b7 0x2a0c02889650a06)) (q (w 0x2ec08e8163093a 0x1fd421b88288037 0x313c5604051900a 0x16c3ef409f912e) (w 0x2bc54c40a18fb2 0x39c018849d0172 0x1f6c059811d17f2 0x2be00587d88157))) (q (q (w 0x1f7a05cc42f0155 0x27c05c87d70872 0x1f9c3f180af031a 0x70a04fc023039a) (w 0x2be26381290486 0x124445d80f909fd 0x2a6404988a90286 0x1f8428c8ab1028a)) (q (w 0x4740738031002a 0x28da00acbf90166 0x1f5c2e1812b0326 0x2a644548015026e) (w 0x39c0268031028a 0x2cc5fc811d1542 0x1f8428c85670782 0x27c3ec8023000e)))) (q (q (q (w 0x2ac01181270016 0xc6003881c802b 0x5601183890029 0x35ac04d82270409) (w 0x2c2c2448d950d5a 0x22a4392839105ae 0x4fc4a685191a12 0x15bc3ec80070fc2)) (q (w 0x2c04f8015081e 0x8c00981270046 0x5400d87da802b 0x1f7a00ac18d0016) (w 0xb743ec87d7086e 0x33402b401b8046 0x13607080e700a6 0x6a029c0cf1c65))) (q (q (w 0x560058015031a 0x1f9a00dc043101d 0xe841104015802a 0x52021c45d088e) (w 0x2e942f24057835a 0x202a049c4c7075e 0x206204dc7ff0006 0x123c48a409f804e)) (q (w 0x12e4374837b0296 0x211c3b180d5016e 0x2ad426380910486 0x24633180dd1b82) (w 0x10a055c49f0a91 0x1c5400040438262 0x16a43bc877f0e06 0x146028881e8003))))) (q (q (q (q (w 0x15c02880a10fb9 0x159c05440518016 0x36ac24b84ab0002 0x604092829f122a) (w 0x10dc41740018046 0x4001809b03de 0x14405980230fba 0x602b80150016)) (q (w 0x1b843ed8301088d 0x1f7c53487d90fae 0x1460f6838b097e 0x1fea04dc30101ad) (w 0x27c04d87f50056 0x1443ef8a690fb2 0x5400580b30046 0x222028c00100ae))) (q (q (w 0x1c41380a90956 0x151c011880f0036 0x604023880114d2 0x2a43f9401b824a) (w 0x151c003809b006a 0x169458f40898fb2 0x22401a87f3071e 0x1f641a480070136)) (q (w 0x4940c080470036 0x198c2a38023085e 0xb9c3fd401b8166 0x155c24587df0136) (w 0x1f64534829f013e 0x144059801b0046 0x15c00a800b0002 0x1fd402d87ee8003)))) (q (q (q (w 0xd601287da8037 0xcec64f40518fba 0x10d4067833280af 0xde426583ff12b6) (w 0x26e15a818e8113 0x254a000c18d0001 0xf0400387830146 0x8c13080308143)) (q (w 0x35a018c45d004a 0x401887ef0262 0x2c3ec8025002a 0x1fb421b880c8063) (w 0x540188c1d031a 0x209a018c00b0fb2 0x28e00381ad05de 0x6b40518c1d101d))) (q (q (w 0x28e01880150002 0xc405181ad1001 0x2a2018c0150016 0x2e5406d80470b4a) (w 0x98401b807700e6 0x1ce011813f0aea 0x1f82016c2930059 0x1ce22e8073000e)) (q (w 0xb66fa81250059 0xc43ec80730065 0x1ce00580150002 0x1dd42d280a901b5) (w 0x6040928575006e 0x29a440740378046 0x7b203bc827000e 0xdc03b8ab50122))))))) (q (q (q (q (q (q (w 0x4940c0802d008e 0x24ac3a98088805b 0x24404987630116 0x198c55a8cdb098e) (w 0xb6059802c806f 0x2bc423803701a9 0xb44008ab5098e 0x54005803100e6)) (q (w 0x73c3d0402d8002 0x117441b86c907de 0x29a404f82ef000e 0x5400587d90046) (w 0x601680310002 0x6000816b0029 0x13bc1a182e30019 0x12c43aa83111592))) (q (q (w 0x100c2298ad30852 0x79c2ed400b8c6a 0x8e1428a28802b 0xb61d780f31a91) (w 0x4d41f084e10045 0x313c00540238d92 0xc60b38a408017 0x15201bc6c91c3d)) (q (w 0x7a423a81b10002 0x147438482110336 0x11e000857d0c92 0xc9c07280190191) (w 0x66030817d121e 0xfcc07b801d0ed5 0xfe36b803e803b 0x434e842100e9)))) (q (q (q (w 0x5bc03280fa80ab 0x68a032c0010412 0x1c3442480e90022 0x2f1c550837b0eba) (w 0x1f5c08d8c83056e 0x1a8c032800d011a 0x1f7c53280d90f2a 0x16543ec87e3024e)) (q (w 0xc5c02a82810556 0x1874312851705ea 0x11c4e482750c2e 0x15f406385ad065a) (w 0x1c20181550026 0x460e687e70002 0x320a02ac0070fb1 0x5c14a89c71bd6))) (q (q (w 0x4402a8129118e 0x17dc1f1879480cb 0x193c0ac81b10baa 0x185430e875501b2) (w 0x2b5c51086130d36 0x100c36b820d0556 0x1f5a039c0010b5a 0x442bc807300ca)) (q (w 0xc3f487e700aa 0x4406387de8023 0xfa008c1cd0fce 0x101c10e403f8002) (w 0x115432180658002 0x4600887e480e7 0x1f9c008845503ad 0x1b5419681b680ef))))) (q (q (q (q (w 0x1d52044c00102aa 0x324c09e81c50792 0x18fc2d6858f0db2 0xa9c56b408b8d76) (w 0x4442fd408d8002 0x194c2808795079e 0x1f6404687df098e 0x5e44da87d70236)) (q (w 0x16b400386cf0b1e 0x1dc3ee800102ba 0x1fa203bc7e70022 0x101c0c5408b8116) (w 0x1dc04540918002 0x1c2008c0110fce 0x6740fc80950266 0x4ac37088f102b6))) (q (q (w 0x1c0aa8047065a 0xe62038c00104b6 0x136403f40778002 0x30c12a407f89c6) (w 0x2b4187408b845e 0x22e000808a8127 0x198c38b84a303c1 0x436680bc8147)) (q (w 0x24ac2b68666815b 0x2ad4055848f0e42 0x336c3b184ff15ee 0x28a055c663098e) (w 0x442908127023a 0x4b42e640a38fbe 0x96c057c7950fd2 0x4743eb83d70156)))) (q (q (q (w 0x1c3ec81bb160e 0x43ef80110146 0x379c1e98c5c8157 0x1841918b07023a) (w 0x2ac05180550af2 0x2caa051c0110fbe 0x24546d584ab10da 0x46c52980ab87b2)) (q (w 0x1c43f187d70396 0x1f7433d8521008e 0x11e05181270022 0x46c5298ae10155) (w 0x1c6331867b1316 0x6740ad80410019 0x4ac0458041812a 0xcb403887d704b6))) (q (q (w 0x554008857d0a42 0x3b463540ab8002 0x82c5ff8029095a 0x7cc15a84e5119a) (w 0xc54008898b18a6 0x8c3f1815102aa 0x2ac3f486c9065a 0x2ce00080070fb2)) (q (w 0x2540ce815b18c1 0x1f5c12d812b015a 0x1fa40aa832d0166 0x2ae00080070156) (w 0x3412d812b06b9 0xa0452980490fae 0x8c2d187e91b56 0x15b453280bf02ae)))))) (q (q (q (q (q (w 0x1c3ec80ab0aca 0x19ec2908155008e 0x8e00080a30022 0x24546d584ab1655) (w 0x294c0fd81f507b2 0x11e33d898b0236 0x49c008852102fe 0x12601180a30fba)) (q (w 0xc9c6e581190125 0x24e030872d0032 0x334561811502d9 0x62448783bd112a) (w 0x4030811910ae 0x2ac00e87948157 0x1f8c384807f058e 0x1c43eb86e10126))) (q (q (w 0x13d420785210cc6 0x76000801100aa 0x1e5455486790ed5 0x6408d81190fae) (w 0xe427286c10fc6 0x148400e87e90d92 0x1541a6842f081e 0x29c48740198002)) (q (w 0x2b6c0f182ba803b 0x8c00c80a28073 0x15e402a40198092 0x35da00cc0230032) (w 0x379c08e801d178e 0x24d409080ae803b 0x4ac02040238002 0x15f40aa808b065a)))) (q (q (q (w 0x1f1462640418002 0x198c08e8dc117c6 0x6600c87e48093 0x32c052899d00f1) (w 0x4a4030824101ce 0x19ec2be87d90fbe 0x1cc00386430806 0x4008801908aa)) (q (w 0x7e202ac01914ba 0x185c29e89970bda 0x85403286370cbe 0x19ec2be8155080e) (w 0x400c80090022 0xbd46f885fa80cb 0x42d8806f0436 0x15602a87dc80df))) (q (q (w 0x115432189330fad 0x1563ee80550032 0x7e410f88ad15bd 0x13b40d0882f132e) (w 0x24008867b0a42 0xb44032845f083e 0x101c10a857d02aa 0x1f7c1a080010032)) (q (w 0x154008806508be 0x37aa032c2d10032 0xdec15982d908ee 0x2f8c3e285c30e72) (w 0x198c0948cdb1b82 0x1ce100879480e3 0x1b6c03fc177025e 0x243f180710fbe))))) (q (q (q (q (w 0x1b040378a6080e3 0x32fc10084bf0f2a 0x18fc1d486c30fbe 0x1842b880710fd2) (w 0x44003858f0fb2 0x243f1806500aa 0x117c44040658032 0x8c402487e880df)) (q (w 0x4400380411772 0x1f5c4da80090fc6 0x403280550032 0x1c03787de800f) (w 0x6403287d7136a 0x7544d240078002 0xc7a008c0010102 0x2d40af4019800e))) (q (q (w 0x6427f85030992 0x1f6a00cc7db024e 0x62020c02704da 0x6600380410252) (w 0x13fc28184c30351 0x26940e0811d0e2e 0x1f9c18e8663122a 0x1c01387e90a42)) (q (w 0x55454287d88083 0x10419a82ab091a 0x6400387db0fae 0x16844d340198002) (w 0x1f92020c0010afa 0x221c2b040198032 0x12600c80070fce 0x1f9c1988a85080d)))) (q (q (q (w 0x1c02487db0fb2 0x57a024c0010032 0x2d465f8b070992 0xc742be891f0fd2) (w 0x1c3ed81290cf6 0xd3403180490fae 0x1f6c19780010032 0x190c70c4055800e)) (q (w 0x44da86f50dba 0x7e410f879480cb 0x104281899707ae 0x101c27687e90cc6) (w 0x1f64004857d02aa 0x163c032867b063a 0x400384f50032 0x1f6c0948b4e8083))) (q (q (w 0x1f5c0948041000e 0x12402a80650fb2 0x6427a80070b1e 0x10600082508033) (w 0x26d2024c00104a9 0x415440558002 0x1be00080c280cb 0x312038c0010491)) (q (w 0x411740818002 0x24e00081468117 0x13a2051c0011309 0x42ac40a78002) (w 0x2b6000822c8157 0xaaa057c00102b1 0x42c140b38002 0x2e60008678816f)))))))) (q (q (q (q (q (q (q (w 0x162a05dc0010b11 0x42ca40bd8002 0x30e00085aa817f 0x16f2062c0010331) (w 0x400240c78002 0x32600085d6800b 0x18c2068c0010bd1 0x431e40d58002)) (q (w 0x366000865881af 0x9a206dc0010cb9 0x434340dd8002 0x3a600086b881c3) (w 0x11a2076c0010de9 0x411c40ef8002 0x3d6000811e81e7 0x8207bc0010669))) (q (q (w 0x420340218002 0x3ee000815481f3 0x54a088c00104b5 0x40a641158002) (w 0x4960008256823f 0x1d201ec0010079 0x15403b40018002 0x12a40f1814e80eb)) (q (w 0x2fac1f080208263 0x3ec36a8089030a 0x4140584089865a 0x2ec0f381b08163) (w 0x1b5404682bd0f32 0x2ee07c89fc811b 0x1b6c07c80db0121 0x24619680fb000e)))) (q (q (q (w 0x24206dc11100ed 0x1cb445d40918176 0x4202fc05f03fe 0xcb404487e70952) (w 0x1f7c00387db01f6 0x6943ec40118032 0x1f6c0468089816a 0x23600c87df000e)) (q (w 0x2343f38521008d 0x2974168801104ce 0x1e52023c0190fbe 0x2bc14782c70ed6) (w 0x1f6407b80b300c2 0x1c3ed87e7164e 0x643ef87d70dc2 0x11c21b87d6811b))) (q (q (w 0x4c2057c0190fbe 0x1842bc872d016a 0x23433180af0fb2 0x29743f280470022) (w 0x1f7c00387db0a42 0x1d43eb40118032 0x1c0088348808f 0x2d6c55387d68023)) (q (w 0x163c0488ad901aa 0x443f480270fca 0x6400387db0fbe 0x4607c85b8800f) (w 0x20aa00cc09f1029 0x9c412408d840e 0x114c0e440919042 0x313c0378ac101a2))))) (q (q (q (q (w 0x6ec3f3400b8016 0xf946f5400b8016 0x1f410182db0572 0x1f141ec85270e2e) (w 0xbfc049407d8cc6 0x2b842fe852d0a5e 0xb640ca8b05138e 0x1c4c0948bc71b1e)) (q (w 0x9ec13f40938efa 0x2fc0d880ad0ce2 0x14643f181e50336 0x6cc67a81b50a2e) (w 0xad415c8deb138e 0x1f43f380170126 0x1f8400587d914de 0x100c0558129000a))) (q (q (w 0x1f743ed87e5000e 0x32005c7df0fae 0x1f8200bc06f0102 0x2c3ef800702c6) (w 0x1f608883728017 0x2cc09586d70249 0x20408f82c68103 0x3ac03c403f807e)) (q (w 0x1be045806f152e 0x1f6c005803f0fcd 0x1e608688a4807f 0x114c03c806f0019) (w 0x100c055867b01a2 0x264034800c80df 0x2a417487e3058e 0xf3c1e9812d01d2)))) (q (q (q (w 0x130c14082a1051a 0x140c4478795097e 0x29bc0908de7122a 0x128c3f0806f0fb2) (w 0x1c0888403023a 0x1f7c005803f0fb6 0xfe3ef8007000a 0x19e033817300f9)) (q (w 0x102034c5290831 0xb1c08f85b50c26 0x29c08886d70102 0x13c06f40418166) (w 0x79439483f70676 0x2a45bd80850fc6 0xa84146833d15fe 0x140c25f84c30992))) (q (q (w 0x1f643f0844112e6 0x252027c007023a 0x34c035800d022a 0x192419d8067097e) (w 0xf040278d5509fe 0x1f8406b87d90256 0x2d4003811d0222 0x10420787e7063a)) (q (w 0x2e3ef800b007e 0x1f7c01fc0070009 0x2e3f287dd0016 0x1062b482fb01dd) (w 0x1fcc3f68bc50461 0x10f435b8a82809f 0x2fcc4084067800e 0x243448a406b800e)))))) (q (q (q (q (q (w 0x10452b891480df 0x24035806f0fb2 0x13c22d831d01f2 0x196c18e845b00ce) (w 0x28c32189d50cae 0x1c005837101f2 0x27542ad40418fba 0x2c40d80f906e2)) (q (w 0x10602087f10fce 0x1043ee8643021d 0x3b2020c00b01f2 0x104005864306e2) (w 0x1f7c00380050fba 0x3619c800c8017 0x2c020c39b0fc9 0x13c49a800a809f))) (q (q (w 0x87c0e38082809f 0x14045c283cf0f2a 0x354445587e10fb2 0x1f9c08786cf023a) (w 0x2c07c84c706e2 0xcbc3ed804f000e 0x1f5a033c00b085e 0x19e033800b0682)) (q (w 0x582035c5b502c1 0x7c34c406f817a 0x1ac000401f80e2 0x1d541ef80210d2e) (w 0x600380c7084e 0x186c000801f002d 0x22f446286150c32 0x28c2cd87e70d9e)))) (q (q (q (w 0x2c123800708c2 0x24d43eb804f00ce 0xcc00540018016 0x7343f240018002) (w 0x7e3138ad0802f 0x1e52010c0230fb1 0x1f9c08e865303ba 0x18c36e8055098e)) (q (w 0x24d40058001009e 0x347c23c40018016 0x1f7a005cdd30a32 0x27460040018002) (w 0x1b5422b83ed0782 0x372011c0070216 0x8c23e84db17d6 0x1c3f04033833e))) (q (q (w 0x3e41b8865e809f 0x1ae06d800080cf 0x1f9a01ac0350001 0x10ea03cc3c1033e) (w 0x1b540dc8beb016a 0x401a87e709be 0x1f609d87da806b 0x1f6403e82fb03f9)) (q (w 0x13c01a80010fce 0x22403e87e68103 0xd600080350102 0x29bc019c6d50065) (w 0xd42b285750fce 0xd6003804f0002 0x1f613780510001 0x80c255849700bd))))) (q (q (q (q (w 0x262c48a81d907b2 0x19ec3ec8a530236 0x1f402786630a4e 0xa6407f405f806a) (w 0x1f61378001004a 0x24540ec83d90f7d 0x1843968a530236 0x198c293867b0fb2)) (q (w 0xd402f807d009e 0x1c02d8d54806b 0x13c01a85750002 0xd6003803514de) (w 0x4bc011805d0f2d 0x137c21b8a0d0ff2 0x9401a867d0fb6 0x8e00083ed08ae))) (q (q (w 0x6c527812b00ad 0x1f6422b83ed0066 0x6e00385650cfa 0x15e00080db0fad) (w 0xbd428289f5136d 0x2940658989084e 0x23c408b890f01ca 0x184055840308a2)) (q (w 0x15c3eb86e10fb6 0xd400080510fb2 0x4ac3fc4057809e 0xce1e080790066) (w 0x2d408b8133005d 0x1f5c08887e70546 0x2bb2017c0330fb2 0xce02e8bc5092a)))) (q (q (q (w 0x18456381af067a 0xbc01187d905f6 0x13c01a800109ea 0xd43eb402380ae) (w 0x202dc06b005f 0xb4019405d886e 0x1743ec82fb158e 0x8c55d802f00b6)) (q (w 0x13c00084f500ae 0x12a433180688047 0x94028801b016a 0x159c2b985750fb2) (w 0x13c00080350046 0x443f2401b8fba 0x1f92008c0010fce 0x2052011c0b70ee6))) (q (q (w 0x201c012c11b169e 0x1f6458e87da805b 0x137c085802d08fe 0x43f380110046) (w 0x1f5c07087e48023 0x1f74000801b0022 0x4bc03987d68023 0x116436d806708fe)) (q (w 0x426f87e501c2 0x463ee80110036 0x80c02680531585 0x46c4c582b71bd6) (w 0x44331852718a6 0x1f5c008839b009e 0x6a011c1110037 0x1f94011800100ee))))))) (q (q (q (q (q (q (w 0x8e1cd80108037 0x225414c83bd03a5 0x6c01180110236 0x44005804e805b) (w 0x38c21987068017 0x141c08c80f107b6 0x1cdc3c4804b0eca 0x13d41bd87390eba)) (q (w 0x1cb400586630002 0x13c2ba806105f2 0xe2c01c400b8022 0x2c2658497108e) (w 0x1f5c37080430fb2 0xd2400886630002 0x44217802d0046 0x122005c7e50036))) (q (q (w 0x6fa00dc00700de 0x291c3ec402381f2 0xb605182fd0fb6 0x4417e8bbb0fb5) (w 0x2a3c000402f8146 0x1d7406781128067 0xbf401683270ad2 0x132c3ed8033157a)) (q (w 0x117c05d802f099a 0xdc405180f900ce 0x2c01186630db6 0x8e02780010022) (w 0x30c425a80710d31 0x32f4501402d8146 0x228401687e714a6 0xfb43e586150c32)))) (q (q (q (w 0x117c36d80a313fa 0xa2016c0010016 0x10b421385b309c6 0xec72780710a16) (w 0x28c29a84b506fe 0xa6003845f0db6 0xb4014807f0fcd 0x8c000800b0db6)) (q (w 0x4421782c28053 0x545ef402d8052 0xdf40c1839d11ea 0x166c016867b077e) (w 0x10bc350846307da 0x2c36d80090022 0x5600380290002 0x1f643f1894902f9))) (q (q (w 0x4401480150fb6 0x1c011800b0012 0x60058001008e 0x362005c0c51081) (w 0x23343aa838309d6 0x4607e86bd0186 0x10400ac001024d 0x2084005883e8047)) (q (w 0x2102005c0010046 0x42178a010022 0x2e011883f0016 0x1f6200ac0150fc9) (w 0x1f7c27280a104e6 0x1b400c87e90376 0x13c005867b0ace 0x32fa005c001002a))))) (q (q (q (q (w 0x2db41d84015898a 0x146465f80150982 0x1f9200ac0010ad2 0x43f4400b8016) (w 0x172c10f85f48047 0x1e541e785a30802 0x48c09085030d16 0x162014c2990946)) (q (w 0x401381bb0022 0xb40158206805b 0x400581010046 0xb6404d87de8057) (w 0x5c529811b0376 0x4c001800b0fc6 0xb601180270056 0x28ec72789d3006d))) (q (q (w 0x1c20085cb0d92 0xa44c587df03e6 0xb43f180170fb2 0x9c001802b0026) (w 0x2e3f2800b0046 0x3e405184ed0045 0x1f5c005c00b0053 0xf416581248057)) (q (w 0x1f6409586cb0782 0x1f9a016c0230056 0x4c01581110042 0xd3401180030fba) (w 0xc3403281248043 0xbe09586cb0596 0x6401680210fc9 0x36c3ef40198002)))) (q (q (q (w 0x1fda00cc0190056 0x103c013800b005e 0x6419780190046 0x13041b7400b8052) (w 0x2c1c6f387270756 0x1f8400b8575023a 0x8c001864b000a 0x5e3ef80070016)) (q (w 0x1f9200cc03f0015 0x1f6400b80230892 0x324063800c802f 0x41c08185450aba) (w 0x254c04385d1020a 0x74422e84e50f06 0x1f6400b80230d92 0x7c00d400d8fb6))) (q (q (w 0x5e00580070156 0x23c0028dd70f85 0x3941a6878f01ce 0x1f7c003800b00c2) (w 0x5c00780f50916 0x99c08d80e7014a 0xd34325800308d6 0x3e005806105a2)) (q (w 0x1f9c3f080150fc5 0x1c00287e50012 0x3c00887df0016 0x1f9a007c023001a) (w 0x1f7c0058013003a 0x1f8a009c0030fba 0x4240d58165008a 0xbac05c85d30d82)))))) (q (q (q (q (w 0x15416585650ac6 0x1b0c3eb80f301da 0x443f280090c7e 0x1f7c00580130032) (w 0x1f6c0078023001a 0x23c425980b0801f 0x367c62940118282 0x73413987e30b96)) (q (w 0x1b2400187dd0fc2 0x42001c0070002 0x46364875f08a2 0xe9c04b40138fba) (w 0x16fc2e486af0a8a 0x405589e70062 0x21ec05287850016 0x1e5400584e51412))) (q (q (w 0x3940668177025e 0x18fc22f81910fc6 0x4c3f087e50012 0x2c36480610006) (w 0x8c00687db000e 0x279c3f14003801e 0x1f5c02780c10b7e 0x1f6c00887dd041e)) (q (w 0xc007800d0046 0x4002808c8007 0xa002c00b000e 0x1b40934009881e) (w 0x442088370aea 0x36003800b0006 0x160018a690009 0x1f9c1f782010f45)))) (q (q (q (w 0x115c013807b0d92 0x143fb80090016 0x240068027100e 0x245348090800b) (w 0x600280010006 0x9c00080250fed 0x60058009001a 0xc051891f0111)) (q (w 0x1f5c00080230016 0x1f92000c003065e 0x160048023004e 0x2e00280550001) (w 0x1f7c4a4831d03d5 0x18c1a6802302f6 0x24001800b0002 0x2001c005000e))) (w 0x2800300ea 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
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
  intro h12 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u14 := (R (R (R Z3945 u27 27) u78 78) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4105,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1199,(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨Z372,Z1500,(R u101 Z2311 101),Z3168⟩,⟨(R u79 Z752 79),Z1729,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3382⟩,⟨Z1001,(R u101 Z1895 101),Z2677,Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 Z1228 120),Z2161,(R u121 Z2941 121)⟩,⟨(R u65 Z449 65),(R u14 Z1520 14),(R u14 Z2344 14),Z3211⟩,⟨(R u14 Z792 14),Z1765,Z2541,Z3506⟩,⟨Z1040,(R u101 Z1939 101),Z2693,Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1315,Z2205,(R u121 Z3027 121)⟩,⟨Z479,(R (R Z1579 u15 15) u27 27),Z2383,Z3294⟩,⟨Z899,Z1808,Z2591,Z3610⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),Z2823,(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u12 Z161 12),Z1438,Z2263,Z3105⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1637,Z2416,(R u120 Z3310 120)⟩,⟨(R Z932 u81 81),Z1846,Z2644,Z3670⟩,⟨(R Z1154 u151 151),(R u120 Z2045 120),(R u120 Z2889 120),(R (R Z4057 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z404,(R u14 Z1506 14),Z2325,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z759 79),(R Z1737 u33 33),Z2477,Z3445⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1907 37),Z2681,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1245 57),Z2167,(R u121 Z2945 121)⟩,⟨(R u12 Z462 12),Z1537,(R u14 Z2348 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z796 12),Z1774,Z2553,Z3522⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),(R (R Z2776 u53 53) u56 56),Z4017⟩⟩,⟨⟨(R u65 Z129 65),Z1326,Z2219,(R u121 Z3039 121)⟩,⟨(R (R Z508 u76 76) u78 78),Z1588,Z2390,(R u120 Z3298 120)⟩,⟨(R Z906 u17 17),(R Z1814 u97 97),Z2606,Z3635⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),(R (R Z2830 u53 53) u56 56),Z4040⟩⟩,⟨⟨Z179,(R u21 Z1449 21),(R Z2273 u76 76),(R u57 Z3117 57)⟩,⟨(R (R Z644 u5 5) u15 15),Z1653,(R u79 Z2421 79),Z3321⟩,⟨Z946,Z1859,Z2650,Z3694⟩,⟨(R u85 Z1166 85),(R u120 Z2051 120),(R u120 Z2897 120),(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1219,Z2135,(R u121 Z2933 121)⟩,⟨(R u1 Z414 1),(R u14 Z1512 14),(R u14 Z2333 14),Z3200⟩,⟨(R u79 Z774 79),Z1753,Z2485,Z3491⟩,⟨Z1021,(R u37 Z1911 37),(R u120 Z2685 120),Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4141,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 Z1280 121),Z2181,(R u121 Z2976 121)⟩,⟨(R u14 (R u12 Z470 12) 14),(R Z1547 u78 78),Z2361,Z3259⟩,⟨(R u79 Z813 79),(R Z1787 u33 33),(R (R Z2565 u58 58) u178 178),Z3547⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),(R u120 Z2792 120),Z4023⟩⟩,⟨⟨(R u12 Z149 12),Z1336,Z2250,Z3091⟩,⟨(R (R Z538 u15 15) u27 27),Z1606,(R Z2406 u15 15),Z3302⟩,⟨Z922,Z1825,(R (R Z2618 u59 59) u179 179),Z3644⟩,⟨Z1128,Z2016,(R u120 Z2840 120),Z4047⟩⟩,⟨⟨(R Z189 u76 76),(R u85 Z1475 85),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨(R u14 Z683 14),Z1657,(R u79 Z2427 79),Z3327⟩,⟨Z969,Z1867,Z2657,Z3755⟩,⟨Z1180,(R u120 Z2056 120),(R u120 Z2906 120),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4123,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1223 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨(R u65 Z440 65),(R u14 Z1516 14),Z2340,Z3207⟩,⟨(R u14 (R u12 Z788 12) 14),(R Z1759 u97 97),(R u57 Z2490 57),Z3500⟩,⟨Z1032,(R u101 Z1934 101),Z2689,Z3906⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4151,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨(R u12 Z474 12),Z1562,Z2372,Z3263⟩,⟨Z894,Z1798,Z2586,Z3560⟩,⟨(R u21 Z1080 21),(R Z1983 u167 167),Z2797,Z4027⟩⟩,⟨⟨(R u12 Z155 12),Z1340,Z2255,Z3101⟩,⟨(R u12 Z566 12),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2412 79),Z3306⟩,⟨Z927,(R (R Z1842 u44 44) u164 164),Z2639,Z3661⟩,⟨(R u21 Z1133 21),(R Z2034 u56 56),Z2850,(R (R Z4053 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u85 Z1487 85),(R u37 Z2290 37),(R Z3155 u117 117)⟩,⟨(R (R u14 Z693 14) u142 142),Z1724,Z2439,Z3372⟩,⟨Z989,(R u37 Z1879 37),Z2667,Z3810⟩,⟨Z1190,(R u57 Z2067 57),(R u120 Z2910 120),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4106,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1205 u56 56),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨Z381,Z1501,(R u101 Z2316 101),Z3178⟩,⟨(R u79 Z753 79),Z1732,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3422⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2678 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1229,Z2164,(R u121 Z2942 121)⟩,⟨Z455,Z1527,(R u14 Z2345 14),Z3231⟩,⟨(R u14 Z793 14),Z1770,Z2547,Z3517⟩,⟨Z1041,(R u101 Z1940 101),Z2753,Z3915⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1316,Z2213,(R u121 Z3028 121)⟩,⟨Z495,(R u79 Z1582 79),Z2385,(R u120 Z3295 120)⟩,⟨Z901,Z1809,Z2592,Z3613⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),Z2824,Z4035⟩⟩,⟨⟨Z164,(R (R Z1441 u76 76) u91 91),Z2266,(R u57 Z3106 57)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1643,(R u79 Z2417 79),Z3317⟩,⟨(R Z934 u81 81),Z1849,Z2645,Z3689⟩,⟨(R u85 Z1156 85),(R u120 Z2047 120),(R u120 Z2892 120),(R (R Z4058 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4113,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1216,(R u121 Z2106 121),(R u121 Z2930 121)⟩,⟨Z405,Z1507,Z2329,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z771 79),Z1749,Z2482,Z3446⟩,⟨Z1016,(R u37 Z1908 37),Z2682,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4138,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1256 u17 17) u27 27),Z2168,(R u121 Z2973 121)⟩,⟨(R u12 Z463 12),Z1539,(R u14 Z2349 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z797,Z1775,Z2560,Z3524⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),(R (R Z2777 u53 53) u56 56),(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z130 65),Z1328,Z2220,Z3052⟩,⟨Z512,(R u79 Z1589 79),Z2394,(R u120 Z3299 120)⟩,⟨(R Z908 u17 17),(R Z1817 u97 97),Z2613,Z3639⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R u120 Z2837 120),Z4041⟩⟩,⟨⟨Z183,(R u21 Z1452 21),(R Z2274 u76 76),(R u57 Z3118 57)⟩,⟨(R u79 Z657 79),Z1654,(R u79 Z2424 79),Z3322⟩,⟨(R (R Z957 u17 17) u27 27),Z1862,Z2651,Z3696⟩,⟨(R u85 Z1167 85),(R u120 Z2053 120),(R u120 Z2899 120),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1220,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨(R u1 Z417 1),Z1513,Z2335,Z3204⟩,⟨(R u79 Z775 79),Z1754,Z2486,Z3495⟩,⟨Z1023,(R u37 Z1913 37),(R u120 Z2686 120),Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4145,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1282 u81 81) u91 91),Z2188,(R u121 Z2977 121)⟩,⟨(R u14 (R u12 Z471 12) 14),(R Z1550 u78 78),Z2366,Z3260⟩,⟨Z823,(R Z1788 u33 33),(R (R Z2567 u58 58) u178 178),Z3555⟩,⟨Z1076,(R u37 Z1971 37),(R u120 Z2793 120),Z4024⟩⟩,⟨⟨(R u12 Z150 12),Z1337,Z2251,Z3097⟩,⟨(R u79 Z551 79),Z1609,(R Z2408 u15 15),Z3303⟩,⟨Z923,Z1831,(R (R Z2619 u59 59) u179 179),Z3645⟩,⟨Z1129,Z2022,(R u120 Z2841 120),Z4048⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1481 85),(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨(R u14 Z684 14),Z1658,(R u79 Z2428 79),Z3328⟩,⟨Z972,Z1868,Z2661,Z3756⟩,⟨Z1182,(R u120 Z2057 120),(R u120 Z2907 120),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1224 120),Z2154,(R u121 Z2938 121)⟩,⟨(R u65 Z441 65),(R u14 Z1517 14),Z2341,Z3208⟩,⟨(R u14 (R u12 Z789 12) 14),(R Z1760 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3501⟩,⟨Z1036,(R u101 Z1936 101),(R u120 Z2690 120),Z3907⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨(R u12 Z475 12),(R (R Z1574 u15 15) u27 27),(R Z2377 u78 78),Z3291⟩,⟨Z896,Z1799,Z2588,Z3606⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),Z2798,Z4031⟩⟩,⟨⟨(R u12 Z156 12),Z1431,Z2257,Z3102⟩,⟨(R u12 Z567 12),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2413,(R u120 Z3307 120)⟩,⟨Z929,(R (R Z1843 u44 44) u164 164),Z2641,Z3663⟩,⟨(R u21 Z1140 21),(R Z2035 u56 56),(R Z2858 u117 117),(R (R Z4054 u27 27) u91 91)⟩⟩,⟨⟨Z333,(R u85 Z1490 85),(R u37 Z2291 37),Z3158⟩,⟨(R (R u14 Z695 14) u142 142),Z1726,Z2444,Z3373⟩,⟨Z990,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2674 120),Z3811⟩,⟨Z1193,(R u57 Z2070 57),(R u120 Z2911 120),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4107,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1206 u56 56),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨Z402,(R u14 Z1503 14),(R u101 Z2317 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z756 79),(R Z1734 u33 33),Z2465,Z3427⟩,⟨(R (R Z1013 u28 28) u148 148),Z1905,(R u120 Z2679 120),Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4132,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1235,Z2165,(R u121 Z2943 121)⟩,⟨Z459,Z1530,Z2346,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z794 12),Z1771,Z2548,Z3519⟩,⟨(R u21 Z1046 21),Z1957,Z2770,Z3916⟩⟩,⟨⟨(R u65 Z127 65),Z1319,Z2217,(R u121 Z3036 121)⟩,⟨Z505,Z1583,Z2387,Z3296⟩,⟨Z903,Z1811,Z2593,Z3632⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),(R (R Z2827 u53 53) u56 56),Z4038⟩⟩,⟨⟨Z173,(R (R Z1444 u76 76) u91 91),(R Z2271 u76 76),(R u57 Z3111 57)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1644,(R u79 Z2418 79),Z3318⟩,⟨Z936,Z1851,Z2647,Z3690⟩,⟨(R u85 Z1157 85),Z2048,(R u120 Z2895 120),(R (R Z4062 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4114,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u120 Z1217 120),(R u121 Z2109 121),(R u121 Z2931 121)⟩,⟨Z406,(R u14 Z1510 14),Z2330,Z3192⟩,⟨(R u79 Z772 79),Z1750,Z2483,Z3449⟩,⟨Z1017,(R u37 Z1909 37),Z2683,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4139,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1268 121),Z2169,(R u121 Z2974 121)⟩,⟨(R u14 Z466 14),Z1541,Z2356,Z3257⟩,⟨(R u79 Z811 79),Z1782,(R (R Z2562 u58 58) u178 178),Z3525⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),(R u120 Z2790 120),Z4019⟩⟩,⟨⟨Z141,Z1331,Z2221,Z3085⟩,⟨(R u12 Z516 12),(R u79 Z1595 79),Z2399,Z3300⟩,⟨Z920,Z1818,(R (R Z2615 u59 59) u179 179),Z3641⟩,⟨(R u85 Z1110 85),Z2009,(R u120 Z2838 120),Z4042⟩⟩,⟨⟨Z186,(R u21 Z1458 21),(R Z2275 u76 76),(R u121 Z3132 121)⟩,⟨(R u79 Z660 79),Z1655,Z2425,Z3323⟩,⟨(R (R Z962 u17 17) u27 27),Z1865,Z2655,Z3750⟩,⟨(R u85 Z1168 85),(R u120 Z2054 120),(R u120 Z2900 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4121,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u120 Z1221 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨(R u65 Z434 65),(R u14 Z1514 14),(R u14 Z2336 14),Z3205⟩,⟨(R u79 Z776 79),Z1755,Z2487,Z3496⟩,⟨Z1027,(R u101 Z1932 101),Z2687,(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1553,Z2367,Z3261⟩,⟨(R (R Z829 u76 76) u78 78),Z1796,Z2579,Z3557⟩,⟨(R u21 Z1077 21),(R u37 Z1972 37),(R u120 Z2794 120),Z4025⟩⟩,⟨⟨Z151,Z1338,Z2252,Z3099⟩,⟨(R u79 Z556 79),Z1620,Z2409,(R u120 Z3304 120)⟩,⟨Z924,Z1834,Z2630,Z3649⟩,⟨(R u21 Z1130 21),Z2026,(R u120 Z2842 120),Z4049⟩⟩,⟨⟨Z285,(R u85 Z1482 85),(R u37 Z2284 37),(R u121 Z3144 121)⟩,⟨(R u14 Z687 14),Z1712,Z2435,Z3352⟩,⟨(R (R Z983 u81 81) u91 91),Z1869,Z2662,Z3773⟩,⟨Z1187,Z2059,(R u120 Z2908 120),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4125,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u120 Z1226 120),Z2156,(R u121 Z2939 121)⟩,⟨(R u65 Z443 65),Z1518,(R u14 Z2342 14),Z3209⟩,⟨(R u14 (R u12 Z790 12) 14),(R Z1761 u97 97),(R u121 Z2516 121),Z3503⟩,⟨Z1037,(R u101 Z1937 101),(R u120 Z2691 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4153,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2198,(R u121 Z2982 121)⟩,⟨(R u14 Z477 14),(R (R Z1576 u15 15) u27 27),(R Z2379 u78 78),(R u120 Z3292 120)⟩,⟨Z897,Z1800,Z2589,Z3608⟩,⟨(R u21 Z1082 21),(R u101 Z1986 101),(R Z2804 u117 117),Z4032⟩⟩,⟨⟨(R u12 Z158 12),Z1433,Z2260,Z3103⟩,⟨(R u12 Z570 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2414,(R u120 Z3308 120)⟩,⟨(R Z930 u81 81),(R (R Z1844 u44 44) u164 164),Z2642,Z3665⟩,⟨(R u21 Z1142 21),Z2042,(R u120 Z2887 120),(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1493 85),(R u101 Z2304 101),Z3166⟩,⟨(R (R u14 Z697 14) u142 142),Z1727,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3375⟩,⟨Z992,(R u101 Z1889 101),Z2675,Z3816⟩,⟨Z1194,(R u57 Z2074 57),(R u57 Z2923 57),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4111,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1213,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨Z403,Z1504,(R u101 Z2322 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z758 79),(R Z1735 u33 33),Z2474,Z3430⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1906 37),(R u120 Z2680 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1242 57),Z2166,(R u121 Z2944 121)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1533,(R u14 Z2347 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z795 12),Z1773,Z2551,Z3521⟩,⟨(R u21 Z1050 21),Z1958,Z2771,Z3917⟩⟩,⟨⟨(R u65 Z128 65),Z1325,Z2218,(R u121 Z3037 121)⟩,⟨(R (R Z506 u76 76) u78 78),(R u79 Z1587 79),Z2388,Z3297⟩,⟨(R Z904 u17 17),(R Z1813 u97 97),Z2594,Z3633⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),(R (R Z2829 u53 53) u56 56),Z4039⟩⟩,⟨⟨Z177,(R (R Z1445 u76 76) u91 91),(R Z2272 u76 76),(R u57 Z3112 57)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1646,Z2420,Z3319⟩,⟨Z943,Z1855,Z2649,Z3691⟩,⟨(R u85 Z1159 85),(R u120 Z2049 120),(R u120 Z2896 120),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R u120 Z1218 120),Z2117,(R u121 Z2932 121)⟩,⟨(R u1 Z408 1),Z1511,Z2332,Z3194⟩,⟨(R u79 Z773 79),Z1752,Z2484,Z3488⟩,⟨Z1020,(R u37 Z1910 37),(R u120 Z2684 120),Z3866⟩⟩,⟨⟨⟨Z87,Z4140,Z87,Z87⟩,(R u121 Z1271 121),Z2170,(R u121 Z2975 121)⟩,⟨Z469,Z1544,Z2358,Z3258⟩,⟨(R u79 Z812 79),Z1785,(R (R Z2563 u58 58) u178 178),Z3545⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R u120 Z2791 120),Z4022⟩⟩,⟨⟨(R u12 Z146 12),Z1335,Z2222,Z3088⟩,⟨(R u12 Z521 12),(R u79 Z1599 79),(R Z2404 u15 15),(R u120 Z3301 120)⟩,⟨Z921,Z1822,(R (R Z2616 u59 59) u179 179),Z3642⟩,⟨(R u85 Z1111 85),Z2011,(R u120 Z2839 120),Z4043⟩⟩,⟨⟨(R Z188 u76 76),(R u21 Z1461 21),Z2276,(R u121 Z3137 121)⟩,⟨(R (R Z669 u69 69) u78 78),Z1656,(R u79 Z2426 79),Z3325⟩,⟨Z968,Z1866,Z2656,Z3752⟩,⟨(R u85 Z1170 85),Z2055,(R u120 Z2901 120),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4122,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1222,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨(R u65 Z437 65),Z1515,(R u14 Z2339 14),Z3206⟩,⟨Z777,Z1758,Z2488,Z3498⟩,⟨Z1029,(R u101 Z1933 101),Z2688,Z3903⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4147,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1296,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨(R u12 Z473 12),Z1557,Z2369,Z3262⟩,⟨Z883,Z1797,Z2580,Z3559⟩,⟨(R u21 Z1078 21),(R u37 Z1974 37),(R u120 Z2795 120),Z4026⟩⟩,⟨⟨(R u12 Z152 12),Z1339,Z2254,Z3100⟩,⟨(R (R Z562 u76 76) u91 91),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2411,(R u120 Z3305 120)⟩,⟨Z925,(R (R Z1839 u44 44) u164 164),Z2636,Z3651⟩,⟨(R u21 Z1131 21),Z2029,Z2849,(R (R Z4050 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1484 85),(R u37 Z2287 37),(R u121 Z3150 121)⟩,⟨(R (R u14 Z692 14) u142 142),Z1723,Z2437,Z3359⟩,⟨(R (R Z988 u81 81) u91 91),Z1870,Z2663,Z3774⟩,⟨Z1188,Z2064,(R u120 Z2909 120),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4126,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1227 120),Z2158,(R u121 Z2940 121)⟩,⟨(R u65 Z446 65),(R u14 Z1519 14),Z2343,Z3210⟩,⟨(R u14 Z791 14),(R Z1763 u97 97),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3505⟩,⟨Z1038,(R u101 Z1938 101),(R u120 Z2692 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2201,(R u121 Z3026 121)⟩,⟨(R u14 Z478 14),(R (R Z1578 u15 15) u27 27),Z2382,Z3293⟩,⟨Z898,Z1801,Z2590,Z3609⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),Z2806,Z4033⟩⟩,⟨⟨(R u12 Z159 12),Z1435,Z2261,Z3104⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1633,(R u79 Z2415 79),Z3309⟩,⟨(R Z931 u81 81),Z1845,Z2643,Z3668⟩,⟨(R u21 Z1144 21),(R u120 Z2043 120),(R u120 Z2888 120),(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨(R u79 Z346 79),Z1496,(R u101 Z2310 101),Z3167⟩,⟨(R u79 Z751 79),Z1728,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3380⟩,⟨Z995,(R u101 Z1891 101),Z2676,Z3817⟩,⟨Z1196,(R u57 Z2076 57),(R u57 Z2924 57),Z4104⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
