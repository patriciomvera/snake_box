import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2687854 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131953475846196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430754) (lf 7583965201) (lf 141303956250849)) (node (node (lf 112710479093893) (lf 15435915366) (lf 112710479093893) (lf 112710479093893)) (lf 3691405331) (lf 123709958095056) (lf 3408193)) (node (lf 118208171532423) (lf 106115557138589) (lf 1941739) (lf 3473789)) (node (lf 29139809902597) (lf 6778560517) (lf 2007251) (lf 92369580261406))) (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 761877) (lf 3514795)) (node (lf 936845489248256140) (lf 1098977826827436180) (lf 9003056068993060733092) (lf 3293515)) (node (lf 120407194837147) (lf 35738356211743) (lf 139104396091621) (lf 100065222246416)) (node (lf 30239321546759) (lf 581701) (lf 140754200461544) (lf 12080021539))) (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 35737416622121) (lf 16846119067) (lf 3522847)) (node (lf 29139004465171) (lf 4228358203) (lf 1071983720075411622) (lf 3424613)) (node (lf 990895282651873428) (lf 864796144299327646) (lf 110620845065368920025317422) (lf 12080840756)) (node (lf 8486322021408760414342) (lf 1679437) (lf 2072701) (lf 1335403))) (node (node (node (lf 92919001325703) (lf 16107880560) (lf 92919001325703) (lf 92919001325703)) (lf 132503030833321) (lf 1826911) (lf 3440941)) (node (lf 30238650327059) (lf 35738221977645) (lf 132506789404841) (lf 3441009)) (node (lf 35736342749213) (lf 1153027620231151792) (lf 141303419347153) (lf 92369446043676)) (node (lf 1044931881915957412) (lf 7449747535) (lf 9445872513900345131196) (lf 126455112319016)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 123709085556881) (lf 1157563659344281792)) (node (node (lf 43432789811215) (lf 138553901154406) (lf 43432789811215) (lf 43432789811215)) (lf 12550856883) (lf 1859683) (lf 3547567)) (node (lf 84122774184073) (lf 139101174472861) (lf 1941613) (lf 3383707)) (node (lf 55528894275589) (lf 112163408068740) (lf 2056371) (lf 10603749406))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 122060220809366) (lf 3457297)) (node (lf 1543675923) (lf 1396149973036711974) (lf 61029808136231) (lf 3473749)) (node (lf 981886983818403986) (lf 4228341815) (lf 139104396091565) (lf 14362476560)) (node (lf 56628540137479) (lf 12101532530699875680264) (lf 17181909224) (lf 12885426211))) (node (node (node (lf 11208351879) (lf 1925315) (lf 11208351879) (lf 11208351879)) (lf 62125695672361) (lf 6241869853) (lf 3227941)) (node (lf 3557007381) (lf 12685107355) (lf 57731273498665) (lf 3359079)) (node (lf 52229017165847) (lf 1581121) (lf 1080995317913600174) (lf 1597592)) (node (lf 22542605918217) (lf 7315628109) (lf 1711436586065559612) (lf 2031651))) (node (node (node (lf 92919001391241) (lf 15436873830) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 123710025195735) (lf 3473717)) (node (lf 100615582834835) (lf 68723839311901) (lf 136904835899561) (lf 3359091)) (node (lf 303139) (lf 565315) (lf 8892402629997261095088) (lf 10469531676)) (node (lf 385069) (lf 14027448519) (lf 9445872510601273245884) (lf 16644374568)))) (node (node (node (node (lf 1335443) (lf 125356540198966) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 1728595) (lf 3227907)) (node (node (lf 927837191354310790) (lf 2031851) (lf 927837191354310790) (lf 927837191354310790)) (lf 1387141674136125476) (lf 1876069) (lf 3424585)) (node (lf 84122707067016) (lf 139100905906333) (lf 68727060930637) (lf 3539327)) (node (lf 125906229502117) (lf 6912794631) (lf 1126034062429536434) (lf 125354929586206))) (node (node (node (lf 13221601413) (lf 16644571200) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 1794139) (lf 3391773)) (node (lf 12013707411) (lf 11437260579116744491030) (lf 13208337187768711561254) (lf 3277149)) (node (lf 85837127663781805736280084) (lf 106115691405495) (lf 1957999) (lf 131951059927056)) (node (lf 100616656707719) (lf 1794253) (lf 8389615675) (lf 1753123))) (node (node (node (lf 13356032135) (lf 2031811) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 12839492372788972978204) (lf 3424553)) (node (lf 99516339626131) (lf 12550824091) (lf 7584161893) (lf 3539303)) (node (lf 86441664369572614550765582) (lf 1441187619047702576) (lf 13577312605488510992464) (lf 15436284006)) (node (lf 10920940892388331929608) (lf 15906480325) (lf 141304224768189) (lf 98967321215016))) (node (node (node (lf 15944059559941) (lf 2031840) (lf 15944059559941) (lf 15944059559941)) (lf 8855301943827497320616) (lf 122610245099679) (lf 3408183)) (node (lf 118208171548823) (lf 68723570745373) (lf 1117020816129425576) (lf 3252619)) (node (lf 1351843) (lf 1614019) (lf 1007699) (lf 125354795368476)) (node (lf 1417379) (lf 14966972615) (lf 210014103650366) (lf 12080144436)))) (node (node (node (node (lf 1409359877) (lf 131953610063926) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 14430134419) (lf 3326211)) (node (node (lf 79724190736521) (lf 138554572243056) (lf 79724190736521) (lf 79724190736521)) (lf 1387141674136010772) (lf 13134568226422339960868) (lf 3162443)) (node (lf 17044376608787) (lf 1564735) (lf 68726792429613) (lf 9663963152)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 16980549861) (lf 16644292638))) (node (node (node (lf 7231862348606289805445) (lf 1835075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 14967087323) (lf 3359007)) (node (lf 12013756563) (lf 100617260679318) (lf 1071984270166999238) (lf 3228003)) (node (lf 121508719730843) (lf 106115691307167) (lf 7584211023) (lf 10604445726)) (node (lf 127005338427527) (lf 1925327) (lf 16980599003) (lf 15301640227))) (node (node (node (lf 2751537157) (lf 15302574180) (lf 2751537157) (lf 2751537157)) (lf 106114751783057) (lf 123709890863261) (lf 3195179)) (node (lf 99516339626117) (lf 35738222026781) (lf 132506789404901) (lf 3285391)) (node (lf 999886538786652302) (lf 1441187618913386528) (lf 13577312605488242360368) (lf 2031768)) (node (lf 128104447402121) (lf 15906480269) (lf 141304224653501) (lf 13087604776))) (node (node (node (lf 9887797121270329483268) (lf 15772450916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3691421747) (lf 141302345490653) (lf 3522871)) (node (lf 100615985488019) (lf 103916399665309) (lf 893035) (lf 3375485)) (node (lf 1351717) (lf 630853) (lf 679987) (lf 131951865233436)) (node (lf 1532079) (lf 8781650092566125265038) (lf 141304224751809) (lf 125356405981236))))) (node (node (node (node (node (lf 1106053) (lf 16644472884) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 132506252353743) (lf 141303956250817)) (node (node (lf 918828892453707908) (lf 15772467302) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282405043) (lf 140752589668572) (lf 3440961)) (node (lf 118209782210711) (lf 139101174472885) (lf 1958123) (lf 3506557)) (node (lf 55528894308389) (lf 6778560517) (lf 2007219) (lf 98966650126366))) (node (node (node (lf 78582687194285503361908741) (lf 14362869824) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449485359) (lf 1531274456344330260) (lf 3547567)) (node (lf 936845489248256136) (lf 9002857884217955877012) (lf 9003074083391570215076) (lf 3342667)) (node (lf 102814874558611) (lf 4362592311) (lf 132507057823949) (lf 105562780467216)) (node (lf 56628540153895) (lf 663623) (lf 140754200461544) (lf 12080930868))) (node (node (node (lf 10134560903) (lf 15436636262) (lf 10134560903) (lf 10134560903)) (lf 62125695688745) (lf 9224371956933029675162) (lf 3211553)) (node (lf 3556941843) (lf 4228341787) (lf 1908841) (lf 3457381)) (node (lf 990895282651873420) (lf 864796144299262110) (lf 132507192058063) (lf 12215058486)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 68726792364093) (lf 1925283))) (node (node (node (lf 84122371432581) (lf 2031830) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766673) (lf 6376087583) (lf 3375413)) (node (lf 30238650327047) (lf 35738221977629) (lf 136904835915945) (lf 3457393)) (node (lf 35736342749201) (lf 140750441922736) (lf 141303419314353) (lf 98966515908636)) (node (lf 1044928033423917192) (lf 6375989319) (lf 9445872513900345000124) (lf 11275165736)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 132505178579089) (lf 1157563658807279808)) (node (node (lf 96217938927759) (lf 16107044971) (lf 96217938927759) (lf 96217938927759)) (lf 12282388627) (lf 6913040483) (lf 3293511)) (node (lf 84122707067016) (lf 103915996946589) (lf 68727060930661) (lf 3408255)) (node (lf 88255274378863047984037892) (lf 125357547602052) (lf 1859795) (lf 13087522846))) (node (node (node (lf 13221568645) (lf 12885778496) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 118211594469526) (lf 3424531)) (node (lf 82814444134824463330082835) (lf 1396149973036711958) (lf 13208364209916567371846) (lf 3490133)) (node (lf 981886983952621714) (lf 4228341791) (lf 139104127590605) (lf 15033565200)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 2056315) (lf 12886237248))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (lf 62126769446957) (lf 8389369933) (lf 3309861)) (node (lf 3556941829) (lf 16845873339) (lf 7584161895) (lf 3408231)) (node (lf 52228882882575) (lf 35738356260913) (lf 1076488969238724782) (lf 1753240)) (node (lf 57727112241189) (lf 14027432133) (lf 14020088513050138345532) (lf 2031779))) (node (node (node (lf 756683911430455428) (lf 1835115) (lf 756683911430455428) (lf 756683911430455428)) (lf 132504104607913) (lf 123710025162959) (lf 3506485)) (node (lf 118207768879251) (lf 33538661785629) (lf 136905372803241) (lf 3391859)) (node (lf 319523) (lf 581699) (lf 9445818464107209818288) (lf 13087506460)) (node (lf 483373) (lf 14966989007) (lf 210014909087838) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 126456051843126) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 745555) (lf 3252619)) (node (node (lf 1187857) (lf 16912449643) (lf 1187857) (lf 1187857)) (lf 1387141674136125460) (lf 13134568226422340206660) (lf 3457353)) (node (lf 10268885128) (lf 9298023808194401697964) (lf 68727060930605) (lf 10201726992)) (node (lf 125906229436549) (lf 12027736546106338197510) (lf 16980582645) (lf 126454441230366))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 6376104027) (lf 3440925)) (node (lf 14161191059) (lf 105015642841255) (lf 13208364209916567142438) (lf 3211615)) (node (lf 85837127663781805736230924) (lf 106115691405471) (lf 7584211047) (lf 16644177936)) (node (lf 127005875314855) (lf 1925325) (lf 1007707) (lf 1753251))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 139103322218715) (lf 3457321)) (node (lf 86321931657349) (lf 16845856923) (lf 62129454227497) (lf 3178861)) (node (lf 87421577519247) (lf 1441187619047702560) (lf 13577312605488510992432) (lf 1245291)) (node (lf 10920940892388331913224) (lf 13758931085) (lf 139105067180221) (lf 100066832859176))) (node (node (node (lf 24740957921293) (lf 16913268860) (lf 24740957921293) (lf 24740957921293)) (lf 8855234388183685070992) (lf 122609976598687) (lf 3424567)) (node (lf 100615582834823) (lf 106115557187765) (lf 1117024664621465768) (lf 3449251)) (node (lf 1368227) (lf 1630403) (lf 1007667) (lf 126454307012636)) (node (lf 1532077) (lf 16040714439) (lf 1720442135247568958) (lf 13087703092)))) (node (node (node (node (lf 4630585349) (lf 16644489270) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 14698569875) (lf 3350935)) (node (node (lf 114908697059465) (lf 16913465468) (lf 114908697059465) (lf 114908697059465)) (lf 846776247694688404) (lf 9003074085041039229124) (lf 3195211)) (node (lf 32437673631771) (lf 35738356244535) (lf 110016382146554406048989228) (lf 10939924496)) (node (lf 1368103) (lf 963883583311200390) (lf 16980549813) (lf 138549069316126))) (node (node (node (lf 4764803079) (lf 1835203) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 14832853147) (lf 3408159)) (node (lf 14161240211) (lf 104465886920854) (lf 1071984270166999206) (lf 3342691)) (node (lf 103914386137229) (lf 105015911309471) (lf 7584210991) (lf 1245219)) (node (lf 127005875298439) (lf 1794243) (lf 16980598971) (lf 15302156388))) (node (node (node (lf 2751602697) (lf 15436791910) (lf 2751602697) (lf 2751602697)) (lf 132504104607919) (lf 139103322218653) (lf 3244331)) (node (lf 702645114753925252) (lf 68723839311931) (lf 136904835916005) (lf 3342703)) (node (lf 999903581552459926) (lf 106115691421873) (lf 13577312604388730732592) (lf 16912679036)) (node (lf 128104447385737) (lf 8707854109071898083468) (lf 141304224522429) (lf 14362673192))) (node (node (node (lf 86321394720901) (lf 131956697071716) (lf 86321394720901) (lf 86321394720901)) (lf 3959857203) (lf 141302345490641) (lf 3391803)) (node (lf 118208171532435) (lf 139100906021045) (lf 909419) (lf 3391869)) (node (lf 29140078370853) (lf 6778626117) (lf 1666398938913718322) (lf 16644276252)) (node (lf 1925295) (lf 1712209) (lf 141304224686305) (lf 126455917625396))))) (node (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 123709085573265) (lf 141303956119745)) (node (node (lf 17043571204103) (lf 131956831289446) (lf 17043571204103) (lf 17043571204103)) (lf 12550840499) (lf 140752589668560) (lf 3473729)) (node (lf 118209782145159) (lf 106115557073053) (lf 1925347) (lf 3539325)) (node (lf 55528088969221) (lf 125907840311429) (lf 2056419) (lf 100066161770526))) (node (node (node (lf 9463472261) (lf 15033958464) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 118211661586583) (lf 3383707)) (node (lf 936845489248239752) (lf 1098981675319459988) (lf 9003074085041038983332) (lf 3391829)) (node (lf 120407060603027) (lf 4362592303) (lf 132507057823917) (lf 9664225296)) (node (lf 56627600613383) (lf 565257) (lf 17181909236) (lf 12214255651))) (node (node (node (lf 11208302727) (lf 1925187) (lf 11208302727) (lf 11208302727)) (lf 62126769446959) (lf 1810525) (lf 3293473)) (node (lf 29139004465157) (lf 94905178124558541550665754) (lf 62129454243941) (lf 3506533)) (node (lf 990895282651824268) (lf 864796144030826654) (lf 132507192058031) (lf 12886147136)) (node (lf 1384489) (lf 7315497029) (lf 1711436586065690716) (lf 16107044899))) (node (node (node (lf 92918464454789) (lf 16913186940) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607917) (lf 6375989279) (lf 3391797)) (node (lf 1252017190627065862) (lf 68723839311925) (lf 136905372803301) (lf 3482023)) (node (lf 35736342732817) (lf 140750441906352) (lf 9445818464107210014928) (lf 100066027552796)) (node (lf 1044931881915957384) (lf 7449731143) (lf 9445872513899808129212) (lf 15771959336)))) (node (node (node (node (lf 1335431) (lf 14362787894) (lf 1335431) (lf 1335431)) (lf 90673421238059478307602444) (lf 132506252353681) (lf 3162371)) (node (node (lf 113811198713999) (lf 16108052592) (lf 113811198713999) (lf 113811198713999)) (lf 6863008549520194945170) (lf 106993846205060452603936802) (lf 3375433)) (node (lf 84122707067016) (lf 139100905971885) (lf 62129722662989) (lf 3441023)) (node (lf 99517145063557) (lf 1630279) (lf 1859763) (lf 14362591262))) (node (node (node (lf 10000375941) (lf 15772155968) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 122060220711062) (lf 3522835)) (node (lf 10134659219) (lf 1396146124410372118) (lf 13208364209916567371814) (lf 3539285)) (node (lf 1286173) (lf 4228309039) (lf 8855504637150434525356) (lf 125353990062096)) (node (lf 96218610196615) (lf 1695949) (lf 1024123) (lf 1335363))) (node (node (node (lf 11208417415) (lf 16107724912) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 6241755165) (lf 3375401)) (node (lf 86321931657363) (lf 12819325083) (lf 62129454243881) (lf 3424615)) (node (lf 86441664369572614550798358) (lf 35738356260897) (lf 1974385) (lf 1835160)) (node (lf 10920940892388331929636) (lf 14832771277) (lf 14020088513050138345532) (lf 16912449571))) (node (node (node (lf 756688309476966532) (lf 1925344) (lf 756688309476966532) (lf 756688309476966532)) (lf 132503030800529) (lf 123710025162911) (lf 3522869)) (node (lf 87421443301511) (lf 68723570810925) (lf 1117024664621465828) (lf 3424627)) (node (lf 417827) (lf 680003) (lf 9445818463007429755056) (lf 14362574876)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 210014909087806) (lf 100067638165556)))) (node (node (node (node (lf 873787397950718084) (lf 12214689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 679955) (lf 3260675)) (node (node (lf 82209907429036952849072136) (lf 16913358972) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1387137825643986964) (lf 13134568226422340206628) (lf 3490121)) (node (lf 10268868744) (lf 9298023808194401632412) (lf 62129722466349) (lf 85771570872336)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 16712114405) (lf 15771877406))) (node (node (node (lf 13221666949) (lf 1753155) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 8255168603) (lf 3490077)) (node (lf 10403111059) (lf 104465887019174) (lf 128108608413863) (lf 3318163)) (node (lf 86322065875085) (lf 106115691372719) (lf 62129856897103) (lf 138548129792016)) (node (lf 127004935774343) (lf 1695939) (lf 1007675) (lf 1835043))) (node (node (node (lf 2751537159) (lf 16913031292) (lf 2751537159) (lf 2751537159)) (lf 106114751783081) (lf 123709890977949) (lf 3522857)) (node (lf 99516339658901) (lf 1548349) (lf 7047258153) (lf 3309933)) (node (lf 122606218076311) (lf 11806208975238779502624) (lf 111225344864161882050265136) (lf 1925272)) (node (lf 97318121824393) (lf 15906611405) (lf 141304224719037) (lf 105564391079976))) (node (node (node (lf 42333143965709) (lf 126459138850916) (lf 42333143965709) (lf 42333143965709)) (lf 8855301943827497320592) (lf 1008928926708908190) (lf 3473719)) (node (lf 118207768879239) (lf 106115557187741) (lf 1117024664621449384) (lf 3187075)) (node (lf 1466531) (lf 1728707) (lf 811091) (lf 10469859356)) (node (lf 1925293) (lf 13893165199) (lf 141304224751857) (lf 14362771508)))) (node (node (node (node (lf 4630618117) (lf 138550679928886) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 679957) (lf 3391749)) (node (lf 792713258540826760) (lf 1098981675319574692) (lf 9003074085041039229092) (lf 3244363)) (node (lf 50029859676187) (lf 4362592315) (lf 110016824881924623630434348) (lf 92368640737296)) (node (lf 30239724216359) (lf 1035941177349128326) (lf 16443547829) (lf 11274616867))) (node (node (node (lf 2617434119) (lf 15301640259) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 14967070875) (lf 3440927)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 1044962122311188646) (lf 3375461)) (node (lf 846763051944411276) (lf 105015642808479) (lf 7449927759) (lf 1335448)) (node (lf 6715398561535624495238) (lf 1925339) (lf 16846119099) (lf 15435874339))) (node (node (node (lf 84122371432583) (lf 1753195) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849681) (lf 139103053652125) (lf 3309867)) (node (lf 810733704834072708) (lf 33539064504349) (lf 128108608659625) (lf 3375473)) (node (lf 999903581552427150) (lf 141300197744817) (lf 141303419363565) (lf 86871887822876)) (node (lf 128104984289417) (lf 1695823) (lf 139104127525053) (lf 15033761832))) (node (node (node (lf 112710479126669) (lf 16644866148) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 141302345474257) (lf 3473723)) (node (lf 118209782145171) (lf 139100906021021) (lf 876643) (lf 3416479)) (node (lf 24741763391493) (lf 827461) (lf 2056437) (lf 138548935098396)) (node (lf 1532067) (lf 7583965263) (lf 141304224686273) (lf 12080472116))))) (node (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 132506252353741) (lf 141303419248833)) (node (node (lf 25840603766799) (lf 16644882534) (lf 25840603766799) (lf 25840603766799)) (lf 12148170899) (lf 140752589652176) (lf 3522881)) (node (lf 7896026205551422750854) (lf 139101174472877) (lf 2056427) (lf 3359103)) (node (lf 55528894341157) (lf 125358017388738) (lf 2056403) (lf 105563719991326))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 122060220809414) (lf 3293453)) (node (lf 1204243) (lf 1499191) (lf 1892455) (lf 3424597)) (node (lf 981871590655615122) (lf 4362592287) (lf 139104396091597) (lf 13087408144)) (node (lf 56628540203047) (lf 663561) (lf 16712106216) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 1597547) (lf 13355786375) (lf 13355786375)) (lf 35737416605737) (lf 8389369947) (lf 3178789)) (node (lf 1946329093) (lf 12819341499) (lf 7047274597) (lf 3539301)) (node (lf 1302559) (lf 860289795624386718) (lf 132507191861423) (lf 1245251)) (node (lf 26940786663461) (lf 5167947789) (lf 1711436586065690684) (lf 16107462768))) (node (node (node (lf 92919001325701) (lf 15302656100) (lf 92919001325701) (lf 92919001325701)) (lf 132503030833297) (lf 1576312102422429726) (lf 3424565)) (node (lf 87421443301523) (lf 68723839311917) (lf 132506789388457) (lf 3539313)) (node (lf 1297054836638056464) (lf 1597507) (lf 9445818464107210014896) (lf 105563585773596)) (node (lf 1044931881915941000) (lf 7449862223) (lf 9335178535360133824700) (lf 131952670539816)))) (node (node (node (node (lf 1597575) (lf 15033876534) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 1080978823360118928) (lf 3187075)) (node (node (lf 927837190414786694) (lf 2031723) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 15504023779) (lf 3408201)) (node (lf 10268885140) (lf 139100905971869) (lf 62129722662957) (lf 3473791)) (node (lf 125906229469349) (lf 6912860231) (lf 1728691) (lf 15033679902))) (node (node (node (lf 11074117765) (lf 131954281152576) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 999917328870719638) (lf 3277079)) (node (lf 10403094675) (lf 1396149973036613654) (lf 108202919607636519910162470) (lf 3391835)) (node (lf 51131384602653) (lf 4228309023) (lf 9298240007368015970476) (lf 15771762704)) (node (lf 127005338443943) (lf 1679555) (lf 8389615707) (lf 1597603))) (node (node (node (lf 13355901063) (lf 2031683) (lf 13355901063) (lf 13355901063)) (lf 62126769446953) (lf 8389369885) (lf 3408169)) (node (lf 99516071190675) (lf 16845889723) (lf 7047274537) (lf 3457383)) (node (lf 86441664369572614550798350) (lf 11806208975238779502624) (lf 62129856946225) (lf 15302066276)) (node (lf 10920940888539839889416) (lf 15906513101) (lf 1711436585126035516) (lf 16912769148))) (node (node (node (lf 1155085) (lf 16107962480) (lf 1155085) (lf 1155085)) (lf 7084346957107568115856) (lf 123710025097375) (lf 3359031)) (node (lf 100615985504407) (lf 68723570810909) (lf 1080992019110461608) (lf 3539315)) (node (lf 811043) (lf 811075) (lf 1007715) (lf 15033663516)) (node (lf 1433773) (lf 14027448463) (lf 210014908956734) (lf 105565196386356)))) (node (node (node (node (lf 1089541) (lf 15772074038) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 14698602707) (lf 3293443)) (node (node (lf 82209907429036952849055752) (lf 16644964464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11363464594523139899412) (lf 13134550210374361710628) (lf 3539273)) (node (lf 1269787) (lf 9298010295745849426076) (lf 68726792429645) (lf 86871082516496)) (node (lf 8412490009117514285188) (lf 118211393151111) (lf 16712114357) (lf 131951999451166))) (node (node (node (lf 13221798021) (lf 1753283) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 104576584825608357357961242) (lf 3522845)) (node (lf 14161207443) (lf 104465887019158) (lf 131407143297191) (lf 3514795)) (node (lf 103914386186389) (lf 106115691372703) (lf 62129856897071) (lf 10470227996)) (node (lf 127005875364007) (lf 1794255) (lf 8255135803) (lf 1835171))) (node (node (node (lf 1140924421) (lf 1835222) (lf 1140924421) (lf 1140924421)) (lf 132503030849705) (lf 139103322218701) (lf 3162411)) (node (lf 99516071190661) (lf 35738222026805) (lf 7584161833) (lf 3211631)) (node (lf 105014031999119) (lf 1441187619047604256) (lf 13577312605488510795824) (lf 16107372656)) (node (lf 128104984289447) (lf 14832738445) (lf 141304224653533) (lf 11274838056))) (node (node (node (lf 24740957888517) (lf 15301697636) (lf 24740957888517) (lf 24740957888517)) (lf 1466419) (lf 1004422578034032798) (lf 3506487)) (node (lf 118209782161559) (lf 139101174472891) (lf 1925227) (lf 3219847)) (node (lf 1859747) (lf 1613893) (lf 811059) (lf 15771861020)) (node (lf 1433763) (lf 16040845519) (lf 141304224751841) (lf 15033860148)))) (node (node (node (node (lf 2483200005) (lf 12885450816) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 6241804309) (lf 3416479)) (node (lf 936828446616682632) (lf 1098981675319574676) (lf 8707908163813707907236) (lf 3260747)) (node (lf 87421711769747) (lf 35738356211759) (lf 110016824868412175078228012) (lf 98965710602256)) (node (lf 56628003282983) (lf 5436399685) (lf 141303956283625) (lf 11275624488))) (node (node (node (lf 4764917767) (lf 15302418532) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 14698569883) (lf 3490079)) (node (lf 1220629) (lf 1531963) (lf 1071984270166769830) (lf 3391845)) (node (lf 990878240020267148) (lf 864796144299327662) (lf 7449927727) (lf 11275534376)) (node (lf 8486285992611741450374) (lf 1053962173398220994) (lf 1135045110511911098) (lf 15436374118))) (node (node (node (lf 92918464454791) (lf 1925334) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766697) (lf 1135028616763637916) (lf 3326251)) (node (lf 1237015) (lf 68723570860085) (lf 136905372803303) (lf 3408241)) (node (lf 18144022470673) (lf 140750441922748) (lf 141303419363505) (lf 10940022812)) (node (lf 792726454291169416) (lf 6376005711) (lf 9445872513900345131228) (lf 125355600674856))) (node (node (node (lf 112711552868493) (lf 138553766936676) (lf 112711552868493) (lf 112711552868493)) (lf 3959873587) (lf 1153045214564942032) (lf 3375425)) (node (lf 100615985488007) (lf 106115557138605) (lf 1007723) (lf 3441021)) (node (lf 55528357437477) (lf 565253) (lf 2007267) (lf 10940039198)) (node (lf 1925307) (lf 7583965261) (lf 141304224555201) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22760b0832106a5 0xa6e14d85830549 0x17ba44fc283056d 0x228e19788a18b5a) (w 0x1b7c35fc6fd0d7d 0x17a42be85e4914b 0x17a6384866e8bcb 0x1292453c6fd0df5)) (q (w 0xaa224fc49f0afe 0x62c0f6832d033a 0x183c30986470cb6 0x1296000860d0c22) (w 0x4aa306c5330bd9 0x183e09f81450592 0x1c1a323c5730555 0x22ae37c88a98e12))) (q (q (w 0x22b607380ed0029 0x1714457c8a70dbd 0x17dc41248b18aa2 0x181441948b38bf2) (w 0x802459c8b310e6 0x12aa199c3330672 0x1bf431843398916 0x22d637e86808c63)) (q (w 0x15ea34dc6f70d35 0x17ba374c6250dd2 0x22de33f86250e0e 0x198a333c6f30ccd) (w 0x1bf435248b98bd2 0x22f645a86649177 0xa5245fc5ad0bd5 0x164c2d248c18032)))) (q (q (q (w 0x1a9e37986a69187 0x17b2462c46d0851 0xc8c2f748c78b5a 0x19fa465c5ad1193) (w 0x19fc1ab48cd8e12 0x17b4467c7070c4a 0x234e38486f891a3 0x80246ac5e90cfd)) (q (w 0x9ac1b248d784be 0x236e33782a891b3 0x201246ec7090db9 0x179246fc5970b26) (w 0x188431a48e18a42 0x197435a86a08c43 0xae231ac1ed0756 0xa1c14f48e38362))) (q (q (w 0x7b430d865e91cb 0x239e2c0842a8cbf 0x23a619b81b10575 0x178a475c577092d) (w 0x802476c30f0b36 0x14cc2f848ef8b76 0x23ce107820091e3 0x5247ac6fd0cc9)) (q (w 0x1792428c7cb10a2 0x23e622e88f78a4e 0x23ee35586b70cd5 0xaea47ec30f053d) (w 0x233438348ff8356 0x240646785f0919b 0x108a481c8bd06b1 0x1aaa482c2970af2))))) (q (q (q (q (w 0x11b421646ab8d6e 0x242638486c8920f 0x17ba485c58f0571 0x16e4221490d8ae6) (w 0x244622b847e921f 0x1c1a32ec65d03d9 0x244e2f688dd91ba 0x110a476c45b11d9)) (q (w 0x1832092c41b024a 0x1e2c00a441b919e 0x3d4075877f8efe 0x22b43c6478b81e2) (w 0x1e2e3c587b3106e 0x5cc0ba82b90f4d 0xa0c2cd88fc915b 0x2456184836491fb))) (q (q (w 0x1bfa48bc8d506a5 0x1bcc37f46678cce 0x246e33385c89233 0x240c14c491d8532) (w 0xd4a481c183049e 0x187c340891f8646 0x248613c82930cca 0x171a491c5ad0b91)) (q (w 0x17a437c49258b5a 0xc8c2e482a9124f 0xc8c15449298b5a 0xc8c48b82a89257) (w 0x24b645a86fa922f 0x1bf4327492f86a6 0xa440e689318cca 0x24ce0c1824f09a6)))) (q (q (q (w 0x1a0a49ac0d30229 0x164249bc6510de6 0x1a6c36b45bd8b7a 0x1a4236bc5410756) (w 0x1bcc33946918de6 0xaa449cc70d0ce7 0x16c389493b8bde 0x24fe3788610927b)) (q (w 0x14ba4a0c0010cb6 0x250e24d84a1042e 0x19424a2c30d0401 0xbec4a246518de6) (w 0x449f869c928b 0x1bec2e4493f8756 0x9e414849478c3e 0x252e14182a09293))) (q (q (w 0xaa2312c62511b5 0x9e415448db8aee 0xbf41888200929b 0x253e0c1849685fb) (w 0x5740ac82cd067d 0x186630d8618867f 0x80230dc5750925 0xa8414f833b0426)) (q (w 0x524a8c283113e 0xa0c14f80d901a2 0xb9417487410e6e 0x344472495385aa) (w 0x25560c181cc91cb 0x16b42e2495789a6 0x256e191894c92b3 0x16424aec3231275)))))) (q (q (q (q (q (w 0xcbc49d495f8b72 0x60c26a849692c3 0x2596198835e92c7 0x209a4b3c6f90b91) (w 0xb541b0496986fa 0x25ae45e835286c3 0x24b42e3496d8526 0x25c6172835912df)) (q (w 0x1a524b9c5130b8d 0x153c2e346958d6e 0x93c285897092eb 0x25de2cb85a292e3) (w 0x24bcc6a70dfd 0x126a308c6130c22 0x105c2de46138b2a 0x25ee1be87f88b7b))) (q (q (w 0xa724bec37d1021 0xa0c3ff497f8506 0x195631186549303 0xaa433cc6230cf1) (w 0x26160d782009307 0x19b24c3c3190bd9 0x9a405246238c46 0x25064a081ec8cdb)) (q (w 0x7b24c4c19112fd 0x15bc249465b8cb6 0x263626a887a9317 0x80234ec69d0755) (w 0xbe4100498f85e6 0x24b42e749918616 0x1b8e37286e29327 0x193a4cac24f12ad)))) (q (q (q (w 0xcc14f49978d7e 0x266e109829e9333 0x1a4a2e8c5d10b21 0x2e414646938dca) (w 0xa362b988c88173 0x21fa4cec07b0289 0x267e2ca88df0306 0x248a4d0c6e50ca5)) (q (w 0x268e340861f0df6 0x22d4352491f923e 0x60c26a81ce8d4b 0x37c2308428916b) (w 0xa4c2b985c8934b 0x187c33286fb134f 0x199608f80bc8c3f 0x269a2e5c5ad0b95))) (q (q (w 0x27a37dc7030cd6 0x9e44ae470380c6 0x26a6384864c92bb 0xc844a6466f8cde) (w 0x25ae4b582909357 0x16424d6c50b0b89 0x171a4d7c2d305a2 0x1aca4d8c51305da)) (q (w 0xc4a34dc3ab0d36 0xbbc3b343138592 0x171c37287009367 0x24cc4ca85730ca6) (w 0x169a329c50b05ca 0xbfc4c749338b2e 0x17ac46e8552931f 0x26d629d8243132b))))) (q (q (q (q (w 0x12724dbc8b90525 0x12024dcc4a107a2 0x1c2435e49bb87d2 0x26fe07782b6937b) (w 0xa544e0c5770929 0x244e48985529387 0xa724e2c5970b49 0x8442f08589041e)) (q (w 0x272629985ea938f 0x272e08d811d0c69 0x1562383c9bd0e0d 0x17ae2f589bd91ba) (w 0x168a4e6c6f30e19 0x274626f89cf8c02 0x274e0f781f30685 0x275626d848f0979))) (q (q (w 0x165c4ebc6050b49 0x246648c86c093b3 0xc524edc4990b8e 0x11ac21349dd858e) (w 0xa0c4cc897e93bf 0x105c23484269333 0x3f420c842a93c3 0xbd4182820093c7)) (q (w 0x171c46986c885eb 0xc16245850b095a 0x7cc14281970539 0x13c02882b891a7) (w 0x279e0bc829a93cb 0x5124f4c3f30a91 0x14fc31a49eb842a 0x1bcc37049ed8a7a)))) (q (q (q (w 0x6fa370c6cd0aa6 0x242c15b89ef8466 0x1b742ac49f18b1e 0x142c37084ac93e7) (w 0x27d602281128dc3 0xae415b89e513dd 0xc124f7c0f70856 0x1b82182c5ad0a66)) (q (w 0xa82370c48b0a66 0x27de06b81150052 0x19d42f985730561 0x1b3c37986e50e1a) (w 0x22942a949f98d9a 0x27f629984aa93f7 0x324177844f1209 0xd9419a82f4920b))) (q (q (w 0xbd44b249ff86c6 0x27fc132825b0402 0x2806299855292cb 0x12b2501c56f0955) (w 0x25e42e649f993f2 0x1bcc36049798846 0x173448c84948d83 0x1b32502c51902fe)) (q (w 0x16b42f549cd939a 0x1b3e37286ce8bd7 0x2812503c46d0909 0x3dc4564a0585e2) (w 0x12124f7c9ef1413 0x121a505c40308d6 0x120a506c40708b2 0x1b22507c46908aa))))))) (q (q (q (q (q (q (w 0x21c4a046c99352 0x54408d8119010a 0x171a042c15f029a 0x142c4ed49a98a16) (w 0x24642e649db86fa 0x19a44824a118932 0x23ec21149058d52 0x10ac25a82b891f7)) (q (w 0x156a50ac0f71427 0x1b943614a1791ba 0x44c013810e8d87 0x286e2ca85a69433) (w 0x137c2d44a1d89b6 0xa6a510c601143f 0x8ac1b14a2381aa 0xcd41328200944b))) (q (q (w 0x289e1af83650662 0x802514c1b70569 0xa414d4a2b8662 0x14842f04a2d804e) (w 0x28c629984ac945f 0x12f2479c22d11e5 0xa144794a33808e 0xa961b2829f054a)) (q (w 0x23ce2e288af0ab5 0x28d62bf858d0539 0x16362bf858d0541 0x251bc3cf090d) (w 0x1cc4e546198c32 0x28e60af81310266 0x15aa51dc4690859 0x28f612d83630476)))) (q (q (q (w 0x100451fc5ad11e5 0x272c1788a389483 0x5440a68089010e 0x21e0af86330c7a) (w 0x53624784d90979 0x54616a831906bd 0xd0a178c1bb0571 0x113c2e44633858e)) (q (w 0x16740c982a09487 0x291e11b82b4948b 0xa0c44f82330571 0x292e24584ac9493) (w 0x18ce44f8a490c65 0x41a4cdc99b0541 0xaea083c0050006 0x279a526c19b0632))) (q (q (w 0x93439849e785aa 0x142c4b74a4f849e 0x1a1e344868694a3 0xcf415d823502b9) (w 0x295611582ba94a7 0x18ca52bc4010ab5 0xa0c14f8a4912a2 0x1c4c128875694b3)) (q (w 0x1cd4128889894b7 0x21ec128872c94bb 0x2986199836294bf 0x298e005800301b5) (w 0x17c2532c04d0569 0x1bcc3664a67939a 0x29a61538a088d9b 0x29ae18382f70401))))) (q (q (q (q (w 0xc5a536c3fb0ab5 0x12e218bc1ef03f2 0x29541b14a6f891e 0x10042f54a55866a) (w 0x9444174a7184a2 0x16b44ed4a738e46 0x1906344864093b7 0x29d640e82e90ec9)) (q (w 0x29de44482e90ee5 0x29e617f826506c9 0x177c53dc5850945 0x162428085e094fb) (w 0xc0c1af829f054a 0x29fe1be887e854b 0x5c40178215032d 0x7060b981c09503))) (q (q (w 0x152a2dfc5070b7d 0xdcc1ce454b8a06 0xe6e1b9839a873b 0xe221c3c371070d) (w 0xdc41c5438986e2 0x6f60b981bc8717 0x6fa0e1c1730385 0x140c2a441bf82e6)) (q (w 0x14b6280852c8a93 0x65a297c5010a5d 0x5c40ca419782e2 0x6660b88198832b) (w 0x267a541c59712fd 0x165c4a5499f8b26 0x2e616880b89297 0x147a4f4c50313d1)))) (q (q (q (w 0x13e428e451f89f2 0x146e27c851a8a3b 0x15021c9c36b0725 0x13f4246454189f6) (w 0x62e0b4818a891b 0x29f2474c0ff11d1 0xc344e34a7d8b32 0x234e0fe88d2938f)) (q (w 0xc12370c4c50dc1 0x13444ed4305898a 0x27b627d89ec93b7 0x254a4a8ca4912a1) (w 0xa9c4f749538e92 0x12960b484a493df 0x230bc6170001 0x187401140018c2a))) (q (q (w 0x185631580aa8047 0x7b2055c62d0155 0x19640f6461d8cae 0x836330820c83db) (w 0xb12315c67b0589 0x1a641d542c58cfa 0x195e34f83aa8c5b 0xeaa32cc6a10755)) (q (w 0x1abc21b43ab8d46 0x198635c848c886f 0x15ea246c6bb0919 0x1bb42bd467b8dd6) (w 0x15ee377857a8cfb 0x8a31cc7090c71 0x1bf431540238dfa 0x10de37e84368c57)))))) (q (q (q (q (q (w 0x18a233dc6fd0cf5 0x1bcc30a46298dca 0x19f6379867c8c2b 0x18da31fc6b70c7d) (w 0x1a2405546378d12 0x187637a861c8157 0x7b2316c6f50c59 0x1bc432441ed8dee)) (q (w 0x198637886608c93 0x195a000c6d90001 0x1ad431346578db2 0x191635a86448c4f) (w 0x185a344c6b50d15 0x1ad432c46178d6a 0x1a2e42480148cb3 0x521dac3b50029))) (q (q (w 0xdc400a437586ea 0x1a66423801486e3 0x521b3c3670029 0xebc00a437386e6) (w 0xeee1dd8014875f 0x5234fc7d90029 0x208400a46a1907e 0x1abe42a80148d47)) (q (w 0x5235ac84d0029 0x202c00a46b7906e 0x1aee42180148d73 0x5236cc7490029) (w 0x1fcc00a46e59076 0x1bb639380148dd7 0xefa00ac76b0029 0x1ebc1df40138026)))) (q (q (q (w 0x2600483be8ddf 0x1bba007c00f077d 0x1f0c34543bf8f86 0x2e60ba80b88d17) (w 0xd9a34cc7c10d31 0x165c4cc43678f5a 0x12360b7848c8ddf 0x1a7a330c16f0cc1)) (q (w 0x1eec350469f8f3e 0x1a8e3d586a28d43 0x1ad2357c7cf0d5d 0x1ecc35b46b58f8e) (w 0x1ae63d386b88de3 0x1b6235dc7bf0d75 0x1edc37246d98e7a 0x1bae3d186ea8dcb))) (q (q (w 0x52376c71b0dd9 0x166c4e340158ebe 0x1bd639e89528de7 0x126237bc1831385) (w 0x23ac14846fd8306 0xb943be47098306 0x9ec4a0471b85c6 0xa40cb472784fa)) (q (w 0x1c223a4c2a11336 0x2142384c8f50d7e 0x2244004800f0026 0x1a0435f84948ebf) (w 0x142c4b883590ade 0x1a023b5c4d30306 0xb8c22783590c3e 0x3a4428461f8192))))) (q (q (q (q (w 0x270414847a781e6 0x1c1437f86230d82 0x60c269850b0b8e 0x1ebe0d984bc8f57) (w 0x1f6638886790555 0x1fce29682190bc5 0x295a405c22d04e9 0x18d2410c2530a16)) (q (w 0x125c27c8207078a 0x14cc3fd4837892a 0x634150483b9002 0xba43b1483f8506) (w 0x1fcc2ef484385ca 0x211e201847e8fe7 0x212607980e90dd5 0x1252426c1b30975))) (q (q (w 0xa442b786690d86 0x142c0c184d30f56 0x9641318a2a90ab 0xd8a475c36506be) (w 0x29ac12c8953866a 0xb943b5497191d6 0x15cc42a476b849e 0x8e404e47ab8f56)) (q (w 0xcc14e4855845a 0x270646982851333 0xd7c379822d0402 0x5124e1c2a506ca) (w 0x24fa4e3c29b1502 0x23ba49fc4150826 0x23be2f285e30422 0x6960cf81a51281)))) (q (q (q (w 0x270e181859b1385 0x270614289c1053d 0x98e13182590401 0x122c29981a30959) (w 0x295e2c3842a9457 0xd62540c1a31495 0x13ec2a94a85849e 0x5a40e64a8789f2)) (q (w 0x3ec05e4a8982d6 0x34408f82870832 0x196436a851e9517 0x2a36269887c8a3f) (w 0x65a547c5bb0bc5 0x14cc525420f841e 0x2a4e23085ee9523 0x207a54ac1a30961))) (q (q (w 0x122c4fe4a978646 0x3c00986a293fb 0x15cc1544a998012 0x5bc24a87b89537) (w 0x142c2494a9d82d2 0xdbc41e8853153f 0x171c4494aa186d2 0x26a2551c4f909fe)) (q (w 0x11cc2164aa58b5a 0x2aa62d885c8954f 0x17b24acc50b12b1 0x10aa555c2210446) (w 0x1b4c28e4aad8206 0x1472316c4f90c5a 0xa0c14f451d840e 0x2ac616d8aa8955f)))))))) (q (q (q (q (q (q (q (w 0x292a01fc03f0961 0xfa111c223043e 0x122c249403f807a 0x166c181897e9567) (w 0x2ade2da85ee956b 0x171a55cc5770925 0xdc1b84abb9316 0x2afe00f81ce957b)) (q (w 0x24009800f0d41 0x2af60b88abc9583 0x10b2561c1030579 0x20b454c4ac588c2) (w 0x2b161c68ac49533 0x2b1e27c84fd0925 0x146a564c5b50bd9 0x1502565c6590daa))) (q (q (w 0x3c37845418db6 0x1b6e42f80130012 0xd5c566c93703a1 0x22de45b8352959f) (w 0xaaa568c1030f31 0xa362f488a9051a 0x73a364c6c903a1 0x122c0d18497132e)) (q (w 0x2b5648c849295a7 0x132454083e50961 0x10b21f2c1a30916 0x24bc4914ad7871a) (w 0x2b662dd85e0925f 0x165c4bf86ef032d 0x251429485e092ff 0x14645084adb8402)))) (q (q (q (w 0x25fa508c17f05ce 0x18ce44f863313a6 0xd4a56ec6790da1 0x1894326496f92de) (w 0x2b7e49b834e8c4b 0x122c0d186c90961 0x135c4c646c98992 0x55e0ab809e931b)) (q (w 0x996132825b0401 0x2b860ba81710539 0x2b8e217858b0979 0x1ad2572c25d0141) (w 0x2b9e4468013001e 0x2ba633f85e90555 0xb9c289899306b1 0x2bae49683589327))) (q (q (w 0x6f2146c3230519 0x2bb625e84b9046e 0x27c2577c1a3159d 0x10961538425115a) (w 0x106a4ccc999053d 0x71c2a9441b8b5a 0x2bc637184951496 0x512579c41906e9)) (q (w 0x17e42d24af580fa 0xdec28b849295ef 0xc7c0d382a895f3 0x2bee0d482ac863f) (w 0x2bf605180250141 0x16a257fc2e50b8d 0x16b44584b018c06 0x8e404748b18a66))))) (q (q (q (q (w 0x18520adc15b02b2 0x16b44ca46158232 0x17dc46149958a66 0x2c1645389a89607) (w 0xd061a081f90689 0xd1628585ad1225 0xa962ff859b0549 0x1aa489c5210bbd)) (q (w 0x43c08980dd0016 0x9944a94b079432 0x289e51382f714d6 0x452584ca1313dd) (w 0x186c2114b0b8e92 0x186e37f86a70d82 0x15d44bc4b0d8b9e 0x15c42e649798ade))) (q (q (w 0x1b0c35587010846 0x108a587c4930d8a 0x15c43628b118d56 0x2c4e4bc85cd0926) (w 0xe7258ac0f7021d 0x10ac2358b17808e 0x3c44624b198852 0x3c004806a9637)) (q (w 0x28ca58ec40d080e 0x148c24f4a33808a 0x142c56a85ce893f 0x1b3c4fe452385ca) (w 0x2b5607b84288b9f 0x16b44a3c9470e15 0x17f62fe8a26963f 0x34c513c0630229)))) (q (q (q (w 0x2bde2c98af69643 0x164c591c5f50b49 0x3dc485842a964b 0x10a41f8839c964f) (w 0x44a594c4190856 0x12aa595c05d01da 0x44a1c7c535071e 0x452596c05d01ea)) (q (w 0x452597c10f0086 0x266c0cb4b318056 0x64424e41978542 0x34c34f45258a4a) (w 0x123c24e4b33819a 0x2cde031810a966b 0x123c3094b3981a6 0x8ec523461389b6))) (q (q (w 0xa0c532889e948f 0x2cee02681be94cb 0x2a7a59ec4db0b45 0x23742a84b3f8916) (w 0x2d0629989c911bb 0x26225a1c9cd0bd9 0x11b43194b458616 0xa0c4f28105085a)) (q (w 0x122c2628494968f 0x5ac0b682a89693 0x2d362d688529697 0x2d3e2ca848f0b21) (w 0x1eaa5a8c3230555 0x18142414b5385ca 0x2d5e2fb848296ab 0x58419082e9125d)))))) (q (q (q (q (q (w 0x2d6e3c48b59889e 0x12040318601081d 0x1da406981150906 0x214c5aa881f16b6) (w 0x10f41d883b71606 0x1d1c07888390876 0x202421480b506ce 0x27da21dc43d087e)) (q (w 0x19c49a4b5b84ee 0x2d7e271839c96bb 0x17b254bcb55152d 0x1c2c37c835112ea) (w 0xb9433d86e90d02 0x16b41b7836d04f2 0x10ec41a49758646 0x2d8606b83668877))) (q (q (w 0x24ba21dc43b109d 0x259a5b1c2e9089e 0xdb413c82e50dd2 0x11ac4dd496786de) (w 0x206040860e9377 0x2d96009800906cd 0xfbc0ae4b678806 0x2da6202848487df)) (q (w 0x2a525b5c0c90525 0x2d9a5b6c36f06d6 0x2bc5b04b67880e 0x108c352835296c3) (w 0xda41b680c905c6 0x1a944cc87f08d4b 0xdbc1b4894e8d4b 0xdb42d586e896df)))) (q (q (q (w 0x940864b7186de 0x225b9c0d3028a 0x2dd6243846f079e 0x20f25bbc5f716ae) (w 0x212c53e83a909a2 0xf2c02980290d1a 0x240868b71080e 0x11bc0aa85df07f6)) (q (w 0x1d1c5ab8b77090e 0xc3c09b87f104f2 0xb24095812908b6 0x164c1b4884506d6) (w 0x2dd424141558bee 0x17942f185bb0256 0x17dc2c9884508b6 0x5943524b7182aa))) (q (q (w 0xc8c24284050e4a 0x115c004844508de 0x4a409382d30bc6 0x17dc0aa8b710ed2) (w 0x10ec40488451072 0x207c1b3884f0b26 0x20e42fb88ec82ab 0x2e416881290b12)) (q (w 0x2bdc427843b02aa 0x188c3634155909e 0x10aa169c29505a3 0x43a2c4c42907e2) (w 0x2d63a380b5015e 0x178e37486630525 0xa4a352c7070925 0xda41b680c911f6))))) (q (q (q (q (w 0x23b632781d28e0f 0x248a05ac0b502a9 0x2db43eb41558e0a 0x2dc62678b6c91f7) (w 0xd4a5bac2790dd1 0x13ac47d4b7795d2 0x9341ab48fb8986 0x2d9e4228b6696f3)) (q (w 0x259c42584450902 0x21024b3c5ad12ea 0x24cc3f84b7b8996 0x2df6261885312ce) (w 0x207a5bfc6050b51 0x2df62618b7f16fa 0x18345c0c9cd0955 0x2e0e1b7836b0a66))) (q (q (w 0xd4413b82d5053d 0x1b1c35e86870dd2 0x138c3eb8aa1049e 0x2e0c4208a1d0b4e) (w 0x2d844e286011096 0xc8c4b387f10b2e 0xdbc1b68b7d0b5a 0x213c05a88531072)) (q (w 0x2a8221dc8090876 0x16b45c18841143a 0xb944d4496790a6 0x2874499883d0fe2) (w 0x259c2618b7b16c3 0x229c35f8323109e 0x10ec23088c90e16 0x202405a88530b5a)))) (q (q (q (w 0x16a447d884096f7 0x2dec42586011442 0x16b4464870d0d9a 0x213c05a88531072) (w 0x10ee21d84611012 0x2a843f88b750d79 0xdbc1b685970b2a 0x14cc5c089c891f7)) (q (w 0x2dd62d6836f06d6 0x21043eb86cb16d9 0x9e451084eb0cf6 0x165c47d87f11096) (w 0x2dfc26185ad13ae 0xdbc1b6843b103e 0x2d4429884f1012 0x111424040b59072))) (q (q (w 0x1c042ad85c507f6 0x2a8435f86c30dbe 0xdb6429883d0a16 0x16a205ac0b50e8d) (w 0x60c169443b8c02 0x13c21442d396de 0x11c0894b6f884e 0x2df607a842d16f7)) (q (w 0x18458e8601090d 0x2dd422c81131096 0x11b42358127001e 0x118407a800b108a) (w 0x130c5bac839087a 0x1e225c0c85316fa 0x20e4454846d1146 0x137c4258aa10d7a))))))) (q (q (q (q (q (q (w 0x11842618b811082 0x21023c4c85316fa 0x2df43c484db16ea 0x20243a388530986) (w 0x3d43a34789816a 0x2df605f810e96eb 0x234c3f8827905a6 0x4ac1648b750e8e)) (q (w 0x2d4001800b1012 0x1f5c3c485930986 0xb4e26d883d09c6 0xb4e169846d1071) (w 0xe641698b750859 0x10f45b742d3816a 0xb4e05a82d3087e 0x4041cbc3970859))) (q (q (w 0x116c22b8127001e 0x105c42284830016 0x49e41c85f716de 0x207c425832311e1) (w 0x1184469caf7164a 0x2db4367870f024e 0x234a5b6c4c30fae 0xdac23085cf0e1e)) (q (w 0x212c274883d0986 0x21045b6812709d6 0x2d4404878905a6 0x212c4ba881e824f) (w 0x1604023842a85a7 0x1d1c07a85a70226 0x1e2653384aa8b9f 0x169a469c3231705)))) (q (q (q (w 0x173c05a4b6d8b26 0xfdc2a440b5824e 0x49e25e84b90372 0x49a0dcc57f0b4d) (w 0x10ac2168581139e 0x173e1cc84bd009a 0x12825bac5210939 0x1342154b818712)) (q (w 0x124c4528550970b 0x164c5a688fa914b 0x23ee2d485a50986 0x234a05ac0b51069) (w 0x212c40f85ad0996 0x17dc300860510a6 0x2d360d1893a91a7 0xa4a5c3c2790525))) (q (q (w 0xcbc1554b8985de 0x244e2cc89129717 0x17925c6c58716dd 0x9e433d4a37946e) (w 0x2e3e20384808cf7 0x2d9a05ac0b5109d 0x106405e4b67801e 0x2f607580cf050e)) (q (w 0x2b625b2c00f16c9 0x21145b34ad98a42 0x21145b24b678806 0xe5e07a839696cb) (w 0x2fc0864b9188d6 0x2e5610d852e9727 0x243a5cbc48f0941 0x1664517490f88d2))))) (q (q (q (q (w 0x11a42358b64945f 0x1c1e17787069733 0x1b045504b9b8ed2 0x248c49986ff0986) (w 0x207c42082e9143a 0x180430288d31096 0x1204222848510a6 0x1c1e13c8706973b)) (q (w 0x214c3b48b9d0fe2 0x1204222845708b2 0x1c1e3838852973b 0x1da438389c50fe1) (w 0x111422b845908f2 0x234c4204707973a 0x229c4b384c316c2 0x16b4465870b0d7e))) (q (q (w 0x1804425846110a6 0x121c302881f0646 0x121c2fb8b9d0e0e 0xb4c42947078e0e) (w 0xb4e2fb86010c0a 0x1c1e4048707109d 0x20d24b3c2e712e5 0x1c1c24289739732)) (q (w 0x2e6613c8b5096c3 0x2e6a4fec4c513f9 0x15625cdc44508aa 0x14ba5cec2530802) (w 0x130c2d34b9f8432 0x214c2d6884b1706 0x93c1b64b838b2e 0x130c26d84e30fae)))) (q (q (q (w 0x16b44b98ba19266 0x2e0c420884b10a6 0x207c16987f10646 0x202438386010c0a) (w 0x1c1e4278b610bee 0x21025b0c47d0b49 0x234c42587f11742 0x16ac241860105a6)) (q (w 0x170405a88090886 0x2e864278b55103e 0x2d845d084171069 0x21025d0c707109e) (w 0x7445b8819b0982 0x1a5c34686551212 0x135c128805b0752 0xfb41f4884b0e4a))) (q (q (w 0x2e845b28b67080a 0xfec404836906d6 0x27545504ba18e0e 0x7445b8819b1082) (w 0x1a3432a86bf1212 0x16c1d486970d1e 0x212c39284d704a2 0x2d945b3840507d2)) (q (w 0x17041fd836906d6 0x162c5b084429747 0x2e8c05a8ba10b0a 0x2d86404884f0e0e) (w 0x1fc45cdc2791735 0x15f42c085970886 0x2d44048ba316c2 0x20d25b0c707109e)))))) (q (q (q (q (q (w 0x2104260858b084e 0x24240e88b710336 0xea434b868d0caa 0x212c392825100b6) (w 0x2d9c20283ed07d2 0xda41b5845316ca 0x164c2d084c307f6 0x1c1c40484830bee)) (q (w 0x213c5b088530bee 0x13ac425497392e6 0x2d8623d85a911f6 0x1fc42218b9b10a5) (w 0x25dc2be85810b26 0x202430084eb0b42 0x22c25b8c84f016a 0x20f4221850b088a))) (q (q (w 0x15f42c088531082 0x2c0c26184e309d2 0xfec05a85a90b4a 0x1c1c5b08b711096) (w 0x25cc3eb8809109e 0x110e27185a6816b 0x1fc45c185971082 0x17dc23e82d3152e)) (q (w 0x2d845b880b505a7 0x1f5c383884f1012 0xb4c47d40b592e6 0x2d945b383eb1096) (w 0x1c1c4278809016a 0x16a205ac9730fae 0x23ec40442d389d6 0x2d4203884b109e)))) (q (q (q (w 0x13441b648fb8e0e 0x234c4208613107a 0x214c40f85ad04a6 0x23ec2fb860508f6) (w 0xf3c204884b0e4a 0x1c1c05a83cb080e 0x2d641c884f1012 0xa421b6c24f0ab1)) (q (w 0xc3c470470785ca 0x13c60e284f08e4b 0x2026030806706cd 0x10a2469c39d084d) (w 0x286c42748fb882e 0x2a5e14582b892e7 0x106415c81b31631 0x2d407b88090516))) (q (q (w 0xfc45bd839c9013 0x3dc5b0c42b0852 0x14cc3c44b65816a 0xadc216831908c2) (w 0x2d944f8858f13ca 0x212c420883501ee 0xdac27284e9143a 0x130c05a836f0f5a)) (q (w 0x168a1b5c84f12e6 0x1f5a3c4c5930bea 0x212c08986531012 0x16a45bf8601103e) (w 0x2c0c429836b107a 0x66c2cb87f11072 0x2d407b85830572 0x194c5af8b088ca7))))) (q (q (q (q (w 0x10a4215846b13ca 0x3dc41c85810b06 0x35452c4653816a 0xb9417487f10ed2) (w 0x2a8436187011352 0x130c425881f0b5a 0x16942d386010c0a 0x21143d680f70ca6)) (q (w 0x2c0c429836b107a 0xdae41a80b51072 0x213a329c58f056d 0x6cc15c436b86d6) (w 0x1140238b268ed3 0x1e2626f87889013 0x2bca10ac2150329 0x207e21684290732))) (q (q (w 0x20f622c807d027d 0xab418d80a91281 0x286a420c2a9063e 0x8c42a4484b89ca) (w 0x63c142829c8463 0x235e12a88d692e7 0x2a861e484330755 0xe3a579c0370329)) (q (w 0x32c30c438f8996 0x4c36c4b098186 0x2d963aa8009001e 0x243e2298417121d) (w 0x2b9a166c2cd0251 0x2a82573c88d0012 0xa4c2e3801f0c32 0x77a5b3c2910b92)))) (q (q (q (w 0xa4a5b8c033004e 0xb340ac47278e4e 0x2dee17685c8859b 0x2a225c1c0f70859) (w 0x93c269892b0cde 0x5b40b586010f8a 0x5a40b687069737 0x2e8630287b48e0f)) (q (w 0x93c38c80690f39 0x19fc1a8471984a6 0x24ac1918ba38bd2 0x1ec25d2c16d02d6) (w 0x1c443064ba781ee 0x1e9449583230cf2 0x5ac50e87bd174e 0x138c4994ba982da))) (q (q (w 0xb943ce87a11757 0x1b843de8ba51736 0x2e6e30087c502d6 0x1ee45cd8ba70f49) (w 0x18043e285ad1752 0x17dc3da4b9b8f6a 0x1ed25cdcb9b0f9a 0x1c643e28ba58c02)) (q (w 0x4545d087a91736 0x1ed238cc0bf16fa 0x14cc3de4b7d9606 0x2a244cb8a9c9737) (w 0x1e743dc824f0a16 0x265e26184e309b6 0x3dc3878987113d 0x14cc25687b10d9e))))))))) (q (q (q (q (q (q (q (q (w 0x18043e289970f7a 0x27642d284c30f52 0x165c0b7816b1266 0x2df43e685ad0e76) (w 0x2e9e1be8496930f 0x261c3da4ba98d7e 0x2eb607b842a930f 0x1ef250aca1513dd)) (q (w 0x4144714a319462 0x5bc0b48ba691c7 0x2ec60b08352975f 0x44a4c3c9870f91) (w 0x163c1504bb39012 0x2ede58187c8976b 0x2ee622b852d0bc1 0x1ed2533ca670959))) (q (q (w 0x265c3e24bb7976e 0x24e42f6499789be 0x16b449583231777 0x261c3d2816d02d6) (w 0xe224c3cbb70f9a 0x2e6c3e24bbd87a2 0x16942d38601132e 0x2edc3e689870f6a)) (q (w 0x11844e449878b2e 0x1ea44eb87b4932f 0x1ed63e48597130e 0x261e3dc850b1539) (w 0x25ce2ce82f312e5 0xe6e25d83f30735 0xfce3da87070f41 0xd8254ecbaf0f71)))) (q (q (q (w 0x2a241488319047e 0x19e432a86231696 0x1ed43d0816902da 0xa5438c873a86c3) (w 0x1ed43d0816902da 0x2d2e1f584868e33 0xfca108c2110a59 0x1ee42618baf05a2)) (q (w 0xfce2c987cd0b2a 0x16a2296c4d5175d 0x2e942d28ba507e6 0xb4e30182d287e7) (w 0x1ea25cdc3f30f52 0x27ba580c3f31602 0x16944f7c5810b06 0x1b1c1b087a50e76))) (q (q (w 0x139426f87b90a5a 0x180c3d88b010986 0x2e6c3ce83f30f52 0x261c26d8a3086c3) (w 0x198c33489090d86 0xd843e2816f02d6 0x135c544416f8986 0x26841b087c5049e)) (q (w 0xb9449243f38cd2 0x164c3dc87cd0a16 0xd843e285a70b2a 0x188c38287b50f42) (w 0x130c2748a9c8a5b 0xfcc3ce852d0e77 0x16a21f9c6690d86 0x1b0c39d852d9742))))) (q (q (q (q (w 0x1cee1f987a90cd2 0x1e961f98ba10f51 0x1ee43e684d3130d 0xd843e285950b26) (w 0x1cec3ce86690d86 0x1cec3d285a08e77 0x1cee39d85a48f4b 0x1cec2fc816f0f99)) (q (w 0x5be1f987a90f4a 0x1c1c3e643f38e32 0x1ed43d08b7d0e0f 0x276c3dc471982de) (w 0x1f141f985a50b2a 0x2bdc3e6816906c2 0x1b8239dc7190f52 0x1cec16a8365047e))) (q (q (w 0x1ee40b584e30f7a 0x1f141f985a50b2a 0x1ea457b87cd06c2 0x8fc1b2473b8e32) (w 0xa440e682d50f4b 0x1b1c32a873b0f3a 0x2bdc2ca87cd130e 0x5a40b6816b0b4a)) (q (w 0x1ed43d083610f8a 0x1ea41f984c302de 0x5ae29681698e32 0xfcc2d085930e0d) (w 0x5bc0b4816b0f52 0x4520b4c7b50f42 0x5a43e4416b80ce 0x5b6329842882d3)))) (q (q (q (w 0x15b201bc0370711 0x28da0b7c527080e 0x1034242436188ae 0x149e16a836487e7) (w 0x1d1a296c809075d 0xdbc330436b86d6 0xdbe1b7848c8ca7 0x2d121ecc3d91729)) (q (w 0x166456c448d8b3a 0x1c1e27c8aa08cc3 0x208238cc4cd1455 0x2c594473b89a2) (w 0x147e27c851e8e8f 0x2cc23cec4031639 0x17fc4b847a1806a 0x1ec62cd8ada8f53))) (q (q (w 0x264a3dac4c915a5 0x27645a347b98496 0x1f162648a808f7b 0x1c923e4c48b129d) (w 0xfc4a0472588b6 0xa4411082c10152 0x253415681cd052a 0x9e433c86550c46)) (q (w 0xa42110c1690346 0x188c11081cd040a 0x8160d182790caa 0x88c11486250399) (w 0x8863e281a30992 0x8401f80a90c2d 0x17a414a8497055a 0x193c32688f50d7e)))))) (q (q (q (q (q (w 0x122c15380b504f2 0x5a40d184c90306 0x188c46082048043 0x81615380b504f2) (w 0x185c2d784150af5 0x6c1e2854f0a3a 0x1b1c24b8495106e 0x73c0e6803b040a)) (q (w 0x197430e86d30042 0x12c41f282a7016a 0x88424581a30992 0x1f1427d818304f2) (w 0x24fc2bd402182d2 0x5a41e2862d0b62 0x16dc209857a8443 0x153c10380210442))) (q (q (w 0x8143638497092a 0x13ec1f282a7016a 0x73c01d81cd0f8a 0x122c0d184c90962) (w 0x81622d87668077 0x125a110c4eb0b45 0x12b2111c29505a2 0x21e4560422991b6)) (q (w 0x14a418685e4878b 0x2c00180dc861b 0x1476528835887cb 0x43a294c0d7144d) (w 0x1da22dbc0eb019e 0x4c37646258b06 0x18b6397800f0012 0x179a3e6cb4b0905)))) (q (q (q (w 0xcdc15d482188b6 0x87c1138558906f 0x89e35f86f6843f 0xc8c13c8ae906a1) (w 0xaa401e80e49183 0x11c21640e58556 0x26f42f848db8086 0x1c143438350924b)) (q (w 0x10242028008927f 0x2160b480849283 0x21a4a7c1691395 0x5a451c408782d2) (w 0x261e0b489ec92e3 0x20d2c1690349 0x5a430c400182d2 0x18460b486108c33))) (q (q (w 0x197230bc1690c2d 0x5a432f465d82d2 0x196e0b4865a8cbf 0x7b230ec1690c39) (w 0x5a431a41ed82d2 0x21060b488408c6b 0x2d9a393c1690e4d 0x5a4584499382d2)) (q (w 0x18d41bd849282d3 0x334069885086f7 0x272e30b865c937b 0x110a4f6c3910961) (w 0x28ae07b8a278c4a 0x28c642c81830fb5 0x2a4251bc06903bd 0x185c3254a398336))))) (q (q (q (q (w 0x1a4089464b8316 0x2a062748a1a94a3 0x1b92544c0610225 0x21b40098009001e) (w 0x2a7630c83aa9523 0x2532550c5770959 0x69c29f832d1776 0x106407e84289583)) (q (w 0x2b660c1829495a7 0x2b6e0f2802903c1 0x86e10d82190289 0x4a24c2c1731309) (w 0x43205dc0bb087e 0xada094c0f511b6 0x10b221fc58f01ee 0x192a574c81f073a))) (q (q (w 0x192e1488293003e 0x2c060da83990979 0x23d422780c9134d 0x35c52249a7914e) (w 0xf541e784809613 0x2ca61718b6a963b 0xe2254ec3791539 0x194438647a18f42)) (q (w 0x13340d185ed039a 0x2712598c5ad0a66 0x13c3454b4586ba 0x45408980d3019a) (w 0x66c02984c10eaa 0x24144ab81d30eee 0x1bf436386c30caa 0x1f94285837d0306)))) (q (q (q (w 0x137c2718895111a 0x16a457b83c50986 0x8fc5a287ff143a 0xef41dc83b30a06) (w 0x2d1e448835d0a0a 0x140428385990bc1 0x2d9e0cd84c09697 0xae25bec18303a5)) (q (w 0x2d144484b9581ee 0x2e6e1ce842a968b 0x2e8608980ad0229 0x2534337c66f03a1) (w 0x14c0ee87e50346 0xa525d2c4c3047e 0xd1a5d7c2ab1172 0x44c5d0868b01da))) (q (q (w 0x7fc0fd82a7174a 0x1ffc5a388830632 0xd7444885a9168a 0x3a4079868a976f) (w 0x1140ee81be9777 0x160c5dd81130572 0x16a45db88170b4a 0x2d1c1ae81fb1122)) (q (w 0x286407b885e83bb 0x142c5874bb783ba 0x1782587c2ef089e 0x2c3c44a8bbb8b26) (w 0x13a41e2837d0916 0xef41dc83b30a0e 0x78c44884c30a02 0x1ddc08a80bf0066))))))) (q (q (q (q (q (q (w 0x9ac5ae8067111a 0x7ec0e1835b06ba 0x2d143ff81dd0006 0x2efe5a38883176e) (w 0x1ddc5a58b891129 0x60c05f80d310f2 0x130c5d281cd022a 0x19c447a81a3047e)) (q (w 0x9e415586751342 0x22425a5ca1901be 0x2efc3f28b4b0b52 0xc640ee8bb7102e) (w 0x2d1c441835b06ba 0x25320eecb450ffe 0x16b4306435b8346 0xd125a2c8a906bb))) (q (q (w 0x141c5dd4b478a66 0xdf43e445078a02 0x228423189869697 0x7745b24b898bda) (w 0x7761d983b9077a 0x16a25d2c5950b49 0x2e9443c4bb789ca 0x2efe3018bb69777)) (q (w 0x66c0d182b5102d 0x2f0e197835c9783 0x5e425187a10ea9 0x141428083b3039a) (w 0x2f163f2888d099a 0xecc44886051521 0x12ca5e3c3bd0772 0x144c31a4ad795ae)))) (q (q (q (w 0x2f2e5e385a49793 0x2f3643c88910b2a 0x2f025e7c1bf0569 0x82c0104bc18506) (w 0x9e41ad82910652 0x193448485e911ea 0x60c32786bf092a 0x141a010c4c90916)) (q (w 0x180c1af45078bf2 0x141c44a850b111a 0xada283c1dd05aa 0x9dc59dc2b51676) (w 0x8440b85070522 0x193c47a86bf092a 0x122c25381dd03f6 0x1f940c188910992))) (q (q (w 0x3dc5b24507979a 0x66c0d188170576 0x8fc0c18507039a 0x1f945e684c903ba) (w 0xecc1dc83bd0db6 0x68c5e088168a0f 0x223437088949783 0x2f042d286030bf2)) (q (w 0x141c3ff45f98b2e 0x1f940ee823f0bf2 0x2f3a283c891179a 0x7322fcca650506) (w 0x2bdc4484bc18042 0xb0432f4bcd912a 0x26a41c783ab0412 0x24242198af9092a))))) (q (q (q (q (w 0x22c411286bf114e 0x2d1c28586df0dba 0x17ac2ac848b0dc2 0x130c2748401078a) (w 0xef41dc83b30b52 0x16b4299884509ee 0x18b4135888d1122 0xecc1de83b904d2)) (q (w 0x2f1c5e6823f0a0e 0x60c4c082b4844b 0x9ae0e881d30336 0xfec4368605090d) (w 0x1b9c2e2855b088a 0x8fc3278655114e 0x223428585ad0986 0x220c26d83c509be))) (q (q (w 0xee41d983bd044a 0x74c49882908583 0x1ffa1dec18304f2 0x225416a85970f56) (w 0x1814581835f0b4a 0x1274579849a8a0f 0x223428388788c5b 0x2d7c5108a1d0fca)) (q (w 0xee4448886d16fe 0x776112888303ba 0x220c0ee839910bd 0x1340de41dd844a) (w 0x1b8602689f48a0f 0x2f2a498c60510d9 0x255a4c0c8910b2e 0x225443c888d0582)))) (q (q (q (w 0x8fc57b8a1d09be 0x13040eb87e50336 0x220c0ee85030972 0x26043ff8505044a) (w 0x2c1433841d79122 0x16b43ff894d05ca 0x225443c8597111a 0x169c40b8a210646)) (q (w 0x6cc4368b03143a 0x140c27184bb0336 0x22440eb882d0a0a 0x1804206856483bb) (w 0x9bc13884df10da 0x140c0fa889103ba 0x7760eb850103f6 0x2132112c0f70225))) (q (q (w 0x10a2160c5050a06 0x3bc089484d9216 0x824105849492af 0x260601981148413) (w 0x3dc15d49f58332 0x40c15d4af3902e 0x2c1645e835095f3 0x1c1a5a3c4c5168d)) (q (w 0x6a429e870782d2 0x232414985c71246 0x23d4453894d0bda 0x19fc34085e91152) (w 0x16b4191827906a2 0x3bc1a1453d85ca 0x169c2c182b50572 0x22525e3c1ff03f6)))))) (q (q (q (q (q (w 0x35418a4bcd8a7a 0x22425e7c29d0542 0x27d40f14bd19266 0x153413a875500d2) (w 0x2f440eb81fb03ea 0x17d45e642758922 0x21145e385a9102e 0x774441882d047e)) (q (w 0x2f443ff81d71122 0x9d613a888d0eaa 0x169c4fac5830569 0x2f1e18c8323102e) (w 0x9d45e6ca1b10f1 0x60c5e042759122 0x21b25e0c4c90346 0x9c42d48bd18c02))) (q (q (w 0x7ec0eb81f504ea 0x2be440b42759122 0x2f041a18af295f3 0x27141f987ff08da) (w 0x774441823f03fe 0x139443c826f0fca 0x7d4138856310da 0x217c0eb827503f6)) (q (w 0x2c0c43641ff8eaa 0x8fc5a3889504df 0x13ac44684e910f2 0x774441827503fe) (w 0xc8c57c879483ff 0x7fc13ac319064e 0x75e42f81d7105a 0x7fe2158b170219)))) (q (q (q (w 0x70a0ebc1d71121 0x158e08986e101ee 0x75602281d5037d 0xe72579c0511709) (w 0x158c42f4af980a2 0x75c0fd81dd03aa 0x24c42d441d58eaa 0xaac054864a83af)) (q (w 0x6a413c835b0526 0xb944ad89671352 0x1c4431186790b5a 0xc8c1ae870b114e) (w 0x205c0cd895a83bb 0x141428182c10976 0xd740cd8bc68583 0x19e41608883060a))) (q (q (w 0x26a437c88a90e0a 0x24cc3ff82e50b5a 0x180444681d7105a 0x16a45b6889510da) (w 0xb043d587e48583 0xb942d48601111a 0x225443689330ffe 0x2f340eb882d16da)) (q (w 0x24243608af083af 0x122c37c86ff0e02 0x158e18c835c8583 0xd943d5c2d513b5) (w 0x137c3f2888d0306 0x22540eb81d509c6 0x1ffc436860515ee 0x217a578cbcb0b2e))))) (q (q (q (q (w 0x66c40b8755164e 0xea445a87b5071a 0x1b1402d86550d2a 0x1f240c1872f0d8e) (w 0xdf43f283fb081a 0x140c44684eb0ad6 0x75c26181d50a02 0x1af445485628a07)) (q (w 0x122c285837d0926 0x7560ea83628ac7 0x75234acb450d79 0x2bc444185030ac6) (w 0x18145e585970ffe 0x22540eb84c310da 0x21320eacbbb15ee 0x24c40ea456395f2))) (q (q (w 0x154c1a5860c83ab 0x229c36e870f1352 0x142c36589090d9e 0x1a921a5c5ad0a66) (w 0x66c13a835d06fa 0x9d61a58a4b10be 0x230c44a850b0a66 0x22340ea882d0986)) (q (w 0x13a443c848b09d6 0x1a960eb84e31106 0x1f9435285f710d9 0x225428582748d4b) (w 0x223424585330d4a 0x13a4275888310f2 0x75c26187e509c6 0x1ffa13ac1d5105a)))) (q (q (q (w 0x21b42d285970a06 0x139443c84df1106 0x1ffa281c1d7111a 0x7d416a82e512fe) (w 0x9d40e281d5105a 0x22345e8850283eb 0x205c2fc87fe8a07 0x1a960bc81d28bf3)) (q (w 0x1436287850d0c69 0x1dac38c83190bf1 0x9bc44a834b168e 0x75c26181fb1106) (w 0x20b4281824f038a 0x9aa0fdc27503aa 0x1a1c32a83510632 0x130c0fa89a90e0a))) (q (q (w 0x20b4281824f03ae 0x7d643c827503aa 0x1ddc3ff80d5138d 0x4bc16a82e5088a) (w 0x229c1ab83510b8a 0x232c388870b0d0e 0x26a2097c5ad0646 0x14cc5a382c1069a)) (q (w 0x44a0fdc88303f6 0x7d407b826b80a6 0x207a0fac5ad0eaa 0xb06078826f9432) (w 0x18d41a6c3ff0ab5 0x1a1416d82e70dc6 0x211427b83570a3a 0x4a434544f78a16)))))))) (q (q (q (q (q (q (q (w 0x1ddc39780d50a52 0x13dc0b081630b6e 0x14e4160879508c6 0x4bc1a284610a76) (w 0x1f0c0fa88170646 0x1d5412781d70986 0x2d4c3ff85ad0a16 0x9d428181c510f2)) (q (w 0x225442f81d5105a 0x16b40fd886d1606 0x21e458188950a16 0x140c12781d70986) (w 0x21b413a81d5105a 0x7140d18bc4825f 0x2864404868a83eb 0x205c07b87470226))) (q (q (w 0x2724388865503ea 0x20b4281824f0a9a 0x136c441827503aa 0x16b4097859503ae) (w 0x21b43aa8b03112a 0x5e43d084a283eb 0x14041d983231662 0x2e0a0fdc24f0a0a)) (q (w 0x7ec40b80f70ac6 0x20b41dc81f508c2 0x165413a850303aa 0x75c09784db1106) (w 0x21b43aa8b03112a 0x60c148412f90be 0x75e1918aee83ab 0x26a20fac93703a5)))) (q (q (q (w 0x23341a841fb927e 0x12c1ce427586ba 0xee60bc84a28767 0x1b4a27bc27b0521) (w 0x69425845018c3a 0x6141c184968a07 0x141618e8ac8892f 0xf7e1ef85390ab1)) (q (w 0x196c28ec1a10c21 0x187612783508bf3 0x1a2e2d882df0b8d 0x2722362c53b0cb5) (w 0xf0c2ad46cb8b5a 0xc9418e865c8787 0x1c66501860c8da7 0x2c6a097c12f1121))) (q (q (w 0x66c259472f8b02 0x1d562b784ac8967 0xa423b5c5331392 0x188c1a8894d038e) (w 0x18ba0e3c6870cf2 0x1992000c0e50002 0x166424e40e58516 0x199606586108c5f)) (q (w 0x114632b86b108a1 0x1c9232bc5190b8d 0x16c42e346b18bf6 0x1c9619185ec8b63) (w 0xa623bbc2530ab5 0x195a3cac18305c6 0x9fc32e465785ce 0x35418089c68f87))))) (q (q (q (q (w 0xc0c2ff83648fcb 0x1dac52688f08fff 0x205e0dd84bc8ed7 0xcc419a81730401) (w 0x20b609782b70572 0x2ada422c019157d 0x5ec252485f8652 0x196a436c18304f2)) (q (w 0x1a72121c2490486 0x2092124c44b088e 0xb7c27b4205840a 0x11441e483c289ef) (w 0x85601782148787 0xf0e1ef84330785 0x21e624784d90935 0xcca100c12f0401))) (q (q (w 0x4bc4a84333825e 0xbf609782fc9107 0x250a446c12f1321 0x4bc4c74891825e) (w 0xbd609782f4912b 0x2982498c12f13fd 0x4bc5354937825e 0x251609789449287)) (q (w 0x224a8c12f14b1 0x4bc4e14009825e 0x23ae09788ea931f 0x98a477c12f11dd) (w 0x4bc0074263825e 0x4e0978012801f 0x1e723d8c12f0f61 0x4bc132479d825e)))) (q (q (q (w 0x17f609785fc84cb 0x1ea24b2c12f12c9 0x4bc46b47a9825e 0x2506097894091af) (w 0x732097c12f1309 0x243754985847e 0x270e127855a9323 0x1fdc41287e50edd)) (q (w 0x2b844c747e58e9a 0x1ae24c7c3030b36 0x1aba4ffc0090026 0x3c35d4a038026) (w 0x2aa526c0090026 0x3c4c840ab8232 0x1a7a4c8c0130233 0x2ee252cc0090026))) (q (q (w 0x235c47789730b76 0x1ffc46c82550de6 0x235a2ddc59b0606 0x23661b2835f0662) (w 0xbdc4a188d712a5 0x122c24a48d991b2 0x25ce166815c92a7 0xdba01cc07b0071)) (q (w 0x13745cb4a618cbe 0x240078a0294d7 0x192c10183509407 0xba43b042038522) (w 0x5d40b882a08c97 0x1cdc0648740956f 0x2bc60348114957f 0x1b92598c50b0931)))))) (q (q (q (q (q (w 0x8025c2c0cd01a6 0x5219dc33d0676 0x2e5e0048013001e 0x1cdc06880d90db1) (w 0x2ae13e80aa9773 0x2eee17081870521 0x27fa52cc00f14b1 0xcc410049ff801e)) (q (w 0x16ee2ff85ba8663 0xd7c1b2825f0665 0xbdc46b893684bf 0xcd419842f7860e) (w 0x166c57085ba8663 0x79427381988667 0xdfc54e45bb83be 0x24de29d85ec86ff))) (q (q (w 0xd4254ec60712c9 0x14ec2a94aab9556 0x2b6c0cc81e0978b 0x2f2e077810e978f) (w 0x5c43d1894b0f95 0x138c1cd84bc979b 0x2f464f484ba8737 0x3cc0748b030d5d)) (q (w 0x2f5627187fa97a7 0x25425ebc23b13d1 0x2f66141899b105a 0x8825edc3270f31) (w 0x3cc06d4bdd8c02 0x26a206dc0ad0006 0x151425d48af915e 0x2f8622a875e97bf)))) (q (q (q (w 0x2f8e20284090ebd 0x288a5f2c5470ad5 0x13ac21d4a23861e 0x262e4c589ac97cf) (w 0x2fa603380610d5d 0x128424e83d10a5d 0x2d165a286f897d7 0x2fb62508bbd0939)) (q (w 0x2fbe06a888d0535 0x12ea5f8c6870dcd 0x19f437f4bf38a62 0x127401a8bbc97eb) (w 0x69c2564bbd8942 0x14445e44bf78a6e 0x115422c80129793 0x22461c4889097f3))) (q (q (w 0x4625f0c45917c1 0x264208cc45517f2 0x2aaa5fdc45308ae 0x9145e24325864a) (w 0x1a1c31182029557 0xe6e0d9839a8407 0x5a60b4836f0af5 0xdca1b7cb431495)) (q (w 0x8ac0e1457b93ca 0x2f160f381e30387 0x2ff622584470c69 0xaf2280c5010a35) (w 0x101c2434bff867a 0x300e22c8b649803 0x16a2602c8f51651 0x3a415c4c0789c6))))) (q (q (q (q (w 0xbbc4bc8b0e9813 0x30360648c0b889e 0x19c2607cb7f10cd 0x115c3af4c05980a) (w 0xbdc12f4c1188a6 0xbde19388f084bf 0xea609cb0310d1 0x198c1c18c159212)) (q (w 0x122c01082950446 0x21b21c1c2790306 0x604252486d8302 0x23be11688ee894b) (w 0x305e26f84e510e9 0x306640884e51031 0x1b1c35e86551829 0x9e42458183092a))) (q (q (w 0x305605682b8892b 0x1bda1b4c36906fd 0x1ab435486230d86 0x1aa6436829486ff) (w 0x1ab643e84d1112d 0xea37bc59916e9 0x1afc4d086cf092e 0x60c24586710cea)) (q (w 0x3bc52a486d84f2 0x4cc03a897096eb 0x2f465e884bc92e3 0x99260dc59910f9) (w 0x21b41ad4c1d8cc2 0xd6a436c3230992 0xc8c59488b99172 0x13244a94c1f84f2)))) (q (q (q (w 0x151e2a3856492a7 0x1272610c8cd1219 0x140a611c62d0426 0x140e2bb827d04f6) (w 0x309618c89bf0f21 0xe0a59ac4d91669 0x27ec5a443838992 0x27c117827093f7)) (q (w 0x1a041a8422f814a 0xc9c3c24b498e12 0x177c1e787f2984f 0x2ffe0db8bfe8fe7) (w 0xa42614c2791651 0x34c4ce4c2b82f6 0x3086610896c933b 0xa4a21ec43d0255))) (q (q (w 0x1a0445488f5121a 0xa4a486c3510cfe 0x30b613c8323160a 0x2c22617c05d10a1) (w 0x165459e4b098506 0x1f2626487c8967b 0xd2a0b7c5fb02dd 0x13545a5434b898a)) (q (w 0x2ae06080aa9697 0xb02441cab71105 0x13e45e442c188da 0x143627c850c9793) (w 0x2c3a4a8cab712a1 0x132424a4b0f8192 0x27ee26289fa892b 0xf0a01dc1830075))))))) (q (q (q (q (q (q (w 0xc3c47243c3950e 0xc0c19948e58b36 0x269e17789a68667 0x260a543c5ff04bd) (w 0x23c453387110aee 0x133c44249838a66 0x101452c4c3189ae 0x24244d0803a9867)) (q (w 0x17841088364986b 0x12c656e84b08423 0x25e04b86290d09 0xd4a56ec9bd021d) (w 0x16cc31a4c219842 0x1fb40648764986f 0x30ee06487729873 0x3243b84c3d8ff6))) (q (q (w 0x1d240884c3f8ff2 0x310628684928e93 0x1832621c6e30ce9 0xf2c1c44c458eaa) (w 0x1cdc5dc88fc988f 0x2514547820091fb 0x37c5cc4a8f8b36 0x89e47a82269893)) (q (w 0x282313c6270cb9 0x6dc100426384c6 0x54c4a0809e9897 0x23bc1b2409f8242) (w 0x13c3d7415386be 0x6621cdc4e30736 0x6660f08adb042e 0x197204fc07b013d)))) (q (q (q (w 0xa4a10bc2dd05d6 0x9340e942dd84f6 0x496092801291df 0x156c2ac85150d89) (w 0x145634e824307fe 0x1b16196819d1299 0x1c72626c3fb1385 0x202a627c24f04a6)) (q (w 0x197c2a0480b93a6 0x31462cc8b348a83 0x752582cb0503a9 0x8cc4a14c5384f2) (w 0x66262ac36306ca 0x138409785670a42 0x188c4228ad8825f 0x12544a986c70caa))) (q (q (w 0x68c13c84c90306 0x12562c28a2e8333 0x103a2b3c11b0cb5 0x132c3f048458f52) (w 0x2a3a4a9cc310fce 0x16c477430d861a 0xc1c181862c91df 0x148448988e10b0a)) (q (w 0x97612e8200951f 0x1e8a62bc1bb0569 0x8e44a14ae195c2 0x1a4051836506c6) (w 0x28dc376423984d2 0x1c006817102e6 0xb8c5d84a378022 0x31662038b649763))))) (q (q (q (q (w 0x308a519ca330219 0x1843724c238bb2 0x23b602d88ec98b7 0x2d241a883a503e9) (w 0x1f4a0fac18309aa 0x15c0114b498646 0x6241c080c500e2 0x1c647385a680af)) (q (w 0x44c06688090d31 0xbbc3ba810f1432 0x11842f8418981ee 0xe0615d884d0632) (w 0xe7262ecb0310d5 0x10ac57983f1096a 0x160c2c785a70852 0x2b1a62fc0f7056e))) (q (q (w 0x220450e887706fa 0x1afc27e84c314ce 0x299e27d85f10e16 0x2b1e27f81891351) (w 0x20ac56386031115 0x24cc43b87fd15fe 0x1c2c4538a671436 0x13ec27f84f90be2)) (q (w 0x224c62f83190336 0x2d0c2574a6798ba 0x169c26184b51102 0x10b4214838d0b02) (w 0x13ec27f8a6708c2 0xc640cd80f709fa 0xfc45af44af98be 0x2854214842b15e6)))) (q (q (q (w 0x12bc2d285a90b02 0xace07b8c5f0566 0x1c2c45381891545 0xae414187fd0702) (w 0x13ec62e88930566 0x1d4c40a888f01ee 0x150c537418990ba 0x12be2c084268567)) (q (w 0x17e227ec37d161d 0x184412445f9833a 0x180444c424986d6 0x153c57f481590e6) (w 0x188c45487050bda 0x9e41498c2d0cc6 0xfbc24048818b5a 0x58430f43ef88de))) (q (q (w 0x299e07b82bc88df 0x10a421584730739 0x142c269855288e7 0xcb40d3836e94df) (w 0x12e402881bc865b 0x199c2e6436f8976 0xbbc064844f0526 0x28961198a248b9b)) (q (w 0x120a563c4d30931 0x2dbc1ce4b5f88a6 0x9e46028b9898bb 0x17f44224c059036) (w 0x1e2422c3b1076e 0x11a45af40798c4e 0x121a5afc5ff0c4f 0x1ecc2ff8453108a)))))) (q (q (q (q (q (w 0xcc41af484596be 0x2ad655a83030322 0x2aca5afc6bf1565 0x17fc4614c5f86fa) (w 0x318e26a887c98c3 0x2a3c632c4d7112d 0x1fa42ff8c630b32 0x31843ac4a8f8986)) (q (w 0x13040b98c4a98c3 0x4c06e4c4b891e 0x295407b847698c7 0x103c1b0894316ea) (w 0x17fc24187cd090e 0x31843d485fd108a 0x17f653487b288ef 0x218a23bcc6108ee))) (q (q (w 0x2ad44c748459606 0x31842ff85fd11b2 0x211407b8b0694ab 0x17f446c87a914aa) (w 0x17fc630847708b6 0x374035811488ef 0x141e51285068f53 0x2116213858b0981)) (q (w 0x221c40d838310f9 0x109a46cc7e91006 0x29562cc84a10b16 0xcc46cc4f311b2) (w 0x60c3da4a69817e 0xdf440180c90ec2 0x236461c8c3f187a 0x454029802914aa)))) (q (q (q (w 0x141c42284f314d2 0x11ac24283e907da 0x3ac3d480091416 0x2c0c3d08b0701ea) (w 0x116c22b84770bfe 0x3241c144f388a6 0x1bac00a86bb0d42 0x3ac07a869f0d72)) (q (w 0xfa4007839c8a0f 0x130c5bf8a8e8f53 0x29f44d086a491b3 0xef4149887d0cd2) (w 0x225c3bd82510192 0xf2c02d82d50612 0x1ccc1b08407079e 0x9e446c87e90ebe))) (q (q (w 0x11a43e684871186 0x11dc40d85ff0906 0x200c184c5ff1186 0xef62ff88c309e6) (w 0x1f3424389910812 0x13ce2ff848308d2 0x11a42798be30611 0x17fc46184870906)) (q (w 0x13ce2028c108613 0x230c242846b1821 0x13cc1de46a58bfe 0x1a9418485ff1186) (w 0x11ac5b443098612 0x8b41398c11077b 0x1bcc60e835f02a6 0x1ffc4c7830315c2))))) (q (q (q (q (w 0x230c184828f0b36 0x2dc404141538bfe 0x8e462a88550812 0x245408a83071286) (w 0x1a41b28363146e 0x20e2ff809304d2 0x4241ce8a3b0025 0x16ec09783e501ba)) (q (w 0x28940fc81ef0666 0x9541b1823b122a 0x318a049c1530bfe 0x24c207848708a6) (w 0x95448a80830666 0x272a049c5ff02a6 0x2144a780e3058a 0xa5c2f981870a72))) (q (q (w 0x190431180571152 0x1a5c347868d0d26 0x225c43e837d0752 0x9e444787990ef6) (w 0x200c097c3fb0632 0x130c26e87331036 0x2d42c285ab0976 0x289410e833308ee)) (q (w 0xb5448a81f704be 0x9541b1823b06ca 0xccc401422d8bfe 0x196c07186108473) (w 0x15c14b8187010a 0x1a5c34786410c46 0x21f42da837d0752 0x9e427f87990ef6)))) (q (q (q (w 0x1ccc40d8239025e 0x15fc2cc84bb0986 0x2c641c6822d0bbe 0x2e8420c80530856) (w 0x118406e80a701d6 0x120c1fd8407079e 0x24c1e08457090e 0x230c23b80b5017e)) (q (w 0x289410e80830666 0xb5448a81f704be 0xd8c11d831906ca 0x15e0a985ff04aa) (w 0x24e06488f5170d 0x1bac13c82ab0ce2 0x37c07586b9002a 0x11dc02b810f165e))) (q (q (w 0xd9416a89150666 0x17fc12a83630632 0x2dc40b5405782a6 0x17fc12a8a2500ae) (w 0x1f2c4a1405782a6 0x1d7c2ff88c306c2 0x17fc31388c300ae 0x185c20a80aa80af)) (q (w 0x1b9c31b8971042e 0x16642f085090aaa 0x13b429981a70352 0x66c42281e3110e) (w 0x225c447842d01be 0x14cc2aa40a782be 0x29ac2f088870a12 0x310c15840ab8b32)))))))))) (q (q (q (q (w 0x225c13c80a70156 0x206c39987990ef6 0xc6421680df016a 0x11dc4018a550986) (w 0xf7404183331186 0x1f343d0845b088a 0x10b407883ed07f6 0x8441b2823f06be)) (q (w 0x12bc50583ad02a6 0x15c235848507d2 0x235c05f82cf0bfe 0x5c033816b0066) (w 0x250c1da836506be 0x10b407580f502a6 0x11ac2ff848507d2 0x28940ef408380ae))) (q (q (w 0x19c0b5803304aa 0x3ac3e583b50106 0x12141f4842d01ea 0x230c0a9805708d6) (w 0xbb461540578bfe 0x4e416483148107 0x2ae2c78426814f 0x3761b98375084d)) (q (w 0x17e42ce84970d41 0x1a6416a82e70546 0xc8c2d681fa825f 0x54e30089c48273) (w 0x74a0fdc4db0941 0x846126805b15be 0xae411986e1037d 0x2f9c2d28583056e)))) (q (q (q (w 0xb941a842178c02 0x8e61278274845b 0xa6212ac06718b5 0x5dc25e425f8772) (w 0x11541df427382e6 0x7c42cb8bce852f 0xb160fe817102ea 0x1eec2ca84db17d5)) (q (w 0x5c40f885c116a6 0x1a820f8c7c702ee 0x2f9c2ca869f10da 0x1eb40ee86b5139e) (w 0x1c00689330dd6 0x28845e843078022 0x1edc35c83070f7e 0x5cc0ba834314ce))) (q (q (w 0x1a8c0fe81f702ee 0x5d600680070022 0x12ec4f48a210f6d 0x5dc0b987bf097a) (w 0xc1c3db417383ee 0x5d407888ad02e6 0x3400380110d46 0xc8c45c894882e7)) (q (w 0x4450486b882eb 0x5d20fbc00d000e 0x13ac350869f0306 0x440ee86b509ca) (w 0xb943d6800d000e 0x2eb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287710403957583072691270092636164),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,10957829906074121445417),(17,126033025614159698469126149),(27,13691822245),(28,59243416400319521383055493),(29,7261835529744121302002566739337220),(31,13208337187768711176199),(43,1139534415212847257),(56,1121523864994103446),(60,262466260059102798556430442500),(64,544759511306613043529272934533),(65,11363757328498919055401),(66,389300641935207681905832873525591345864708),(67,38365811920806453636391324482660539411576364630033),(73,1878034033653751837),(75,97019248719316160239206408),(79,557121078272726585324201902213),(83,9298154414233064145051),(85,122060220711091),(90,1491011),(92,100067639189659),(93,116010960257179),(94,968373436022988947),(109,824244503850426503),(110,8191322731717166416004),(114,63475357754257671850197139),(131,963870386419851397),(140,68010231742057156204273716),(146,75566055071188231870718099),(147,72544109506583725417742471),(148,999917325045104775),(151,9828696839856296382149565494705305033923091405637466821242926795564834834),(156,37783101282017120587538480),(166,1085494519158849702),(168,140750440882237),(169,136905372737717),(170,237502900961340),(171,62871189992352237745176712),(173,67102983763327300746215558),(180,71780786478927096825868539432771166214),(181,92919001415813),(182,999917327528419478),(183,9335137996365679403184),(185,75264192528640351298330749),(186,616564565507313503661136994357),(196,876598),(197,10773348923201055662084),(202,810742502202318980),(203,73752887527039391577047172),(204,3984960646211910934569),(210,2150190453584585897409895756611588),(220,16712007907),(222,819750800968704134),(223,1035923583082487942),(224,1035927981128999046),(225,1035927981732978822),(227,1072075721353374567144484126761),(234,11363649245956354228265),(235,257522660409538627833044402184),(238,37783101291024869933637685),(246,1769972931565568044),(248,616566683636426172167159717929),(250,30527775301255134706008105),(251,118208439984182),(253,75264635322576059558822052),(255,69521167673662054367150228),(256,102266259734690),(257,589385676195812714953657517110199597547526),(258,1139532214645030940),(260,13134550210374361653293),(262,126941195826498353548787724),(263,1026918033095172228),(264,257511175503594338563137994769),(266,98967322140813),(267,75264524637605815764852886),(269,1067474069576982676),(271,13577312602188096593959),(272,1153058410181042345),(273,257522057164172478927826354196),(274,118209782161544),(275,126034501659974902867107860),(276,886458763938104537795170590758),(278,11806479192865823432752),(279,594274090083926928477748560008),(280,131957436039345),(284,37783101291024319976538153),(289,14610330271413866733609),(292,37782842991578435641458692),(298,1008899235532390537),(302,8892168410377017901201),(303,6247586343998958740120056403238932),(305,62871263900931769836355724),(306,1085473625552068770),(309,10268885001),(311,8523395679379461972118),(313,127558852591779),(314,37783101291024319976538160),(326,1860038327513047062),(331,8302030241950336311453),(333,103366241058964),(338,9335065917328211591316),(345,8892375605650516467910),(352,8523409190178344132761),(354,9298280515022093574297),(358,549711270947250233615007760526),(360,2924853),(361,136905372475561),(366,1387141674538803220),(376,1040432131183132807),(378,869298643609600157),(379,14093821435703147896863),(382,1139514621251829917),(386,4612194981816908087334),(390,77380587593326032837787810),(393,9298023808193998979227),(395,1135011022027219100),(399,11437445232199360462895),(402,14094753691269427855407),(406,36876296250373398803701807),(408,869299743725289634),(412,13208364209916567396422),(413,860288145685758111),(415,67102467358087024028598414),(416,105565935550622),(418,37783101322570960462135344),(421,13245325257006199382081),(422,13577312604388730708016),(429,11437445230550093045801),(430,1720443784716410942),(432,1153060607928934588),(435,80273342496835),(436,3911115110478472429574),(437,67),(438,111225344864159681416273961),(439,71939646596776408078729384),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(445,3969679664935341329451999059053977205614166060),(447,103064911087296948547690516),(448,14094280846850437333102),(449,3800484172986658922516),(451,15302492357),(452,13691822212),(453,15302434948),(455,1612350795918622799),(457,1468229558850871302),(459,999917328669024391),(461,75264155684703895750516887),(462,126457663250566),(469,15053020595190753755202),(471,923326993851793540),(473,126457663250575),(474,932334193106534532),(477,986377388634980484),(478,1153045214095073425),(481,7464233777429549245094465548714012),(482,1026940575633997924),(492,138554573168781),(495,13577312602189103489072),(498,98966516703367),(503,8302025738899525197974),(505,1153054010859307153),(525,37783101291024319976439840),(530,69521167678161807717236870),(539,126035018123768025208995866),(541,136905372795105),(542,1004404982089474194),(543,968389931113570457),(545,136905574113449),(552,307041169708493860410606764060),(567,4611978781543446601757),(569,8486470663285670854790),(571,139103321989303),(582,1031424932129906845),(586,9445872508951536099516),(587,13134550210374361489413),(591,8892375604549394137252),(594,28317776298905680239079452404477992151261181526022),(599,134705074331846),(600,11474343244840013709350),(601,13208620918393929523270),(632,1117020816129425449),(635,1387177408666705956),(638,37783101295547713229070365),(640,277331515939669825596911108140),(641,487301963811353665401371977905545115148292),(642,210014103412795),(643,38219929800575193585931653835438350468),(646,279807395833728110513388732462),(650,65804249997893968773498326056115322921),(653,13429734148748914294828),(654,119988322814690197361541124),(655,307042076661112988414421516332),(657,2535581006341135292622127065735221),(658,73753367372096930460377261),(659,140750441807933),(660,99516071157893),(662,532376181093206766191595561092),(663,1135039063399170220),(670,37782732189509659102978096),(672,277332120402588641210264829996),(675,77380144848956864553672879),(676,131957436039342),(677,131407076245678),(689,69521425950597087525003414),(691,119687567058781688916320283),(701,7342628397935618048132),(708,118211594543254),(710,124806717800596),(728,1711436585125773371),(731,118209647943827),(734,9003029041897000100018),(735,138555311210682),(741,1711436585126035516),(742,4612235516959112183837),(743,75264192600716641195188359),(744,77682819061743789494739122),(753,36875853429412795251048468),(754,1153060608667254972),(756,3383607),(757,37783101322570959992520752),(764,2150098843603716459575852614696964),(766,12282257561),(774,1720442135448969278),(775,66498963570875804693971084),(776,1787965337157812228),(777,1121526065091354820),(778,1042370297902406326266942881811),(779,1823994134176776196),(780,1842008532686258180),(781,115154169283443242912219156),(782,11806425149670295044137),(783,4611978781543446609949),(784,3514653),(785,3547445),(786,1103508914581086358),(787,1153060607929049303),(788,3481873),(789,126035017979635242799349786),(790,604186074354943536044875022504),(791,9335115478367811158180),(792,3416349),(793,616563055420211393316076634262),(794,262470492037476332793191841836),(795,3547421),(796,3383583),(799,3514655),(802,3318049),(803,1396183508611162134),(804,3252517),(805,6198808639032118452264),(808,3449129),(809,218259904036963),(810,3547433),(811,14020088513049668362285),(812,14942340130748496445506),(813,1783483730447679532),(814,1819512527466643500),(815,1842030525603495980),(816,9445872508951535780027),(818,14647012061239258005510),(819,3121461),(822,7674714822309720457352),(823,11474343214599618478088),(825,3449143),(828,3547447),(829,15385134050509878386741),(830,1896082519909613618),(835,3547457),(836,3318087),(837,1711436585125765173),(840,3449161),(842,1607853794032148542),(845,12950091770787864870978),(846,14610298737421724516418),(847,756685010740740136),(848,1026900988382969956),(849,864771401797632064),(851,3449173),(852,3457034751261902909926668778704163414525231110),(853,3514709),(854,136355549839465),(855,1134987379439861884),(856,9335137994716411764893),(858,1080944183911415920),(859,963859390498128004),(860,819735405523927094),(861,1035908187637710950),(863,3416421),(864,3449189),(865,3481957),(866,1396146124611772457),(868,31133566412661804285370376),(869,1720443784716410974),(870,3449191),(871,3481959),(873,1819512527936544812),(875,2271904730338006202848682145497134),(876,83572682702980),(877,119861130412236),(880,11208433799),(881,3481969),(882,123155101302916),(884,1860053722890649650),(885,810728206269186100),(886,657604719426961424),(887,1121499673590669445),(888,117657543164036),(889,1153060604975915181),(890,73751227189444176381485117),(891,9335137996365948010660),(893,15790975927630359339028),(894,107598382910851808959569961),(897,7674534665130284777605),(899,269899643983874462139260510214),(900,126034354072493372836585513),(908,945894393044345653132953960510),(909,1134992872366907445),(914,1720442135247331383),(915,51177427936563469212387987540404125700),(919,1103505618193604761),(925,13577366650332836798481),(931,126458266828947),(932,604183654621506695799506124948),(938,13208422760010325221414),(943,136354073264332),(948,1040432131183288470),(949,945894395627069972385255710814),(955,111225344855152482161532945),(959,711649014467035166),(964,139104932995303),(965,84122774044702),(970,93091014645392451370721300),(974,8892344073304956797065),(978,140750441906225),(979,1116993323170717828),(980,1035947775090065607),(981,851249056633888804),(983,8560329705973257527465),(984,633901773896662832675353378978),(986,31133566403654604560826376),(988,4612194975767178092576),(990,616563056637840618469367021703),(993,14905446623357811671084),(994,13208364209366676987945),(996,13134545706772720951337),(998,140752589652175),(1004,1724912745834758166),(1010,68917036850263166131011612),(1017,633901773896676373164203933905),(1028,968374535467376775),(1029,8855301951524279926928),(1034,1157563659410440304),(1035,8560329705973257527431),(1039,8523395679379461947524),(1040,76473782561670216627486877),(1046,869295345343234198),(1051,869295344537821334),(1053,1080990366486618164),(1054,8301958157414907936913),(1055,9002835366219214913669),(1056,3456759802610970310560007358970267057571020804),(1057,810733703222796349),(1058,8781690632659889864870),(1059,9445818456959444811983),(1060,6752319063033396625460),(1061,16712081637),(1062,999917327058518166),(1064,136349240836228),(1071,210013029621815),(1078,3800484178484351377449),(1084,9003096605238333579460),(1088,309519164374105167747145441300),(1089,9002835366218543841428),(1094,851279847053607069),(1096,623995533130310267332200071300),(1098,869298644079460514),(1102,11806208974138932191261),(1103,104465887043734),(1104,210015110283326),(1105,1720443783440949279),(1106,279807698323500494243930701892),(1107,3416445),(1108,3383679),(1109,3137917),(1111,13614260143428863828028),(1112,37783101313563761341857872),(1113,141303955292224),(1114,10920927384338228887560),(1115,4501428928088392564768),(1117,3416405),(1118,2629941),(1119,210015110414430),(1120,2398346975800010866710),(1121,17181942009),(1122,1013428127752511638),(1123,210015110414398),(1124,1720442134173589559),(1125,1720443783441031223),(1126,3137857),(1127,1724914395571945504),(1128,4501500985682430394400),(1129,8486502191235264528518),(1130,2629943),(1131,869296994543542434),(1133,122060220211335),(1134,14130714927699797540944),(1135,136905640345652),(1136,9445872508951536042172),(1137,968374537145360519),(1138,139100368904339),(1139,134704604430486),(1140,869295344739147911),(1141,9445602263833748193425),(1142,15348159470078624301073),(1143,10920940901734180749329),(1144,1720437186975481918),(1145,309521886228293921513503588400),(1146,3416373),(1147,9445872508950931939516),(1148,9445872508949925167261),(1149,122060489285782),(1150,9334876759544845877276),(1151,855784546259771542),(1152,4058707070319363227680),(1153,279804976653788186213557207060),(1154,15643401961846073491485),(1155,1013428126947205270),(1156,3383655),(1157,116010759012502),(1158,28412155116929533650272276),(1159,1139534415481462938),(1160,9445872500154973159629),(1161,9445872513900143747292),(1163,2398346975799809458208),(1164,3121509),(1165,1391681012522254396),(1166,37783433282875301464145940),(1167,4612100385331260874784),(1168,2398346975800010735636),(1169,208915598639164),(1170,34156213156235533949059120),(1171,3121463),(1172,37782326356633689086378022),(1173,1396151622304153638),(1174,3121473),(1175,4612100385331395133472),(1176,9445602261084499361949),(1177,16712007861),(1178,86321931550853),(1179,1720442135448633391),(1180,3137847),(1181,4501428926438655279142),(1182,83572547723273),(1183,1715907196317302832),(1184,1013429776952729733),(1186,1139514621721690274),(1187,1724947384947671100),(1188,1387141674270367780),(1189,1121496924677243028),(1190,1396149973036736550),(1192,9002875899716178198676),(1193,131956831748201),(1194,89464348029142593159110694),(1195,100615985504392),(1196,1711436585461653596),(1197,1396151622304178214),(1198,4501428928087922745382),(1199,9335151503865624019122),(1200,4501428922590028939295),(1201,13134536697924198768681),(1202,9445818439364641046685),(1203,14020088513050473668653),(1204,125357211033664),(1205,19647332235247982129479712),(1206,19647332235247982129446932),(1207,37783433354935644885319712),(1209,67103426485186169287098510),(1210,4612194962023282827317),(1211,140754200363189),(1212,37782916805584028181168148),(1213,125356405727284),(1214,125356539945014),(1215,75264044833085625088704680),(1216,90719978061957),(1217,34155991790803048599052326),(1218,10921269685947455553572),(1219,33551491928950896100589612),(1220,9003042535651304448173),(1221,7708197100478707265419444872773700),(1222,131956697014313),(1224,981897982156111924),(1225,34714098371530974360876913147404806476809793323014),(1226,37783101313563761341874224),(1227,1720497661390233703),(1228,1098981675319574661),(1229,1098977826827509908),(1230,8117414155484079988869),(1231,1121531005711491109),(1232,3481897),(1233,176480005619772),(1234,118211593625623),(1235,229256563433501),(1236,14020088513050473963580),(1237,11437274089915827929119),(1238,14020088513050473963612),(1239,1099002567986733211),(1240,14020088513050473570349),(1241,7084252354570109820981),(1242,36876406948852788856479785),(1243,1400652473018236948),(1244,9003056068993060806820),(1245,1013430876867518663),(1246,1116979029519540358),(1247,855784546461016217),(1248,9003038032051945513128),(1249,111225344855152482161532969),(1250,17181909173),(1251,68916889132202542184505492),(1252,1720442135448969310),(1254,3137895),(1255,1121530463808979169),(1256,1121530463808970977),(1257,105565935476894),(1258,1121523316177813670),(1259,136905574064321),(1260,136904298733749),(1261,563012082606768164),(1262,9298023809294114586780),(1263,1013428127752904902),(1264,123709756727494),(1265,118210789040275),(1266,109413689344135),(1267,99515734925349),(1268,131957435981998),(1269,8117414164280978415764),(1270,13208337187768711299079),(1271,9039940542241757790361),(1272,69521019978091384634785926),(1273,15200626083974682902576),(1274,134702926586022),(1275,1098977826827346053),(1276,2231322579063310946018978504687638),(1277,34156213174254881670037540),(1278,1612350795918647366),(1279,981897982156128310),(1280,13577312604388730921008),(1281,1135026966690889852),(1282,2535603289261842429467073706270749),(1283,1153045214095081631),(1285,1153054010859249871),(1286,1153054010859167901),(1287,1153045214363574429),(1288,2535603289261842402432283144724521),(1289,70428452356703584127434902),(1290,70427862038360383542329497),(1291,14130714926600017281072),(1292,10268885125),(1293,16712007909),(1294,16711999717),(1295,140754200436967),(1296,136905372786913),(1297,1139510222534189209),(1299,1121523313090568342),(1300,1040435979809603759),(1301,9187518998431061581977),(1302,103366240837765),(1303,9445872513900143747260),(1304,1026938374059368485),(1305,70126220951308184438603911),(1306,124807187701924),(1308,13208620920043196964965),(1310,9445818463005819019439),(1311,37783101313563760603562032),(1312,37783101313563760603299857),(1313,1711436586065297437),(1314,1031423832416747653),(1315,131403921899695),(1316,100617462079638),(1317,13208364209916567396390),(1318,1035947774888738918),(1319,1080943079768596521),(1320,92919001432209),(1321,999899734335545494),(1323,138003139313814),(1324,981897982156013608),(1325,1080947483116707881),(1326,9298239956233342033961),(1327,8855464055267173736489),(1328,32040297805993102333558828),(1329,85772108734599),(1330,104465887043719),(1331,7932955736241568268441),(1334,13577744952702006001712),(1335,111225787599531549271654441),(1336,37783101322570959992201233),(1337,8855301925678172479529),(1338,9297978754048064987190),(1339,9298194926832661831741),(1340,1153054008711487661),(1341,9261364533069014925476),(1343,138553766936645),(1344,16711983273),(1345,1121499673590669476),(1346,11806425149670160670752),(1347,9335065917327406284959),(1348,92919001432199),(1349,968373436358566035),(1350,1117018059497611305),(1352,123159933731020),(1353,210021687181374),(1354,108202698242201285109932073),(1355,100616455241875),(1356,981897982156210240),(1357,1396183508611162150),(1358,8892344059559316570269),(1359,107599010140684363213062212),(1360,13208364209916566986790),(1361,208924121587772),(1362,1711436585461653564),(1363,968387732626989206),(1364,1711436584052031547),(1365,13577312604388730609711),(1366,968389381894627487),(1367,1098981675453816980),(1368,1711436584052072507),(1369,13134568226422474448964),(1371,134152566628500),(1372,13134568226422339960883),(1373,940942028867007175288410374204),(1374,108312969494662),(1375,98966516727829),(1376,549495783079452719),(1377,7932955736241568268447),(1378,118207567093831),(1379,107598567396306944564469796),(1380,210014103388219),(1381,2271899778577775274351287710793772),(1382,11843278096073809510408),(1383,257511175503540295367743766536),(1384,1117010917370028062),(1385,122060220588179),(1386,999917328870596761),(1387,886432171444096440866301599782),(1388,11363649242107862130708),(1389,1044931881915957381),(1390,1116979029519548550),(1393,70126220933327874010955926),(1394,8892267488467496321164),(1395,1080983771162443888),(1396,67103316016394208050987140),(1397,1715907196182986784),(1398,70126220951332925597876358),(1399,2109625634075198725154377962881032),(1400,92919001415825),(1401,118211594215559),(1402,8117490733720443977873),(1403,16980582593),(1404,126457663250599),(1405,11437445226701466550279),(1406,936845489248256133),(1407,14020088513050138124341),(1408,8560329705974398263431),(1409,16980582625),(1410,250083535267882063511752671273),(1412,1031424932129742981),(1413,73752887527039391577088148),(1414,309517654655852345188548050964),(1415,309519165813126866773551259677),(1416,1932094823180304404),(1417,7707625167042290613445144036737044),(1418,118209782161556),(1419,126457663250569),(1420,8486515702034146181257),(1421,1013428127752511641),(1422,130307229204685),(1423,210564866080828),(1424,86321931624581),(1425,139104933019889),(1426,16980582641),(1427,968382783818088601),(1428,1387144422915194909),(1429,87421443252359),(1430,118207768830087),(1431,10268868743),(1432,107599010140684363212816420),(1433,6198813158030546354216),(1434,9003096605238333579428),(1435,689133216293068933),(1436,707149264204210309),(1437,8486358058452854882472),(1438,140754200355045),(1439,107599010140684363347304516),(1440,36876406948852789460844624),(1441,197370525368382),(1442,1715940185089040446),(1443,4612194981816908103728),(1444,819747495520755752),(1445,1603338098971156521),(1446,36876037950897827520856105),(1447,9224493560170953719986),(1448,1396151622304153622),(1449,4612194980714980483113),(1450,1121520017173348545),(1451,1139547610023706844),(1452,562985691240456221),(1453,1098977825149460531),(1454,92919269892229),(1455,15385071003415039746116),(1456,1035946125889314966),(1457,562985691710226461),(1458,119860593524888),(1459,1071983720075411495),(1461,1387141674136125469),(1462,16980582632),(1463,122060220809351),(1464,792726454291046533),(1465,8117414155484080029829),(1467,19647332235249081641074710),(1468,11806208975237504303121),(1469,14020088513049064284205),(1470,89464348029142593159110664),(1471,136904768757953),(1472,73753035317191154062360708),(1473,999917328065290393),(1474,1008892638462648454),(1475,1387141674270367764),(1476,63473172402018691619650015179443634207),(1477,1396146124410314774),(1478,138003609215111),(1479,1085491220154384589),(1480,1013428127551135879),(1481,84122706968597),(1482,968374537145335961),(1483,981897982155915292),(1484,1396151622304178198),(1485,8486470663288824971398),(1486,13577312605488242237457),(1487,1135039063399170237),(1488,10268860552),(1489,1400655222401368112),(1490,17181909221),(1491,1603338648727339044),(1492,1878058225996939300),(1493,136904701288617),(1494,968389381894627481),(1495,18740379584593130716053524),(1496,11806208975238309601309),(1497,968374535467483271),(1498,1098994319703179412),(1499,140754200436965),(1500,815235105438089244),(1501,11363649248705133297709),(1502,9003056068993060470933),(1503,136905372770497),(1504,3800484172986658979881),(1505,14093875484396838379551),(1506,70126183859670450447646854),(1507,70126110063690805182537894),(1508,309519165997544756919495245870),(1509,100615985504404),(1510,100616253898804),(1512,8855482117502895767718),(1513,75263934130086690006532220),(1514,9187527986387922763828),(1515,131957435982015),(1516,9002835366218745168020),(1517,136350045577279),(1518,1121530463808921769),(1519,8892375605650314879142),(1520,1117016417478754461),(1521,1117016417277452433),(1522,77380144848943670346776751),(1523,136905372737705),(1524,9297920205609078169724),(1526,9003056068993060470916),(1527,6678505071188846551193),(1528,3023169),(1529,1044962122310926447),(1530,1715938534814793778),(1531,108203030288100962167349295),(1532,1013431426018943123),(1533,9335065932723052249140),(1534,309517049787010571166598676524),(1535,8523220018653901873302),(1536,1153054010859290829),(1537,8302030248547540246680),(1538,9150404751429803941910),(1539,140754200354985),(1540,824256599484997779),(1541,2535581007550171806198802233401364),(1542,309519165960714331811377225757),(1543,1121523865866477668),(1544,1139547060267884750),(1545,139104932905062),(1546,824256599484965011),(1547,1121528814003601508),(1548,9187527987483609169974),(1549,139104865919076),(1551,3800322043400073584669),(1552,28412155116929533650141204),(1553,5213205739551393018564695593222312),(1554,68915524028089693677019166),(1555,819741997962616886),(1556,1387144423049437213),(1558,2398346975800010866708),(1559,9150274191577006022788),(1560,131956831232041),(1561,68010121075103512023670824),(1562,8621046651157975999391358970568708),(1563,304565289076457720656460890156),(1564,819754098697355285),(1565,1035913683047718933),(1568,484580867950477526198262923973449409314862),(1570,945894393044345653132953894950),(1571,14027366532),(1572,1396198901975277621),(1573,71939609694265668510605484),(1574,111228886652534833166164009),(1575,756683909819277361),(1576,9335137998565105508516),(1577,11363649245956488470569),(1579,1040435979809603719),(1580,8892344073304957108376),(1582,8486502191235264528583),(1583,1603340847951962213),(1586,136355548831785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687854,get4 s2687854 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687854 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c27181f10d3d 0x1c00881750f7e 0xb143d14175801a 0x1a8c2e0817302ea) (w 0x7dc00680070022 0x1f3c58187b682e7 0x1cf43e587b302e6 0x5d62908c5082e7)) (q (w 0x119a0f8c459052d 0x102424041fd8d36 0xb1629584a2852f 0x9e406180cb0001) (w 0xc260618664860f 0x10b40ad83f502b1 0xcce1f4839c862b 0x129c1a1cba509dd))) (q (q (w 0xee60b9860516fe 0x1af43bf88a91785 0x16942c08c5f1636 0x13a4350850b0de2) (w 0x1f3c26187c70772 0x5cc3028b7f1606 0x4400680070e7a 0xefe05f81148773)) (q (w 0x60c02983a50446 0x68c2458021116a 0x13ac272869f0d42 0x445bf84c30772) (w 0x5cc13c800d000e 0xe963e587b70e7a 0x1c35c85fd0e79 0xe961d28011001a)))) (q (q (q (w 0xe943d189d90f95 0x26e21d2c7b702e6 0x19a20bbc17702e2 0xee613c8663186a) (w 0x30c1b285f91309 0x20c16a82df0196 0x7dc13c8949052a 0x1954311873d0de2)) (q (w 0x1bac0c186fd0d8e 0x1eb41be85a50b2e 0x142c26886050f82 0x1a843db8b030f9e) (w 0x7de00680070022 0x138c1d2c3a50d75 0x3400380110b52 0x7dc3cf87b70c0a))) (q (q (w 0x3400383a483ef 0x7dc59e83a58022 0x120a0fbc7b70c0a 0x7dc0b943cf879a) (w 0x16b4457855283ef 0xfb628584c50a66 0x4400681f710a1 0x3c448341f7800e)) (q (w 0x13ce0fb80dc89db 0xed41dd8b030ebd 0x4ba2aac1f7075e 0x15dc140827f02f2) (w 0xabc1a881d304ee 0x1a434f824f0556 0x24cc261811500a6 0x2e6437580d50ebe))))) (q (q (q (q (w 0x1a1c33c86550d7e 0x1ae446587110e16 0x1bb421580df01ee 0x5840b18b65172e) (w 0x13cc230846d0efe 0xeec1b385550d5e 0xdd41d783b506e6 0xdcc215412f83ee)) (q (w 0x2a421b3c1f706ea 0xebc1da83bb025e 0x2ab43bf412f83ee 0xdcc19183270d72) (w 0x4be09781f706ea 0x2dda279c4470b91 0x124a2aac27905ca 0x3545cb45ab873e))) (q (q (w 0x1abc17282e90dd6 0x1a7c0348b03022a 0xd5c129824f0dda 0xeec146867f06a6) (w 0x1d7c0fb83af076a 0x3c407b84750d72 0xdd41b9842b01be 0xed41d78b65025e)) (q (w 0x37423081f70776 0x1e2c215412f83ee 0xeec5b2812f064e 0xdd41d783b506e6) (w 0xe3c31a412f83ee 0x1e2c19786b88b77 0x15221b3c36701ee 0x8de25e84b9046e)))) (q (q (q (w 0x1b621b3c3670db1 0xdd41b9842b01ee 0x9e43ec45df83ee 0x271435786eb1142) (w 0x118421580df1186 0xdd41b984270c0a 0xeec1da812f1532 0x1ae41b381f7075e)) (q (w 0xed454883678bbe 0x21440fb83bb075e 0xebc1da86db0bbf 0x27aa2f0c1f70776) (w 0x17f610d84a30426 0x2dba2ffc46b16dd 0x35c378464188d2 0x3cc3784665819e))) (q (q (w 0x174378468d81d2 0xe54159468f80c6 0x96612c82f48567 0x25aa17ac47111f5) (w 0x93c116469385ca 0x12e41fb84268d33 0x1a6e1ca89de87ef 0x27d2352c2df0bf1)) (q (w 0xc4c0a246ed8632 0x5941ac4313827e 0x18045db473d85d2 0x1e8623488fa8f17) (w 0x1eb6201860108fd 0x7ee2ca848f03f5 0x1ede0f18af31789 0xdca3ddc5931835)))))) (q (q (q (q (q (w 0x17b23dfc0330162 0x22a412488cb07ce 0x19fc00f80c1007a 0xd4c349896d16ee) (w 0x16b413c8917123e 0x2ba200fc2e90646 0x324486424988da 0x2de2349c77d0e36)) (q (w 0x3ac21547c182c6 0xfac1e689908fb3 0xc8c13a43eb8872 0xfb40a88b468fff) (w 0xc645a285c682a3 0x8fc1b2836305aa 0x5462d6850b02a2 0xfb63fa872f0b49))) (q (q (w 0x1cbe4218b1f1195 0x24aa42ac8c31009 0x14cc0d184cd1542 0x22e627485a6915b) (w 0x1c3436688ad0fa2 0xc8c1ae87110cf2 0x18143f785f7100a 0x16545d286011002)) (q (w 0x44c40485de915b 0x230e07b87471432 0x129c45687ed0fea 0x22b65d286011002) (w 0x2061d884590101 0x22b64568a1d0ff5 0x51446cc0250229 0x1a6c3fa490781a6)))) (q (q (q (w 0x241c22c84551322 0x237c2c082d51086 0x1fb407b87f4920f 0x1fe412789070272) (w 0x1d8a483c8df115a 0xc841aa816116ba 0xb0407b87830fda 0x79a1aac7a30fea)) (q (w 0x2456033823f1302 0x171c382868706a9 0xd5648a85ad0a16 0x1f441aa8b5d1085) (w 0x1fbc45687f9120e 0xd562d388df16fe 0x28641aa8a211001 0x241e5a187c486ab))) (q (q (w 0x1fb41a286ed0b4d 0x292c0cd81a3049e 0x13145bf87ef0696 0x1fe42d486011002) (w 0x5e44fd46ed915a 0x1f44033891503c6 0xd2c525819b0dda 0x200441d850b098a)) (q (w 0x22b43fc85a90c02 0xd543fd8b7f0fde 0x1bb62fb85a086ab 0xd561aa880511be) (w 0x20ee40285f710a9 0x1f0242acaef0ff5 0x137c400873b17e2 0x93402d816310aa))))) (q (q (q (q (w 0x46242ac3210986 0x46600280d30102 0x24564218161125d 0x4544a1c02d0149) (w 0x1c7c031840d129f 0x8fc5f387d1049a 0x1bfc3608c5e92d7 0x1fec5ae88430b96)) (q (w 0x142c12787d109c6 0xd54261896b1002 0x25ae45687f91076 0x34c421897b1619) (w 0x1c7a4b8c7f9017e 0x25ac08a80631482 0x11143fc850b12e2 0x22b41aa84c31076))) (q (q (w 0x2606193892e92e3 0x4640b18843125d 0x12141f984030e3e 0x1e0c19384451076) (w 0x210a4c2c60107da 0x1f041a8871f1642 0x11842f787110d0e 0x20ec2d68327130a)) (q (w 0xfb43c18be70fa2 0x25ac4b888010c02 0x21438f4843888a 0x19dc048863f0e06) (w 0xf541578a05147a 0x68c197876307ae 0x11ac3f681191322 0x1ff43f885a513de)))) (q (q (q (w 0xd5426180170006 0xfb43c18a1901be 0x2f9c3e887ef0c0a 0x1fe451087fb0916) (w 0x111442185ad115a 0x10e41f584611076 0xf5c2c088d287af 0x28843fa85a51416)) (q (w 0x210c3f786050006 0xc5c163834687af 0x28fc11f836506c6 0x130c07b869b0232) (w 0x1fd450c84450b82 0xfb41aa85a50b02 0x1fe41eb88010a16 0x12141fd883b115a))) (q (q (w 0x46642187ef0c0a 0x1fe408c81510ff5 0x22b442187ef0c0a 0x4661eb88011076) (w 0xc5e45188ab1359 0x3dc3f683478b5a 0x200408c84610fea 0x28641f6878307ae)) (q (w 0x1fe442187ef0c0a 0x466222883b115a 0x100416a88af0ab5 0x9438f814504a2) (w 0x16b4069850b00c6 0x130c45687f9022a 0x34c08c883b06aa 0x120462687ee86c7))))))) (q (q (q (q (q (q (w 0x4641aa84c316aa 0x26b438086e30a16 0x113c45687f90b5a 0xf5e1b187631076) (w 0x43c19780f70fd9 0x118423685ef0f06 0x108c05f87f507ae 0x1a9c36084930aea)) (q (w 0x26b437c86ff1152 0x25ec1aa84c30b5a 0x113c45687f90a16 0xd8e1b187631076) (w 0x1fb4191869518bd 0x27f41c687f51706 0x130c5aa87ef0696 0x22b43fc850b0232))) (q (q (w 0xd5427187fb1076 0x1c7a1ebc3630fa2 0xfec200823f129e 0xf5c2308b41132a) (w 0x138c03387fb0b5a 0x1fe428583630fa2 0x20ec1aa84c3115a 0x113c174898086c7)) (q (w 0x11a4600899087af 0x4641f5c7f508d6 0x156e1b188010c02 0x21543f68b830fe9) (w 0xfcc3f7839d0e3e 0x1fe42ad8b550f5a 0x46441d8003115a 0x2f9c3e8835509be)))) (q (q (q (w 0x200430083ed0f06 0x2c64089411986c6 0x2f9c26f850706ab 0xd8c18b880086c7) (w 0x11b43c18119054e 0x16942c085a90b5a 0x111423088ad0ff2 0x264422c8bfb100a)) (q (w 0x1fd423c843908d6 0x3dc5098354862f 0x16042c183170fda 0x11e43fa85a90b4a) (w 0xa2c509839c862f 0x2024375841913c6 0x46442481131092 0xc9c48a435588d6))) (q (q (w 0x1e0c1aa8b7f0fde 0x1fd43f6876308da 0x264423487f486ab 0x1e0c1a38801080e) (w 0x18143e683ed090e 0x11841aa872f0fde 0xd5645687f9062e 0xc5c1b1c60107d5)) (q (w 0x232430287ee87d7 0x11841a3878307da 0x20044d686f91152 0x22b43fc85ad07d6) (w 0x1bac40487f487d7 0x21240878113019a 0xd541f583ed8fda 0x4641f643558232))))) (q (q (q (q (w 0xfac227876287d7 0xb9c5fe43eb86aa 0xd1409c853905b6 0xfb62698323049e) (w 0xc6411f8a170bdd 0x2ff21afc35f06ca 0x217c45f83f38a72 0x276c37c817f1152)) (q (w 0xfec1af82d51352 0xfb43f78605090e 0x16b418b84d3136a 0x11841aa83eb0a16) (w 0x1fc43fe88ad0ff2 0x18140a88bd486bf 0x141e45687f916fe 0x14e42adc3fd0aa1))) (q (q (w 0x259c55582db17fa 0x1c3c45386e31352 0x11b43c188a30e16 0x11843fe87f10fea) (w 0x1fbc268850b0b5a 0xfac1af87d10a0e 0xd561aa88ad0ff2 0xc5c1aa83631001)) (q (w 0x85e5108216862f 0x1baa18bc3171075 0x10a45b7835581d6 0xc5c08c85a50b02) (w 0x3d41aa435f8fea 0xd8e1a589fc86ab 0x10b440f838d0ff6 0x20143fa87a306aa)))) (q (q (q (w 0x200430287ef0bee 0x46418b835f0c02 0x43a08cc8ad0ff2 0x2a6c4834317819a) (w 0x1f1436886790346 0xc8c0d1898286ab 0x3ec06e435f899a 0x8a207dc81f0202)) (q (w 0x1fda080c6790d9a 0x4643a042299076 0x109c19984848233 0x106a1f5c46b0bfe) (w 0x96c2a5441b864e 0x16ac19c45078aca 0x1be437f89090d82 0x9fc2fc45658916))) (q (q (w 0x141e283856c8b57 0x17b438881010e19 0x15b63018a1e8203 0x5b619b810302d9) (w 0x23aa2ffc1ef178d 0x1fda12cc93104b2 0x16fa08cc8030232 0x11064d785910882)) (q (w 0x23ea31fc103085d 0x22a438c467781e2 0x2bea375c5331212 0xe34255403f807e) (w 0x1c0e2088575084e 0xaca323c6470e49 0xe6421542b389b2 0xa2c07e82b88e33)))))) (q (q (q (q (q (w 0x1cbe5af86de8e3f 0x1d06263873b0a16 0x6cc1ce83f502b9 0x1d8e41b833711d2) (w 0x1e0e35f88a71575 0x154a11dc23b0a91 0x152629984c50e5e 0x20600280d30101)) (q (w 0xc601883d30711 0xe2617b89cd13f9 0x10aa1e9c0f10225 0x2fca397c589162e) (w 0x1e8e0e885530336 0xdb40e8853116cd 0x12cc56147c5849e 0x10a4216858f071a))) (q (q (w 0x6445f644b38206 0x2aba3e8c59d091e 0x2dc44f42c7858e 0x2de2ce80b3058e) (w 0xb3c55780ad113d 0x123c05b85910596 0x80205bc59d0506 0x4400281b70fa2)) (q (w 0xa0c60a42c7816e 0x86415142cf858e 0x8662ce8191093a 0xb3c10c8a470401) (w 0x4405b82c70976 0x291205bc283091e 0xb1e2ce8193177a 0x123c0c88bbd0431)))) (q (q (q (w 0x12f210cc59d0506 0xa0c24781bb13ca 0x123c16380b70de2 0x167429242c78506) (w 0x14962f086b4859f 0x14ba3e8c399102d 0x127400482fb0a86 0xd455e83850546)) (q (w 0xd62ce848f06e2 0x1ad42ae897710a1 0x128424d81930bbe 0x86410085bd006a) (w 0x12f425c8273036e 0x1f4405b859d0506 0x14ba01ac48f058e 0x16440db8bdf0ba6))) (q (q (w 0x242de84170402 0x12745de83850546 0x8641b981930942 0x1f4405b859d0506) (w 0xb1c01a8395091e 0x5c40bb8b80806b 0x16742478035000e 0x2de0fb87c6806b)) (q (w 0xb120bbc41712bd 0x16740c98009070a 0x86626d875883ef 0x1712139cb9f0945) (w 0xb163ad8bb9089e 0xa0c5848c090af5 0x136405b84b50432 0x291c6254219806a))))) (q (q (q (q (w 0x266c1798895058f 0x2dc2ce8283155e 0xdc610c803509b2 0x262211dc23b0981) (w 0xcc62ce8331112a 0xcc225ac0f305e1 0x2dc1418c57148e 0x6ec260803509b2)) (q (w 0xcc225cc219091e 0x136405b889f1492 0xbfc1634331806a 0x14944cc82f3112a) (w 0xdc425c8331015a 0x136405b859d0506 0x149210cc219006a 0x13641418b09096a))) (q (q (w 0x1492163c0cf006a 0x2542068c0d101b2 0x167458487a7058e 0x1d6410c803509b6) (w 0x29ca01ac03509b6 0x58c3c74219949e 0x31943f442c78e56 0xbfe126873c85e7)) (q (w 0x1782198c6011679 0x16740c9829f050e 0x1da45cd43718536 0x81c2e344b991c6) (w 0xd4225ec2e706a2 0x157619182e91346 0x1a322c8c27912c1 0x5c43df45bd81ee)))) (q (q (q (w 0x11c623886768ba7 0x1c22efc33511fd 0x105c320407181ee 0x19de20c87d88c83) (w 0xfda0eec97503b9 0x3cc5d943f7872a 0x150627d85408d1b 0x2f6201dc2790075)) (q (w 0x175461146b5956e 0x159626385648bab 0x14520ffc58903fd 0xdac183451589ae) (w 0xc4c1098144860f 0x86c1894213842a 0x8ac1b7421587b2 0xfe210dc5690976))) (q (q (w 0x2429243d98806 0x47e090811f07f3 0xdcc1ba8bad0d71 0x16bc21985c88243) (w 0x101c20183c48d73 0x1f3420483c48e7b 0xc3c0a247bf890e 0x3d437247c788b6)) (q (w 0x6411147d181d6 0x25240e783b90036 0x122c13c81a30042 0x311c10d40198306) (w 0x2cd42478193031e 0x86e2ce84d910f2 0x281a3ecc16516f1 0x9221e7c46d079e)))))))) (q (q (q (q (q (q (q (w 0x13b450c8113008e 0xfb44ac424981e2 0x1fb62068ae487db 0x1fbe202846b0901) (w 0x16923f8cb03110d 0xf3424247f591be 0x2d8443243cd8906 0x1fde3ad84e30b02)) (q (w 0xcbc0b0871b1841 0x185c20a86148ff3 0x1856042865d0c7a 0xbac62f86c10419) (w 0x1854287818700e6 0x235c13482bf0e6a 0x2dc411f87f91066 0x27e40cd81a9034e))) (q (q (w 0x2fc3be84af08c2 0xfac08a8b5d073a 0x14cc13c832f002e 0x1e6c5f4881d06ce) (w 0x2c6c07580f701ea 0x16043e788531126 0x22642cf84c311be 0x138c444848b09d6)) (q (w 0x37c3ad859510fe 0x21920c3c8650fee 0x1d6c08a8be901d6 0x9a63f580bf041b) (w 0x1faa175cc5d095d 0xcc3db420d841a 0x219407b80f506ce 0x1d6c5f381091132)))) (q (q (q (w 0x129c3f581870b02 0x301a056c20d015a 0x1c6c14941099166 0x31243388b5d11ea) (w 0x3ac40e86af04f2 0x42443280f701ea 0x9a405688890eb6 0x1df2056c7eb11be)) (q (w 0xd9c33f83171762 0x226440e8a19051a 0x237c3ad8be70c4a 0xc9c38c842908c2) (w 0x23143cd87eb0212 0x2052084c0ad0b02 0x16a4106c8b30712 0x11843cd81091112))) (q (q (w 0x10ac21488c5071a 0x61c2ca887f0b02 0x2b643280ad0fd6 0xd9c18b87f90ef9) (w 0x1d6c0878a19017e 0x22242e78769103a 0x1e6c44c88b3041a 0x2f9c2d4838d08c2)) (q (w 0x37c2158429118a 0x165443f818710ca 0x15fc2c0858311be 0x191a056c7eb015a) (w 0x1b4436786790e1e 0x1bac33f41098646 0x83621a850c830f 0x1d6c33b8be90229))))) (q (q (q (q (w 0x27f41c688650fd6 0x1cd45ce86dd1212 0x130c2d288b315e2 0x14cc2d384e910fe) (w 0x226405684431112 0x9a63ad87eb17ce 0x2fdc392820d05ed 0x2c9c276881d0f36)) (q (w 0xe3c282819b071a 0x24244548a4b13fa 0x2e7412986dd0a92 0x836245853310a6) (w 0xb8c0b0827912d9 0x2d74294877d100a 0x20741b3879b0646 0x2e8407b80f501e2))) (q (q (w 0x83439a80690226 0x1d6c53f8269017e 0x130c274888910fe 0x169c22188991166) (w 0x1fac4328be70b4a 0x13545be420d815a 0x12ec298872484d3 0x281c1f48a02851b)) (q (w 0x21942768471079e 0x23e04d808e86cf 0x19ac04dc5751621 0x121c56c8223088a) (w 0x21fc53f840904f2 0x16544cf8a03103a 0x16941de87a1142a 0x2c4059880510ca)))) (q (q (q (w 0x1ac08780bf019e 0x8340e280050016 0x1aba058c5a90986 0x1cbc21583991432) (w 0x219405885a50b02 0x268452e81d28163 0xaac444867509be 0x18c19782790f6a)) (q (w 0x1abc40e887f14fe 0x3dc3fa8595133e 0x10c43285a501d6 0x83402980b101be) (w 0x16a426183670f36 0x37c05f8bae8163 0xcbc13c8113022a 0x160c4cf8a15103a))) (q (q (w 0x7142d287f50b02 0x16a41b3879b041a 0x21fa058c8650162 0x23545cc40b384d2) (w 0x1e6c06f881d0f82 0x1cd4276842d1706 0x1cd21b3c40507d2 0x1c6c4ce867f0f82)) (q (w 0x230435785e905aa 0x37c07a80eb1732 0x194430980b28713 0x1f040eb86831112) (w 0x135c39a805b02c6 0x280c58e84090796 0x205412783890f42 0x22cc23d836708fa)))))) (q (q (q (q (q (w 0x922059c20d0162 0x236c57443e98f9e 0x207407b81131432 0xd9c1f4879b0166) (w 0x11ec459820d0f9e 0x23a059c8650162 0xaec0ae83ef0dc2 0x1e6c077895714a6)) (q (w 0xc641918327103a 0x2c423d847d1166 0x1abc46d8864811f 0x44c0878a19019e) (w 0x3d443243678452 0x58c16a8b7687d3 0x45413b8735145a 0x1e6c06b89f70a52))) (q (q (w 0x21942db80f10d5e 0xfa406f80b11166 0x2f4c14189f687d3 0xd9c1f4881d07d7) (w 0x23c059822911be 0xfaa047c0b108f6 0xfa2059c22911be 0x22cc059881d0646)) (q (w 0x2ce46f82290162 0x4aa1b3c0f710c9 0x1ec117813d03e6 0x34c39a845500c6) (w 0x1e6c35787c10712 0x219407880f501d6 0x17a416a871b0cfe 0x20741918b991182)))) (q (q (q (w 0x71406f80b306ce 0x205412786050c02 0x23c10680b11166 0xe2c2df8b4e8167) (w 0x5141ed82c90172 0x854035807d107a 0xd7c3498889019a 0x10a4501846108f2)) (q (w 0x71435784190b12 0x83412786050c02 0xc8c153828f011e 0x1e8405888151166) (w 0x1b8c3e2408f8166 0x1a0c34288890ca2 0x10042c584d706be 0x1cd421584610f82))) (q (q (w 0xc8c02e804711b6 0x2864047412b80a6 0x22cc106812b011f 0x1e6c05980b1102a) (w 0x173c2c58718842b 0xb260598112845f 0x8542768047011d 0x23e43280b30592)) (q (w 0x286410ac6e10d5d 0xc6415b82bb0516 0x44c40488648593 0x66c566835086cf) (w 0xa2c06682b90e36 0x286402983670d5e 0x135c1278113021e 0x2054047881d0592))))) (q (q (q (q (w 0x2cc10680b11166 0x33c06b8214811f 0x181414189510572 0x8a446f80b30162) (w 0x4ac3cd4215811e 0x1abc023886509da 0x44c0878a19019e 0x23c1148215103a)) (q (w 0x2054459820d0166 0x14cc080408f8162 0x23c3ad40b18346 0x2ce2668a00811f) (w 0x2bb41d680031121 0x2b3a095c48f046e 0x33c2bd420d849a 0x2ed210ac28301ae))) (q (q (w 0x23c43942298b02 0xae21b3c89b0593 0x5fc5d343898506 0xc7449f85b087d3) (w 0x67c25643eb85b6 0x9fc5bb419f8a6e 0x99c12e43ef85b6 0xbae2c082ea84bb)) (q (w 0x247a21ac44f0ab9 0x2bac32b4479889e 0x2e0a23dc2e7048e 0x12b61ca847d88d6) (w 0x10bc0248763037d 0x57421f82bb14a6 0xeca19bc103066e 0xbbc5c343b387ea)))) (q (q (q (w 0xc0c08c43f58192 0x123c26c82ce8607 0x9fc194862a859f 0x17ec488442f8b6a) (w 0x143e2c08950887f 0xf9c31a89371595 0x149229bc8a10bda 0x3d438c455d8e32)) (q (w 0x16ae14085aa8b3f 0x2f0411f85270031 0x65c06785248a4f 0x20c3338b7a832f) (w 0xbbc227891a8b63 0x41407e85248b6b 0x121421c84868b7f 0x11402182ba8b9f))) (q (q (w 0x185634586348087 0x4aa30bc7b10231 0x123c2ca836f13d2 0x4ae59e860109b6) (w 0x18b2027c04f02b9 0x17dc313436f8a5e 0xe161c280088a5f 0x12ea312c57315fd)) (q (w 0x15fc4fa87af17ae 0x18ae0d984e30886 0x18ac6038605101d 0x191e2c984428c7b) (w 0x1d92328c62b101d 0x6d42f0844f16ba 0x2fc0f18ba112f2 0x1c843a18af100d2))))))) (q (q (q (q (q (q (w 0x1b0437184930e76 0x2a940bc86ff0e02 0x142c17289db12fa 0x2c0c2cb80ad0232) (w 0x134427181c50b4e 0x27fa0daca1d1022 0x6d432846578d36 0x18ac40c863d100e)) (q (w 0x18ae2048486836b 0x4622f2c45b0bc9 0x29b4243463d9266 0x108c1b28445047e) (w 0x2b6414c857905aa 0x1b7c36386050c46 0x89c1bf86fd100e 0x142c269818316a6))) (q (q (w 0x25bc0b18720844f 0x271c09782d500c6 0x3542db8115165e 0x142c222844f0eca) (w 0x186c4ac437f9022 0x201c19385ad06fe 0x134c113811913b2 0x2c0c40e850b0fa6)) (q (w 0x279c59842279022 0x1bfc34386c106a2 0x16b41bf89590e0a 0x27644038327049e) (w 0x207440887d309a6 0xdfe11380bf1606 0x283c2c080810cad 0x3ac30289d70242)))) (q (q (q (w 0x2d4c0878807165e 0x2fc1bf81191872 0xb0440e8785044e 0x206440880b71606) (w 0x20344be87430fa6 0x89e4078a1d036a 0x188c3608ab90525 0x2a941be87050dfe)) (q (w 0xdfe28585a70986 0x16b44b781610ec1 0xadc0908319062e 0x28543c0822f1432) (w 0x6d405b82c101ee 0x1f6c2c18581044e 0x2d4c1bf850b036a 0x3dc3ed422f85ca))) (q (q (w 0x1cfc11780bf021e 0x8be11381b516a6 0x252c14f81790f55 0xdfe08c82830b2e) (w 0x33c2de82f10bc1 0x124a30dc28301ae 0x1bfc22786c112f2 0x1ef416286f51772)) (q (w 0x186c3a5837d0b5a 0x2fc2cb850b0b82 0x165c2d384c306fe 0x6d450e822f0232) (w 0x2024090422f844e 0x1d9c50c8113062e 0x1b0c48242c581ee 0x4621bfc1830dfa))))) (q (q (q (q (w 0x25a4162837f0c66 0x208c26982c101ee 0x2dc50e87d50e8a 0x89c117850b036a) (w 0x8fc02d8268845f 0x23ac1b286550e52 0xdf459882d50d8e 0x28543ed8a3113b6)) (q (w 0x296c0e942c58986 0x1cdc32a8259127a 0xdf4598837f0d8e 0x130c162873f0306) (w 0x16a408c85810b06 0x8bc30289d90b4a 0x89c05b8a1d0a16 0x285442c422f836a))) (q (q (w 0x18142d285810b06 0x1a8212cc74f181e 0xc5c04081131012 0x1e841e2846f0ee2) (w 0x12b416080f70f22 0xb1605b824f10b2 0x3092319c0d51615 0x1a1c542835102c2)) (q (w 0x113c17489230e0a 0x165c14186330ee2 0x209c12782c50232 0x8bc3a787df04b2) (w 0x8be0da8227143a 0x243212cc6250525 0x27744bf42c5864e 0x299417880ff13a6)))) (q (q (q (w 0x102452c42f18506 0x121c2048b648c4b 0x2c0c0474651877a 0x14b2117c22f0caf) (w 0x1de459c8113062e 0x1a041a88bb1149e 0x2dc17283270e12 0x160c50a431781ee)) (q (w 0x20bc30285a50b02 0x20ba296c7e7062e 0x2b9c2968b7f062e 0xb0407b87970f42) (w 0x21843f380b7095a 0x4644c6837d0eae 0x1f9c581808f10f6 0x1cc42948196862f))) (q (q (w 0x248c382868705fe 0x1de441782e9089e 0x18cc4ec808f05e2 0x165c14187571606) (w 0x287411787e7062e 0x28a2117c227036a 0x16fc2ae42f1866a 0xc5e117886e85ff)) (q (w 0x16fc17f828b1425 0x17840dd890a866b 0x106419a452d85fe 0xbc444a43358a5a) (w 0x2192178c2830dde 0x1782296c82316a6 0x45459780e900c6 0x12d40cb455d821e)))))) (q (q (q (q (q (w 0x25420cbc74d0506 0xbc43a680f70c36 0x2dc2cb8857032e 0x1a345c2810e832f) (w 0xdfc42b876f01ee 0x1f7428584d306fa 0x1d340cb811910ce 0x169c50c8334832f)) (q (w 0x164c42b874d01ee 0xc5c113819710e6 0x65e0da822f143a 0x1c24327826b039d) (w 0xb9426a837d0336 0x1e242c182c90572 0x137c3a680f70b4e 0x219c40781970306))) (q (q (w 0x20920dac857143a 0x6d60cb81b50ada 0xe6a113ca2b0e99 0x137c1138a270372) (w 0x65c40781b50fba 0x6d60cb84df0c7a 0x220cbca21032d 0x8420dcc45908aa)) (q (w 0x26c4b14227864e 0x241414c86c30cd6 0x113c0c182ef0192 0x65e0cb81b48137) (w 0x6d62e78c03090d 0x8be2a18395097d 0x29ba135c605180d 0x60c11142f1849e)))) (q (q (q (w 0x1741ba431784f2 0x2cc219ac10d1672 0xb460c18ad905a2 0x142c35f88a71315) (w 0xc6e18d83ee86ff 0x1be40cd88a90519 0xa362d689231252 0x215a1cdc9b10c29)) (q (w 0x12d627183ef96fe 0x215c25fca2110c1 0x110c2bf828c8b9f 0xb940cb827909c6) (w 0x186e08c84210c2b 0x65c30d83231101 0x2eac2e7811905ca 0xb2225ac4b51046))) (q (q (w 0x2e6225ac4b50c8e 0x118406f85f11272 0x109e19184270856 0x256c06f819b15c5) (w 0x12dc2ff45cf9732 0x1b5a118c9e90462 0xc94392854f07ce 0x1c445518aff06a2)) (q (w 0x17a433c88a70cfe 0x66c4ad893b0ce2 0x112c22382310976 0x2b417286150b5a) (w 0x2d425382370c16 0x9e41a481c5054e 0x164c2bf8a1d0232 0x65c19184e30b52))))) (q (q (q (q (w 0xa441728872815b 0x11842f887110c46 0x5e41b980eb103e 0x109c25b81e115b6) (w 0xc8c13c85310abe 0x256c21089b683c3 0xb240cd82e51252 0x2b430081e10976)) (q (w 0x16042c98b0107ee 0x138c22185a90afe 0x65c5d5811904f2 0x2b45f3874c815b) (w 0x78625a834902e6 0xa34491848917e9 0x16b44408421083a 0x1d5c323875b05ca))) (q (q (w 0x138c19180ad03c2 0x9e41a48173096a 0x2b60cb8bab0232 0x2b43a2826b0e99) (w 0x8c6118823683c3 0x1c2c15889a51145 0x10a2146c32f0ce2 0x2d7423086a301d6)) (q (w 0xdfc22787671276 0x12ec268819b051a 0x8c419785ad12d2 0xb045108787105e) (w 0x28740b98827104a 0x16041fb8b01015a 0x24cc08c82790afe 0x164c164819709c6)))) (q (q (q (w 0x2b625a81e10886 0x2e145ae87d1021d 0xdf42688c0d0ede 0x15b4607886f0a16) (w 0x2c0416480ad04d6 0x28742bf85930232 0x12d40f084431266 0x24644ac40ad89c6)) (q (w 0x13541be850b0932 0x4643ee886f0306 0x2b44998b7f181e 0x1e3a0f0c56d143a) (w 0x43c06f80f11716 0x15dc2ba8423017e 0x1bfc35386c10926 0x65c1bf867112b2))) (q (q (w 0x219c2b6886f0a16 0x2874433837d143a 0xb543d282688463 0x188c08a81d500a6) (w 0xb4436380bf0caa 0x17e20eac1831662 0x20c27b80e10196 0x188c4a682ab15b2)) (q (w 0x9e415380b50cf2 0x3d4292426b8306 0xe3433b842b0523 0x16c13586970752) (w 0xfec2048731065e 0x2b9c22c8081090e 0x222c3bc8797141e 0x18141be809b03aa))))))))) (q (q (q (q (q (q (q (q (w 0x9e42b680b70582 0x1a6c0cb89d90232 0x14da135c9d70b02 0x1724231851105be) (w 0xcbc45185c50b62 0x9e415380b50b5a 0x1292192c7110e0a 0x2fc149829505be)) (q (w 0x68406f80e1021e 0x19e4311894d0556 0x1e4419783250b62 0xa9c05a887b10ee) (w 0x287413585ad04f2 0x4642b680b70582 0x1a7a192c19713b2 0x2d545b781b917f2))) (q (q (w 0xd1c2e684610ec2 0x1e043ef87e70a16 0x9e434d85ad064a 0x275c16081190b02) (w 0x784261823113b2 0x2dc50e80ad032e 0x14e41cd41e18ada 0x229c371821f0aa2)) (q (w 0x142c385870f0b22 0x1f8c3ef87e71146 0x16b415380b50f02 0x2dfc261826a843f) (w 0xeac07086188463 0x74c29c82ab0302 0x17ac0d086790caa 0x297c2c8871100b6)))) (q (q (q (w 0x1efc19788a30e5a 0x8c443d88770f22 0xfec13c85ad043e 0x464261846108d2) (w 0x2dfc1608b55090e 0xa9c05a860513b2 0x15b405b8a1d032e 0x9e421082d0843f)) (q (w 0x21bc3f284d506fa 0x111c10f88670fba 0x784222844f0896 0x2b40cb8a1d0ada) (w 0xc2412141e18692 0x17e445a895500aa 0x1954311808309ee 0x2b1c06180cb0d8e))) (q (q (w 0xa9c05a850b05a2 0x13540c1837d04f2 0x282c62c81b480ab 0x1cdc50780550eae) (w 0x4643a7837d0136 0x1d3430289d9167a 0x65c0f087530e7e 0x87e42b81e1815a)) (q (w 0x16a4261837d03a9 0x16942cb811904f2 0x7563ed81970c0a 0x7543a980550e7d) (w 0x65c2d285970232 0x2b410f860503c2 0x75610f81e1097e 0x18140f08b3d10b1))))) (q (q (q (q (w 0xb220eac1d5043e 0x7560ea81e195ee 0x65a10fca210e99 0x1cfc3ab824f0272) (w 0x118c0b34231815a 0x7b431a86430487 0x1cec1ff8aab1196 0x1c2c17482a7016a)) (q (w 0x270c1f0832306ae 0x1b7c178850b09a6 0x1d3c11882e705b6 0x1d6c0cb8753143a) (w 0x1d1410f8757049e 0x2b439f868103aa 0xd1429d83ec8463 0x93c15380b50646))) (q (q (w 0x8c4453826b89a6 0x28743a7821f0eae 0x1d143a981970eb6 0x87e0ea80ad0e7e) (w 0x2d415585ab055d 0x14e46204231854e 0x217c2b785b30a76 0xa9c05a88c90be2)) (q (w 0x1a0435f867f1152 0x1d34581821e85a3 0x1e1c1608822843f 0x65c191832f104a) (w 0xbc610f81d502e6 0xc96285837d0f05 0xb941cdc9c50231 0x7542a6860b104a)))) (q (q (q (w 0x2cf443343e18b82 0x93c30583e10272 0x65c05687dd0a9a 0xf860ea88250b82) (w 0x146a0e3c279038d 0x1b540f48241160a 0xf241f386590dae 0x171c46585ed0866)) (q (w 0x1c14388892303d3 0x24cc08c8279038e 0xbc415380b5094e 0x65c05687dd10d6) (w 0x137c0ea88250b5a 0x18f2120c3e110de 0x21bc26f824105ca 0x9060ea882507c2))) (q (q (w 0x123c24e85090f45 0x219c0bc81cb0392 0x196c1848ad9052a 0x2e644ad86c5007a) (w 0x46413c82d705c2 0x21ac15380b51266 0x188c32a86790b26 0x1c44127870f0dc6)) (q (w 0x14c5c941c9832e 0x2e641348ad901be 0x1f6439541cb84f2 0x3542f0876f00ba) (w 0xf86089810f1432 0x37c3e88b5b0555 0x72c08c85b707c2 0x219c42b81cb849e)))))) (q (q (q (q (q (w 0x195431181c909b6 0x65c38886870cf2 0x219a0e4c5930fba 0x16c01582690c26) (w 0x2dcc395810d0bae 0x49a1f0cb3901a6 0x49e38c83990b16 0x82431a850d0699)) (q (w 0x15bc2d9853b0a72 0x2d442f85ef0be2 0x2c843b7434d854e 0x1e3c3e081610e56) (w 0x118413780f10fa2 0x130c26d8867069a 0x1b8c33f835716da 0x19c433a85e90d7e))) (q (q (w 0x215c0e4819710d6 0x1f743c4886f049e 0x9dc4cc434d904a 0x1f445cc82ab0232) (w 0x8241bd43ed81be 0x195431181ca8413 0x143410486c70d0e 0x15bc2d9853b0a72)) (q (w 0x118442f85ef0be2 0x130c26d886704de 0xfb443582a7016a 0x72e0cb859305aa) (w 0xf845c28127103d 0x26840e98053021a 0x134c0c18ad90cd2 0x168c3c4886f049e)))) (q (q (q (w 0x24cc08c82790b26 0x2440f4127832e 0x18b4230852b11f6 0xe5429881ef0be2) (w 0x123c4ea84bb17a2 0x684184812710ce 0x1b143b7865b0336 0xb8c16b82e112b6)) (q (w 0xfb40e589330232 0xb540e48857069a 0x65c43582a7016a 0x20943c4886f0b26) (w 0x14ac30941278fba 0x23ec40f83851522 0x17542e783ed072a 0x209449985a10232))) (q (q (w 0x136c2478593032e 0x66c5f985f08393 0x72408c846112b6 0x123c26d88571266) (w 0xd4433f88a90bd2 0x49c3c4886f049e 0x7260cb87dd104a 0x72e40f80d70e91)) (q (w 0x5c2bb83e90b55 0x37c3e882af0556 0x82643582a7016a 0x824214858f0395) (w 0x215c1be82d108c2 0x219c2698c530232 0x17a447a86bf0392 0x49c1a8867f0d02))))) (q (q (q (q (w 0x21bc1278593032e 0xb243ee88250f12 0x7540b980ad0482 0x11fa093c2f1043e) (w 0x161c00484570fe6 0x207c2168429072a 0x1e041e78a588393 0x14bc6278161077a)) (q (w 0x3243ed8c2d12da 0x72e17182790bee 0x3c009812f0db5 0x7a2104c4570012) (w 0x1c1438889231546 0xa9c05a85ad038e 0x129c0f4c2e504f2 0x49c58182c9032e))) (q (q (w 0x28843f3424185e2 0x90605681270482 0x1cc42948b2d0a49 0x11b42db87970f82) (w 0x232c388868710c2 0xa4440f426f88c2 0xb4646a87c08523 0x37c13b87310556)) (q (w 0xa4450c89f70a52 0xb8616085b70f2e 0x28b415582d51745 0x14a408a8277149e) (w 0x3b429280d713ee 0x2182073c0df01ce 0x27443f3826f05c2 0x65c12081190b2e)))) (q (q (q (w 0xbc40938b030592 0x2b40ea8173043e 0x232c121863481db 0x22a41ff840106ae) (w 0x1c1437c88f30d0e 0x7b41358bfd0c86 0xb9c27d853b0a72 0x142c09c834507d6)) (q (w 0x10d42d682a7016a 0xb443964241849e 0x178403182ab0f22 0x9dc14380df01ce) (w 0x18cc0878b2f022a 0x10d4120877101aa 0x39e12785970a9a 0x28b462782d50271))) (q (q (w 0x45414385e100c6 0x165c06a8633165e 0x1e0416087da8483 0x1d84174896f02c2) (w 0x39c3ef850b0482 0x3b40cb89330986 0xbc458182c90b5a 0x287405681d502e6)) (q (w 0x43a073c21f024e 0x26a438286791892 0xb9444080bf0b5a 0x14e40d089928483) (w 0x23d4465872512b6 0x1c1438880a90bd2 0x71c460867f0d02 0x21dc3ef824f0d32))))))) (q (q (q (q (q (q (w 0x9e417288810482 0x2d450e80e70232 0x16b40cb80ed054e 0xbc40938b030592) (w 0x65a054c0ad043e 0x2a43ea882b00aa 0x20ba073c1d5015a 0x49c05480e71442)) (q (w 0xcc10940e783aa 0x17340fd8767032a 0xdbc28483d107aa 0xa9c09581ef0c5a) (w 0x65c13c828f0b82 0xcc426d848f0b2a 0x2b405480e7104e 0xce2d681d5024e))) (q (q (w 0x2fc41182290851 0x15d4118842301be 0x11840bc818502fe 0x1b042f78ac70926) (w 0x1bfc338870b0d4e 0x142c415895906fe 0x19c2073c5ad06fa 0x9dc16a82ab064a)) (q (w 0x43c31989c701be 0x1114227876701aa 0x130c417882701ce 0x165c4998a21143a) (w 0xbc40cb80330232 0x2a43ea821f024e 0x23b2019c0ad03aa 0xb54391870904a2)))) (q (q (q (w 0x2a644b483610812 0x121c3e687f30b72 0x20bc4c68593040a 0x722073c8270306) (w 0x22a415580df1526 0x14bc331856f0bd2 0x3244118ad90446 0x1e244c6859312d2)) (q (w 0x2cf4413818304f2 0x2cf43fa80e7032e 0xcc41988b30f12 0xbc409380a90faa) (w 0xce05681d502e6 0xa9c05a82ed0d49 0xa44075881e8153 0x39e0788aa6815b))) (q (q (w 0x2a2076c0f11431 0x7a2054c0c30196 0x2cbc09741278646 0x4ae2db80d50a52) (w 0x183a093c5c1024d 0x4ac08c412f88ba 0x65e078810e8257 0x6e60dc8bf906e5)) (q (w 0x7263ea864b0fd5 0x75641182e90ed9 0x11540f4c00f07f1 0x7a20fdc45917f2) (w 0x283c1de81e98026 0x84e22d82058c56 0x47c09f807b081d 0x14e45e4411f8006))))) (q (q (q (q (w 0x87e16b896c827f 0x290a111c581084d 0x22ac552424185de 0x309a135c6cb0487) (w 0x18140a8426f8646 0xb4619185548523 0x16a216bc5930dd9 0x18aa170c0330686)) (q (w 0xc0408c42e788b2 0x22a44c385f285e3 0x9942098663057e 0x15ac2f182930a32) (w 0x152c06482ef0b9a 0xf5422c8a3d0ec2 0x29641e08407090e 0x1184234832f04f2))) (q (q (w 0x27bc17585ad0fa6 0x169450581190fd6 0x1cfc3ed89d91606 0x122c301879f0fae) (w 0x1e2c3ef80330fc2 0x282c17542658fba 0xc0601985a508da 0x180c13287810fb6)) (q (w 0x99630282e10fba 0x1f72184c4c5167d 0x12cc3c0426584ca 0x28c57e806c864b) (w 0xd0e01987e88663 0x72423c43458fc2 0x5842e087d50ec2 0x30021a6c7d50ec2)))) (q (q (q (w 0xd865058a5908ae 0x10fa1b7c46b0f59 0x144212437b880e 0x3dc56a884d085a) (w 0x35606a811880a3 0x4621bfc89f0231 0xb9448f4287850e 0x1c9402887d287c3)) (q (w 0x156423086dd1152 0x1f842d685330bd6 0xfa613287d50066 0x29ea1f5c1630835) (w 0xc2c08c43ed8afa 0xa7614e81188617 0x462150c2a10231 0xa8c08c429f853e))) (q (q (w 0xa6e14d81188547 0x46206cc0d90231 0x35c08c40cf819e 0xfde2cb811881af) (w 0x4621fcc59b0231 0x63408c441d8b3a 0xa0e1418118831b 0x462142c2850231)) (q (w 0xbec08c42f985f2 0x63e0c7811885f7 0x4620c8c1910231 0xa3c0ca41938326) (w 0xc3e1878118832b 0x462212ca830231 0x223408c44279106 0x10fe4a581188853)))))) (q (q (q (q (q (w 0x46205cc28f0171 0x29e408c444393b2 0x1176516811888ab 0x46223cc6f30231) (w 0x254408c4493928a 0x129652481188933 0x46225ac9f70231 0x28d408c44b7948a)) (q (w 0x12fe2c681188977 0x462269ca8b0231 0x1ef408c44db9382 0x1236246811889bf) (w 0x46205ec0bd0231 0x16dc08c44e38d62 0x146e294811889ef 0x4621f2c28f07c9))) (q (q (w 0x1ad408c45299612 0x152e1478abe8a6f 0x4622a7cbb90231 0x2fbc08c42a5854a) (w 0x157e51181188aab 0x4622b5c8e50231 0xc3408c456d91fa 0x54e0a98118861b)) (q (w 0x462147c28f0625 0x34408c41f783ee 0xc4e1b8811881a3 0x46201ac0350231) (w 0x1f1c08c421b8436 0xe261c4811886e3 0x462114c2290231 0x85408c4575907e)))) (q (q (q (w 0x15f63328118842b 0x462287c50f0231 0x102c0524119859e 0x102e034866c859f) (w 0x2cba2bfc27916d5 0x34c01c43e587ca 0x16360bd82988073 0x165e12984011249)) (q (w 0x6fa2cdc6e10de1 0x44c15c86e103b2 0x13ac14888608b3b 0xcc42d847710ca) (w 0x18142d2859510b2 0xdf404d876c8b43 0x1f6c0a8886112ca 0x216c2ca88590b42))) (q (q (w 0xfbc30285a50886 0x21943d988630066 0xa8a23bc85708ee 0xab217cc28505f2) (w 0x246458945a18cde 0xba42e445ab9566 0x23d445382588b63 0x5cc09086d884b3)) (q (w 0x173634a83088b6f 0x2e222e7c9270b91 0x15dc54a45d58b5a 0x2a7a2ebc9090552) (w 0x98a2f0c82712d2 0x7cc035840900fe 0x20b404884b90ebe 0xa2c2c48b19036e))))) (q (q (q (q (w 0x1e8442884190e3e 0x3dc089868d1432 0x51c3e588710eb2 0x246206833080ff) (w 0x1fe40d807f10c5 0x6de0d080e30559 0xeb41db845f0f99 0x282c608848684c7)) (q (w 0x18042968860855b 0xfac3c643318bee 0x216c3c58bcb10c2 0x9dc15043ad8066) (w 0x17a422fc95b1256 0x20340d181d10c9a 0x9345818865075a 0x14c2ca803310b6))) (q (q (w 0x9442d043ad8fb6 0x37c0d1886104f2 0x43c406878b0736 0xeb441184770c0a) (w 0x1a3c3ed8729099e 0x14c013802900ce 0x14019885b10ae 0x21945878860875b)) (q (w 0x1f6c5438be706fa 0x2e9442c848b0706 0x1814019885b0f66 0xfbc2618477101a) (w 0x2fc069857d0eda 0x11dc50c8115020e 0x1d02083c0031046 0x12e6578872906fa)))) (q (q (q (w 0x13f6265848b09f9 0x13f42c4cb0310c9 0x15f43b68a8110b2 0x2f9c430800301a6) (w 0x13f608a803310b6 0xb943b685e510c9 0x1e322d0c2d505c6 0x2c0c4ab886508de)) (q (w 0x21841278c2d101a 0x1db405f82e30f16 0x19a43618b4a88df 0x1db423788590f2a) (w 0x45405f80d30afa 0x216c08384fd0fb6 0x89a001c0030066 0x1e3451882e502c6))) (q (q (w 0x2f2c21f882310ca 0xa401384771606 0xeb4002868f0e52 0xc03387db099e) (w 0xa52083c03310b6 0x28c413c8bbb1082 0x68c42c883510ba 0xfdc22f42278fb6)) (q (w 0xe4447a85e9044e 0x744364864f0c9a 0x9c0298017049a 0x1434787290052) (w 0x68c26783ad10b2 0x19c3ed8107101a 0x89e019885b0006 0xe6c518837d0f69)))))))) (q (q (q (q (q (q (w 0x203411388230c0a 0x14c019885b020e 0xeb442c80670fb6 0x6c3e440038006) (w 0xee44d086c3039e 0x14242d08c530cd2 0x6e26481a30332 0x16f4296821710c1)) (q (w 0xcc400d880d1606 0xcc42d87db1462 0x6e1a488590006 0x1b7c39d8a510e51) (w 0x142c25c80bf04b2 0x2c0c2de886505ca 0x2184001803310b6 0x774430410797ce))) (q (q (w 0x2034019885b17ce 0x216400d8589020e 0x2b2461b401b90c6 0xff41ff88a90c1a) (w 0x229435e82450496 0x122c1be8c5f0a92 0x1622083c533098e 0x20d442e81070a16)) (q (w 0x218442c803310b6 0x21820ccc32317ce 0x216c30083550a66 0x6643ed85a50066) (w 0x6661fb88590646 0x130c430834b1471 0x18f40a988650572 0x203458185bd0506)))) (q (q (q (w 0xcc42d801b0332 0x6e42c88630006 0x1f6a0ccc24306b9 0x2bdc43241cf8a4e) (w 0x73c5f388610522 0x2164019885b0886 0x130c23b880d0c0a 0x218c00d882307de)) (q (w 0x73e2ca89d68037 0x1d5210bc8630036 0x89e33a81010d9e 0x90e191895b0a66) (w 0x4060d183230201 0xb940ea80d50a6d 0xa2c2cd41d59046 0x9d418c82b70576))) (q (q (w 0x40440685bd03aa 0x16b4266824f0a66 0x17dc300886510c2 0x1f6c10b8823174a) (w 0x1654001803310b6 0x165445c88630036 0x215c001c8630036 0xc3c06a829e8037)) (q (w 0x85e597831283ab 0x89e0d1822706b5 0x45212cc287053d 0x67c393429581aa) (w 0xa4c0bd81810aee 0x151c249419f8532 0xfec24043318bb6 0x6460c882a28723))))) (q (q (q (q (w 0x157408988091665 0x4ac0ee87d301ee 0xee638e873f075b 0x129c4a98b9d0fb6) (w 0x1c3c37185330a9a 0x229c491844f0ec2 0x85a1f7c6cb0e16 0x724172873f01aa)) (q (w 0x1f542e083ef05aa 0xfbe13287e8842f 0x2c0c3ee4217842e 0x85e10b87e90fd6) (w 0x92c2a9820b06a1 0x11be3c587dc8417 0xd8210bc2170fce 0x85c3f443618c4e))) (q (q (w 0xfbe1f787d4842f 0xd1223bc44f0b61 0x19041ce4217842e 0x12cc5a444b993c2) (w 0x14cc48486eb0632 0x2e7414b871c8967 0x12e452c84b30dba 0xf741f184650f02)) (q (w 0x1f8429984cb08c2 0x18921eec2650faa 0x119c21884810fde 0x11fa1f1c7dd08c2) (w 0xf042fb852f1866 0x118c5e486350fd6 0x81c0f686b307c6 0x2e742ac85510e3a)))) (q (q (q (w 0x1f7423087d70fc6 0x1faa0f6c2650faa 0x1b74454835d16ae 0xc9c1928b48840f) (w 0x1b7448482070632 0x81e13287d50a66 0xf74103839103d9 0x85c23087dd0fd2)) (q (w 0xd0c3f085330996 0x101425c8a5883db 0x2e7438e84810812 0x1b8c3f482650faa) (w 0x14cc2658ac90e1e 0xcdc39f43258fc2 0xcac3e987d50f02 0x1f741928329063a))) (q (q (w 0xe442ac431d88c2 0x9943ea8207048a 0x14cc26584610fd2 0xc740f687dd0fc2) (w 0x14120f6c2170686 0x81e565850107ce 0x7b43f3846f0fd1 0xecc4b941ed8fb6)) (q (w 0x2c6c07884ed0832 0x85e01987db08e2 0x1fac2fb81cb0fe9 0x1d8402887d3069a) (w 0x9943ea83270066 0x1f9c10b87810fb6 0xedc25c40518f16 0x14439f41cb8066)))))) (q (w 0x1fac0e4892e80a3 0x1e04104832702c2 0x1f9c3ed846d08d6 0x7b422284390f16) (w 0x14413287d50ec2 0x518fd2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287710403957583072691270092636164),(1,15101247641),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,31435871794156094114668585),(13,1753241),(15,37782842865465004040388637),(16,10957829906074121445417),(17,126033025614159698469126149),(24,1613965),(25,2040039),(26,127008962437172),(27,13691822245),(28,59243416400322270162124933),(29,886454532439467932373360123908),(31,886458763716739102561779728391),(33,104465886683271),(39,8191250689517163757703),(40,1031448021001535528),(42,37783101304554909598130217),(43,1139534415212847257),(56,9187523502031695700121),(60,262466260059102798556430442500),(63,136352394297375),(64,8301958157964865118341),(65,11363757328498919055401),(66,389300641935207681905832873525591345864708),(67,38365811920806453636391324482660539411576364630033),(71,138555177050236),(72,596755107506917217648231170182),(73,1878034033653751837),(75,97019248719316160239206408),(77,4612140919376704774173),(79,557121078272726585324201902213),(83,9298154414233064145051),(84,309517048606315360509791363093),(85,122060220711091),(86,72544072572557129944342660),(88,36876406930837838443765801),(89,13577312604388663361577),(90,1491011),(91,1966243),(92,100067571884085),(93,116010960257179),(94,968358592548855860),(103,84122639949876),(104,1080950232232017972),(106,86321931657268),(107,84122639835188),(108,86321663090740),(109,824244503850426503),(110,8191322731717166416004),(114,63475357754257671850197139),(115,968387732626989209),(118,118208171548805),(125,8523395679379462021252),(128,36876296250373396387782697),(131,279807093786799207032730165310),(132,1616852743728062486),(140,1085494519158644788),(143,4868323061667661521312784332259461),(144,64985740238497216365363254),(146,75566055071188231870718099),(147,37783064393032572460245033),(148,999917325045104775),(149,64985555771055928104198196),(151,626463553899448141672615133324),(156,37783101282017120587538480),(159,309519166071417308204323258414),(166,1085494519158849702),(168,9445602229194433814629),(169,136905372737588),(170,237502900961340),(171,62871189992352237745176712),(173,67102983763327300746215558),(180,71780786478927096825868539432771166214),(181,92919001415813),(182,999917327729746079),(183,9335137996365679403184),(185,1573027),(186,1139543212379906212),(187,9335151503865624060082),(195,11843318659260942434366),(196,876598),(197,10773348923201055662084),(198,92919806599220),(199,125905424130100),(200,73752924452052736723288116),(201,125905155432500),(202,774711505958502453),(203,118208171548820),(204,4612194981816908103740),(207,3992252637190523771924464676606262510482522118),(210,2150190453584585897409895756611588),(218,9445746390018483789976),(219,11437229051169969790983),(220,68010231742054406217244806),(222,819750800968704134),(223,1035923583082487942),(224,1035927981128999046),(225,1035927981732978822),(227,130868618329269356340879401),(228,9298023796647515365416),(229,136904298946775),(231,136904567431361),(234,9335151477473183735860),(235,257522660409538627833044402184),(238,4612194981814492127285),(240,16711688316),(244,131956026753228),(246,125908846706728),(248,1013431426018992285),(250,30527775301255134706008105),(251,76473007717344430653481012),(253,1080987620459790493),(254,32040039506528530462162974),(255,8486470663285268201620),(256,102266259734690),(257,589385676195812714953657517110199597547526),(258,77380107905922524633079953),(259,4259594797532611226069142793327421635126738988),(260,76472860120873842840051777),(261,911220587149068666456068571181),(262,257511175503508768520681955336),(263,1026918033095172228),(264,257511175503594338563137994769),(265,77380587588825184271048849),(266,7342628389138921070644),(268,1080969473349263401),(269,72846562344937014544482356),(271,19647332230744382502076436),(272,1153058410181042345),(273,74054639443120935779360821),(274,118209782161544),(275,33249297426074484062199849),(276,116009483796532),(278,11806479192865823432752),(279,8892375605649576943782),(280,767554863178799545422083964932),(283,8855482117502896029894),(284,37783101291024319976538153),(285,72544072590566583067730086),(288,1711436586065240093),(289,34155991790787105210671142),(292,8302003220349753483417),(298,1008899235532390537),(300,1098981673104728116),(302,1085469776657268881),(303,6247586343998958740120056403238932),(305,1153060058173137052),(306,136902151045160),(308,10920927384338698674184),(309,4612194981816908365884),(311,100066161860671),(313,5111771407403391015998046680359076),(314,37783101291024319976538160),(321,12282388532),(322,12550823988),(323,12013690932),(326,1030031100196436166185570320415),(327,623988277804234892915739033653),(328,75263934175107290567073893),(330,86321931550772),(331,1013431976714674321),(333,103365100077108),(334,1098981675118133300),(335,1098981675118002228),(336,1098976176620339252),(337,9002857882567748780084),(338,9335065917326936408116),(342,77380587624862778054598864),(345,1085494519158989007),(352,8523409190178344132761),(354,28412155107918485769150484),(355,1008893187613794337),(356,16913473660),(358,549711270947250233615007760526),(359,8892253978218370007176),(360,4611978782643293782038),(361,136905372475561),(363,139104932921569),(366,1387141674538803220),(368,140754200428712),(371,1153045213423575185),(373,1103508367442895054),(376,106115556941876),(377,136355549347945),(378,120410952949910),(379,14093821435703147896863),(380,9002853371271070253108),(381,139100906020916),(382,1139514621251829917),(383,72544072541029185182908548),(384,9445854494552758083743),(385,139101174472756),(386,4612194981816908087334),(387,93694038664126019601080326),(388,13134644792563942072388),(389,103915459944500),(390,77380587593326032367927348),(391,139100905775156),(393,8449455543861774262324),(394,67103315804720627518144646),(395,257522057164172480027539349524),(397,4611978784842451255318),(399,11437445232199360462895),(406,36876296250373398803701807),(408,42041724011790268927789950927698673716),(409,126457864577158),(410,522459663867091640850098307217),(412,13208364209916567396422),(413,860288145685758111),(415,67102467358087024028598414),(416,105565935550622),(418,11275124776),(419,37783101282033065653624863),(421,13245325257006199382081),(426,4058747622507218919465),(429,11437445230550093045801),(430,1720443784716410942),(431,4169428083101386858537),(432,77380587593328783898509352),(433,4612194981816908169281),(435,2064508),(436,3911115110478472429574),(437,67),(438,111225344864159681416273961),(439,9187564039927376830671),(440,9335065897534787518516),(441,896305396087570564),(442,950348591616016516),(445,1139543211977195725),(447,104465886789684),(448,14094280846850437333102),(449,3800484172986658922516),(450,1031444175261311109),(451,15302492357),(452,100616455241780),(453,15302434948),(455,1612350795918622799),(457,1468229558850871302),(459,999917328669024391),(461,17181909044),(462,126457663250566),(466,1884323),(469,15053020595190753755202),(470,35726410220292446663249497226018824232),(471,923326993851793540),(473,15436669071),(474,932334193106534532),(476,4361134060093259643777034731454480),(477,986377388634980484),(478,1153045214095073425),(479,10268770325),(481,7464233777429549245094465548714012),(482,1026940575633997924),(486,140752589668557),(487,1153045214095057055),(489,118208171548808),(491,562985689696952349),(492,72846562295392469364818062),(495,13577312602189103489072),(496,4612100385330925314080),(498,85772175728693),(500,41376582502864390877955157707544985640),(501,37783101291024319036776465),(502,1130533264211607716),(503,11274813480),(505,2535581008456939921856172757729324),(506,1387177408398270493),(507,16712114228),(508,16980549684),(517,7674714822310257369228),(525,37783101291024319036784671),(526,16443547700),(530,1121499673590530100),(531,9002835354123311939636),(532,851275997957562420),(535,1878034033922203674),(538,562985691240595485),(539,126035018123768025208995866),(541,136905372795105),(542,1004404982089474194),(543,1121496923536261172),(544,9298258015717600673947),(545,136904298733620),(552,307041169708493860410606764060),(554,1153054008711422004),(558,103363288014900),(559,93700753769913438412660774),(568,120410952949913),(569,8486470663285670854790),(571,1711436586065338397),(572,1153060604707446836),(573,37783433323410446352719904),(574,8302003220901925413017),(582,1031424931592904756),(585,1139514621251829812),(586,9445872508951536099516),(587,13134550210374361489413),(588,9002875899714097807412),(591,8892375604549394137252),(594,100617059221556),(598,8523409190181364228249),(599,134705074331846),(600,11474343244840013709350),(602,1098976175882018868),(603,1031422181135917108),(605,124807187562548),(606,114859759342613973703311405),(607,124805576818740),(617,968361341596360756),(621,9003038032051945406516),(623,616563056637840618468494336052),(625,9335137994716411568180),(630,1013428126947205273),(632,1117020816129425449),(633,1711436586065551420),(635,118207768846388),(640,277331515939669825596911108140),(641,487301963811353665401371977905545115148292),(643,633898146602654646518383493313),(646,279807395833728110513388732462),(647,7785390790849267400756),(650,8032745361071041046989189721571369),(653,84122371399732),(654,119988322814690197361541124),(655,307042076661112988414421516332),(657,2535581006341135292622127065735221),(658,131951194325124),(660,1031424930250530868),(667,1098978924459884596),(670,37782732189509659102978096),(672,33854018585804027250196524),(677,85772107948053),(679,684629065969598492),(682,6420205617060791918644),(685,13577312605488510992463),(687,1139500876215558196),(689,69521425950597087525003414),(690,14056914439506230026321),(691,119687567058781688916320283),(693,139098758209588),(694,9334876743600718643228),(698,9002835359620735737908),(701,7342628397935618048132),(702,963854442897129524),(703,1387141674270367773),(710,11363464594522804396052),(712,4501428922590230265887),(715,34156213156235532942426129),(718,70428415319082655842246806),(719,1040449725516685447),(725,2535568626940816239306471794769940),(730,1391681012521934877),(731,7932964723096904826934),(733,487303126926414804873430394193598350737452),(734,100615582834820),(735,1080982120351064196),(741,1711436585126035516),(742,4612194981816908152894),(743,1400688211776995388),(744,77682819061743789494739122),(745,896314743211597958),(746,7748189984737403504464144032432159),(747,8377402720568368475406257415856166),(751,869295345141883030),(752,881482223827021525978410926144),(756,3383607),(766,604183958513357732669514031252),(774,1720442135448969278),(775,66498963570875804693971084),(776,1787965337157812228),(779,633901773896662832674883518516),(782,11806425149670295044137),(783,4611978781543446609949),(784,3514653),(785,3547445),(787,1153060607929049303),(788,3481873),(791,9335115478367811158180),(792,3416349),(794,262470492037476332793191841836),(795,3547421),(796,3383583),(798,16712007732),(799,8191322758108935544991),(802,3318049),(804,3252517),(808,77379554481081215698010257),(809,218259904036963),(810,3547433),(811,16711950460),(812,14942340130748496445506),(813,1783483730447679532),(814,1819512527466643500),(815,1842030525603495980),(816,9445872508951535780027),(825,3449143),(828,3547447),(829,15385134050509878386741),(830,1896082519909613618),(835,3547457),(836,3318087),(837,1711436585125765173),(838,118209782161543),(840,3449161),(844,96718677764131257546350633),(845,1040455223410835663),(846,14610298737421724516418),(848,1026900988382969956),(849,864771401797632064),(852,3457034751261902909926668778704163414525231110),(853,3514709),(854,136355549839465),(855,1134987379439861884),(859,963859390498128004),(860,1711436584253612092),(861,1035908187637710950),(863,3416421),(864,3449189),(868,31133566412661804285370376),(870,3449191),(871,3481959),(873,1819512527936544812),(876,83572682702980),(880,11208433799),(881,3481969),(882,123155101302916),(884,1860053722890649650),(885,15237519568823499931710),(888,117657543164036),(890,73751227189444176381485117),(891,9335137996365948010660),(893,15790975927630359339028),(897,108207052178212438181470291),(899,269899643983874462139260510214),(908,1040449725516660871),(909,1134992872366907445),(911,118209782268051),(914,1720442135247331383),(926,8892357587952733921380),(928,37783101291044111588532241),(931,126458266828947),(943,136354073264332),(949,945894395627069972385255710814),(955,111225344855152482161532945),(959,711649014467035166),(961,126035128867289459990233148),(965,136905372770529),(970,93091014645392451370721300),(974,8892344073304956797065),(976,123709756727446),(979,1116993323170717828),(980,1035947775090065607),(988,4612194975767178092576),(989,16980549732),(992,11806208975237504294929),(993,14905446623357811671084),(1014,8892344049661161619596),(1015,1013430876867518609),(1016,139103657795686),(1023,37783101291024319842279472),(1028,968374535467376775),(1029,8855301951524279926928),(1040,76473782561670216627486877),(1058,8781690632659889864870),(1059,9445818456959444811983),(1061,16712081637),(1062,999917327058518166),(1064,136349240836228),(1078,3800484178484351377449),(1088,309519164374105167747145441300),(1102,11806208974138932191261),(1104,210015110283326),(1105,1720443783440949279),(1106,279807698323500494243930701892),(1107,3416445),(1108,3383679),(1112,37783101313563761341857872),(1115,4501428928088392564768),(1117,3416405),(1118,2629941),(1120,2398346975800010866710),(1121,1035946124077375601),(1122,1013428127752511638),(1123,210015110414398),(1124,1720442134173589559),(1125,1720443783441031223),(1126,3137857),(1127,1724914395571945504),(1128,4501500985682430394400),(1130,2629943),(1132,84122572791941),(1133,122060220211335),(1134,14130714927699797540944),(1136,9445872508951536042172),(1139,134704604430486),(1143,10920940901734180749329),(1144,1720437186975481918),(1145,309521886228293921513503588400),(1146,3416373),(1147,9445872508950931939516),(1148,9445872508949925167261),(1152,4058707070319363227680),(1153,279804976653788186213557207060),(1156,3383655),(1158,28412155116929533650272276),(1159,1139534415481462938),(1161,9445872513900143747292),(1163,2398346975799809458208),(1164,3121509),(1166,37783433282875301464145940),(1167,4612100385331260874784),(1168,2398346975800010735636),(1169,208915598639164),(1170,34156213156235533949059120),(1172,37782326356633689086378022),(1173,1396151622304153638),(1174,3121473),(1178,86321931550853),(1179,1720442135448633391),(1181,4501428926438655279142),(1184,1013429776952729733),(1185,7674638250120938848389),(1187,1724947384947671100),(1188,1387141674270367780),(1193,131956831748201),(1196,1711436585461653596),(1197,1396151622304178214),(1198,4501428928087922745382),(1206,19647332235247982129446932),(1207,37783433354935644885319712),(1212,37782916805584028181168148),(1216,4612100385331260686367),(1227,1720497661390233703),(1230,8117414155484079988869),(1232,3481897),(1235,229256563433501),(1237,11437274089915827929119),(1241,7084252354570109820981),(1242,36876406948852788856479785),(1245,1013430876867518663),(1246,1116979029519540358),(1247,855784546461016217),(1252,1720442135448969310),(1255,1121530463808979169),(1259,136905574064321),(1270,13208337187768711299079),(1271,9039940542241757790361),(1272,69521019978091384634785926),(1273,15200626083974682902576),(1279,981897982156128310),(1282,2535603289261842429467073706270749),(1283,1153045214095081631),(1285,1153054010859249871),(1286,1153054010859167901),(1287,1153045214363574429),(1288,2535603289261842402432283144724521),(1292,10268885125),(1293,16712007909),(1303,9445872513900143747260),(1305,70126220951308184438603911),(1317,13208364209916567396390),(1318,1035947774888738918),(1319,1080943079768596521),(1323,138003139313814),(1324,981897982156013608),(1328,32040297805993102333558828),(1329,85772108734599),(1331,7932955736241568268441),(1336,37783101322570959992201233),(1338,9297978754048064987190),(1339,9298194926832661831741),(1344,16711983273),(1346,11806425149670160670752),(1348,92919001432199),(1350,1117018059497611305),(1354,108202698242201285109932073),(1355,100616455241875),(1358,8892344059559316570269),(1364,1711436584052031547),(1368,1711436584052072507),(1376,549495783079452719),(1378,118207567093831),(1381,2271899778577775274351287710793772),(1383,257511175503540295367743766536),(1384,1117010917370028062),(1385,122060220588179),(1386,999917328870596761),(1387,886432171444096440866301599782),(1390,1116979029519548550),(1396,67103316016394208050987140),(1402,8117490733720443977873),(1403,16980582593),(1404,126457663250599),(1406,936845489248256133),(1407,14020088513050138124341),(1409,16980582625),(1410,250083535267882063511752671273),(1418,118209782161556),(1421,1013428127752511641),(1422,130307229204685),(1424,86321931624581),(1425,139104933019889),(1426,16980582641),(1427,968382783818088601),(1428,1387144422915194909),(1429,87421443252359),(1431,10268868743),(1434,9003096605238333579428),(1435,689133216293068933),(1436,707149264204210309),(1437,8486358058452854882472),(1445,1603338098971156521),(1446,36876037950897827520856105),(1448,1396151622304153622),(1449,4612194980714980483113),(1452,562985691240456221),(1454,92919269892229),(1456,1035946125889314966),(1457,562985691710226461),(1465,8117414155484080029829),(1471,136904768757953),(1473,999917328065290393),(1474,1008892638462648454),(1475,1387141674270367764),(1478,138003609215111),(1479,1085491220154384589),(1480,1013428127551135879),(1482,968374537145335961),(1484,1396151622304178198),(1486,13577312605488242237457),(1487,1135039063399170237),(1488,10268860552),(1491,1603338648727339044),(1492,1878058225996939300),(1496,11806208975238309601309),(1499,140754200436965),(1502,9003056068993060470933),(1503,136905372770497),(1509,100615985504404),(1510,100616253898804),(1517,136350045577279),(1518,1121530463808921769),(1520,1117016417478754461),(1521,1117016417277452433),(1522,77380144848943670346776751),(1523,136905372737705),(1532,1013431426018943123),(1534,309517049787010571166598676524),(1535,8523220018653901873302),(1538,9150404751429803941910),(1541,2535581007550171806198802233401364),(1544,1139547060267884750),(1545,139104932905062),(1547,1121528814003601508),(1548,9187527987483609169974),(1551,3800322043400073584669),(1552,28412155116929533650141204),(1555,819741997962616886),(1556,1387144423049437213),(1558,2398346975800010866708),(1559,9150274191577006022788),(1560,131956831232041),(1565,1035913683047718933),(1570,945894393044345653132953894950),(1572,1396198901975277621),(1575,756683909819277361),(1583,1603340847951962213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687854 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c74627840107d1 0x1f844a987e7075a 0x1fac3f480330f16 0x1f6c02881ed08b6) (w 0x1463ee83ef0e7e 0x14cc2b889970e05 0x1f7c262834483db 0xee210bc7e700a2)) (q (w 0xdf416b87eb0e82 0xcc27787e10fbe 0x9943ea80510a9a 0x296218ec7dd0fd2) (w 0x1f9c3008a0b141a 0x1fa43ee81cb063a 0x32431e431d8fb6 0x16aa192c31d0ec2))) (q (q (w 0x1fac0e4844f0a16 0x13bc19287dd05ae 0x1f7c3f3821706fa 0x1f8418e876100a2) (w 0x2ca210bc2650066 0x108c2bc85710b6a 0x54c192c6fb0d56 0xc743b087eb0392)) (q (w 0x1f7c1be82650faa 0x1f6c1b0821700a2 0xd82028c2170c02 0x1fac3ed82170c02) (w 0xc743b08051089e 0x144064839a80a3 0x85c18e87610c02 0x822028c7e90fba)))) (q (q (q (w 0x115c47b41c988a6 0x243c05c81768413 0x1d7c0198a4c8173 0xe001874a82ef) (w 0x1d6210bc4690ebd 0x996581800300ae 0x165a18ec01b0e95 0x17c42843298a66)) (q (w 0x93c04e805100ca 0x3c4431405f847e 0xedc1d8840e80cb 0x24244548c44813b) (w 0x16bc279432b8a66 0x83602d820c866f 0x6040cf81a513d9 0xa642bb827b04fa))) (q (q (w 0x6d20cfc4cf0526 0x1d2c300840d077a 0x317a0d2c7590e9a 0xe1424f41b5898e) (w 0x23742f6427d8012 0xd1620087768687 0x53a192c0c90649 0x142044c4650112)) (q (w 0x35c08a414f83ce 0x9dc453828c83cf 0xa8440781a30b92 0xcc1fb843f10d2) (w 0x113c11485ad10e2 0xc0c17883670ede 0xa422e805105aa 0x65c3c781e704aa))))) (q (q (q (q (w 0x1600d80d7000a 0x15dc50284b710f9 0x5c155823104ee 0x107425041e7911e) (w 0x8a626184d510fa 0x113c11485cf03cd 0x1dec40d85ad065e 0xac02884430f32)) (q (w 0x117417882d5097e 0xd9c0cb80df0052 0xa9458a810f022a 0x1c06b800502d6) (w 0x110c42840058036 0x13dc37241e789ee 0x1600d800503ce 0x1cac028846114e1))) (q (q (w 0x44c02e806111b6 0x21bc29981e781ea 0xb2443486030986 0xcc57b839b0c7a) (w 0x8a600d800510e2 0xe64260858b0855 0x63c028425581ea 0x16b44a388a2831f)) (q (w 0x206c3bd8799089e 0xd92152c44305aa 0x221a12dc60704b6 0x2494298853304aa) (w 0x225c17982510802 0x53443e425180a2 0x95626184d50a0e 0x15e454a83a10845)))) (q (q (q (w 0x17a448482a90aee 0x74c327864d1176 0xa7444381790346 0x113c05f841d029a) (w 0x136a0a6c0d50ef6 0xa1412a814d11ce 0x121c100823f07aa 0x1e7412d845506ca)) (q (w 0x1e6419782510c0e 0x1b8422187331036 0x144023805d00a6 0x11a4235800f054a) (w 0x18446d846108da 0x3d4089868d01aa 0x3402b8367165e 0x1600d80050452))) (q (q (w 0x11e06782870541 0x53650c80610a49 0x1cca0e9c0cf04b1 0x3dc25242298a36) (w 0x3ac07a885084a3 0x96628483da84ab 0x68c1b6832b0db9 0x14212dc5330646)) (q (w 0xa429242a19502 0x142152cb2f022a 0x5443b8406180c2 0x16b412042f18ee6) (w 0xbce01988c28483 0x1af406589090075 0x865a583830042 0x72c5058a0d02ed)))))) (q (q (q (q (q (w 0x26c01088690ee6 0x14430180050066 0xee1be801b05a6 0x26c4ff8a0d0ec9) (w 0xec40781cb1416 0x27bc028800506fa 0x180c2d2803305a6 0xbbc049403b8036)) (q (w 0x11641ad87710ce2 0x1cf43c88487065e 0x72c1808a0b078a 0xec60b88671832) (w 0x16a45df854d000a 0xcc16989ef00a2 0xee00d86030b4a 0x27bc407802110d1))) (q (q (w 0xb8427786050b4e 0x6c0198005038a 0x532049c4910076 0xcc07883d30e8e) (w 0xcc07587468197 0x5de07a8a88829b 0x1e4c3c782910f2d 0x250420542d38066)) (q (w 0x18442b381308603 0x105431881a70352 0x19cc33e863b0562 0x1cc4043815f010a) (w 0x11841e085190602 0x113c17581e90b56 0x98c05f802d05de 0x2d740b580df0ef2)))) (q (q (q (w 0x5dc29280171432 0x18140e5848b098e 0x21bc442888b13ae 0x16b42e0803306d6) (w 0x1413c837d029a 0x14406582d3065e 0xb601d801b0126 0x2d741788c3b1815)) (q (w 0x181414881770a4a 0x53401d8033000a 0x1441be84910036 0x216268850b0126) (w 0xb404285cd10d1 0xdf401982d3065e 0xec04980510196 0xbcc407402d8036))) (q (q (w 0x216016801b010a 0x275c5bf85830b39 0x206407b85df10de 0x24c028802d010a) (w 0xb601d801b0066 0x21ec2ca89d710dd 0x1e42042c02d0076 0x21d2043ca810196)) (q (w 0x24e0198869039e 0x32e40781cf1021 0x5dc3b88b5d0a49 0xd6c12080511502) (w 0x1c443858679114e 0xbcc065832f06ba 0x2140a6803b000a 0x32e00d802d0126))))) (q (q (q (q (w 0x79c3c780ed0a49 0x32c04382e10c0a 0x21404984cb0a66 0x6c01d814d005a) (w 0x78c028402d83c2 0x2a407086a88077 0x21e2658886810b 0x1ce2049c22910a1)) (q (w 0x1dfa054c73702c2 0x35c067801502c2 0x59403187168197 0x1c52076c75d0efe) (w 0x5840b1801500c6 0x2cbc08a80e901da 0x1b8415c4015821e 0xa0c00a80cb01b6))) (q (q (w 0xa0c02282b8802b 0x44c00a80ef0197 0x15f206dc01501de 0xa9c06b80cf0b6e) (w 0xd2400a80db1796 0x5406a8bca802b 0x3b606a810e81b7 0x58c0494015802a)) (q (w 0x12d429240938f32 0x24c14183f702a6 0x36c00a80f301d2 0x1b9428d82c6802b) (w 0x5407780f301d2 0x1cac0b2876e8127 0x18c01484a50aaa 0xd240b980d70216)))) (q (q (q (w 0x1b9206dc093002a 0x42c28780cb01ca 0xfdc29b40cb81aa 0x3be049810e81cb) (w 0x3bc0678b2b0dc9 0x32c3b781650e56 0x24c00a83490f1e 0x3b43b740cb81b6)) (q (w 0x5404980cb02c2 0x117404f813c802b 0x543a6409380f6 0x10240fd811e813f) (w 0x1ec57e87ed080a 0x1492065c08b01b2 0x6ac11580cb0122 0xad404580f901fe))) (q (q (w 0x24a045c283067a 0x40c21486b701b2 0x55a048c0f901fe 0x4ec1108b3b00da) (w 0x180401983f7084a 0x2dc3e58bcd081a 0x22c048800702e2 0x1d2a036c28301fe)) (q (w 0x6943ab408b820a 0xa7c04782d50472 0x4b4141854f0ada 0xc9c019875107ee) (w 0x1ce43ac808b00a2 0x1b600a809f00da 0x4142df854f0ae9 0xfdc0368bdd0e96))))))) (q (q (q (q (q (q (w 0x27c09680150eb2 0x1ce4081874a80db 0x1b400a871302c6 0x123426f874a80db) (w 0x153c39c81b10676 0xdfc07281630572 0xa0c0b987590e26 0x27c09680150692)) (q (w 0x2edc107408b80da 0x24620686010146 0x93c195864d0399 0x5e40488757099a) (w 0x1240d8842500a2 0x153c0cd8429008a 0xae4252831901b2 0xcc1bf80e50ea2))) (q (q (w 0xd2414181730eb2 0x1b404f812d002a 0x298c07240458116 0x11405480ff0eb2) (w 0xc143ab406d802a 0x2f9c0cd86f50e9e 0xe2404789f11502 0xfdc0818b03118a)) (q (w 0xcc3a8834902e6 0x1b43a680a90e96 0x5600a80450eb2 0x179a022c5fb0411) (w 0xec4097406d87da 0x5cc13286e48117 0x2c8c29240918d5e 0x1abc1dd875f0b26)))) (q (q (q (w 0x24e04883b5075e 0x304a048c0110121 0x7c40dc409f8066 0xe603180388147) (w 0x2b2065c3f903a9 0x13e428040ad816e 0x36629f832c816f 0xfaa06dc4f91595)) (q (w 0x14ec09f40e584a6 0x3be172888081db 0xcc200cc4c90031 0xbbc19240f98bba) (w 0x47e275805081ff 0x142097c26100a1 0x139c028413b89d2 0x4fe26e8050827b))) (q (q (w 0x1420abc4e100a1 0x95c028415f84da 0x1a6034805082d7 0x142033c06700a1) (w 0x7640284171831a 0x5de0d6805082e7 0x1420c6c1af00a1 0x76c02841a58366)) (q (w 0x6ae0d88050834f 0x1420d6c1df00a1 0x7140e0405183ca 0x6c60e281bc835f) (w 0x6520d9c1c5037d 0x7141384195838a 0x6f60e284f48373 0x1aa0dfc1c509dd))))) (q (q (q (q (w 0x47c21d406b838a 0x149442886e50383 0x16a430086e4838b 0x11d20e6c8510a4a) (w 0x54c06e842b01e2 0xeec1b983750a4a 0x214401983a5076a 0x48437840dd8de2)) (q (w 0xcc1d286bb0032 0x14940e684e50d42 0x71406e809305ca 0x1b64428802d0d46) (w 0x37630085a48127 0x20a2090c15f059d 0x57e0198751005a 0x4be097816b0401))) (q (q (w 0x1ec01c808b070d 0xe6032825501d6 0x24a032c2e5170d 0x19c0308173152e) (w 0x716235821682e7 0x4c00780090125 0xf3450581cb0013 0x14d42ad400f8c02)) (q (w 0x29402080a08027 0xbe01781948083 0x2e8408980f30125 0x28402180928143) (w 0x28603080928087 0x1a34079c0cd0125 0x3dc0e6cb151432 0x7560348112839f)))) (q (q (q (w 0x44c087880901e5 0x235434c40f381ee 0x26a0ecc3211356 0x7b4374409b86fa) (w 0x21c20edc9091152 0x20940efc74d005a 0x11840cd8ad683c3 0x2424454876b0702)) (q (w 0xecc0ae41e38a66 0xa2409741e5885a 0x1baa0f3cb9500a2 0x7a645488f1158a) (w 0x21c401984c710d1 0x7c606b84b683db 0x130c0f68a1b10cd 0x19340e841ed90e2))) (q (q (w 0x68c12d832b074e 0x203a0fdc24f0646 0x21bc0fd8209844a 0x21cc59281e110d2) (w 0x215c438803303da 0x15cc06f8b50841f 0x203c191872503d2 0x292c1c6819b164e)) (q (w 0x215c15088670672 0x7842f489091152 0x85e01988690a66 0x8fc0d68179174d) (w 0x292c1d1819b0ab2 0x219c24585330672 0x21c401988690542 0x42406f81128443)))))) (q (q (q (q (q (w 0x21c401988690a66 0x1af4110820903c2 0x21c410782170dba 0x16a2084c85703da) (w 0x85e2fa8209823e 0x83c10b810910dd 0x2292084c87110e6 0xd8c28583a10746)) (q (w 0x16a409d88670916 0x21a42a685330c16 0x7841a485c10066 0x169c111880e841f) (w 0xe3442b863d00e2 0x160c4df422183c2 0xc9c407878f0b4e 0x1c3c46387250632))) (q (q (w 0x21a411083390d9e 0x8862d681e10066 0x2e5403883f115f1 0x256a038c03315aa) (w 0x8fc028819b0962 0x215c038880f0a7a 0x20e42c0858307ee 0x47c019886903c2)) (q (w 0x7b4084820f10de 0x47c2d3422390e2 0x21c40f6820f10de 0x11844ae42298212) (w 0x215c03884af101e 0xfdc111838d0952 0x88411485810b06 0x78401988690916)))) (q (q (q (w 0x83c437811f0b5a 0x83e43881ed0212 0x21c410782a110cd 0x8861128856841f) (w 0x113c111c2950edd 0xabc33888a71246 0x784191811301be 0x21a4110880f0346)) (q (w 0x424438820f0066 0x784084822305d2 0x12f41e482068447 0x1c4435c867f15fe) (w 0x24ec49485e90e0a 0x9e41ad8019038e 0x14fc299822305ca 0x203c19181a30202))) (q (q (w 0x4242d6820f0442 0x784435883903da 0x66438803310d2 0x42606b81710535) (w 0x1d320f6c1e90cfd 0x232c43940198032 0x21bc3268b251152 0x7840d1835f03a2)) (q (w 0x21a4267801900a6 0x202440742078066 0x1cac1268871040e 0x11843a6806100ba) (w 0x81e00c81e111b6 0x11cc2f4858108bd 0x744163864d01e2 0x2c5440781a303ae))))) (q (q (q (q (w 0x19c39584cf049a 0x24c0318029004e 0x21c4019814d10d2 0x81c00c805303c2) (w 0xadc11981b28033 0x9e14580fd0e3e 0x215c00cc0190e99 0x44c0308b8481fb)) (q (w 0x70c01d4207821e 0xffc28f41c3829e 0x88616f82dc841f 0x19c0d380470125) (w 0x68c12141a780c2 0x340484223899a 0x114c0044091800e 0x5bc01b422988ae))) (q (q (w 0x1614097849b0dee 0x24447089130596 0x4f42cc85210b82 0x4be2358846806f) (w 0x63c07c84950ded 0x2462e08091027a 0x3e629080350435 0x220b7ca0b0011)) (q (w 0x86e5058a0f141a 0x8ae03080670125 0x12620b9c1730225 0xe22067c0e9019e) (w 0x24a074c1ab020a 0x1e0088007001a 0x2132006c16b029d 0x101c004401181ee)))) (q (q (q (w 0xf445cf829a8357 0x107424e84a1177a 0x8ce247813f031e 0x2042120c2850539) (w 0x8d40d942439696 0xa4c05f808a84af 0x10f212dc2770516 0x642130c285050e)) (q (w 0x2ef20c8c41d0616 0x34418942638976 0x9b60788b3681a3 0x95a021ca190085) (w 0x143a140498092 0x3dc1bf4257900e 0x171c22580b684e3 0x2fc14740b78b92))) (q (q (w 0x20e13c8082850b 0x2aa2144c0050e9d 0xa24413428b85be 0xa3e17281c68513) (w 0x13e1d9804f0739 0x1a2a090c07d0241 0x26ca06dc1eb01b6 0x1c7c11541eb85ca)) (q (w 0x79e0ab81a503ce 0x1b2148c1030e71 0x161401885fd005e 0xbe2cc85e7028a) (w 0x8d41d980ab0579 0x1b607b833d02ba 0xa4210fc27b043d 0x5cc2d3427b81ee)))))))) (q (q (q (q (q (q (q (w 0x1c0f3417381ee 0xa46265875083cf 0x4ee2ca813b0b45 0x6aa149c7f110d1) (w 0xdbc30084870396 0xa7617282c48357 0xc8c2f48c4903d1 0xac61e48450853f)) (q (w 0xb1611181cf101d 0x1c4c39c83270651 0x62163c2d70986 0x2c01342cb9606) (w 0x3c410340278066 0x5e45d4828c840f 0x8ac028814f0336 0x219c245814d098e))) (q (q (w 0x9e401988690542 0x14f411f85a70b02 0x81c3c78839023e 0xcc43481cf101e) (w 0x81e22281aa80a3 0x40c21689bb0ac5 0x22146c46d0066 0x1d42167c4050812)) (q (w 0xb3c52787430a7a 0xcc14680b50396 0x8e2167c46d0902 0xb4e3ab8739064e) (w 0xcc3a882cf05ca 0xb2c1648445040e 0x26ec12442cf8032 0xb7600384ed05af)))) (q (q (q (w 0x1e5c13c83211699 0x1ffc61342e19032 0x36a178c24f0472 0x91c382863510da) (w 0x14f456081c708ca 0x20643cb82e10642 0x16b417282f11116 0x68420f816881b7)) (q (w 0x9e40ec81c7185a 0x204c5a9824f064e 0xb7406d88850f26 0x111c17280330b5a) (w 0x6ac0e7836b0896 0xb2c16482cf088a 0x7743a140db8032 0x1d4414681c10eae))) (q (q (w 0xc9c0cc41698066 0x1d5c15087390e9e 0xcc0b4875105ca 0x34c04941698382) (w 0x8ac089811501ea 0x6406d8169029a 0x36e22282cb0592 0x1cda0b4c6570031)) (q (w 0x30a20b4c169089e 0x5a20e3c29f0cc6 0x88c3b2416981b6 0x81c00c41d98ef2) (w 0xc640138042848f 0x1de40ec823901ee 0x2c0c164871b089e 0xb22013c2470032))))) (q (q (q (q (w 0x9c3b9844f013e 0xc9c0fe40278066 0xd2c0cc826b071e 0x1dd43bc87710916) (w 0x113c223844b0ee6 0xa8458182c90e36 0xdac00c80270382 0x6601980db02d2)) (q (w 0x93c26683c305ed 0x36e00c8758804f 0x179c17e8bff00d9 0x161c2c0858f0c12) (w 0x1b600380f115aa 0x226c03288bd0459 0xc6405f81371042 0xbac0948b8d02b2))) (q (q (w 0x206c19983b3009e 0x225c129806d0582 0x243998407163a 0x12044dd87a117c6) (w 0x11b427680f10906 0x22da036c0070692 0x71209bc73302c6 0x17ec1568483080e)) (q (w 0x99c142829c82d3 0x2b720ecc349047e 0x1e6403e81d90082 0xc9c12a81371136) (w 0x71404084070b5a 0xb94036879908c2 0x49a0ecc1691136 0x19fc40d85e906b6)))) (q (q (q (w 0xc9c20b87c115aa 0x101c206875f0e66 0x1e640ec84810806 0x5a444d854d00da) (w 0x4dc034812083b3 0x11840e285ad064e 0x1c1a090c2e50f32 0x25bc45b803d08ca)) (q (w 0x9e4490891705a2 0x105c0b18ad51036 0x1d7c39985ad064e 0x12042018407081a) (w 0x226c17281d90242 0x1b43cc884f02d2 0x64222887101b6 0x1184210890c807b))) (q (q (w 0x11140368799064e 0x225c12780db10e2 0x102090c019007a 0x26f40f981f90372) (w 0x50c0a280af087a 0x1b41a4812105aa 0x2f8c01e844501b6 0x21c40e2807d08d2)) (q (w 0x20412a81d50032 0x21c4222806d038a 0x2082020c01901b6 0x228c22840af8b0e) (w 0x14e445488c90b66 0x206c1ab89010cfe 0x1ccc0b1825301e6 0xf0404083270082)))))) (q (q (q (q (q (w 0x213c4478461038a 0x36c0368799025a 0xf444b844510e2 0x2c8405640418032) (w 0x2b5440d8223110e 0x48644b8be3082e 0x286209bc4ad081d 0x20409b881b1892)) (q (w 0x1b8c0138887015a 0x19fc34285e91152 0x170409087330f82 0x213c1a483270c12) (w 0x225c0368799025a 0x1042418481007a 0x111400c887101b6 0x4d402f89f2804f))) (q (q (w 0x43c0258533053e 0x24c4438087085a 0x206c44b80ad04aa 0xe4248818a8097) (w 0x252432d81790c92 0x19c412588f5085e 0xbf45cc88c1043a 0x2ce44ce80df05aa)) (q (w 0x206c025801701a6 0x243c1128125022e 0x2f8c20480690b72 0xfec44b888f0fde) (w 0x120c1a486090902 0x11941584039800e 0x14cc17b85570866 0x2b4040840e8097)))) (q (q (q (w 0x10b44dd804b110e 0x22a43718b9901be 0xd5c33f86850bd2 0xe4399816304a6) (w 0xd2419386090b82 0x1e64096884f111e 0x120c01e889700da 0x1114020848107f6)) (q (w 0x21c401381cf1036 0x22013c01901b6 0x17ec1bd8627025e 0x106227889a807b) (w 0x12e06f80f71809 0x58423082e31841 0x17e2368799064e 0x42090c00705ad))) (q (q (w 0x1974443817b034a 0x196449b860d0532 0x15cc23288a911ea 0x308410f867f0d02) (w 0x1e641938bb112da 0x206c427888f0242 0x10b444b82e31242 0x1ccc3d08be28023)) (q (w 0x12c00881650902 0x32402f8449089a 0x9c3bd844502d2 0x10400c887101b6) (w 0x4600c80270ef6 0xd0a00cc6030411 0xbb42c640278a66 0x48600881e081b7))))) (q (q (q (q (w 0x2ff2092c595037d 0x67c2e18013136a 0x1b3437180db0442 0x1c44386870f0c46) (w 0x4e26685ad1392 0x1d3a06dc53b07e5 0x23c3a8875702a2 0xcc3028af70276)) (q (w 0x443a281210eb2 0x169409285a8825b 0x1d64092c6050066 0x443a28121025a) (w 0x4b60908759040e 0x51408a802504a9 0x3ac115412f821e 0x4d60968115021e))) (q (q (w 0x26f412a80610225 0x4d4227877b01a6 0x4b443880571136 0x10209ac0111062) (w 0x44418812d00ae 0x181c10d404190e2 0x10b40278798826f 0x118418c832f072e)) (q (w 0x221c2998013044e 0x15c44d888f06d6 0x26f405f81cf1036 0x225c26b80d304aa) (w 0x21c4020877b026e 0x4d409680111062 0x20c1108a608027 0x1644311867b033a)))) (q (q (q (w 0x228c2d687110e16 0x104427684610f32 0x129c2cf8399015a 0x15c44d888f0026) (w 0x4dc0e7881b026a 0x2fc008883110e2 0x1dec09689bd01a6 0x226c44780550082)) (q (w 0x73c40d813500ae 0x1043bd8137112e 0x4b4008883110e2 0x120409483328027) (w 0xcbc3cc846d09da 0x206c2228533044e 0x221c2668013039e 0x1dec09b8897026a))) (q (q (w 0x4441888710082 0x1c16040d3825a 0x4b4009810e8277 0x36c21082208027) (w 0x23d43888083118e 0x37c15586710cf2 0x4d4447836b0026 0x15c44d889704f2)) (q (w 0x34c09d8799065e 0x1dec0e7881b026e 0x20c409688710082 0x3dc0f140138022) (w 0x9e40ed86bc8083 0x1d9c0e788070bc2 0x23c245844f0b5a 0x20bc5818827098a))))))) (q (q (q (q (q (q (w 0xb40af81c10542 0x1d9c22786568107 0x26ec02740d3805a 0xcbc3c3846d09da) (w 0x133429982270632 0x6ac0e7882f100e 0x57c090808301a6 0x4b40098033005a)) (q (w 0x196a008c4450022 0xaf2009c2df05da 0xecc31f858f0092 0x13e236816c8093) (w 0x124a041c0070401 0x1c1da40d3800e 0x486003861681b7 0xcea096c00715d1))) (q (q (w 0x1c54e4135800e 0x546003830c8287 0x15ea07dc00701f5 0x1c124416d800e) (w 0x67e003825c8317 0xcd20d5c0070429 0x17ec01b4007800e 0x741e38078806f)) (q (w 0xd4c09881330586 0x94c12286810c42 0x187c07f89a70df6 0xb8c44788970f72) (w 0x1240ae401d9136 0x1e60f186dc8093 0x57634088f51851 0x13e027807f0f31)))) (q (q (q (w 0x1c1431183f51036 0x226c17785ad0b92 0x1d64008883100ae 0x225c0e3877a80ff) (w 0x221c3bd887100fe 0x15620dcc897010e 0x21c443853300f2 0x1ccc200807f04a6)) (q (w 0x225c3ac80f703aa 0x1dec43881b91036 0x2f8c4a180ac80f3 0x1ccc02f8069021e) (w 0x30b43d08165047e 0x1d64064804b1242 0x12e03f881b05c6 0xe6408885d30359))) (q (q (w 0xae4593822b1016 0x4ec0ea871f0576 0x1e402580f7034a 0x21c403f83490eb2) (w 0x57444e404b8ef6 0x206c0dc813b0f32 0x21c403f82e30eb2 0xb3402440698ef6)) (q (w 0xecc56980f70f42 0x61c1ac40499706 0x1243cc8161064e 0x93c3bd8b83071a) (w 0x243203cc88709ae 0x1e4230846d17b6 0x93c17187590192 0x1dec438807f0096))))) (q (q (q (q (w 0x97a03cc069112e 0x21f447a852b070a 0x5941ac89030d02 0xa5c2c0858b0e66) (w 0x17c6088ad5015a 0x2444b824f05c6 0x1d6407b87a1095a 0xf3c3cc405f8192)) (q (w 0x17c304801d02c2 0x241a480110192 0x1d6407b87a1095a 0x1fc025806900f2) (w 0x15fa00ec8710ef6 0x1dec177881b0b6a 0x21c402b889b0b5a 0x13a025c8310eb2))) (q (q (w 0x20c4438804b054e 0x30406280008097 0x19e4311806504f2 0x24a40b087050352) (w 0xb8c191801f1246 0x7e44d800184f2 0x17ec0b48a0b1821 0x4400f804f803a)) (q (w 0x12c3bd884f111e 0x21c200fc88710e2 0x46c2ea404f809e 0xf9418a405f864e) (w 0x1d402f879908da 0x4c4099811700e6 0x1c1437c86371152 0xb8c42780111246)))) (q (q (q (w 0x32439981650eb2 0x754027889b0ef6 0x206c07b88870096 0x7e3ac8871003e) (w 0x226c1178c1102d1 0x1c1449589230336 0x30a433186230bd2 0x79c0ab881b04f2)) (q (w 0x743ac8011003e 0x21c43bd804b05c6 0xe842818b28803f 0x5ec0c086231212) (w 0x247438286f901fe 0x133c17185ad1246 0x13c44d805f8192 0x223c4278011110e))) (q (q (w 0x1a6025801f0ef6 0xddc0bc84d9093d 0x26c07f891d10fa 0x12b43d0875f0192) (w 0x49c2d6881b01ee 0xb8c00e854d0022 0x7c3ac88710ef6 0x226c03484a70096)) (q (w 0x334115401d809e 0x24d200fc113021e 0x7c07582550456 0x13e3ac801d0097) (w 0x1e0ff8419000d 0x1a607180e10c21 0x792039c45b02d1 0x1e6403ac0f108da)))))) (q (q (q (q (q (w 0x14cc1138319065e 0x73c09b881b112e 0x133c3ac801d10e2 0x281a03cc887009e) (w 0x116422d87a90c12 0x1e8400e806d09da 0x13c111881b01ee 0x1e44188897110e)) (q (w 0x3ca03fc75910e2 0x226c16a845b16e6 0x7a433f86990c3a 0x3dc03f8799064e) (w 0x1d6400e82231036 0x225c44384cf10e2 0x1fe02780791062 0x11ac1cb89bd032d))) (q (q (w 0x20c402781d917c2 0x21c43ac807f00f2 0x3dc00340c1803a 0x1f041ad87331036) (w 0x19e40608799064e 0x26f449187050d0e 0x226c235839705ca 0x1fc0ec807317c2)) (q (w 0x4402780791062 0x1d6400e8871110e 0x1ce1ca8be0800f 0x19e410180e30555) (w 0xc8413c89230e0a 0x206c427801105ca 0x1c0e7813b0f32 0x1e64388759003a)))) (q (q (q (w 0x2b44de88d90c1d 0x1a6c23583970832 0x1c6416a80ae80ff 0x43c05f89bd185a) (w 0x1d7c040852b04aa 0x93c15380b900fe 0x7422d806d112e 0x21f424787bb0eb2)) (q (w 0x1cc27640af800e 0x1c00e875900da 0x248c496869880db 0x4a039c2e5064e) (w 0x1c442e48653126e 0x19c433c88a70cf6 0x104421680df0556 0x129c34d839508d6))) (q (q (w 0x1722009c2790b5a 0x229c155828b010a 0x1c2c0d086790c46 0x16b4451893b0e22) (w 0x103a042c32f04f2 0x2b424080811642 0x4c5f0808508c2 0x206c3cc832f00aa)) (q (w 0x15c0e7813b1136 0x213c0088831009e 0x744388007111e 0x1fa009c8970eb2) (w 0x7c00e4055876e 0x274240401f8eb2 0x2040e2875f0072 0x116c02a801f04aa))))) (q (q (q (q (w 0x1b43ac801d000e 0x2e6200fc8710026 0x1e433c83470292 0xf8449180c30e0a) (w 0xc8444b801101de 0x743ac81cf1036 0xb94438806d0f32 0x7e009801f1136)) (q (w 0x1c00e80550eb1 0xe6424482368073 0x1d6405f89bd062e 0xb540978007003a) (w 0x12441be8b05037a 0x93c26b8279015e 0x1e643ac8327112e 0x7c00e845b0072))) (q (q (w 0x156438801300da 0x163c2c5823b14cd 0x26f417f83990376 0x10642e84057819a) (w 0xf2c12d808b090e 0x1a0425188f50062 0xb54188861d032a 0x1eec247852b005e)) (q (w 0x1e64193889710fa 0x1e843af808100ae 0xe402a881b01ee 0x4c036801f08b6) (w 0x1d6400e800710e2 0x1a143e08732805f 0x9a416a89a115ea 0x434029802f03ea)))) (q (q (q (w 0x1e843af808100ae 0xe402a881b01ee 0x1c00e845b064e 0x21c403687990eb2) (w 0x4c44b801f049e 0xbc039889a805f 0x4c0368799003e 0x4e4388011112e)) (q (w 0xf6442282350361 0xe542358397003f 0x7645f084ad0a86 0x4c09b8831009e) (w 0x1c00e875910e2 0x132c2688874800f 0x1c581874c8027 0x25642b288b0803b))) (q (q (w 0x20a4017c5330a16 0x1d3a018c013104e 0x1d44148802f0542 0x7416480330022) (w 0x1e4a00ec757000e 0x1d3201cc82900e6 0x724328404f824a 0x1184236846b058e)) (q (w 0x1c2fb80330ea2 0x10b43d4848480ab 0x15cc46840578206 0x1ce4054832712da) (w 0x152c39b82e300ae 0x154241845b08ae 0x14cc3a681cb0bee 0x1d141118743049e))))))))) (q (q (q (q (q (q (q (q (w 0xcc3a8801d009e 0x79202ac757000e 0x9d413d846d0632 0xb24172807305a6) (w 0x88c127874300aa 0x1d5c3a6804f0e8a 0xcc00e80110ea2 0xefc4bc401d800e)) (q (w 0x21d41be850b0a46 0x1be2027c2e50026 0x77449188110082 0xc4172804f005e) (w 0x52418340138026 0x19446583e1007e 0xc613c83231732 0x22a401882251031))) (q (q (w 0x1be433c86231212 0x131c24585c90e0a 0x20bc43d85ad05ca 0xb40198013110a) (w 0xb240a6822b0542 0x1c00880fd1606 0xc640214013803a 0x3dc0f1867f0c3a)) (q (w 0x88c3b7880f05c6 0xb44348825058a 0xc60198c31029a 0xc6419780750f0d) (w 0x7aa01fc829044e 0x1be42d685c9039e 0x3dc58181e3011e 0x20a4299803f100e)))) (q (q (q (w 0x1ea201fc02d0066 0x1062768a07079e 0xfe0198c31007d 0xc8c172828f02a9) (w 0x10c3f888888087 0x4c01f82230066 0x13e0088007003a 0x12623681cd0091)) (q (w 0x204c04780f70072 0xe60168033013e 0x1b4a02ac1ed06ad 0x2e7428981670c8a) (w 0x1a1c3718a850166 0x17c49187050e02 0x23c03982e504ea 0x30c41b585331606))) (q (q (w 0x15e0c4824f0066 0x12607b80330091 0xfc02780570071 0x1c00e80130062) (w 0x84c39840318022 0x1e5c60f87c10ef2 0xc8c0e585f70082 0x68c49585e90cfe)) (q (w 0x20bc13c8033110a 0x10c0474039805a 0x44016882f0072 0xe6003801d0026) (w 0x26040b081cd0ef1 0x124047879705ca 0xe440c80f71606 0x44018882f10de))))) (q (q (q (q (w 0x4c003801d005a 0x4c00c87448027 0x50c39b4019800e 0x23c010809b0e86) (w 0x57c3a6874f1606 0x1c30185a909ca 0x663a280190026 0x7608f843b01f9)) (q (w 0xc62a587950e6d 0x180401882e702dd 0x23bc389874d0396 0x2d2c36386550c46) (w 0x1d443a784cf0306 0x1c019884b003a 0x10200cc0190026 0x3f423880330c02))) (q (q (w 0x1dbc000880e803b 0x16042c1805100e2 0x209443585a70592 0x70408f821710d2) (w 0x61b5802d0066 0x3dc2d2858116c1 0x18044138021100e 0xcc41488250f16)) (q (w 0x7343b94021805a 0x1e4c07b83271762 0x1c1434380331026 0x90a016c2e51246) (w 0x1e42018c80f0f16 0x3c3b740399696 0x2ec44508461039a 0x3dc4258039064e)))) (q (q (q (w 0x22a4360802d0062 0x1be437f80430d0e 0xb2417289230e0a 0x400e8021164a) (w 0x4400380130032 0x1e0318c2e8003 0x3e1a888cd118d 0x4644d82651061)) (q (w 0xc72009c91f1031 0x99441540018002 0x13ec0c488930e4a 0x11a4004401989fe) (w 0x861498888803b 0xb609f848f0c5d 0x36a00cc01910d5 0x28640c588db019a))) (q (q (w 0x3c42368113021e 0xe61ca80e68063 0x24a00ec01d0159 0x67c2b4403f80ba) (w 0x417d86608087 0x13e29981008093 0x1f0a028c5e90bad 0x15e15782ab033a)) (q (w 0x70a02ec38d1529 0x20a02fc09300ce 0x11e40bb80d30482 0x4030814f0076) (w 0xec0c680d280c7 0x24c02f80670212 0x18e000804700c6 0x13a032c2771255)))))) (q (q (q (q (q (w 0x5dc01d404f899a 0x18400680d280cf 0x5d437b805f0976 0x63c20e8047027a) (w 0x146c049400d8002 0x1b600080d5165e 0x420e82630535 0xc8c0d1832a80e3)) (q (w 0x157c06a82a480e7 0x151407c40798002 0xd9c2fd80490106 0x24203fc0010232) (w 0x17ec01b82290806 0x36000800d0e9a 0x35a01bc0010545 0x414340858002))) (q (q (w 0x24600083f68117 0x107204dc00107f1 0x4141409d8002 0x2a600082fa813f) (w 0xc3a057c0010325 0x41bf40b38002 0x2fe00084268173 0x110a060c0010c79)) (q (w 0x406940c38002 0x32600084a4818b 0x134a066c001097d 0x409040d38002) (w 0x36e000848c81af 0x138a05ec0010179 0x427b40e38002 0x3be000852881cf)))) (q (q (q (w 0x157a079c0010a6d 0x42b540f98002 0x446000815081ff 0x7da08cc0010931) (w 0x401a411f8002 0x4860008370806b 0x6aa092c0010711 0x409541278002)) (q (w 0x35600080d48257 0xbe2097c0010a35 0x406541318002 0x4ce00081528197) (w 0x1209bc001031d 0x40e940058002 0x50e00081708277 0x94200ac0010029))) (q (q (w 0x402341498002 0x53e00081a6808f 0xa52084c0010211 0x406741518002) (w 0x3a600080e8819f 0x8ca0a9c00103e1 0x414441558002 0x34600080d082af)) (q (w 0x6420aec00104ad 0x413841658002 0x6000826082cf 0x17c062806100cd) (w 0x4dc04e804700e2 0xa84006889680cf 0x38c07e400d86ce 0x103415640e386ce))))) (q (q (q (q (w 0x295a0b8c5fb164a 0xb5454a8a2f071a 0xaa41a780df0aee 0x17a44848685055e) (w 0x16c0e8864d1342 0x5840b88733049a 0x1043bd8799099e 0xc8c07e85fb0c4e)) (q (w 0x2c9407181a3094e 0x20c400683670036 0x361b38005164a 0x6e3a6878b0eb1) (w 0x2c0c44b400d801a 0x361b3800d10de 0x18401d804d0225 0x129c04e804700be))) (q (q (w 0x1d6201dc13d026e 0x4f43a6809d139e 0x2ce401f403b8076 0x13b201fc0d5021a) (w 0x58c106404180ba 0x4c40cf80a4809b 0xfc12a80af00f6 0x1e06a809d000e)) (q (w 0x1a1c45384bd016d 0xb54388870b04fe 0x11840a288a31276 0x264046842d17f2) (w 0x20c0cf823d0766 0x6bc0b28123021a 0x2c04580bd01d6 0x134399840d000e)))) (q (q (q (w 0x16b424881470682 0x1409988310646 0x17a4032400781aa 0x744053864d006e) (w 0x7bc057824d0902 0x14c03587330666 0xfc094833f02b2 0x11b406983b3021a)) (q (w 0x1c3cc84ed01e2 0x20c42e0809d01aa 0x102003c0050266 0x15dc37c87991212) (w 0x247c494892302c2 0x1c3bd844f05d2 0x16b408085310a7e 0x1441881a3094e))) (q (q (w 0x142003c133099e 0x1c18e400b8346 0x6c006803b01fa 0x1c1508896800f) (w 0x1e5c0b18ace8037 0xc402982190e62 0x14417815100da 0x1e5c59580928077)) (q (w 0x4c5278161025e 0x1de422782e9086a 0x21bc0a68c310076 0x2184002882f0646) (w 0x1d5c00d81a3112e 0x1e253800d000e 0x9f2006c07f0041 0x11b417a80fb015e))))))) (q (q (q (q (q (q (w 0x4e15984d901e2 0x6e04982551465 0x71450785610901 0x2bc0408b3504fa) (w 0x2f8400984d9013a 0x110201dc78b0566 0x6c04580bd0832 0x2d643bd80d50076)) (q (w 0x123c26c80130f32 0x2743c588871062 0x3418e80050b82 0x1d62006c0fd000e) (w 0x1c00687510066 0x18c2ec8070801b 0x27409b802d027e 0x267457a801c8027))) (q (q (w 0x8c200dc7ef01aa 0x2b400b801d80d2 0x22140198896805b 0x206a003c007001a) (w 0x1c40788190f16 0x82c1ef820e800f 0x1b741b685530b66 0x14cc1af804f0cfe)) (q (w 0x135c127832300e6 0x3d40a98092801b 0x12ac1c6842d0156 0x23c42f684610ade) (w 0xee48488a90a66 0x1ccc097825503a9 0xec36e8b9d0083 0xa8403380470986)))) (q (q (q (w 0x1c2998137013a 0x4c5818759110e 0x2c0c3ac88310646 0x4e07e836704ca) (w 0x2e743bd806d0e65 0xec37c86dd08ee 0x221c1918533010e 0x1415080471062)) (q (w 0x1d642d68137013a 0x55400982a1000e 0x1c2a680130b82 0x2d4248800c8027) (w 0x20c2006c013000e 0x9943f8800d1606 0x47a006c0fd06ce 0x11b401c80fb05ea))) (q (q (w 0x25a01dc48f01e2 0x16c20087c102c6 0x6c3994051849e 0x2cc090806f00a2) (w 0xcc2a680d508b6 0x14608d842e8037 0xffc1bc80590751 0x6dc1d580690726)) (q (w 0x135c2b985b316a2 0x2324230802c80bb 0x197c32d868900ba 0xc8c253854d0cba) (w 0x16403b8022805b 0x1a41b480c702fa 0x2d440db851501c2 0x17a434085730b66))))) (q (q (q (q (w 0xd5c34286e30cfe 0x8e127832302c2 0x2d4415782810a39 0x2b428a801700d2) (w 0x8c464846108c6 0x22a42f4854d005a 0x1b8c34186910cfe 0xc8c0b083570d0a)) (q (w 0x14e41b64023849e 0x24aa016c4d707fa 0xc8c0ce89370ae6 0x14202cc8a90bd2) (w 0x164011805d85b2 0x1a0434286e3005a 0x1dec0b083570cfe 0x1d6401d87990036))) (q (q (w 0xcc05a8367111e 0x93c19180fd001a 0x10da01dc013000e 0x118c2248413023a) (w 0xec008405f8b66 0x3607e800d0066 0x344066808104e5 0x2cbc152806b0056)) (q (w 0x3540a6812b022a 0x153404e81470ea2 0x93c21a87730b82 0x16b4009804f110e) (w 0xae07e8007001a 0xac3c980310ea1 0x16b402784350ee6 0x4c003824f001a)))) (q (q (q (w 0x1114479402b81fa 0x121424180ed07f6 0x231c465846108c6 0x81201dc3230b5a) (w 0xc6a027c3bd17c2 0x232c01d80950296 0x19fc34288a90c52 0x16c20087c102c6)) (q (w 0x135c191804f0e66 0x17042a683490c12 0xee12784350ef6 0xe424181290145) (w 0x13e23680d509da 0x1dec01d87990eb2 0x10d401580330c12 0x153405a8349049e))) (q (q (w 0x342e080fd0026 0x143ac402b800e 0x1d64061874480c3 0x20a4061888680c7) (w 0x19e030883080cb 0x1d43a240698056 0xcbc03480c30f0e 0x3f403280b10632)) (q (w 0x135c015800d0b5a 0x19a006c013000e 0xc74015800d0066 0x144418f85ba801b) (w 0x2ac419b85730ade 0x242445384770b96 0x19fc34087b90bd2 0xba4227889d02c2)))))) (q (q (q (q (q (w 0xae1d982cc8027 0x196190816106ad 0x1a607d808504d9 0x1ae00682a11035) (w 0x39453a812b0e41 0x2c0c299881d001e 0xc9c40d80331026 0x574127880f0e86)) (q (w 0x1b6006881a801f 0x534018802b03c9 0x3c403680330396 0x3c3c2846d09da) (w 0x1c006880f0e86 0x1e006880d00d6 0x27407780470125 0x3a43ac8007026e))) (q (q (w 0xc9c568400d800e 0x32015c319056e 0x3615088630542 0x5240b68a5701ad) (w 0x27407785bd019e 0x17ec0248007013e 0x59c18c80548063 0x1c00a80ef0b7a)) (q (w 0x11e00684cd049e 0x225c44d80310eb1 0x1d62018c8710692 0x1c01a8887008e) (w 0x2d8c3bd40318062 0x46418c80d5008f 0x27407787a702ce 0x1c01880150692)))) (q (q (q (w 0x5242ce40318eb2 0x6cc06d8a628093 0x2e409280c9026a 0xd404e8103017e) (w 0x12202ac007001a 0xd404f80ef0b7a 0x3043ab806b800e 0x1b601880fd0f16)) (q (w 0x304035841b0ea1 0xc407e8b03011e 0x54036800d049e 0x15439c8007006a) (w 0xc7401880c100d6 0x1c0028830800f 0x1ac3a2400d8eb2 0x1c00688230182))) (q (q (w 0x1c06181df000f 0x2840854007801a 0x3e406980d50286 0x27c015400d81e2) (w 0xc607b80f28057 0xcc01ac1bf0181 0x21ec099887c80ab 0x8a2035c00701fa)) (q (w 0xc4088812708fa 0x3f42fd809b0292 0xf4000814080db 0x32c06a80ff00f2) (w 0x622d800d0166 0x4ec0048b910125 0x189c04d80450212 0x2864050400d8bf6))))) (q (q (q (q (w 0xf607880e70226 0x1be2fd862702dd 0x1c62fd80b311f2 0x1ba039c01d0cb5) (w 0x1d6236806f86f6 0x49404286e10125 0xc607b8031019e 0x8a42ee840317c9)) (q (w 0x5ac0b480c50bf6 0x2c0c44b800d018a 0x17a40288072801b 0x5fc0c2867f0d02) (w 0xb5410e8211069e 0x71411480450222 0x58c126806f08d6 0x1c444787330ef6))) (q (q (w 0x3f42fd813302e2 0x1e6440d84d50646 0x2c0c44b807500da 0x1ac07e8367001a) (w 0x2d643bd400d86d6 0x11601e804b0f32 0x53c0a88b590ef1 0x24406e80c10f2e)) (q (w 0x14607e803d008a 0x206c3bd801507ad 0x12e01e804b0f32 0x24406e81731031) (w 0x3407e80510096 0x2bd40e284808097 0x14606a8133081a 0x6742a086390111)))) (q (q (q (w 0x134468867f03ae 0x1ccc12687c100b6 0xc8c0a0811700a2 0x13607e80d50266) (w 0x16e2e289190369 0x15a42ea823f119d 0x14c402d85090a2e 0xc8c253835509e2)) (q (w 0x1b600385ad08f6 0x7e2a18395003d 0x100c5c8806d110e 0x111422c8be1038a) (w 0xa9c16a82db009a 0x1dec03585ad08f6 0x13607e813316b2 0x100c06f80170259))) (q (q (w 0x4a42408057003a 0x119432c869d0bd2 0x111c225867f08c2 0x247c1a988b7088a) (w 0x1ac2d6847b009a 0x1dec06a888f0646 0x5e07e813316b2 0x1c2c1c582590f05)) (q (w 0x714451808100fa 0x14424082d508c2 0x4cc0a3837d081a 0x72026c00701fa) (w 0x1c2c33c86bf092e 0x196c28b85d50e22 0x16b424580d900b6 0x142415f8042803b)))))))) (q (q (q (q (q (w 0xd5402d801d0a62 0x2e4400f888709e2 0x11645f08a11038a 0x10341be804d088a) (w 0x1ac00b81630e66 0x223c19182a70b5a 0x3f40998b590ef6 0x2e3c0044017800e)) (q (w 0x1b24443803917c2 0xfc0298733049a 0x3543d080d3021a 0xe34078846d0266) (w 0x1a4443400989da 0x248c39986f90016 0xba421a844f049a 0x13b41c680090ef6))) (q (q (w 0x135400b879908da 0x3407e836b0266 0x26191804b00d6 0x12c0048055112d) (w 0x3540874009800e 0x5407b802b008e 0xd200ac81b0017 0x2400a80330266)) (q (w 0x1c07e800d0096 0x1d5c09987588013 0x2607e831d0012 0x1441781331061) (w 0x2607e800900c6 0x1639b80050ecd 0x22006c00f1019 0x1c43e400f83f6)))) (q (q (q (w 0x1dec00d831c802b 0xd9c07e800f0042 0x1c0048a8d064e 0x363ac8009001a) (w 0x3f400180010ef5 0x61b38759001a 0x94c373868700c9 0x174286400d973a)) (q (w 0x1a1402f86e3068a 0x19429d85390d02 0x1040048253001a 0x3f4001801506d6) (w 0x1d64004801509a2 0xb4011400d9036 0x1a14371836b110e 0x19fc02c8a8d001e))) (q (q (w 0x93c1ab868100ba 0x1c0b08009064e 0x206c3ac80fd0006 0xd5c33f88a90032) (w 0x40b0800d049e 0x63cc8009064e 0x48401b80a90175 0x56c2c780250052)) (q (w 0x2c6c042826d0226 0x8401c80fb0732 0x3c42768a8d001e 0x11b404d8009007a) (w 0xc3ac800701fa 0x206c000836701fa 0x13c01d87988003 0x4e444382e90ef6))))) (q (q (q (q (w 0x1ab4022824f001e 0x18241b580fd10fa 0xd24004854d0b82 0x1d64000831d000e) (w 0x26c01840019036 0x1d640008349063a 0xc7400587588007 0x6000800306ce)) (q (w 0x1e443b8801310e9 0xe00388771022 0xba453b8775020d 0x1dca005c0090a16) (w 0x6644b7879302c2 0x2428585ad0016 0x53c0a8800304de 0xd9c06081bf007a))) (q (q (w 0xdac004854d1606 0x418e80910066 0xc22001c00701fa 0x9c385839f0d7e) (w 0x16b4285836306ba 0xc8c2628b03011e 0xc3a787430ea2 0x3f400080330012)) (q (w 0x3dc0244003800e 0x2e060809f0066 0xc6408286f50331 0x292c0cd82b50572) (w 0x1d3c3a885330696 0x2c0c261808f0016 0xc74001809f0182 0x3f400080330122)))) (q (q (w 0x44000c0070012 0xe07e865701fa 0xbc0a8844f0009 0x30c2d38745029e) (w 0x19c0af84c50122 0x400480fd02ae 0x1544184005800e 0x1400480010a9a)) (q (w 0x30c0304001800e 0x7e80030002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h42 h44 h58 h59 h63 h64 h80 h92 h100 h106 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u44 (R u42 (R u36 Z2225 36) 42) 44)
  have u48 := (R u44 (R u42 (R u36 Z2234 36) 42) 44)
  have u60 := (R u44 (R u42 (R u36 Z2237 36) 42) 44)
  have u12 := (R u44 (R u42 (R u36 Z2238 36) 42) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687854 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4046,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2030 36),Z3307⟩,⟨⟨Z291,Z4148,Z291,Z291⟩,(R u57 Z1251 57),(R (R Z2483 u80 80) u108 108),Z3615⟩,⟨Z556,Z1538,(R u101 (R u85 Z2736 85) 101),Z3877⟩,⟨Z897,(R u36 Z1728 36),(R u121 Z2933 121),Z3963⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u44 (R u42 Z2130 42) 44),Z3337⟩,⟨(R Z403 u80 80),(R Z1338 u92 92),Z2591,Z3668⟩,⟨Z648,Z1559,Z2790,Z3902⟩,⟨Z944,(R u44 (R u36 Z1820 36) 44),(R (R Z3099 u108 108) u123 123),Z3983⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4089,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1187,(R u101 Z2322 101),Z3467⟩,⟨Z465,(R u21 Z1449 21),(R Z2646 u123 123),Z3778⟩,⟨(R Z720 u80 80),(R Z1602 u127 127),Z2829,(R Z3923 u12 12)⟩,⟨Z986,Z1905,Z3158,Z4007⟩⟩,⟨⟨⟨Z175,(R Z4129 u43 43),Z175,Z175⟩,Z1221,Z2382,Z3530⟩,⟨Z524,Z1511,Z2680,Z3828⟩,⟨Z780,(R Z1656 u80 80),Z2899,Z3943⟩,⟨(R Z1037 u92 92),(R u37 Z1961 37),Z3206,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4051,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),Z2052,(R Z3312 u127 127)⟩,⟨⟨Z309,Z4152,Z309,Z309⟩,(R u121 Z1274 121),Z2488,Z3620⟩,⟨Z593,Z1542,Z2753,Z3881⟩,⟨Z903,(R (R Z1760 u100 100) u106 106),(R u121 Z2941 121),Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R (R Z2219 u108 108) u123 123),Z3395⟩,⟨(R u1 Z408 1),(R (R Z1363 u28 28) u59 59),Z2613,Z3712⟩,⟨(R Z669 u69 69),(R u63 Z1566 63),Z2794,(R Z3908 u43 43)⟩,⟨Z956,(R u36 Z1841 36),(R (R (R Z3103 u92 92) u108 108) u123 123),Z3987⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4094,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1195,(R u42 Z2336 42),Z3491⟩,⟨(R u42 Z478 42),(R u85 Z1481 85),Z2651,Z3784⟩,⟨Z731,Z1606,(R Z2856 u127 127),(R Z3927 u12 12)⟩,⟨Z992,(R u37 Z1913 37),(R (R Z3181 u58 58) u64 64),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z184,(R Z4134 u48 48),Z184,Z184⟩,Z1225,Z2409,Z3568⟩,⟨Z541,Z1516,Z2688,Z3833⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),Z2908,Z3947⟩,⟨(R u21 Z1044 21),(R u101 Z1985 101),Z3210,(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z2064,Z3321⟩,⟨⟨(R Z352 u69 69),(R Z4157 u60 60),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1310 u28 28) u58 58),Z2541,Z3654⟩,⟨(R (R Z615 u92 92) u108 108),Z1546,Z2767,Z3886⟩,⟨Z927,(R u36 Z1775 36),(R (R u121 Z2945 121) u123 123),Z3973⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),Z2276,Z3452⟩,⟨(R u65 Z440 65),(R Z1367 u59 59),(R Z2618 u59 59),Z3746⟩,⟨Z694,Z1580,Z2806,Z3914⟩,⟨Z970,(R u101 Z1891 101),(R u57 Z3112 57),(R Z3997 u43 43)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4098 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,(R Z2353 u48 48),Z3510⟩,⟨Z491,(R u85 Z1490 85),(R u36 Z2659 36),Z3792⟩,⟨Z749,(R (R Z1628 u28 28) u64 64),(R Z2880 u64 64),(R Z3933 u12 12)⟩,⟨(R Z1014 u28 28),(R u101 Z1937 101),Z3188,Z4017⟩⟩,⟨⟨⟨Z258,(R (R Z4138 u48 48) u60 60),Z258,Z258⟩,Z1230,Z2421,Z3574⟩,⟨Z545,Z1520,(R Z2697 u100 100),Z3854⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),Z3953⟩,⟨(R u85 Z1061 85),(R u101 Z1995 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4061,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R u121 Z2106 121),Z3327⟩,⟨⟨Z380,Z4163,Z380,Z380⟩,(R (R Z1314 u28 28) u58 58),(R Z2567 u58 58),Z3661⟩,⟨Z619,Z1553,Z2771,Z3898⟩,⟨Z934,Z1811,(R u121 Z2977 121),(R Z3978 u60 60)⟩⟩,⟨⟨⟨Z87,(R Z4085 u48 48),Z87,Z87⟩,(R u85 Z1169 85),(R u101 Z2304 101),Z3460⟩,⟨(R u65 Z449 65),(R (R Z1391 u92 92) u123 123),(R Z2641 u123 123),Z3769⟩,⟨Z707,Z1587,(R u63 Z2814 63),(R Z3919 u12 12)⟩,⟨Z981,(R u101 Z1896 101),(R u121 Z3137 121),Z4001⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4125 u43 43),(R u36 Z157 36),(R u36 Z157 36)⟩,Z1216,Z2370,Z3519⟩,⟨Z502,Z1503,Z2674,Z3823⟩,⟨(R Z772 u80 80),(R (R Z1632 u28 28) u64 64),(R Z2884 u64 64),(R (R Z3937 u12 12) u60 60)⟩,⟨Z1025,(R u101 Z1941 101),Z3199,Z4021⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4143,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1239 57),Z2464,Z3579⟩,⟨Z550,Z1532,(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨Z883,(R u42 (R u36 Z1723 36) 42),(R u57 Z2928 57),Z3957⟩,⟨(R u85 Z1066 85),Z2009,Z3303,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4047 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),Z2045,Z3308⟩,⟨⟨(R Z298 u69 69),Z4149,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1265 121),(R (R Z2484 u80 80) u108 108),Z3616⟩,⟨Z557,Z1539,(R u101 (R u85 Z2742 85) 101),Z3878⟩,⟨Z898,(R u42 Z1732 42),(R u121 Z2934 121),Z3964⟩⟩,⟨⟨⟨Z61,(R Z4069 u43 43),Z61,Z61⟩,(R u21 Z1133 21),(R (R u42 Z2142 42) u58 58),Z3339⟩,⟨(R Z404 u80 80),Z1339,Z2592,Z3670⟩,⟨Z650,(R u63 Z1560 63),Z2791,Z3903⟩,⟨Z945,(R u44 (R u36 Z1823 36) 44),(R (R Z3100 u92 92) u123 123),Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4090,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1189,Z2325,Z3470⟩,⟨(R u42 Z469 42),(R u21 Z1461 21),Z2647,Z3780⟩,⟨(R Z721 u80 80),(R Z1603 u127 127),Z2838,(R Z3924 u12 12)⟩,⟨Z988,(R u37 Z1907 37),Z3178,Z4008⟩⟩,⟨⟨⟨Z178,(R (R Z4130 u43 43) u60 60),Z178,Z178⟩,Z1222,(R u63 Z2398 63),Z3563⟩,⟨Z529,Z1512,Z2682,Z3829⟩,⟨Z785,(R (R Z1657 u80 80) u92 92),Z2903,Z3944⟩,⟨(R Z1039 u92 92),(R u37 Z1969 37),Z3207,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),Z2053,(R Z3314 u127 127)⟩,⟨⟨Z334,Z4154,Z334,Z334⟩,(R u121 Z1277 121),(R u57 Z2490 57),Z3649⟩,⟨(R (R Z612 u80 80) u92 92),Z1543,Z2764,Z3882⟩,⟨Z906,(R (R Z1762 u100 100) u106 106),(R u121 Z2942 121),Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R (R Z2220 u108 108) u123 123),Z3405⟩,⟨Z429,(R (R Z1364 u28 28) u59 59),(R Z2615 u59 59),Z3713⟩,⟨(R Z670 u69 69),(R u63 Z1569 63),Z2796,(R Z3909 u48 48)⟩,⟨Z967,(R u37 (R Z1888 u5 5) 37),Z3105,Z3988⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4095,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1197,(R u42 Z2346 42),Z3495⟩,⟨(R u42 Z479 42),(R u85 Z1482 85),(R u36 Z2653 36),Z3786⟩,⟨Z742,Z1608,(R Z2858 u127 127),(R (R Z3930 u12 12) u43 43)⟩,⟨Z993,(R u101 Z1932 101),(R Z3182 u64 64),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4135 u48 48),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1226,Z2413,Z3569⟩,⟨Z542,Z1517,Z2691,Z3835⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),Z2909,Z3948⟩,⟨(R u21 Z1046 21),(R u101 Z1986 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u57 (R u42 Z2070 42) 57),Z3322⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,(R (R Z1311 u28 28) u58 58),(R Z2562 u58 58),Z3656⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1548,Z2768,(R Z3895 u12 12)⟩,⟨Z929,(R Z1791 u43 43),(R u121 Z2973 121),Z3974⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4077,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),(R u37 Z2278 37),Z3454⟩,⟨(R u65 Z441 65),Z1378,(R Z2619 u59 59),Z3752⟩,⟨Z697,Z1582,(R u63 Z2811 63),(R Z3915 u60 60)⟩,⟨Z971,(R u101 Z1892 101),(R u63 (R u57 Z3117 57) 63),(R Z3998 u43 43)⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,Z1202,Z2358,Z3512⟩,⟨Z496,(R u85 Z1493 85),Z2660,Z3810⟩,⟨Z761,(R (R Z1629 u28 28) u64 64),(R Z2881 u64 64),(R Z3934 u12 12)⟩,⟨(R Z1015 u28 28),(R u101 Z1938 101),Z3193,Z4018⟩⟩,⟨⟨⟨Z261,(R Z4139 u48 48),Z261,Z261⟩,Z1231,Z2426,Z3575⟩,⟨Z546,Z1527,(R Z2698 u100 100),Z3861⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),(R u57 Z2925 57),Z3954⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R u63 (R Z3237 u59 59) 63),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4062 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u121 Z2109 121),Z3328⟩,⟨⟨Z386,(R Z4165 u60 60),Z386,Z386⟩,(R Z1335 u92 92),Z2588,Z3663⟩,⟨Z621,Z1554,Z2776,Z3899⟩,⟨Z936,(R Z1813 u100 100),(R u121 Z2979 121),Z3979⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4086 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),(R u101 Z2311 101),Z3462⟩,⟨(R u65 Z450 65),(R (R Z1392 u92 92) u123 123),(R Z2642 u123 123),Z3774⟩,⟨Z714,Z1591,(R u63 Z2815 63),(R Z3920 u12 12)⟩,⟨Z982,(R u101 Z1898 101),(R u121 Z3138 121),Z4002⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4126 u43 43),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1217,Z2371,Z3521⟩,⟨(R Z507 u106 106),Z1504,Z2675,Z3825⟩,⟨(R Z773 u80 80),Z1634,(R Z2885 u64 64),(R Z3938 u12 12)⟩,⟨Z1031,Z1957,Z3200,(R Z4024 u43 43)⟩⟩,⟨⟨⟨Z284,Z4144,Z284,Z284⟩,(R u57 Z1242 57),Z2469,Z3591⟩,⟨Z551,Z1533,(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨Z894,(R u36 Z1724 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3958 u60 60)⟩,⟨(R u85 Z1068 85),Z2011,Z3304,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),Z2046,Z3309⟩,⟨⟨Z305,Z4150,Z305,Z305⟩,(R u121 Z1268 121),(R (R Z2486 u80 80) u108 108),Z3617⟩,⟨Z558,Z1540,(R u101 (R u85 Z2745 85) 101),Z3879⟩,⟨Z899,Z1757,(R u121 Z2939 121),Z3965⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4070 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),Z2211,Z3341⟩,⟨(R Z405 u80 80),(R Z1340 u92 92),Z2593,Z3708⟩,⟨Z651,(R u63 Z1562 63),Z2792,Z3904⟩,⟨Z946,(R u44 (R u36 Z1833 36) 44),(R (R (R Z3101 u92 92) u108 108) u123 123),Z3985⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1191,Z2329,Z3473⟩,⟨Z476,Z1470,Z2648,Z3782⟩,⟨(R Z723 u80 80),(R Z1604 u127 127),Z2839,(R Z3925 u12 12)⟩,⟨Z989,(R u37 Z1911 37),(R (R Z3179 u58 58) u64 64),Z4009⟩⟩,⟨⟨⟨Z179,(R Z4131 u43 43),Z179,Z179⟩,Z1223,(R u63 Z2402 63),Z3564⟩,⟨(R (R Z534 u12 12) u43 43),Z1513,Z2684,Z3830⟩,⟨Z791,(R (R Z1658 u80 80) u92 92),Z2906,Z3945⟩,⟨(R Z1040 u92 92),(R u37 Z1970 37),Z3208,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4055 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1102,Z2057,Z3317⟩,⟨⟨Z336,Z4155,Z336,Z336⟩,Z1282,Z2511,Z3652⟩,⟨(R (R Z613 u80 80) u108 108),Z1544,Z2765,Z3883⟩,⟨Z923,Z1765,(R u121 Z2943 121),(R Z3971 u43 43)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),(R (R Z2221 u108 108) u123 123),Z3410⟩,⟨(R u65 Z434 65),(R (R Z1365 u28 28) u59 59),(R Z2616 u59 59),Z3715⟩,⟨Z671,(R u63 Z1571 63),Z2802,Z3910⟩,⟨Z968,(R u101 Z1889 101),(R u63 (R u57 Z3106 57) 63),Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4096,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,(R u42 Z2347 42),Z3508⟩,⟨Z486,(R u85 Z1487 85),Z2654,Z3787⟩,⟨Z747,Z1609,Z2859,(R (R Z3931 u12 12) u48 48)⟩,⟨(R Z1011 u28 28),(R u101 Z1933 101),(R Z3183 u58 58),Z4013⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4136 u48 48),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1227,Z2415,Z3570⟩,⟨Z543,Z1518,(R Z2694 u100 100),Z3837⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1677 1) 37),Z2911,(R Z3951 u43 43)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4059,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u57 (R u42 Z2074 42) 57),Z3323⟩,⟨⟨Z378,Z4159,Z378,Z378⟩,(R (R Z1312 u28 28) u58 58),(R Z2563 u58 58),Z3658⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1550,Z2769,Z3896⟩,⟨Z930,Z1808,(R u121 Z2974 121),Z3976⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4083 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),(R u37 Z2290 37),Z3456⟩,⟨(R u65 Z443 65),(R (R Z1389 u92 92) u123 123),Z2630,Z3756⟩,⟨Z702,Z1584,Z2812,Z3916⟩,⟨Z972,(R u101 Z1894 101),(R u63 (R u57 Z3118 57) 63),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4100,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1213,Z2359,Z3515⟩,⟨Z497,Z1500,(R u36 Z2663 36),Z3816⟩,⟨Z763,(R Z1630 u64 64),Z2882,(R Z3935 u12 12)⟩,⟨Z1021,(R u101 Z1939 101),Z3197,Z4019⟩⟩,⟨⟨⟨Z262,Z4141,Z262,Z262⟩,Z1232,(R Z2432 u127 127),Z3577⟩,⟨Z547,Z1529,(R Z2699 u100 100),Z3866⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),(R u57 Z2926 57),Z3955⟩,⟨(R u85 Z1064 85),(R u101 Z1997 101),Z3301,(R Z4040 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4063,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,(R u44 (R u42 Z2121 42) 44),Z3330⟩,⟨(R Z400 u80 80),(R Z1336 u92 92),Z2589,Z3665⟩,⟨Z622,(R u63 Z1557 63),Z2777,Z3900⟩,⟨Z941,(R Z1814 u100 100),(R u121 Z2981 121),Z3981⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R u101 Z2317 101),Z3463⟩,⟨Z455,(R Z1393 u123 123),(R Z2644 u123 123),Z3775⟩,⟨(R Z718 u80 80),Z1596,(R u63 Z2823 63),(R Z3921 u12 12)⟩,⟨Z983,(R u101 Z1901 101),(R u121 Z3150 121),Z4003⟩⟩,⟨⟨⟨Z172,(R Z4127 u43 43),Z172,Z172⟩,Z1218,Z2375,Z3524⟩,⟨(R Z510 u106 106),Z1506,Z2677,Z3826⟩,⟨(R Z775 u80 80),Z1641,Z2887,Z3940⟩,⟨Z1034,Z1958,Z3204,(R Z4025 u48 48)⟩⟩,⟨⟨⟨Z288,(R Z4145 u60 60),Z288,Z288⟩,(R u57 Z1245 57),Z2475,Z3594⟩,⟨Z554,Z1536,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨Z895,(R u42 (R u36 Z1726 36) 42),(R u121 Z2931 121),Z3959⟩,⟨(R u85 Z1069 85),(R u36 Z2017 36),Z3305,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),Z2051,Z3310⟩,⟨⟨Z308,(R Z4151 u60 60),Z308,Z308⟩,(R u121 Z1271 121),(R (R Z2487 u80 80) u108 108),Z3619⟩,⟨Z564,Z1541,(R u101 (R u85 Z2746 85) 101),Z3880⟩,⟨Z901,(R (R Z1759 u100 100) u106 106),(R u121 Z2940 121),Z3966⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4071,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),(R (R Z2217 u108 108) u123 123),Z3378⟩,⟨Z406,Z1341,Z2594,Z3710⟩,⟨(R Z666 u69 69),(R u63 Z1563 63),Z2793,Z3905⟩,⟨Z954,(R u44 (R u36 Z1836 36) 44),(R (R (R Z3102 u92 92) u108 108) u123 123),Z3986⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1193,(R u42 Z2335 42),Z3488⟩,⟨(R u42 Z477 42),(R u85 Z1475 85),(R u36 Z2650 36),Z3783⟩,⟨Z724,(R Z1605 u127 127),Z2842,(R Z3926 u12 12)⟩,⟨Z990,(R u37 Z1912 37),(R (R Z3180 u58 58) u64 64),Z4010⟩⟩,⟨⟨⟨Z181,(R Z4133 u48 48),Z181,Z181⟩,Z1224,(R (R Z2404 u43 43) u48 48),Z3566⟩,⟨Z539,Z1515,Z2686,Z3832⟩,⟨(R (R Z799 u12 12) u48 48),Z1659,Z2907,Z3946⟩,⟨(R Z1041 u92 92),(R u37 Z1972 37),Z3209,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4056 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),(R Z2060 u100 100),Z3318⟩,⟨⟨(R Z349 u69 69),(R Z4156 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,(R u121 Z2516 121),Z3653⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1545,Z2766,Z3884⟩,⟨Z924,(R u36 Z1771 36),(R u121 Z2944 121),(R Z3972 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4075,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),(R Z2222 u123 123),Z3427⟩,⟨(R u65 Z437 65),(R (R Z1366 u28 28) u59 59),Z2617,Z3735⟩,⟨Z687,(R u63 Z1572 63),Z2803,Z3913⟩,⟨Z969,(R u101 Z1890 101),(R u57 Z3111 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4097 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1200,(R u42 Z2348 42),Z3509⟩,⟨Z488,(R u85 Z1488 85),(R u36 Z2657 36),Z3789⟩,⟨Z748,(R Z1627 u28 28),Z2863,(R Z3932 u12 12)⟩,⟨(R Z1013 u28 28),(R u101 Z1934 101),(R (R Z3184 u58 58) u64 64),Z4014⟩⟩,⟨⟨⟨Z247,(R Z4137 u48 48),Z247,Z247⟩,Z1229,Z2417,Z3572⟩,⟨Z544,Z1519,(R Z2696 u100 100),Z3841⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1678 1) 37),(R u57 Z2923 57),(R Z3952 u48 48)⟩,⟨(R u85 Z1060 85),(R u101 Z1988 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R u85 Z1109 85),(R u121 Z2102 121),Z3325⟩,⟨⟨Z379,(R Z4162 u60 60),Z379,Z379⟩,(R Z1313 u58 58),(R Z2565 u58 58),Z3660⟩,⟨Z618,Z1551,Z2770,Z3897⟩,⟨Z932,Z1809,(R u121 Z2976 121),Z3977⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4084 u43 43),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2299,Z3458⟩,⟨(R u65 Z447 65),(R (R Z1390 u92 92) u123 123),Z2639,Z3763⟩,⟨Z703,Z1585,Z2813,(R Z3918 u12 12)⟩,⟨Z980,(R u101 Z1895 101),(R u57 Z3124 57),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4124 u43 43) u48 48),(R u36 Z154 36),(R u36 Z154 36)⟩,Z1215,Z2369,Z3517⟩,⟨Z499,Z1501,(R u36 Z2666 36),Z3820⟩,⟨Z767,(R (R Z1631 u28 28) u64 64),(R Z2883 u64 64),(R Z3936 u12 12)⟩,⟨Z1022,(R u101 Z1940 101),Z3198,Z4020⟩⟩,⟨⟨⟨Z264,Z4142,Z264,Z264⟩,Z1235,(R Z2434 u127 127),Z3578⟩,⟨Z548,Z1530,Z2700,Z3868⟩,⟨(R u85 (R u65 Z875 65) 85),Z1712,(R u57 Z2927 57),Z3956⟩,⟨(R u85 Z1065 85),(R u101 Z1998 101),Z3302,(R Z4041 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4065,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u42 Z2124 42),Z3331⟩,⟨(R Z401 u80 80),(R Z1337 u92 92),Z2590,Z3666⟩,⟨Z645,Z1558,Z2778,Z3901⟩,⟨Z943,(R u36 Z1819 36),Z3089,Z3982⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u101 Z2320 101),Z3465⟩,⟨Z459,Z1447,(R Z2645 u123 123),Z3776⟩,⟨(R Z719 u80 80),(R Z1601 u127 127),(R u63 Z2824 63),(R Z3922 u12 12)⟩,⟨Z985,(R u101 (R Z1904 u69 69) 101),(R Z3155 u127 127),Z4004⟩⟩,⟨⟨⟨Z173,(R Z4128 u43 43),Z173,Z173⟩,Z1219,(R Z2380 u106 106),Z3525⟩,⟨Z512,Z1507,Z2678,Z3827⟩,⟨Z779,(R (R Z1655 u80 80) u92 92),Z2894,Z3942⟩,⟨(R Z1036 u92 92),(R u37 Z1960 37),Z3205,Z4026⟩⟩,⟨⟨⟨Z289,Z4146,Z289,Z289⟩,(R u57 Z1248 57),(R Z2482 u108 108),Z3614⟩,⟨Z555,Z1537,(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨Z896,(R u42 (R u36 Z1727 36) 42),(R u121 Z2932 121),Z3962⟩,⟨(R u85 Z1073 85),(R u36 Z2023 36),Z3306,Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
