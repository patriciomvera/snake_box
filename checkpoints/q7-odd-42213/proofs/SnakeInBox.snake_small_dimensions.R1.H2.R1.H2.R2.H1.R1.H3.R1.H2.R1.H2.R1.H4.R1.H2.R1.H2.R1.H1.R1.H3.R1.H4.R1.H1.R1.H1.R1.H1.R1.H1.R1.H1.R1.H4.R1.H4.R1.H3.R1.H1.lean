import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953460905) (lf 68725987057755) (lf 141304358772929)) (node (lf 1204243) (lf 95509714816837451367415836) (lf 9445746397716005191840) (lf 3342661)) (node (lf 8117414157133615939724) (lf 127008023109831) (lf 139104127590605) (lf 139649252048936)) (node (lf 26940786663433) (lf 5704933395) (lf 16443416757) (lf 26940786663433))) (node (node (lf 13221568645) (lf 29140413874196) (lf 139103053766869) (lf 3285391)) (node (lf 1946329093) (lf 9298023808193998979228) (lf 130307766132933) (lf 3277149)) (node (lf 270353) (lf 7315529805) (lf 16040714415) (lf 126456722931776)) (node (lf 3288703013) (lf 50583239688212) (lf 9445854497302812360920) (lf 3288703013))) (node (node (lf 13355786375) (lf 2039977) (lf 6510338139) (lf 3293467)) (node (lf 954862087519248516) (lf 17114325167) (lf 128108608413863) (lf 3219847)) (node (lf 105563922071696) (lf 6376005711) (lf 1153052362061512880) (lf 136353669906516)) (node (lf 3288719399) (lf 122610110881991) (lf 68727664902236) (lf 3288719399))) (node (node (lf 95117487743109) (lf 1548349) (lf 140202833862871) (lf 3326251)) (node (lf 2147663880) (lf 55531042086981) (lf 15638257833) (lf 117658213859356)) (node (lf 1026919682631073957) (lf 16040714383) (lf 2023603) (lf 139653278580836)) (node (lf 26941189333009) (lf 136354476007636) (lf 69827176415294) (lf 26941189333009)))) (node (node (node (lf 1106053) (lf 1466419) (lf 68725987057749) (lf 17249050849)) (node (lf 5570224147) (lf 139100906021045) (lf 6913040483) (lf 3162443)) (node (lf 6375612439) (lf 126458200121478) (lf 1135037413527748780) (lf 117659824472116)) (node (lf 468400752277372936) (lf 14430150867) (lf 2040055) (lf 468400752277372936))) (node (node (lf 11074183301) (lf 9002857884217955877012) (lf 139103322218709) (lf 3178761)) (node (lf 5704425477) (lf 4362592303) (lf 8707908163813707907236) (lf 3178861)) (node (lf 6509830161) (lf 14027432133) (lf 1144045712428351662) (lf 1736788)) (node (lf 7315234853) (lf 8117540287063797563540) (lf 8389615675) (lf 7315234853))) (node (node (lf 13356032135) (lf 4094124083) (lf 6510338127) (lf 3309861)) (node (lf 188423) (lf 35738356260897) (lf 9076870068535266394278) (lf 92368640737296)) (node (lf 29139809902597) (lf 7449731143) (lf 1007667) (lf 125358687682646)) (node (lf 4228243495) (lf 8191327264458147414166) (lf 139105067180221) (lf 4228243495))) (node (node (lf 918828891648401540) (lf 68723570860085) (lf 1008928926708973774) (lf 3260721)) (node (lf 120409073885339) (lf 125908377247941) (lf 1117020816129425576) (lf 136349911810076)) (node (lf 56628003282983) (lf 53331750395921) (lf 1859795) (lf 139654620758136)) (node (lf 35737416605713) (lf 6376087635) (lf 9445881521099733975230) (lf 35737416605713)))) (node (node (node (lf 1089541) (lf 1482931) (lf 68725987057693) (lf 17249018049)) (node (lf 12013756563) (lf 139101174472877) (lf 59930162520133) (lf 3293515)) (node (lf 423355958903881742) (lf 181425459019852) (lf 69826438094895) (lf 136351522422836)) (node (lf 483373) (lf 14430134419) (lf 16577781975) (lf 483373))) (node (node (lf 1105927) (lf 1368215) (lf 139103322218653) (lf 3244303)) (node (lf 83418980840616371454885892) (lf 8523341871) (lf 1892455) (lf 3162479)) (node (lf 53330676293661) (lf 15906480325) (lf 16040960177) (lf 1884262)) (node (lf 12684992677) (lf 9003002018649834291348) (lf 17114833147) (lf 12684992677))) (node (node (lf 1140924421) (lf 12685107379) (lf 8523604059) (lf 3227943)) (node (lf 14429642899) (lf 35738289143840) (lf 1908841) (lf 116557896908816)) (node (lf 10773348923201055662084) (lf 4058707078566841466894) (lf 67076786634802) (lf 139652339056726)) (node (lf 12819243183) (lf 9076798001593970114710) (lf 9445872513900345000124) (lf 12819243183))) (node (node (lf 9961593105863934074886) (lf 68723839311925) (lf 53332690051153) (lf 3277117)) (node (lf 1286173) (lf 116561924366468) (lf 1639370194458083372) (lf 105564391079976)) (node (lf 127005338443943) (lf 14027448465) (lf 16980582645) (lf 127005338443943)) (node (lf 11879702697) (lf 14832853203) (lf 141304359002361) (lf 11879702697)))) (node (node (node (lf 1409392645) (lf 1482805) (lf 105181121517887267174711324) (lf 3195139)) (node (lf 1946329107) (lf 139100905971869) (lf 486445941139456068) (lf 3293521)) (node (lf 1318945) (lf 14631420108) (lf 16040911055) (lf 116561118134336)) (node (lf 1532077) (lf 51132995510293) (lf 16712130793) (lf 1532077))) (node (node (lf 1543626759) (lf 1482921) (lf 139103053652125) (lf 3195157)) (node (lf 117110136348821) (lf 12953575599) (lf 495453140528414790) (lf 3309935)) (node (lf 106113677893777) (lf 15906480269) (lf 1153052362330144976) (lf 117661971955796)) (node (lf 15906349229) (lf 51682885648406) (lf 17114816699) (lf 15906349229))) (node (node (lf 92918464454789) (lf 16845889723) (lf 8523604047) (lf 3195179)) (node (lf 2214764553) (lf 12953559217) (lf 66527500738601) (lf 98966515908636)) (node (lf 125906229502117) (lf 14966972615) (lf 2007251) (lf 138553498501216)) (node (lf 16040452239) (lf 136904298930389) (lf 2089087) (lf 16040452239))) (node (node (lf 1187857) (lf 33538661785629) (lf 53332622835744) (lf 3178821)) (node (lf 103914654638229) (lf 56630687948871) (lf 15906676909) (lf 123156577386536)) (node (lf 15503515783) (lf 1008921229322190992) (lf 16980549845) (lf 15503515783)) (node (lf 11879686313) (lf 14698569883) (lf 17249067257) (lf 11879686313))))) (node (node (node (node (lf 155653) (lf 11879653521) (lf 53332555816989) (lf 17249050873)) (node (lf 1543675923) (lf 106115557187741) (lf 9445746397716005126304) (lf 3227975)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 139104127590573) (lf 105565196386356)) (node (lf 26940786647049) (lf 6107619411) (lf 17114800375) (lf 26940786647049))) (node (node (lf 10000375941) (lf 32988905898004) (lf 121510733455517) (lf 3293443)) (node (lf 3557007381) (lf 1564735) (lf 130307497435301) (lf 3293533)) (node (lf 532513) (lf 6241755205) (lf 140203773452495) (lf 136352327729216)) (node (lf 4094042157) (lf 121510599237843) (lf 2056315) (lf 4094042157))) (node (node (lf 11208351879) (lf 12953493673) (lf 69825498701911) (lf 3178789)) (node (lf 1237015) (lf 1144019871287689390) (lf 127008828350631) (lf 3309947)) (node (lf 1351717) (lf 7449747535) (lf 1153051262549885104) (lf 138552693194836)) (node (lf 4228259887) (lf 119311441649815) (lf 68727664902204) (lf 4228259887))) (node (node (lf 95118293082253) (lf 35738222026805) (lf 140202833862863) (lf 3178801)) (node (lf 2147647496) (lf 55531042021381) (lf 16712016101) (lf 123155772080156)) (node (lf 1026915284316102788) (lf 8781650092566125265038) (lf 2056419) (lf 138553901154406)) (node (lf 35737416622097) (lf 6376104027) (lf 69826371108926) (lf 35737416622097)))) (node (node (node (lf 1204357) (lf 3959857203) (lf 53332555767837) (lf 17249050817)) (node (lf 10134659219) (lf 139100906021021) (lf 15504023779) (lf 3195211)) (node (lf 6375858209) (lf 647245) (lf 1957999) (lf 123157382692916)) (node (lf 468400752277356552) (lf 14698586323) (lf 17114783975) (lf 468400752277356552))) (node (node (lf 13221666949) (lf 1466535) (lf 123709890928797) (lf 3227913)) (node (lf 5704687637) (lf 69823350956079) (lf 9003056068993060733092) (lf 3195245)) (node (lf 6510092321) (lf 14832771277) (lf 16040960233) (lf 1753174)) (node (lf 7315365933) (lf 9003002018649834406036) (lf 8523833435) (lf 7315365933))) (node (node (lf 1122313) (lf 4094124059) (lf 8523620447) (lf 3326245)) (node (lf 712727) (lf 35738221944865) (lf 9076843046387410583718) (lf 98965710602256)) (node (lf 55528894308389) (lf 5302181903) (lf 811091) (lf 126458199326806)) (node (lf 7449468967) (lf 9076798002144061571222) (lf 139104127525053) (lf 7449468967))) (node (node (lf 918828892453732493) (lf 68723570860061) (lf 1144037465621479630) (lf 3227955)) (node (lf 120409073868947) (lf 125907840311429) (lf 1941613) (lf 138548935098396)) (node (lf 56627600613383) (lf 1513254010252525584) (lf 1859763) (lf 139654889193596)) (node (lf 35737416572945) (lf 8255168603) (lf 9445881521099197104318) (lf 35737416572945)))) (node (node (node (lf 1409359877) (lf 12148170899) (lf 68725718556749) (lf 17248821441)) (node (lf 14161240211) (lf 139101174472861) (lf 59930162520101) (lf 3342667)) (node (lf 423372451980984342) (lf 1695949) (lf 1648378493358686254) (lf 138550545711156)) (node (lf 483375) (lf 981902380739747986) (lf 2023655) (lf 483375))) (node (node (lf 1543577607) (lf 2023591) (lf 139103053717709) (lf 3260687)) (node (lf 117108525670547) (lf 11732696719620923932718) (lf 61029942616135) (lf 3211631)) (node (lf 4362346513) (lf 13758931085) (lf 16040927409) (lf 2031736)) (node (lf 11611185293) (lf 1761367) (lf 16980599003) (lf 11611185293))) (node (node (lf 2751537157) (lf 12685107355) (lf 69825364418639) (lf 3309863)) (node (lf 14429642887) (lf 35738289045536) (lf 66527500755045) (lf 117657408552976)) (node (lf 10773348927599370608644) (lf 14027448519) (lf 2023669) (lf 125359358771296)) (node (lf 11745419407) (lf 123709622509781) (lf 9445872513899808129212) (lf 11745419407))) (node (node (lf 96216999387271) (lf 35738221912093) (lf 53332690051105) (lf 3244351)) (node (lf 88521223397525) (lf 125358017388676) (lf 1639378441399271468) (lf 1376296)) (node (lf 15503532199) (lf 15101206733) (lf 16712114405) (lf 15503532199)) (node (lf 106114751783057) (lf 14967070931) (lf 17249067261) (lf 106114751783057)))) (node (node (node (lf 2483200005) (lf 33538661720085) (lf 123709890978005) (lf 3227907)) (node (lf 3556941843) (lf 139100905906333) (lf 486445941139456036) (lf 3162451)) (node (lf 270365) (lf 1679437) (lf 16040911023) (lf 117660629778496)) (node (lf 1532079) (lf 50583239802948) (lf 17249018089) (lf 1532079))) (node (node (lf 2617434119) (lf 2039989) (lf 1826911) (lf 3277077)) (node (lf 117110136283269) (lf 17114341567) (lf 495453140528414758) (lf 3342703)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 1153052362330144944) (lf 123159530176596)) (node (lf 15906218125) (lf 47834259308566) (lf 16846119099) (lf 15906218125))) (node (node (lf 92368641532038) (lf 12550824091) (lf 123710025195735) (lf 3244331)) (node (lf 17593662603272) (lf 12953559201) (lf 15638257893) (lf 105563585773596)) (node (lf 125905692565637) (lf 16040714439) (lf 2056439) (lf 139653010145376)) (node (lf 8781505959783715618958) (lf 123159866687700) (lf 69826438225983) (lf 8781505959783715618958))) (node (node (lf 2951623176328392572936) (lf 68723570810925) (lf 53332488618016) (lf 3195205)) (node (lf 103914654638221) (lf 56630687883271) (lf 16980484301) (lf 125355600674856)) (node (lf 1384489) (lf 1728595) (lf 16980549813) (lf 1384489)) (node (lf 106114751766673) (lf 9224371956933029675162) (lf 141304358969569) (lf 106114751766673))))) (node (node (node (node (lf 155655) (lf 12953460881) (lf 68725718605909) (lf 141304224751841)) (node (lf 1812111379) (lf 139101174472891) (lf 9445746397715736690848) (lf 3293511)) (node (lf 8117414157133615890572) (lf 117661570228358) (lf 130307497500845) (lf 1474612)) (node (lf 468400752277372964) (lf 5839151123) (lf 16712130791) (lf 468400752277372964))) (node (node (lf 11074117765) (lf 12685058213) (lf 139103053766813) (lf 3326211)) (node (lf 5704491029) (lf 4362592315) (lf 9003074085041039229124) (lf 3342685)) (node (lf 794657) (lf 7315497029) (lf 140203773452463) (lf 138551351017536)) (node (lf 7315267629) (lf 119311307530437) (lf 8523849851) (lf 7315267629))) (node (node (lf 13355835527) (lf 136352328220840) (lf 6510338135) (lf 3195173)) (node (lf 188435) (lf 1581121) (lf 131407143297191) (lf 3342715)) (node (lf 29140078370853) (lf 5436465167) (lf 1007715) (lf 139652204838996)) (node (lf 3288719375) (lf 122609976533143) (lf 68727664771132) (lf 3288719375))) (node (node (lf 112710479126669) (lf 35738222026781) (lf 140202699612375) (lf 3211569)) (node (lf 10404369013426366930962) (lf 1459212463857246212) (lf 15638241449) (lf 125354795368476)) (node (lf 1026919682362613892) (lf 1712209) (lf 2056403) (lf 139653412798566)) (node (lf 35737416605737) (lf 6241869907) (lf 9445881521099734106334) (lf 35737416605737)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 68725987057741) (lf 141304224555201)) (node (lf 12013707411) (lf 139101174472885) (lf 15436906723) (lf 3244363)) (node (lf 6375858199) (lf 745549) (lf 69826438291535) (lf 125356405981236)) (node (lf 15637749897) (lf 14295916691) (lf 17114783959) (lf 15637749897))) (node (node (lf 13221798021) (lf 1564839) (lf 139103322218701) (lf 3260685)) (node (lf 46732801187861) (lf 8523358271) (lf 9003074083391570215076) (lf 3309933)) (node (lf 4362346525) (lf 15906513101) (lf 17248936173) (lf 1835104)) (node (lf 12685025453) (lf 9002984002601856041108) (lf 8523833403) (lf 12685025453))) (node (node (lf 1140924423) (lf 4228341811) (lf 69825364451415) (lf 3162407)) (node (lf 5838659591) (lf 292768064666468384) (lf 9076870068535266164902) (lf 105562780467216)) (node (lf 55528088969221) (lf 7449862223) (lf 811059) (lf 136353804124246)) (node (lf 7449600047) (lf 9076770979996205891734) (lf 9445872513900345131228) (lf 7449600047))) (node (node (lf 918828892453707908) (lf 35738221977645) (lf 1144036915530088654) (lf 3309875)) (node (lf 102265051635858) (lf 125908377182341) (lf 68726792429645) (lf 139648446742556)) (node (lf 1324083581899038726) (lf 15101206735) (lf 1728691) (lf 1324083581899038726)) (node (lf 11215841098488869093392) (lf 4501428942933745877018) (lf 9445881518900173848766) (lf 11215841098488869093392)))) (node (node (node (lf 2483101701) (lf 1532083) (lf 68725718556701) (lf 3162371)) (node (lf 7748434236364146507923) (lf 103915996946589) (lf 59930430971973) (lf 3211601)) (node (lf 423372451980984334) (lf 1794253) (lf 1648386740299874350) (lf 139650057355316)) (node (lf 163831125229612) (lf 1744981) (lf 2023639) (lf 163831125229612))) (node (node (lf 2617319431) (lf 1107989973884518550) (lf 121510330736797) (lf 3293455)) (node (lf 117110136283283) (lf 12953575611) (lf 56631493189671) (lf 3244399)) (node (lf 6509830161) (lf 15906611405) (lf 17248919785) (lf 2064508)) (node (lf 15906218149) (lf 52232641372183) (lf 16980598971) (lf 15906218149))) (node (node (lf 2751602697) (lf 16845873339) (lf 6376054863) (lf 3326247)) (node (lf 117657878806662) (lf 35738154827808) (lf 57731273498665) (lf 139647641436176)) (node (lf 125905692598437) (lf 14966989007) (lf 2056437) (lf 126458870415456)) (node (lf 12819226767) (lf 136903762043093) (lf 9335178535360133824700) (lf 12819226767))) (node (node (lf 113809185431687) (lf 68723839311917) (lf 53332622934096) (lf 3277119)) (node (lf 103914654638235) (lf 125358554259588) (lf 16980484325) (lf 116559507521576)) (node (lf 11745419399) (lf 123709085556881) (lf 16712114389) (lf 11745419399)) (node (lf 12953460911) (lf 16846151899) (lf 141304359002337) (lf 12953460911)))) (node (node (node (lf 4630683653) (lf 32988906012708) (lf 139103322218715) (lf 3252619)) (node (lf 5704425491) (lf 7084401006900703232156) (lf 468429893160960036) (lf 3178845)) (node (lf 4362346525) (lf 5436448837) (lf 17114718415) (lf 123158187999296)) (node (lf 12483674284) (lf 50583239802900) (lf 17249018073) (lf 12483674284))) (node (node (lf 4764917767) (lf 1581225) (lf 53332690034775) (lf 3293461)) (node (lf 810733704834072708) (lf 140200686117039) (lf 468430992672604198) (lf 3252619)) (node (lf 123708011454621) (lf 1695823) (lf 1071986469257216176) (lf 125358553464916)) (node (lf 8707709976289488437388) (lf 51682885550102) (lf 2072701) (lf 8707709976289488437388))) (node (node (lf 92368641532036) (lf 16845856923) (lf 140202833862875) (lf 3260715)) (node (lf 2147663892) (lf 9445602264933595480224) (lf 128108608659625) (lf 1277980)) (node (lf 125906229436549) (lf 13893165199) (lf 2023651) (lf 126459138850916)) (node (lf 1450033) (lf 136354006221012) (lf 69827176546398) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 68723570810909) (lf 141302345490649) (lf 3227973)) (node (lf 103914386137229) (lf 1468220762757849094) (lf 16980484269) (lf 126455112319016)) (node (lf 26940786663461) (lf 5839167571) (lf 16443547861) (lf 26940786663461)) (node (lf 12953460909) (lf 1810525) (lf 17249067233) (lf 12953460909))))) (node (node (node (node (lf 141838207991812) (lf 7084346957107568115856) (lf 53332555767885) (lf 141304224751809)) (node (lf 5570207763) (lf 103916399665309) (lf 9445746396616225063072) (lf 3342663)) (node (lf 4228128795) (lf 126457663250566) (lf 139104127393965) (lf 116560312827956)) (node (lf 468396903785332744) (lf 12470404365078758055954) (lf 16712130775) (lf 468396903785332744))) (node (node (lf 13221601413) (lf 12148056213) (lf 123709890928845) (lf 3350935)) (node (lf 3556941829) (lf 69823350956091) (lf 9003074085041039229092) (lf 3318163)) (node (lf 4362346513) (lf 7315628109) (lf 131407143362735) (lf 139650862661696)) (node (lf 4094009381) (lf 9003002018649834406084) (lf 8389615707) (lf 4094009381))) (node (node (lf 13355901063) (lf 4228358203) (lf 69825498701903) (lf 3227941)) (node (lf 5838659603) (lf 35738356260913) (lf 9076870068535266394310) (lf 85771570872336)) (node (lf 55528357437477) (lf 6375989319) (lf 1007699) (lf 123159664394326)) (node (lf 7449485359) (lf 9076798002144061571270) (lf 68726725247036) (lf 7449485359))) (node (node (lf 112711552966797) (lf 68723839311931) (lf 140202699579599) (lf 3244337)) (node (lf 120407060603027) (lf 1459221259950268420) (lf 16712016041) (lf 126454307012636)) (node (lf 1368103) (lf 53331750412305) (lf 2056371) (lf 138555109113976)) (node (lf 26941055115281) (lf 8255152219) (lf 9445881521099734106302) (lf 26941055115281)))) (node (node (node (lf 9798992004) (lf 1378133375302656018) (lf 53332555702301) (lf 17249018081)) (node (lf 10403111059) (lf 106115557073053) (lf 1876069) (lf 3260747)) (node (lf 279240770828025870) (lf 745551) (lf 69826438291503) (lf 126455917625396)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 2089207) (lf 8560081976655523119240))) (node (node (lf 7231862348606289805445) (lf 1564823) (lf 123709890863261) (lf 3162383)) (node (lf 46732801122309) (lf 8523341883) (lf 9003074085041038983332) (lf 3342701)) (node (lf 6509830173) (lf 14832738501) (lf 16040960209) (lf 1867876)) (node (lf 15906250925) (lf 9003002017000365523092) (lf 13946306041455445753914) (lf 15906250925))) (node (node (lf 2751537159) (lf 12819341499) (lf 6376087639) (lf 3211559)) (node (lf 5838659591) (lf 35738289143856) (lf 9076870067985174806694) (lf 1179664)) (node (lf 55528894341157) (lf 7449731087) (lf 679987) (lf 138552827412566)) (node (lf 11879702695) (lf 9076798002144061472918) (lf 9445872513900345131196) (lf 11879702695))) (node (node (lf 5301739535) (lf 35738221977629) (lf 1843297) (lf 3178813)) (node (lf 119859250946194) (lf 125358554316997) (lf 68726792429613) (lf 98967321215016)) (node (lf 1324114368627269638) (lf 123709085573265) (lf 9224480056518695862450) (lf 1324114368627269638)) (node (lf 11215908654132681342992) (lf 14967087323) (lf 9408965512754617893054) (lf 11215908654132681342992)))) (node (node (node (lf 4630585349) (lf 1466515) (lf 105181121531399715726917660) (lf 3187075)) (node (lf 1220629) (lf 139100905971885) (lf 59930162274341) (lf 3244369)) (node (lf 423372451980951566) (lf 1794255) (lf 17114718439) (lf 1572928)) (node (lf 1433773) (lf 51132995624981) (lf 2039929) (lf 1433773))) (node (node (lf 4764803079) (lf 1581237) (lf 139103053717661) (lf 3178773)) (node (lf 117108525670533) (lf 140200686117051) (lf 61029808136231) (lf 3285391)) (node (lf 6510092321) (lf 14832738445) (lf 15906709713) (lf 2080894)) (node (lf 12684992653) (lf 51682885648454) (lf 17114816731) (lf 12684992653))) (node (node (lf 9740061023700435124228) (lf 12819325083) (lf 8523604055) (lf 3162411)) (node (lf 2214780949) (lf 12953575601) (lf 66527500754985) (lf 92369446043676)) (node (lf 125906229469349) (lf 16040730831) (lf 2007267) (lf 136354475212896)) (node (lf 16040583343) (lf 136904298930391) (lf 9445872510601273245884) (lf 16040583343))) (node (node (lf 113261375774854) (lf 68723839311901) (lf 53332622934048) (lf 3350935)) (node (lf 86322065875085) (lf 1630279) (lf 15906676941) (lf 117659019165736)) (node (lf 15503581351) (lf 15101206673) (lf 16980549861) (lf 15503581351)) (node (lf 11879702673) (lf 14967070875) (lf 141304359002305) (lf 11879702673)))) (node (node (node (lf 4630814725) (lf 32988906012692) (lf 123709890977949) (lf 3260675)) (node (lf 46732801122323) (lf 9298023808194401697948) (lf 486445941139210276) (lf 3244381)) (node (lf 6509830173) (lf 6241787981) (lf 17114718383) (lf 125357211287616)) (node (lf 1417261) (lf 46734747664404) (lf 16712016089) (lf 1417261))) (node (node (lf 4765048839) (lf 2040001) (lf 69825498701915) (lf 3277083)) (node (lf 954862087519248530) (lf 17114325179) (lf 131407277777095) (lf 3187075)) (node (lf 123708011454609) (lf 5436465223) (lf 1153052362329948336) (lf 126458065109076)) (node (lf 1433647) (lf 119311441748167) (lf 68726792364093) (lf 1433647))) (node (node (lf 9887797121271134789636) (lf 9224227824150620029082) (lf 123710025162959) (lf 3309867)) (node (lf 1476558856) (lf 1613893) (lf 16712016103) (lf 116558702215196)) (node (lf 810742502202318980) (lf 16040845519) (lf 2023635) (lf 138553766936676)) (node (lf 35737416622121) (lf 136354476007638) (lf 69827176546366) (lf 35737416622121))) (node (node (lf 7674638256168252850312) (lf 68723570745373) (lf 9445746397716005191888) (lf 3293509)) (node (lf 8117414157133615939732) (lf 1468229558850871302) (lf 15906480301) (lf 138549740404776)) (node (lf 22542605918217) (lf 6107603027) (lf 16443547829) (lf 22542605918217)) (node (lf 11879686289) (lf 53332555817045) (lf 17249067201) (lf 11879686289))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xee23b6c5a50bc1 0x151c1cd476f86fa 0xaf40ce47718b82 0x151c2f042b7856e) (w 0x1dd619980688ee7 0x174e2eb85550ba5 0x87a2ebc4450779 0x119c1e347778156)) (q (w 0x155c25747798b1a 0x15ac26444a98952 0x1d403e44af8ac2 0x1792036c31900da) (w 0xbca2b0c55f0aca 0xe9c1d584f50056 0xe2c2bc85b30b9a 0x1df62a783b88ef7))) (q (q (w 0xeac01580b3001d 0x15641d4477f874e 0x15941d543a98762 0x1e062bc85cd0763) (w 0x15e43c1c5b10b99 0x1e1e1be839c8f0b 0xc1a3c4c58d0795 0x1e2e1e483cb0b22)) (q (w 0xf3a3c6c5a50b89 0x87a1e4c3c90abe 0x32c2eb43cf8146 0x15c42f887828baf) (w 0x1d0c27a873c8f07 0x181c302871c8f1f 0x1e4624484b88c0f 0x1e4e2d885f70ba1)))) (q (q (q (w 0x17423cac6c10d15 0x15d42d047978b62 0x1e6e2a385dc8f33 0x16c42e7479d876e) (w 0x188631086328f3f 0x174a319c5f50f2d 0x15e43a0479789ea 0x1a9c34847a18ae2)) (q (w 0x1e8e0ca83110cbe 0x1e723d2c0b5001d 0x14ea1a5c34b069e 0xa342e8434f8a3e) (w 0x9842e8479d8af6 0x65431386608f4f 0x1ea61c483aa8cc3 0x17423d5c54d0939))) (q (q (w 0x6723d6c2990af6 0xafc16087af89fa 0x1ece2da819c8f63 0x1ed621b85790755) (w 0x108e21184350631 0x10e43dbc4fb0ba5 0x13362c984cc8f73 0x174a3ddc2bf0339)) (q (w 0x16ac2f047bd89d6 0x1f062d983fa8f7f 0xe7a3e1c42d08fd 0x197c0ca47c58a9e) (w 0x1f1e19783188cbf 0x1e2a3e4c7730771 0x1dfa3e5c3890462 0x52c11144238846))))) (q (q (q (q (w 0x9f412086f30eff 0x1c1405d87a48f9b 0x1cbc04b87cd0f4b 0xcbc39a84a5075a) (w 0xfbc18c8433066a 0xe242ba84230dba 0x1f3e3018734866b 0xc64174872f0f9a)) (q (w 0x234382856f07ea 0x25c015800f016a 0x1b7419a83ab074e 0x15d42d087cb0846) (w 0x161418287290712 0x23626184c10092 0x15ba19ac6110e35 0x15242e243f58b76))) (q (q (w 0x1f2e2a7821e8847 0x16823e6c443076d 0x4ac23b47d18c06 0x17123eac4430fa7) (w 0x1e5435947d784e2 0x17e42d047958622 0x1f6e15682d28fb3 0xab43b947dd8256)) (q (w 0x1f8611685ec8fbf 0x186a3f1c5b10bc9 0x1c32d87e58d7a 0x1fa614b819c8fcf) (w 0x1fa23f5c3fd075d 0x1f9434642898512 0x170a3f2c311000e 0x1af434647e989d6)))) (q (q (q (w 0x1fbe2a2849a8fdb 0x1fc6145829b0339 0x18923f9c14b0939 0x84c04a46258c4e) (w 0xe6c2a584988427 0x1fd610a856e8c4f 0xe723fbc14b0309 0xb523fcc40b015a)) (q (w 0x16943eb47fb83ba 0x155411685e68ffb 0x16841e087e08fff 0x13dc25247ff8ffe) (w 0xd4c27f83189003 0x14e2401c5410a76 0x1f82402c541035e 0x1ffc024830506b2))) (q (q (w 0x15d41ea85a08fc3 0x14e440285088fff 0x20262dc819c900f 0x131426085850fc1) (w 0x202e13882d48fc3 0xc14406c3530a81 0xd4c3fd8540901f 0x9c418284c50982)) (q (w 0x1c5c09b80490e0a 0x14ea3fdc23f0476 0x4dc40581dd0fd2 0x130411d870704e2) (w 0x1c623f4c5a5098a 0x1d143f4880b847e 0x13042c287fb0ffe 0x29436c47e98fc2)))))) (q (q (q (q (q (w 0x129c27585c08ff7 0x187430d80069023 0x1d842b988108c37 0x88c2a481430296) (w 0x18762048271043e 0x1c9a408c5730949 0x1304380861d047e 0x2ac3f081730986)) (q (w 0x8fc38b461d8fd2 0x16942e282711027 0x18763f4861d0812 0x1fa6110854f0739) (w 0x1c1240ac44b08ed 0x187630e88178476 0xfd240cc05501c1 0xb40af43f5871e))) (q (q (w 0x10243eb87049037 0x170240ec5a50476 0x5c40ce481f864a 0x1f9e3f3819482e3) (w 0x87a40ec81d1025 0x1f5c13880ab0a92 0x1f5c2fc87268faf 0x17e438a48218812)) (q (w 0x207411d86111042 0x196c0ca481d8c3a 0xe742a385c08cb7 0x208e2a284989043) (w 0x672346c68d0621 0x1712143c295050e 0x1daa412c39b0a8e 0x1fd2413c5f90c06)))) (q (q (q (w 0x20140e7819d0b6a 0x13d425348298a82 0x20b63e282209057 0x1fea417c0ab0441) (w 0x18c0de47fb8156 0x20c628184a680c7 0xcac40181ad0ba5 0xc640ce85071052)) (q (w 0x141e2b785b30b6a 0x1e2c2b8859d0456 0x131426080490b0a 0x16760bb83010986) (w 0x1e2e2b883bf0fa1 0x1672419c5710fa1 0x1e2c41983c10786 0x1b6a1e0c4c10b0a))) (q (q (w 0x167609b83c3825e 0x185630b8615000d 0xf0640e83c10e69 0x10ec3b588270bd9) (w 0x161417b83b70f9a 0x32c06e4617898a 0xdf411686168f17 0x175a30bc3c10e9e)) (q (w 0x102c23b481d85ee 0x20d609784769067 0x179a41bc1250f15 0x30c1de48398576) (w 0x10243eb83349077 0xcd61e0861d103a 0x207419a823b0e11 0x180c19ac3c10c2e))))) (q (q (q (q (w 0x20762d885e68c2f 0x168241ec5d70ea1 0xcd42b8861707b6 0xe541e084c10b0a) (w 0x4643c5433588de 0x1241d9880e8783 0xb3230bc4c50982 0x98439b82cd855a)) (q (w 0x20a42b283a30ba2 0x4dc0ee822d103a 0x11bc1ed830506a6 0x168426180490766) (w 0x161426285710982 0x141a30bc7170c2e 0x11bc1ed8301077e 0x8ac26184c50982))) (q (q (w 0x174413082cc8457 0x77441485650746 0x1d4409b8353101a 0x8ac1ea871b060a) (w 0x5dc30b822d103a 0x168426184c50092 0x8fc2b884c10b0a 0xbb4255422b8c06)) (q (w 0xe8e05380e2859b 0x87a1dfc3350e51 0x184438b43db8846 0x130e05180e28983) (w 0x232283c22b0e69 0xefc19a830107aa 0xcd63bf86e4811b 0xab41dfc44b0ed9)))) (q (q (q (w 0xeba308c2f7107a 0x203610f8617812e 0x17e428383010c21 0x1bdc22187008a0f) (w 0x141e28384c08c23 0x8ac283861d0e69 0x8ac04683048457 0x2b410f408d8092)) (q (w 0x141e1c483ca8457 0x97612e825b0add 0xb5230ec4450fa5 0x664150480f83d6) (w 0x50c111429f853e 0x1f863f087368543 0x1d6a414c2df0751 0x20f63f0808d0c1e))) (q (q (w 0xb5241fc3890759 0x20f2420c277025a 0x17823f0c7e10bf2 0x210e22b883d855a) (w 0x2116110854d0935 0xcb62a0832d0a75 0x3520e9c1d300ed 0xf1a06ac00b0012)) (q (w 0x116c1e3484788be 0x3440074849871e 0xaec23085e89097 0x154367484d8b2a) (w 0xa0c147819c909f 0x19ee360867a8507 0x143c3d148518d2a 0x122c264450f8a1a))))))) (q (q (q (q (q (q (w 0xdb422f848490a7 0x141e1e98506890b 0x1cc2426c6011099 0x13d42e7485589ae) (w 0x216622b876e90af 0x179242dc5630bcd 0x1894003485d8a2e 0x217e23083c88c4b)) (q (w 0x20e62aa85531071 0x12ea3ddc2c10f75 0x11843c448618912 0x218e12a856e8f13) (w 0x219613b84150f19 0x210a433c4890979 0x20242f348698b4a 0x21b621483aa90d7))) (q (q (w 0x21be14882850339 0x177a438c48b098d 0x147c40448738b4a 0x1b7243ac5ed0bd2) (w 0x19f243bc73504ee 0x1fb617383110fda 0x173443cc5630959 0x17ac2ad85ec90f7)) (q (w 0x17b622b876c8bd7 0x21f601281b302c5 0x74a3bac0270ee9 0x161c3ff40438086) (w 0x1ffe2bb883083a7 0x21ea166c57d0599 0x114c1a548318aee 0x20d620888348697)))) (q (q (q (w 0x1a311c623000d 0x187c00346198c32 0x187e32b8194800f 0x65232bc6590329) (w 0x19ac10741958cba 0x83e336820e8cb3 0xc4232ec6890621 0x1a3c188466b8d16)) (q (w 0x1a2634883108cdb 0xe1a188c6930621 0x1b142d743878d36 0x16be36185ae8d17) (w 0x1932317c6bf0c5d 0x1afc358464d8d7e 0x187e35f861e8d1f 0xe1a32ec6bf0cb9))) (q (q (w 0x1b0431c43878d7e 0x191636086448c73 0x1862348c6c10d55 0x1b0432b46198d82) (w 0x19ae360866a8caf 0x191a315c6bd0c55 0x1af432846478d7a 0x19f635e867c8ca3)) (q (w 0x1962341c6bd0d05 0x1adc31646598d7a 0x19a635b86688c5b 0x652003c6b7000d) (w 0x1adc33641958d6e 0x18d635386348cdb 0x190231ec6a70c79 0x1a9c33f46418d4e))))) (q (q (q (q (w 0x1a1635386848cff 0x1a8a349c6a70d31 0x1a9c31146998d4e 0x1a2635386888c47) (w 0x1952325c6770c95 0xc543bd46558cee 0x1b6004806c8cef 0x127a34dc14b1089)) (q (w 0x1eac10e46a38296 0x136439746a78296 0x83410587e68d57 0x88c10f81490d63) (w 0x1af62c984ca8d6f 0x6e42e846bf82e6 0x1b0e15682d08d83 0xc943d146c584de))) (q (q (w 0x1dee24d849d034a 0x118c3d5c36d08fd 0x21ee21b85d2908b 0x1f9243fc2df075d) (w 0x38a440c38106fe 0x13c4404883814a 0x1f163e2821e910b 0x174c2e881af0f65)) (q (w 0x5a40b587e6835f 0x1ece2d885e882d3 0x7ee0fd81f30339 0xf323dfc43f0f7d) (w 0x28407148878aca 0x222e22084769113 0x38c1ce80531109 0x11da442c40b014a)))) (q (q (q (w 0x223e1ff888d887e 0x222a448c58d0f65 0x31406e489387fe 0x8a244bc09d112b) (w 0x226610880970286 0x19c244dc5b50ba1 0x18ea0cac281032a 0x100c4464671800e)) (q (w 0x10dc05c83aa911b 0x2ec1d5489d8af6 0x227e04c86228177 0xe72450c5f70f65) (w 0xabc2f048a387fa 0x13c06480e0914b 0x1fae04b87ea914f 0x62c24f805305c9))) (q (q (w 0x16a62d485c49153 0x34c425426b84d6 0x70c0e385de9097 0x70c0e385e29157) (w 0x22be2fb879e915b 0x3840c3803b0c29 0x154054809d092e 0xdfc1b5839d0736)) (q (w 0x1aa4356865d0d26 0x11dc190834109e6 0x3243f248b188f6 0x22d604b80e29167) (w 0x8a245bc66b0d29 0xec0c348b98422 0x22da45dc04f01c2 0x1aa427948bd9126)))))) (q (q (q (q (q (w 0x69419088bf8cba 0x22c60d288b09183 0x1c5c0f588bd06d5 0x11dc1a082e1046e) (w 0x494458862708f6 0x22f602981869163 0x177245fc1a5117d 0x187c33148c38a26)) (q (w 0x7424f48c583de 0x22de45b836a918f 0x1a02464c1a509e5 0x232e00e82e50c4a) (w 0x38a466c5f30fc5 0x7ac38b48cf803a 0x15bc28b848c91a3 0x16342f987e30422))) (q (q (w 0x1cdc469c3890b62 0x224246ac57b0e52 0x234c39348d78be6 0x196a469c57b0e32) (w 0x235232cc24d0cb2 0x11dc458844b0876 0x144c2ef48b1824a 0x23662a684bc91ab)) (q (w 0x171a458c8b10e69 0xb8431348db8346 0x99c2d448dd89da 0x237e22088b68b53) (w 0x1702470c47b0682 0x208e276831d1046 0x2386092847b11c2 0x2c2428c85106d5)))) (q (q (q (w 0x8dc46846718ce2 0x11da458c8b111c2 0x22c645888d1824a 0x2182470c03d0979) (w 0x38a471c1c70382 0x126a472c0530152 0xb8444048e78912 0x12e2474c39d0742)) (q (w 0x233a475c347069a 0x20c31248cf80a6 0x60c0a680e301c2 0x234e469872491db) (w 0xb92470c03b11c1 0x145c2a048ef863a 0x23ce244849891e3 0x231a47ac0e50229))) (q (q (w 0x23b445e48c7829a 0x22f635486af0c2a 0x1862476c2890451 0xd140384619818a) (w 0x7bc0c882b3022e 0x45e33986310cce 0x19d40f781910565 0x1c431786210cc6)) (q (w 0x2140898111068a 0x37402981170c36 0x127a08bc8a701c2 0x10620c8c323064e) (w 0x1a84159c09d0132 0x1886346866d0c36 0xe5c1f28087070d 0x8a42b385d0810f))))) (q (q (q (q (w 0x18be19388be872f 0x19ac15386b311a9 0x126c47385450f46 0x198435746738322) (w 0x2c245fc8c90ceb 0x1782201c3ff0806 0x1c9a46ac2a70b5a 0x19c247bc5f30c16)) (q (w 0x101c20788f98192 0x231c459440f8106 0x23ee04183e30c5e 0x189247ec3991195) (w 0xf8c1888621112a 0x1c942ff876a91ff 0xc9c24c490191ee 0xe5e2bd83969207))) (q (q (w 0x1d0a482c5170bd5 0x8dc38b49078b02 0x19f434f84189213 0xe6447e82e50132) (w 0x38447d80e28cfb 0x23ee24488e08d3f 0x60c45884490d3d 0x19aa34fc909026e)) (q (w 0xdac34a86390806 0x18e61c483ae8807 0x5340f582190805 0x60c07080e30106) (w 0x92c08a490b826e 0x186c32d82a505a2 0x242c1a2890d914e 0x77c458869f08f2)))) (q (q (q (w 0x38c041814d03ca 0x242409b818301c2 0x53407080e3081e 0x4dc45882190306) (w 0x64447f440f9212 0xb94464849e8d3f 0x27434a867b0d22 0x1a7c23c840306d6)) (q (w 0x14c06e81911176 0x1a64159440381c2 0x127c46486ad117a 0x604201830f0cfa) (w 0x22ec07080dd00a6 0xffc33541818322 0x1a44464849f11de 0x6441b586950cf6))) (q (q (w 0x2432159c69f08f2 0x11e41a2830f818a 0x22ec0f282b30892 0x4dc0f581df0302) (w 0x19340b741818432 0x127446484890d52 0x14c4678187093e 0x103c45d81910302)) (q (w 0x24240ef81371162 0x21c04480de8303 0x170c2498551070e 0x198c462824d048e) (w 0x4d423981ef0eda 0x169445584010812 0xd9c46140878342 0x17c0f7807b08e2)))))))) (q (q (q (q (q (q (q (w 0x18ec347862d0cd2 0x2c401c88fb0c6e 0x38407180830ce2 0x6840c1814d010e) (w 0x22ac208840d0812 0xabc3b640398b4a 0x193c3358657088e 0x12740d2848902de)) (q (w 0x20c33888cf118e 0x22ac0c380e101c6 0x127a02fc8bb0b4a 0x19e40f782e509de) (w 0xd0c2ee40878cc6 0x170a159c44708f2 0x17a1c3c4ef0346 0x197433181ef00aa))) (q (q (w 0x86401c81250566 0x1044200840d0812 0xe62d283871156 0x20c058865d0c6d) (w 0x60c0a680e101c6 0x100e15382d080bf 0x17c33987a30b7e 0x86401c81370566)) (q (w 0x1044200840d0812 0xe62d283871156 0x384071808311f1 0x60c0a68909026e) (w 0x17e20484110432 0x24340c1c34508f1 0x4dc31283110892 0x22ec200840d018a)))) (q (q (q (w 0xa9432b440f826e 0x16fc0b782d10c9e 0x61c24e849f0912 0x22ec2078053119e) (w 0xa94168440f826e 0xd14088447184ce 0x11c43d1844908f2 0x14c33880850223)) (q (w 0x86420780e101ba 0x10242088401081a 0x77c0f281371176 0x103e458818100be) (w 0x64c0e181c511e9 0x18fc18880870892 0x31400386250c2a 0x7bc3288666800f))) (q (q (w 0x70424481a502de 0x233c0c3849d093e 0x1ea003c00700a6 0x193c335836700de) (w 0x233c24e848902de 0x38c04186710032 0x1c02a81e1030e 0x45c23c40078432)) (q (w 0x14c043865d0892 0x43a00cc0e100aa 0x21400c81c3038a 0x38406e80530ce2) (w 0x86409288bb000e 0x13bc3f78386800f 0x17c20780068033 0x103420084110072))))) (q (q (q (q (w 0x1cbc45881810812 0xe60bb8234800f 0xe7202fc01b030d 0x236a037c09d0112) (w 0x534187407b834a 0x43423c83451152 0x91c3d1861f0cf2 0xb4c15482d505a6)) (q (w 0x2141548110810f 0x374029804f0ce2 0xb4c10c808701c2 0x10442df82d504ea) (w 0x21e16a840d0802 0x22a40b786550d01 0x534029818a8223 0xa0404c8894822f))) (q (q (w 0x187c32f866f0c46 0x6444738110829b 0x5340a381ab030a 0xb541698247114e) (w 0xaa41694111822e 0x8640438111029b 0x5bc30c864e810f 0x239c1cc80dd1176)) (q (w 0x51c0d58185093e 0x102408b8247032a 0x1742088c2190816 0x15ec0c0c5b10be6) (w 0xb4c15481108323 0x21e003808705aa 0x2422088c57b120d 0x22640c54087810e)))) (q (q (q (w 0x2c077419381c6 0x21f40b181c58206 0xe2405c83ae83df 0xc3e15185e08503) (w 0x372043c125010d 0x1241e84345821a 0x186c34b4387846a 0x154474836b013a)) (q (w 0x169c459440f809e 0x38413080830b8a 0x2374207819301c6 0x189a239c34111ca) (w 0x1c92249c31d0642 0x98416a86db0532 0x1866472840f0326 0x15430d869706d5))) (q (q (w 0xe740718381009e 0x11cc2498619014a 0x239423d84770682 0xfac24b85c088e7) (w 0x186c440868d0736 0x62c0c4806f0076 0xd04472840f01c2 0x7240a381948077)) (q (w 0xb4c0c58189048e 0x1c94207888505aa 0x11dc24983410076 0x237a01dc8e508f6) (w 0x208c23b834100aa 0x22ca037c08708f6 0x38407180830882 0x208c23b8341022e)))))) (q (q (q (q (q (w 0x21c003806f08f6 0x23bc18e885080df 0x5be328816e87d7 0x12740e4865b0912) (w 0x127c0d582d3030a 0x25c1f588b90286 0x4340c980dd00aa 0xb5416982a504c2)) (q (w 0x229c0888341022e 0x11ec003844b11a6 0x1bc04384770876 0x4362d685de80df) (w 0x1ba088c4410621 0x14743f1406f846e 0x11cc2bd803a822f 0x13f43cf403b8432))) (q (q (w 0xfae2bd82970327 0x1bc04380070075 0x1e3978125046e 0xee18e83210ee1) (w 0x1be34486ad09e1 0x2052043c6bb0a25 0x102423b431d87fa 0x1e3558006881f)) (q (w 0x1caa239c5a70b89 0x99c2014007800e 0x77c0f2865e8807 0x146c0bb84c8893f) (w 0x17cc3dd87b28c33 0x189e2f983eb0b1e 0x1cca1f5c5f307d5 0x158c2f74007800e)))) (q (q (q (w 0x18ee42583ca8c5b 0xe6a31fc26505a1 0xab42f1464d86fe 0x17fc15b88748cab) (w 0x7d415b886a8ccf 0x1772334c5ff03fa 0xcbc179466b8a16 0x173a337c3ab075a)) (q (w 0x8ec00346738b6a 0x225c472861a800f 0xff423b467b914e 0xeac3e383ac8cfb) (w 0x111c21f868c875b 0xe241ea83aa887f 0x1a462fc81d28d1f 0x11ea34ac5f10f3d))) (q (q (w 0x104423b469786d2 0x7f40fa819c8d33 0x1aee2d285dc8d3f 0x179a3b8c51d100d) (w 0x10cc3c247c78a3e 0x160c3ec480789f6 0x78e0f1814c8fb3 0xb4a411c27505a9)) (q (w 0xcc4179485191c6 0x21f6475847890d7 0x13c4173867f0d59 0xe740d5801d110b) (w 0xd0c19f84b8912b 0x7a416a487d90fa 0x226623283c683d3 0x176426387e10991))))) (q (q (q (q (w 0x9c42e147e18b06 0x22c61ad83069153 0xf1418244bf897e 0x3ba1e2c04706b2) (w 0x4c441948b3811e 0x22ee2c7881c9173 0xea245ec6090b99 0x13d42e648c38852)) (q (w 0x145c33448c78aee 0x12fc2f246698b16 0x232627b8542897f 0x174a24cc4eb0931) (w 0x17dc40e48cf89fa 0xf2c1ac830691a7 0x237630586f091b7 0x237e30a867905cd))) (q (q (w 0x23a627c8159094d 0x236263808d0991 0x23ae095844508f1 0xf32477c48b094d) (w 0x2ac1ce48f58712 0xd2e1a5835091f3 0x174a1a8c3d30f51 0x10f423b47a98852)) (q (w 0x1ec16a443d8802 0xfa41ce48ff84ea 0xac1d543e987c6 0x242e2ba8907874e) (w 0x372441c12f1105 0x183c23f490d8146 0x244628f85ea921f 0x1824489c3770905)))) (q (q (q (w 0x21762c5885c922b 0x147448bc4630bd5 0x215e2bb88569233 0x174248dc2930ba5) (w 0x128c1d7491d8526 0x15e421b85d48947 0x24862bc886c923f 0xf361e583590799)) (q (w 0x248e2c383d50795 0x1682492c1eb05a5 0x120a493c58509be 0x48c0704929827a) (w 0xf1c02383ca9257 0x24be09582d2925b 0x161c1c483d51259 0x15c42c387d09263))) (q (q (w 0xf5c30785a08fa3 0xdcc24349338b0e 0x1f8628b87e0926b 0x24de27a84fb05e5) (w 0x24b2331c66303d9 0x150a49cc55b0aca 0x118423f493b8402 0x24fe1c683aa927b)) (q (w 0x14fa339c4f50ce5 0x116c3e0494183a2 0x11742db83fa8f83 0x250e496800e87f7) (w 0x24b24a2c5650b99 0xa643cb4947871e 0x252e1ab853a9293 0x14ea4a6c1430951))))))) (q (q (q (q (q (q (w 0x5ec274494f8a42 0x254e09882d092a3 0x11da4aac51d0a81 0xc1c1e34957888a) (w 0x256e09582d092b3 0xf2a4aec2a30469 0x16c4426495f871e 0x258e27c84a892c3)) (q (w 0x8d24b2c6090f2d 0x17cc2e649678b2a 0x25a62bb85b109ea 0x25ae2148579074d) (w 0x25b621485f50f09 0x1b12235c31508d5 0x118c08b46c5823a 0x2560738094822f))) (q (q (w 0xeea073c4f9094d 0x9c4168496f8196 0xc4c1b6877092e3 0xdf41dd47718bfa) (w 0x25d62c584c692e7 0x1e623fac5930fe9 0x72c0b6479987b2 0x1afa0e5c4b9097a)) (q (w 0x182c2e946bf8916 0x102441249778526 0x10741c787c0904b 0x22ee3dd88ba8f83) (w 0x17340dc824f0339 0x46c48649798ba2 0x1ac6358821e92f7 0x22662c6838f1131)))) (q (q (q (w 0xdf44bec0cb0771 0x137626e86be92ff 0x1f2235fc33f05fd 0x1b0a3e4c457055a) (w 0x32c3e4498184c2 0x214e0bb88528f93 0x126a4c1c1230d85 0x1e6c1dc498589d6)) (q (w 0x261e02a80e28f37 0x1ffa4c4c4fb0f3d 0x162c40e498b82b2 0x24179498d8a2e) (w 0x264619882f0931f 0x255a4c9c35b0609 0x9843de4995824a 0x265e21885d08f7b))) (q (q (w 0x20a24ccc565075d 0x147c4374829812e 0x26761aa84869337 0x10624cfc44308ed) (w 0x49423c49a1863e 0xcfc2a387cc9347 0x164c42949a58566 0x1f8626f87e090a7)) (q (w 0xbc24d3c22f0bd1 0xdcc2a149a9805a 0xf4c43649ab89f6 0x2072436c3890af2) (w 0x15c434a49ad8a3e 0x1a3e2ba868e8d2b 0x2632491c3891245 0x17f4422498d8be6))))) (q (q (q (q (w 0xa062c08280908b 0x2182433c4d310cd 0x134c47d49af89a6 0x2362c2808c9363) (w 0x2ea339c5770ce5 0x108433b40bb8b02 0x26ce26988e68cef 0x24920f1c12703c5)) (q (w 0x68400c49258266 0x16c004805c8033 0x2fc00580c080b7 0x2fe18f849280bb) (w 0x1d7201dc4130075 0xc42060c4d709b2 0x1fca249c3ff080e 0x28444f47f38912))) (q (q (w 0x25262188948913f 0x174c1cb85650945 0x2e414c84370ba2 0xebc016886a8947) (w 0x1eb41cb85d30aca 0x15e421b80b90532 0x26de42a86f2936b 0x61a4dcc4d30fe5)) (q (w 0x1f8a4ddc16b009e 0x17f448949bd8bea 0x16cc21287ac9227 0x270619885d2937f) (w 0xeea4e1c32f1351 0x12024e2c385018e 0x163c2b749c787ba 0xa5c2e949c98b62)))) (q (q (q (w 0x10b418c49cb89fa 0xd40b649cd883a 0x274606383b8939f 0xe6a3f2c2f90fc9) (w 0x54a4e9c413103e 0x11143a849d58342 0x4a436349d78896 0x26742404129823e)) (q (w 0x27662f887e2933b 0x276e2c6846107a1 0x27761b9842f0905 0x1a6a4efc3d312d5) (w 0x4cc0f449e18156 0x16ac22685dc83d3 0x32c22b879a93c7 0x32c22783b893cb))) (q (q (w 0x27a634382fe93cf 0xeba4f5c20b0eed 0x24aa2b4c5570ad2 0xc7c23b492b8196) (w 0x19b4350431f88f2 0x256a350c9a10cdb 0x21408949a1855a 0x33c1dc40838106)) (q (w 0x3be0778102819f 0x40e02b86150c51 0x44e32d865102d9 0x1a620b6c58313b1) (w 0x4e416e46998262 0x165406883ca93b3 0xcbc4e043cb8722 0x27b60a582209383)))))) (q (q (q (q (q (w 0x1b7a4cdc99b11a5 0x4124f7c0ab0146 0x13320ddc1bb0372 0x48c3c5417182e2) (w 0x65c0cd829c93e3 0x27ce064861a8337 0xf6a4fac1c70a25 0x8aa4fbc415015a)) (q (w 0x115c4be422b84de 0x27ee0a587e893f3 0xbfa4fec4db0991 0x38a4ffc68d0d06) (w 0x382500c84f0242 0x2ac06f4a038242 0x281e2c585e6940b 0x27a2504c2f70999))) (q (q (w 0x16942e049e98c4a 0x21e33080869417 0x20ee11a82f71075 0x234a267c593099e) (w 0x48c3ed48d38b16 0x277e1c489de941b 0x10a42bc8389120d 0x2576061895c941f)) (q (w 0x126a508c12305a5 0x1982509c1a70356 0x5a250ac26304da 0x1f5a50bc20b041a) (w 0xab44394a198812 0x287649689589437 0x170250fc1a705a9 0x25fa510c5a7080a)))) (q (q (q (w 0x4dc16a4a238876 0x289e10d82d4944b 0x2682514c5a50b85 0x2ac3e24a2b84e2) (w 0x28be0a5821c945b 0x281a022c045060d 0xa8c1df4a318576 0xa6014815e877f)) (q (w 0x1772519c20b0439 0x260a51ac4470a1a 0x7940c54a3784e2 0xbec4334a39828e) (w 0x9844c1416b82d6 0x38c02986229477 0x31c0668624947b 0x2906029861a947f))) (q (q (w 0x197a521c13712e1 0x274a522c2ab054e 0x10c448d49d386fa 0xddc29f4a478c1a) (w 0x292e2a284ba9493 0x1a5a526c3430f45 0x73425d4697881a 0x47c41941c98392)) (q (w 0x78c1b387a2949f 0x8ac2a787f894a3 0x13c06680de8ff3 0xdc01f818894a7) (w 0xb541398a4494ab 0x36450f815294af 0xeea06cc189030a 0x287e51f862505f6))))) (q (q (q (q (w 0x83c1268249059d 0xb84481839a841f 0x219c1a485148493 0xf9e1f38550849b) (w 0xedc28ac3490d75 0x1a9420b490388a6 0xeec1db8a3f07d2 0xdf41ce839f0646)) (q (w 0x189452a83ba8d4b 0x10142394a55947e 0x124c05f847a88e7 0xbe44f38310817f) (w 0x287c12480cb0776 0x170a124c37d0912 0xdc495449389de 0x1dbc1dd834713d2))) (q (q (w 0x2a41be82490196 0x27a2124c9f1013a 0x9244844a1f868e 0x1a741a3865c8493) (w 0xc8c1f484170d4a 0x105e1be839d073e 0x28fc312804f01bd 0xeec01f81868d3b)) (q (w 0x271a0c3c0cd009e 0x1a9609e860d0862 0x29662ea85a30bb9 0x237a4a4c6091291) (w 0x14c3f64a5b818e 0x32c1dd80df068e 0xe741cf83e90646 0x29764bf824906fa)))) (q (q (q (w 0x295431289d5030d 0xa64319464b8c96 0x1c7439287270afe 0x43a38fc71f0db6) (w 0x1c415282d10496 0x1542125c1df093e 0x83c12384b50b5e 0x92c16a82d301b2)) (q (w 0x18c431189e90c92 0x24ac33d804f00aa 0xc44209871f0246 0x27432583bb014a) (w 0xff41be82190152 0xd1c1f1844508ae 0x2974065897f0776 0x1a2a2d7c37d0492))) (q (q (w 0x12d40b4855111fe 0xb4c06c820f048e 0x1544f3824b05aa 0x192c091867b0c62) (w 0x13c4f486230c92 0x274054837d0776 0x115c38b892b0432 0xd1c52e82490b5e)) (q (w 0x25fc1be80cb0776 0x5c3f640d9846e 0x83e1dd80df068e 0xe7c191876f07d2) (w 0x1bca123c37d073a 0x16fc11140d981b2 0x92e4f0814b0493 0x12d624f8a5705a5))))))))) (q (q (q (q (q (q (q (q (w 0x52c2a8c26f0445 0x294c52d820e8b5f 0xe741cf832307d2 0x1abc279420f86fa) (w 0x88c1068a130d3a 0x27840a58491105e 0xe741cf83230e0a 0x1c121f4c20f06fa)) (q (w 0xe7410783e90496 0x83e4bf80d906fa 0x83c06c80ab0e09 0x239408480de81b3) (w 0x25fc06c80a900a6 0x9b40a7822281b3 0x36606c86f28213 0x271a0a7c2750925))) (q (q (w 0x5bc32d420f8bfa 0x92e0bc84ca82df 0x62a02fc01300bd 0x196a1f4c0130036) (w 0x9b411141e183c2 0x16b44524491828a 0x145c24589748927 0x101434644f389b6)) (q (w 0x79c0f046318826 0x1cb421886dc83c3 0x1a2e1348a328c97 0x1a7615282a90cb5) (w 0x1abe0f2827305a9 0xe741cf832311bd 0x1fb611b87148e3f 0x984150c2a11061)))) (q (q (q (w 0x1c72418c4f50f2e 0x2282452c6090c16 0x88a450c58f0576 0x13c213cc14504f2) (w 0x27f24e3c5c7064a 0x27562c5848b0a2e 0x27862c782bb0bd1 0x27f62f986090eb5)) (q (w 0x2782519c1a90315 0x295638a87030b62 0x295252bc5630949 0x17de38a87030bee) (w 0x295624584db0949 0x1c4a52dc17b01b1 0x142c2a045f78bee 0x297e11c80d894bb))) (q (q (w 0x1c0a530c2370e4d 0x23e438a4a6391f2 0x297c11e8a6294cb 0x258a531c37d01b2) (w 0x21d24b1c4e502aa 0x171a533c58f0f76 0xdc1dd4a6984e2 0x152410e4a6b8c4a)) (q (w 0x32c535892a94db 0x197a535c37d013a 0xc42537c26304da 0x29c622a8a6b94d6) (w 0x29c2539c0ab0e15 0x1e1c1cd801d05c2 0x237a538c37d14c6 0x29ac1a383bb019a))))) (q (q (q (q (w 0xdf41cd801d013a 0x237e5388a630f0e 0x196c31481e300ad 0xbec30d86151256) (w 0x27417b84dd0e1e 0x171c386827512de 0x29c446f832514d2 0xe6c00e85a914b6)) (q (w 0x297c531878706fa 0x171206cc44f01b2 0x8e437f439b94da 0x1c4a227ca5b01b2) (w 0xdf406c844f11f2 0x113e28f828881b3 0x127226ec6090905 0x1fc42e946298912))) (q (q (w 0x13f406e87fb0862 0x1c2c3dd80cb0246 0x23e43c3c2c10be6 0x163c1be85f30f66) (w 0x23e6212831891bf 0x1fc427e87b90ba6 0x17cc37187bb0a3a 0x111446f496f8582)) (q (w 0x10ec53180d914be 0x3661be8a5f14ca 0xe7a46fc11b01b9 0x25c4f84a6385c6) (w 0x13602680e094cb 0xc44054809d0c4a 0x1c0c22a80cb13e2 0x46409d813d0d96)))) (q (q (q (w 0x165c1d98395041e 0x1c2c1f183fd0876 0x105436c8413088a 0x17a2107ca5f01b2) (w 0x1c2c2fa85b10f0e 0x83c38985f70b1e 0x83e21d8a5f088a 0x484171803700ad)) (q (w 0x37412383bb01be 0xe7c318862b0196 0x29cc22a841386fa 0x102452d820f0432) (w 0x7e40ce45f781b2 0x25a43a9463183e2 0x1d641fe841705c6 0x25ea171c37d073e))) (q (q (w 0x29cc17186cb8196 0x83c10c80d9088a 0x298c20b42e38bee 0x2ac06582470826) (w 0x83c06c8a5b06fa 0x36622a82e308de 0x36405680cb11bd 0x228437840d9841e)) (q (w 0x8f4393420f8dfe 0x91e06c8a5b0e02 0x1c54171c0ab13e1 0x36606c824714be) (w 0x1792123c6bf08f1 0xd7c234441386b6 0x174a20bc7b3103a 0x169c1f641b18362)))))) (q (q (q (q (q (w 0x11562fe885c87db 0x14ea06cc0d912fd 0x11a6270851703f2 0x36215ac2b50339) (w 0xcfc18840d988ae 0x11e4447831f147e 0x17de22180d70152 0xad206cc0d912fd)) (q (w 0x46436142b58572 0x1bfe0e685128db3 0x1c4e2ef89f5059d 0x18243c3c36d0905) (w 0x13d42bb8a5691bf 0x210a4bdc8c709ca 0x98410f49f58b56 0x87c0d3815094af))) (q (q (w 0x29605286e8834f 0xeda160c2c112f1 0x17de1be876f0bee 0x1ffa4cbc605132d) (w 0x146c2644a5b82aa 0xdbc1ba831894bf 0x29ae290853e94c7 0x172e14485cb03e2)) (q (w 0x129a538c609118d 0xbc253ac4f509ca 0xac4c8432f865e 0x1682015c4ab094e) (w 0x25e22d0c5830bf6 0x7c3e24a7783ae 0x1f1633a84f0803f 0x37253cc61b0d39)))) (q (q (q (w 0x29f60558a7b8246 0x5423f2c2fb0fc9 0x29fe10f822104da 0x18ca540c7af0ba5) (w 0x105a541c4310fe2 0x297c0ce4a858f76 0x2a1e1b9831894bf 0x541114a8986da)) (q (w 0xb0616087b29517 0x23e2546c7f10ba1 0x19ac04648f98872 0x265e1498996951f) (w 0x16c42f3835f0f65 0x2a4e11d87029523 0x20da40cc1351031 0x4d44c34a958156))) (q (q (w 0x21660658858930f 0x265a13cc2790d6d 0x1ef434d46b78ae2 0x228c53b47bd8446) (w 0x1dbc21d87b3137a 0x181c055857106fa 0x1c9c2d88a950e3a 0x2a4c065823f10b2)) (q (w 0xada303c589047e 0x16cc2e8476f89fa 0x228e3d8898c8f67 0x265e4c6876f0f3d) (w 0x270253bc3ef0631 0xb440d82f10522 0x13d426d84a5094e 0x14ea40dc48b0aee))))) (q (q (q (q (w 0x19a428b898d0ede 0x20ae2bb882a8edf 0xd3a469c52511a5 0x215c142886f0d3e) (w 0x16c426880c109ea 0x13443b78736869f 0x1d941a786fc9527 0xa4415b88d2869f)) (q (w 0x288c45048d390de 0x181e30388590ed2 0xd3a38fc20d0e3d 0x135c0bd88591526) (w 0x83c380434f81b2 0x25fc21d834f0b7a 0x182c11e860710b2 0xd3e1fe8830841f))) (q (q (w 0x1a7a13cc1bf04f1 0x163c4cd46078ce6 0x83c38b46738576 0x11a627e8468841f) (w 0x1f4a450c4fd1175 0x22843cf47d387fa 0x25fe33e85d29143 0x158c2da86191501)) (q (w 0x27c41074a238ba2 0x13f40d6853a9503 0x83c17187049527 0x2a5e2d18842952b) (w 0x83a54cc2611341 0x14ac45d4a9b85c6 0x110c3e94a9d89fa 0x239e26a88e68fa7)))) (q (q (q (w 0xa6c54fc51f1175 0x29dc2f44aa18fe2 0x13ec45d87bb0a3a 0x16c43cf85d109fa) (w 0x1dfa53bc58f0be6 0x2a6c3884aa3815a 0x2a9610682209537 0x16d4553c6190339)) (q (w 0x27044d44aa98ac6 0x215c2b18811094e 0x138c27a86030ae2 0x23be26d88ee9023) (w 0x26a62b185a3151d 0x22ea547c22d0999 0xd9c23c45258a4a 0x15409980e29557))) (q (q (w 0x140421c85cc955b 0x2abe02780e08873 0x1ffa558c24f0539 0x8720d8c5030362) (w 0xfe41c947ff828a 0x8543fa825f0126 0xfe61e98a0e8127 0x45a3fac32311f9)) (q (w 0x13543f941178bea 0x128e2bf84a28fe7 0x29d247ec6091355 0x164c30c49ab8aee) (w 0x10e62bb84388c33 0x279a45fc1a5117d 0x17fc3b749e78706 0x283e2f98aa08edf))))))) (q (q (q (q (q (q (w 0x1fda29ac5351539 0x128c4da47f789aa 0x26d613e89f68947 0x1eba4fbc23b1529) (w 0x1fc42e885d30b6a 0x1fc60ab89aa8f5f 0x26ae2ad85670469 0x270429c851b0511)) (q (w 0x12940ae82f106e6 0x15ec26d848b11de 0x22ea29cc4f50c12 0x15ec53b844f889e) (w 0x3724e0c3eb0be6 0x17dc5404a75825a 0x27dc3ab87690886 0x17dc4e08a948bef))) (q (q (w 0x16d40da81ee8bef 0x1eb44df85d3072e 0x25c30482990862 0x29454a85f71502) (w 0x1c420dac9f71502 0x2a0405280ab1292 0x2960da89f70bee 0x2a6a0dac603124d)) (q (w 0x8e405241ef93ee 0x1aac37940a583de 0xe5e3e4820e83df 0x30437d84d30df9) (w 0x1eec4c689b68183 0xe5c39b45f787d6 0xb1412280d90bee 0x83e0528597041e)))) (q (q (q (w 0x2a4c26485570b9d 0x145c3dd822d09fa 0x164c2d885f3131a 0x263423487ba872f) (w 0x134c39844698be6 0x8d415185e28b9f 0x132c266856b0a16 0x1f341dc82f70186)) (q (w 0x18722fbc4430b26 0x12cc1db461d87fa 0x2a5411c820e8df7 0xa2444d819c841f) (w 0x173c39747578af6 0x158c2ab85d08f5b 0x25f6221897c9137 0x1b624dfc26f1341))) (q (q (w 0x1e6439646d984c2 0x1ef24e0c7330e52 0x124452247bd8296 0x13c552892f0c46) (w 0x31c06e449180a6 0x29de06680dc93ef 0x1a2435f83e5076d 0xf9406746bf8d0a)) (q (w 0xb42067c6890d7e 0x10dc36e46bf948a 0x18144e04a818ba2 0x9bc5404a938e5a) (w 0x10cc18c4a8184c2 0x8fc3814a958842 0x246e21b891a9537 0x6ba54ec8d30f25))))) (q (q (q (q (w 0x1e120d7c2dd03e6 0x7ce2bc85b10d82 0xb72360c27910dd 0x2a8614987af03ea) (w 0x27a2559c263093d 0x19f40f94ab58692 0x263442e87bb0876 0x136434d467d8b62)) (q (w 0x2ae64f88718956f 0xeea55dc9f10e2d 0x153c106877d143e 0x2af61078728943f) (w 0x6ba41bc8370e59 0x2afe30684290af2 0x2afc39785030569 0x52c13087a9109e))) (q (q (w 0x14c50f8221043e 0x183425880cb01be 0x6ba50fc70514a6 0xee414987730546) (w 0x46c22b86c90dae 0x1c0406580dd0242 0x10a42bc8a1f153a 0x2af441b83c10c1a)) (q (w 0x4dc3c543c19576 0x7460e8819c8d93 0x1b2639d86c90e31 0x1f54376478b841e) (w 0x288c1fe84370dc6 0x11a42c9826f106f 0x1c543e98a22943f 0xb423e9c5930e16)))) (q (q (q (w 0x20dc0968a7512ba 0x1f4c50f821f0412 0x1f4e23481730b26 0xff421b859d08ed) (w 0x1c743938a230886 0x11a43c585930fa6 0x1c9c3e585f68b3b 0x9844f887030e3a)) (q (w 0x16760b984690b3a 0x126a3c5c3fd1329 0x12bc41d47d3917e 0x1774151850b099a) (w 0x110c2fb85470ee6 0x5cc47b85478b26 0xf042ce89f10e3a 0x16742bc86c88b3b))) (q (q (w 0x10c436f459d841e 0x7cc29245f78852 0x1b2621485f51506 0x115c2858a090779) (w 0x1b6c364872713ca 0x1c6438180cb0d96 0xf040b9820f13e2 0x15e455c459d8b3a)) (q (w 0x197a2cec20f0b3a 0x1672364c26504e6 0xf0411e83c109c2 0x16762a488428783) (w 0x1dce0b984e10a8d 0xb5241bc20b043d 0x20ee13682230342 0x2a32469c8d3132d)))))) (q (q (q (q (q (w 0x23f247bc579086e 0x132428c83190c62 0x156c2b185b50b66 0x19ac267495d89c2) (w 0xc3c2b185670b46 0x1f2436d430f8b46 0x142c17b8170899f 0xa2c06589e5077a)) (q (w 0x15e44ae85d10536 0x5cc26784e10852 0x1c720b8c3c10146 0x115c0b8828b8f92) (w 0x133e0f5818a82e3 0x1eba335c2e90631 0x5c4122495d82ee 0x5c43e4871882e3))) (q (q (w 0x5c61228773041e 0x5c44cbc7c91149 0x5c43b9824482e3 0x174422b830e82e3) (w 0x1b74149843712ba 0xf0405181710af2 0xc641ee899c8ee7 0x3fc08283f70672)) (q (w 0x17dc09e8a470d4a 0x2ad219cc6df0526 0x152c2ee87cd030e 0x52c26c849b0a8a) (w 0x83c2de84eb0f1e 0x1e2c4bb46a58886 0x1cec11e86f50d4a 0xecc3b986df0672)))) (q (q (q (w 0x28c04b84b1041e 0x5c41e0809b014e 0x1dd415a81ae8673 0x6be14981050376) (w 0x1ed40d7813d07bd 0x246c2e88565075e 0x1d043748293086e 0x83c1d983390f42)) (q (w 0x5c41e080a3012e 0xce61bd83b88377 0x5c60b8860b0375 0xef43cd804f1569) (w 0x33455741bb81c2 0xd241c188b68d4b 0xef440c83b90f36 0x6bc4cc47738886))) (q (q (w 0x183409e8a470ba2 0x1c120d7c4370526 0x289c0c5417182e2 0x126616f84988f1f) (w 0x15c40da83d90e59 0x23dc36e479b82e2 0x28c2a389a902ee 0x1e6c30184df0886)) (q (w 0x27022a3c3c102e2 0x1f7c4be479b841e 0x180c26f879b0886 0x165c10785471016) (w 0x127a0b8c1710b0a 0x151e16a82d1054e 0x23da0b8c1710e09 0x16c421b81f30a4a))))) (q (q (q (q (w 0x13ec22e83188a4b 0x25b43cdc85d022e 0x1b8c3e6c5b10b16 0x1d6a3efc9fd0dda) (w 0x1f3439b480b8a4a 0xf0405187df1016 0x1ee23e6c17113fa 0x117418c87df941e)) (q (w 0x16c42c5885d022e 0x1f343a286df0e76 0x28c0b8820f13fa 0xcfc31047cd8782) (w 0x38423c831f006e 0x4942eb89e7132a 0x18861d989d70196 0x263423482bb0489))) (q (q (w 0xf0405385bd0c42 0x5c439b43c18f9a 0x11a426f839688d3 0x17d43cd43c18782) (w 0x16c4107870712da 0xf040b887150b16 0x1c1c0f988ba88d3 0x1c5428b85f3041e)) (q (w 0x1c2c3c581710782 0x19f20b8c3c108d2 0x12841d743c18256 0x128636286d688d3) (w 0x1ef4353809710fd 0x20a411145f58af2 0x25aa310c14b0d4e 0x1674517478b85e6)))) (q (q (q (w 0x1e6e2bb88ee8b3b 0x1f36111820d1195 0x1ed2405c2bb1335 0x37436d80970672) (w 0x163c20b43398d96 0x22bc21084fd056e 0x15e41d986730f26 0x49419c467388de)) (q (w 0xce633984450196 0x76a1acc3590609 0x1b2c37447938a42 0x20a6065890c8f6b) (w 0x21fe23783b307bd 0x123414e82511391 0x10841c5896903e6 0x232e28e88ba84a3))) (q (q (w 0x105a020c04100d9 0x1b62bc898d04a2 0x66c0368a9512f1 0x160c23783b3141e) (w 0x2a12128c5790b62 0x1a542e884fd0842 0x11bc2bc83b304a2 0x14fa128c5830b62)) (q (w 0xa72477c4fd035a 0x93c477829d941e 0x5b41aa85831522 0x1b20b6c2510a3a) (w 0x108428f85d111ee 0x16c42bc8417103a 0x9461aa88ee80db 0x247220bc5010631)))))))) (q (q (q (q (q (q (q (w 0x19aa47bc579086e 0x2476463897b0b66 0x13ac1d782df0d45 0xae455046a38aca) (w 0x1b2c36b813d0f5e 0x22f215cc4290af2 0x28bc2b2854d130a 0x52c21485790bea)) (q (w 0x1ea435185d08beb 0x1ef404b85f504c2 0x1cbc2fac4290af2 0x2a1a36bc6ab0d47) (w 0xb6c243899d0cee 0x1b2c37142db8852 0x25de38584f51236 0x15e41d780971061))) (q (q (w 0x237c1af853e9063 0xa41d7435f86da 0x14844374029895a 0xa1434f836d0a7e) (w 0x21bc34f8a6a92f7 0x1eec0364285850a 0xecc0f9897d8b1e 0x22ec12887e2930b)) (q (w 0xa72128c51d0b1e 0x217214ec3fb04a6 0x25a439b43fb88ba 0x113a4cac4291177) (w 0x232c18c444f87d6 0xfac22781910842 0x2a7c3ab4191900e 0x1cdc227c4291396)))) (q (q (q (w 0x25f412881929337 0x2a5448e497d8af2 0x18c44a7819c933b 0x13d42b185b514b6) (w 0x13ec18c463189ca 0x18cc1c5829c929f 0xc6421481f30af2 0xeba14ec737100e)) (q (w 0xd8c07c8309131e 0x237c4bc81d51562 0x118c2af858b0bd6 0x18cc08b851d03e6) (w 0xc4c21485790b62 0xebe1d9873706da 0x7541b180410611 0x118c2f588df0282))) (q (q (w 0x14841b683170626 0x138439b89cb0eae 0x1d5c0f885210a82 0x128c4e5836d0766) (w 0x1e2a020c429075e 0x7562148579120e 0x2f21b1c6311239 0x4b426143af8116)) (q (w 0x13ec2b281d48987 0xb6c2afc7a90ba2 0x25b216dc4290af2 0x126446145358a6a) (w 0x122453284290f02 0x17d437e449987b2 0x15e41ec81b50932 0x105c4a2896a836b))))) (q (q (q (q (w 0x105e21485790cd6 0x206a24cc9cb0ead 0xc9417245398a72 0x18c633986f88beb) (w 0x15e446986730ea9 0x9843e68a2e8c67 0xc9427588af0f03 0x52c0b587f30936)) (q (w 0x1d4a3c5c20f0912 0x18c4319878b0ce6 0x18c62bc88d3136e 0x19cc319c1910e15) (w 0x1e7a318c7170c62 0x26cc19284eb0f02 0x83c0a5816b1372 0x1e062bc872f0de6))) (q (q (w 0x9bc2e884370dcd 0x15e437e8a2f04c2 0xc64128879e8f17 0x126c1c584eb1037) (w 0x52c104854d1392 0x12344db86fd0f16 0x123640385b10af2 0x22821e0c3c10df1)) (q (w 0x188a37cc57904c2 0x83400e849f030e 0x1a9c111854f0416 0xf0426c814b145e) (w 0x145c15186f9059e 0x18c43c0848d131a 0x149409886e4859f 0xb3c3a9875d0cfa)))) (q (q (q (w 0x2182167c6310f02 0xb540be81dd14ba 0x1744275826111ce 0x11dc1b283fd0f0a) (w 0x15e4222812b11d6 0x13a437984d30b62 0xb3c2cb86330962 0x147c3ab43c18c62)) (q (w 0x2634274870f0a82 0xb4416a82a303ba 0xff40f985d104c2 0x4ac475847706ca) (w 0x16c42cb8579088a 0x18c416786330782 0x19dc548831883e7 0x163c1f583df0f76))) (q (q (w 0x201c16781f30e1a 0xb920f9c5970766 0x18bc33c87bd07d2 0x11dc43e865d07fa) (w 0x246c36e811f111a 0x122410785bd0e2e 0x26cc19284eb09a6 0x1bcc39b89b90296)) (q (w 0x1d92167c3b313ae 0x5c439843c182e2 0x7cc39682cf0432 0x21f446042cf8e5e) (w 0x4ac47587dd0f7e 0x1bcc0a589b3055a 0x16f439b848909a6 0x123410c83c0891b)))))) (q (q (q (q (q (w 0x268418787a68783 0x15e4250843712ba 0x2a02187c6fd0886 0x15e42ce88430b46) (w 0x7cc24683c1061e 0xb3e397872d059e 0x1c12187c7ed0e4d 0x123616783c19212)) (q (w 0x12d2250c1df05a5 0x28fa25ac88d0d12 0x269425a40a18142 0x4c418f84b588f2) (w 0x128c22188d50dba 0x7cc37987050e6e 0x1d6a167c48d059e 0x123416784e98f92))) (q (q (w 0x1b2416a41f383e6 0x22dc0288624859f 0x38c4fb8a770622 0x11e418f888d0146) (w 0x19cc381448d8886 0x2844c3430f861e 0x14960be89ae8143 0x22dc3d1827303d1)) (q (w 0x14c51c41e9934a 0x16764fa86a084e7 0x11e418f888d03d1 0x2a520f4c44311aa) (w 0xecc0c8898512fa 0x227c4fb8a3c8323 0xb3e24f82ce8c5f 0x40b580cd0375)))) (q (q (q (w 0x2354167862f000a 0x176c292877a8003 0x122416a82d1054e 0xed40bf8866800b) (w 0x13ac06e80e31366 0x98436485d3113e 0x1134229816b000a 0xaac25040018002)) (q (w 0x22ec1fe8956800b 0x165c43f833882d7 0x6ec08f86ec8377 0xc3c0b588bb086e) (w 0x29842bc881a823f 0x1084219811f09ea 0xb6429f411f9176 0xdc4094847882d7))) (q (q (w 0x1c5c48d816b06ca 0x159427a88310cd6 0x177428587970b66 0x47c22188c70b46) (w 0x1e5c14687048253 0x2a52094c1290e2e 0x181c29f416b850a 0x215c2d185dd0a16)) (q (w 0xf0c22184f502d6 0xa1418c416b886e 0x11d41b2816a8377 0x110c09483fd08ee) (w 0x1cda08fc1f3023e 0x1e5c13089691342 0x47e0f9811f0c3a 0x47c0f9823712ed))))) (q (q (q (q (w 0x1e7c1288a948253 0x7cc27a857912d2 0x7de0fb819c82d7 0x1d6c09488430e39) (w 0x231c2d1811f02d6 0x4744c0425183e6 0x94421b86e30e3a 0x47c0b5875b0252)) (q (w 0x94454b885684a3 0x4a438e816b0eb6 0xc6208fc1f3023e 0x237408f41298842) (w 0x22b4497416b88de 0x1c0430881e90556 0x7a609883b30be6 0x7ce0b5846f023e))) (q (q (w 0x11dc23c89a50b39 0x1c0410785bd063e 0x11bc08f85f30c22 0x7cc0b5812b0766) (w 0x7ce336841882d7 0xc443b980a1116d 0x223418f8479134a 0x7ca050c443025e)) (q (w 0x11dc23c89a513ce 0x284221820f063e 0x47c0b585bd1202 0x1a9a050c12508de) (w 0x4be0a58a2f0f9a 0xe8a0b5c0531111 0x269423c425180a6 0x110c46a84b4850b)))) (q (q (q (w 0x110c142428d8262 0xc3e37f85dc859f 0xedc1dc803d13fd 0x6de0db819c8673) (w 0xa341d1c5f30e6d 0x11bc08f81e9063e 0x110c1d141e98142 0x11bc08f81e9051b)) (q (w 0x7cc142873683d3 0x279c18f820f0b7a 0x11bc08f85f308ee 0x11bc08f828d03d2) (w 0x178a050c0a10256 0x182c49d41e98562 0xa3611c8704850b 0x2821d1c43712d1))) (q (q (w 0xbe435043b58472 0xc7c36589e70bae 0x16f4107847908ee 0x1c0c11e80a08787) (w 0x8f439044198786 0x28620c81710142 0x9844ad82a300d9 0x15e41d985f30302)) (q (w 0xff42c782c508de 0x1c5220cc0a108ee 0x28420c83c30f92 0x278c15585128787) (w 0x123435c86a10f7e 0x10643b282cf019e 0x11dc18f83c30e1e 0x83c2de80a108f2))))))) (q (q (q (q (q (q (w 0x4941da844502e2 0x14741aa87e28143 0x215c54a855d0b96 0x17cc2d887f112d2) (w 0x54430a8642819f 0x20ec111820d019a 0x9bc051821f01ba 0xed654580e286ab)) (q (w 0xd5613780a306aa 0xf0e30486a30de5 0x28408f899713f9 0x1bc415c86ee823f) (w 0x1b5c38242b98c12 0xae608f82b90c12 0xba4335836d0375 0x18242bc82910052))) (q (q (w 0x15942b1896509ea 0x1c5c2148a710b66 0x6ee484811f0572 0x47c4db83c30e09) (w 0x29c454b89948573 0x47c21482b90787 0x6fc00042b98376 0x1cbc36e8499025a)) (q (w 0x10a4379899b0e62 0xae430484a30376 0x6ec1e189b7023e 0x1fa000c11f0852) (w 0x8f4000407f86ba 0x6443ad41bb8e2e 0x64605082c513fa 0x64215cc09b13ed)))) (q (q (q (w 0x8e414e41918f92 0x64430482c50082 0x6ec3e480010376 0x33417d83bc8083) (w 0x6ee1c289d08323 0x29c214ec12d06a9 0xbee304842906c6 0x804142894b1339)) (q (w 0x1c7427284f5114a 0xe8c37142858142 0x5ec142848f053a 0xa1405084e90142) (w 0xa74067870a853b 0x28414284e90142 0x5c4000804105f6 0x411c811e8003))) (q (q (w 0x28648480008083 0x1f2402086091335 0x1cca000c0010142 0x28600080419026) (w 0x5b403687b10d29 0x2682036c5830766 0x29c31180cf94de 0x1ebc3de81bf0136)) (q (w 0x15e426186dd086e 0x6fc067411f89aa 0x1b7431184370f5e 0x1cb42bc80a30136) (w 0x29bc35f40cf8e6e 0x2a940ef81e50c46 0x47c02980cf0922 0x1cb439b81370296))))) (q (q (q (q (w 0x1ccc162806d0d4a 0x1cc439681370002 0x180c050872f0de6 0x1b638280010e66) (w 0x135416d81b50e2d 0x1cbc379860507b2 0x1b400087330e62 0x8ec399406d8e0a)) (q (w 0x672036c06d0002 0x16e430c84c71006 0x19a450385630b6e 0x28615d85ff0a2e) (w 0x33e2ca8461134d 0xf1a08fc3d70b41 0x21c20b6c38907a6 0x184c49441b58a32))) (q (q (w 0xa762ac83c6850b 0x25c2085c10b0689 0x1f2c1ce42fb855a 0x3b21aac261068b) (w 0xd8e047825301ea 0x3b41e4800d060d 0xc1a1d1c25306c6 0x154c50e43c3925a)) (q (w 0x1d421d1c3a30ba2 0x18640ce43c98d86 0x14dc1e3892d060e 0x17442e9855309fa) (w 0x1f0407480f51136 0x11fc2408317071e 0x1caa07ac41d0b66 0x50407a8419841e)))) (q (q (q (w 0x107423f83770902 0x14bc11884c881eb 0xd8c44d85d30a6e 0x1f041d1859112be) (w 0x11fc2d98317071e 0x1cac20e8481027a 0x1ca207ac20f01ea 0x1caa07ac0f50cee)) (q (w 0x3d4394800107a6 0xe8e538874886c7 0x1b32219c6cb0dbd 0x8d2226c1230242) (w 0x34c1c3448d8092 0xbbc0b0802f001e 0x96c03585d10aee 0x3b40cc825704a6))) (q (q (w 0xe3c2ca85b3062a 0xad401c819c805f 0xe414888ce8073 0x3ac04883d1060e) (w 0x16c017800d011e 0x4f402e823d005f 0x10743ce8317027e 0xe3c2d985950f82)) (q (w 0x183422d80f507a6 0x165418b802e8073 0x16cc3ce805d071e 0x3d41e987c1122a) (w 0x183411e845b083a 0x13f415a82dc805f 0xa4c52380e90d3e 0xe430687c1005e)))))) (q (q (q (q (q (w 0x1c1c1078708805f 0x1d3405287a08073 0x4219803880b7 0x11744f0405d841e) (w 0x174413086c080d7 0x13c3de87490aee 0x1e7438480a301c6 0x24626c83a2811f)) (q (w 0x1d34048811b011d 0x1bdc2d9841d047e 0x1b84017860d047a 0x1ed4388408f805e) (w 0x1834047879d047e 0x23c02e85b3083a 0x16cc017841d0f3a 0x2adc37b408f8c1a))) (q (q (w 0x83c3a4823d0156 0x16c3ce803909d6 0xa4c2e885770d6e 0x291c2d988f7083a) (w 0x246306802f011e 0x30437a80970d35 0xfdc0b8823d01fe 0x2441b187390e7a)) (q (w 0x13ac01c857700b6 0x291c09e88f70ba2 0xbc04786b70526 0x18342d9841d0f3a) (w 0x13ac52386de805f 0x52c3de89b30146 0x1e740b880390e7e 0x426c83b30c1a)))) (q (q (q (w 0xecc10c805c8073 0x2a6c000871080b7 0x8fc3a0408f8e0e 0xe4218805a8123) (w 0x1b437a873d0122 0xb1411b8171011e 0x13d44bd4039847a 0xe44e6860d10ae)) (q (w 0xe63068039118e 0xa416c835f0cd5 0x8f401782910b92 0x183411b85630aaa) (w 0x10a44b285650852 0x13d4523805c8053 0xecc11b80290122 0x291c02d40298072))) (q (q (w 0x2440a589b309d6 0x8f437a873d0e7e 0xa411b808f02e2 0x8dc0b8806d058a) (w 0x23a014c23d0052 0xb1409e86e91052 0x8fc00080290232 0x1740484039846e)) (q (w 0xa409e82370766 0xf4c16d40298072 0x6bc37040398c1a 0x1ef42bc80970146) (w 0x1bdc3a4874d09b2 0x183421480390e12 0x117c46f4039847e 0x8dc01c872880b7))))) (q (q (q (q (w 0x117c31d40398052 0xe241e983f9082e 0x1834017872b0b2a 0x8f401480390e52) (w 0x1cca01cc4190053 0x5a40c4405d847e 0x1fec4fd870480db 0xa411b86f30e5e)) (q (w 0x23e21883fd047a 0x8dc3fd87bd0e09 0x17401481ef011e 0x1bcc397860d047a) (w 0x1ee418c4091847a 0xa4c09e802f00b6 0x183401c808f0122 0x1404017831880b7))) (q (q (w 0x8c034408f948e 0xf44459810101fe 0x117c241836f06a6 0x140c2b285b5011e) (w 0x291c09e85d10a02 0x1654017860d0526 0x1bca011c5770072 0x464034c0e3109e)) (q (w 0xb7c150408f827e 0x13d42e98261145a 0x8dc011860d0ff6 0x8dc382802900b6) (w 0x24611b87048047 0x46c09081fb0d8d 0x6240b38235042a 0x213a052c1dd01c6)))) (q (q (q (w 0x98416e80a5040a 0x2961ce854f043e 0x30c06e811b0db9 0xdbc03f83d08183) (w 0x12c16b831908be 0xe741bd80e300d2 0x18342ca80c1014a 0xbc21680910de6)) (q (w 0x10c43fd83fd0072 0xa411e82370046 0xbc08d864a805f 0x26da017c02308de) (w 0xba01cc60d0a72 0x10c43fd8039011e 0xe5402d82370046 0x8e014805d047a))) (q (q (w 0x2ada014c0551405 0x16344de402f89d6 0x12e22d80f48073 0x221a02dc5530539) (w 0xc044ba405d8ab6 0xd642f540698a46 0x37203fc5fd09e6 0x208a009c0e10026)) (q (w 0x1244ea408f83ca 0x109c1d3404989e6 0x2962be83190cd6 0x2202060c27b0ffd) (w 0xe841ce8033002e 0x12f2074c0dd01c6 0x26c40708035006e 0x160405c835081d7)))))))))) (q (q (q (q (w 0x3fe515874481db 0x1cea080c133101d 0x61208dc20f0002 0x4860a388e7034a) (w 0xe2099c4f50f35 0x7450b403988c2 0x16c42f98856803b 0x5861c0839c828f)) (q (w 0xc1c0b64169813e 0x7ee18383d0835f 0x141a10ac353060d 0x116c0d7425388c2) (w 0x10ac07641af862e 0xd6c15d85ea81db 0x95e3008461060e 0x188a12dc03501bd))) (q (q (w 0x24b204ec09d0152 0x116c496429d88be 0x14242be84688543 0x170a16bc5410a7e) (w 0x79e13f81e71466 0x72624481c910a1 0x1e6213fc423145d 0xc0442342d98c1e)) (q (w 0x106c18c42db8b22 0x24d21a8c42705df 0x69416a4359884e 0x9f411141a58356) (w 0x1340f643638146 0x195c3118665019a 0xb5416881c30cbe 0xdbe09182d4809b)))) (w 0x11ec23b834106d5 0x6d7 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102516093015),(2,571992889958408224),(3,1026920227353051177),(9,2147663877),(12,563007134804353069),(14,255036504018761268568699232277),(15,3136216737647807332357),(17,16980385985),(20,2751643665),(21,73753035317191154599231637),(23,8744301682022133604372),(28,1148557009174143191),(29,68725181653069),(32,983104),(33,13825794191),(34,126457663250575),(36,140203236565127),(37,9445872500154771898583),(38,1764730585858829741031511661101060),(45,1103503968993730758),(46,1130522268155822230),(47,468396903785209861),(49,71333560125763489279221905),(52,9408884439714182652111),(53,9445881521098324664513),(54,2109625631959061982451267304226820),(55,4021840617514677665836),(61,68725651152941),(63,631421359645238220712350040198),(65,423372451980943379),(67,4095636594410358423596),(70,9187550532977523703905),(71,562985690569449504),(72,1581108),(73,5071206585475893846513996392792251),(74,66196437058138960729112723),(78,222656809050118),(80,1148553160480841921),(82,69219305189674169868632270),(93,8117540287063797440645),(95,1010190507854859483463891394592),(96,562979093835259945),(103,9445881521098324631703),(106,14362534021),(108,66527433515093),(115,9003056068993060544676),(116,3394583758416938008596),(117,36573843430036157654892551),(118,1013428127954018461),(119,544759510679549845812714553484),(122,9445872500154973249752),(127,76774611528019490816663605),(128,35738154770449),(129,1475820599486753849348),(132,454899300049461268),(133,6375858196),(134,69826370846779),(136,1837521980657090636),(137,2140029502325107515398),(139,1148557009711014095),(141,1139533859148005463),(143,9408961008055076266199),(144,3837386693621563334694),(148,1139532216055480524),(151,257522056647699677509469937670),(153,139103724937380),(163,140204712960188),(166,35737349513248),(167,563017030409134125),(176,50583239294995),(180,50583239565331),(181,22542136090629),(182,9076811516241478590662),(183,3763397025106856566790),(184,139103724535895),(192,1148557009576755388),(193,436900846203305999),(195,3837314625581896466439),(200,56631157776391),(201,9445881522748866920621),(202,37478951172067865758367772),(205,864795044384989340),(210,59927746158624),(211,722987208043732520057752944644),(215,74357424422003927749927046),(216,77380587552798587014054061),(218,9076843046387611984070),(219,103916332499085),(221,6308945939),(226,544759510679549845812714504325),(228,3837386693622905561120),(229,88859885128367218314510342),(232,105015844151468),(233,1153058409375523029),(234,76472970819351584565772492),(240,1783457341564592145),(241,4362461201),(243,309521885895968766771362668552),(244,69826371108911),(247,125355600846953),(249,37480131907821365579317276),(251,102266461061265),(253,609136020754357694537386868870),(263,16979255381),(265,7748447747163028619411),(266,126457864577158),(277,382841706011574301),(291,98531217871284160153518086),(292,4612176961917619044372),(293,9076843046387410583687),(294,906210194384828244073138995238),(296,29139809861637),(297,9408947486809692741782),(299,77077507516134643295854726),(301,21441953300487),(302,9076897086833086128283),(309,68725651234845),(313,3837377666631099293701),(316,52892718456142193724915718),(319,4612140932571314167849),(320,8117535783463230546077),(321,106115557081245),(322,8302034753246813757597),(323,103915996954781),(324,139100905971886),(325,1008911878170869847),(326,1384500),(334,74357239914028594649227399),(335,1135012671898681500),(336,74357239927539943622721671),(345,572024229395554336),(346,12953575596),(347,140200686117036),(348,47832312840211),(352,633902378470293669818421461212),(358,8560320698775009263749),(359,572010484829118496),(363,348491019236666455105923660003776956563604),(364,1121531562716569813),(365,8523409190731657134287),(369,47834460594229),(375,1013431426489106636),(381,572025876515299360),(391,110621398517228527652814911),(392,224306412503116),(398,121504558489632),(399,53332622811168),(406,1153052362061488304),(407,121510263562372),(410,68914527372429977790414868),(412,30831076793430702073430092),(418,414377898989232148),(421,38387453479846891496267846),(423,77380587539269637263237140),(424,123709890928846),(426,851230912812589076),(428,9445746394417000456352),(431,633901773380081959710890524832),(433,68723033800733),(437,12396648917279309037584),(439,4362567728),(459,140204712984807),(461,563000534983155748),(468,990910679573102740),(470,73752518749803148616515732),(471,810733704968315012),(472,9261364524272049627284),(474,270245116848013317),(479,105011884302433),(480,524340),(481,609136020754362200886062203079),(482,14966907031),(484,9371909807048072069152),(485,122060287959187),(486,9076770979996205965462),(487,32988906012701),(493,563000534983155732),(499,441403896880578610),(500,468400752277233669),(501,140204712566957),(502,4612109407376003186714),(506,74357940935341591244529842),(508,1139534415213011077),(509,9445881521098727366875),(513,572025876515348512),(519,563003286044188704),(521,77380661420849020725223623),(529,68725651243059),(540,9445872513899338244253),(542,563003285842878496),(543,1783495277937418316),(550,12886081569),(551,9445881522747592057013),(554,1148555359436939486),(565,1144037465621381325),(568,68723839295520),(569,68725584339004),(578,9445746394417134690464),(582,9076694405056497369223),(585,8523595835),(591,1819489987478298665),(596,1062977070777794724),(599,1071984270166614182),(607,633902378359595183829352505478),(608,17249017920),(614,1071984270166769830),(615,3837215523849770246152),(622,9335065933273747816608),(633,140203236565190),(647,38387490413869084560539692),(650,572025878461669447),(666,1148557008838598869),(675,14905541204448148529184),(680,292763115253374996),(687,5192923329947593756170463433367740),(688,1153061708313116883),(692,1022438075987951764),(724,68725651284027),(727,3726535066004918345748),(743,126451958227045),(745,1153060608667254972),(747,6510272582),(757,1153061708313116862),(758,69827377684542),(762,1459226208289464324),(763,1139534415614607388),(778,213856219611140),(779,9003002017000365522965),(780,127558852821167),(781,218254266122244),(783,213858904293420),(784,544758907138607916221928480809),(785,222652312633348),(786,224851335888900),(787,140204712902837),(788,468430992873914404),(789,3252489),(790,9408947493957323702462),(794,3318031),(796,9003002018100078477460),(798,3318037),(799,292768064599228445),(800,3318043),(802,3219749),(803,3252517),(806,50583642480708),(808,3252519),(810,69826371108929),(811,216057927548972),(812,2324523968508660645906),(813,217707194990636),(815,222105241501740),(816,224854020571180),(817,14314894102872073764880),(819,1148553159809441964),(820,140203236270257),(821,1031444175731146949),(823,73752887684684622807072900),(824,25389360799403214108672004),(826,200664764760108),(829,218258762702880),(831,3318085),(833,3252551),(834,3318087),(836,222657145061452),(837,68723436593188),(838,217709342736460),(839,1121517267924459668),(840,1148554809748152533),(841,3318097),(843,563003284902903825),(844,563003286044024861),(845,3984965149811403989012),(846,217707664891948),(850,47831507533831),(851,3837377668281373466665),(853,125352446599209),(855,292758717542432797),(856,18135842856281024290144260),(861,69827377872990),(862,1044962122311188646),(865,69823350931488),(866,69823350874141),(869,5838905373),(876,103914654392385),(893,4095650118955552137298),(905,906210496653136089734894305340),(911,247613700556247612757293187076),(950,69827377741886),(951,1148557008771539137),(952,9408974512256620175567),(954,108313439240333),(955,46733271146546),(956,9408812373322977894598),(958,51682885394454),(959,454896551270359060),(961,1148557009912430812),(963,9445746397716005118112),(964,9408852906269715611798),(966,69827377725500),(967,257511175171498902040569094152),(968,495453140528439366),(969,7637807827213723418766),(970,201766424133708),(971,1153060608197492924),(972,9445854497302006997205),(975,9445881522748867313852),(976,139104663568468),(977,3320765255823988736044),(978,117107988676660),(980,9445872506202488479932),(981,9445746397716005191887),(982,126459139006569),(983,9445872510600199127197),(985,9445872510600199495868),(987,1153060607593390268),(988,1153060606586618013),(989,17114325164),(990,633901772789241148365995319316),(991,69825498669118),(993,77380587521269540660576461),(994,4021840609816753848364),(995,9445881521099733713071),(996,8523538497),(999,17249017980),(1000,1139547610493419735),(1001,2515276312909971341079932716826660),(1002,572010485164728385),(1003,563000536660975669),(1004,1148554810553598168),(1005,69823350833184),(1007,1153061709319610525),(1008,140204444541154),(1010,31133160660864922755940356),(1011,2140029502323630850052),(1012,414377898519330836),(1013,9002970490152766119957),(1015,554002134774620196),(1017,463926291520200745),(1018,418872699906048006),(1019,3800484171886811750438),(1020,436895897461628957),(1021,98966516178965),(1022,572025878327337013),(1024,9003056068993060806852),(1026,1153052362061512877),(1027,1153061709319676109),(1028,140204578291884),(1029,1148557009710751933),(1030,604181237950603217833564741682),(1032,1139547610292060348),(1033,2039872),(1034,69825498677280),(1035,2039860),(1036,53329065590801),(1038,9445881522749001547966),(1039,563017029805252677),(1040,563009333223923732),(1042,563003285440069692),(1043,141303955308668),(1045,1139538264443338916),(1046,382843355278901268),(1047,46732801359908),(1049,436900846605959197),(1050,68725987065885),(1051,32989308690452),(1052,1153061708783009985),(1053,292763115857379348),(1054,69827176415297),(1055,9002984003701568995476),(1056,68723839205405),(1058,1148541614803321039),(1060,9076811514592278274246),(1061,14429642884),(1062,1148555359034204353),(1063,9664012297),(1065,1071984270167023791),(1066,126451958226985),(1067,1153060609606852796),(1068,8523538517),(1069,9445881518900173889726),(1070,1153061709118496990),(1071,9408852906269715513494),(1073,74357940935336641697374386),(1074,572025877857574941),(1075,544992186539229222),(1076,69827377684545),(1077,130307430326404),(1078,1139534415213011092),(1079,139101174472878),(1081,69827377872958),(1082,9445881518899099844780),(1083,138548934615101),(1084,9261364533069014925476),(1085,9445872506201682968733),(1086,3837386691975785865248),(1089,53332018438152),(1090,4021840609817492029444),(1093,53332488708128),(1095,572010485097603104),(1096,9445881522747390746814),(1097,53332421550112),(1098,269901155104287026273338302525),(1099,5704515603),(1100,1148538315999994054),(1101,1153060608063275196),(1102,9335025395928627847325),(1103,222653050953734),(1105,140204713025767),(1107,2751725575),(1108,563017030878896181),(1109,69827176046639),(1110,69825296998447),(1112,131407076188294),(1114,9999482888),(1115,405368501919383568),(1116,436900846606229533),(1118,9335178535360133865692),(1119,4575283464424686755886),(1122,2361444477154332344336),(1123,1153060609606852828),(1124,9445777926760882086064),(1125,1153061709319626924),(1126,1148557009711120606),(1127,1153060607593250989),(1128,6510329948),(1130,69825297129531),(1131,1148557008100319422),(1132,468430990793400358),(1133,609136020532996765652402487430),(1136,468430992672219143),(1137,468430992873758767),(1138,46731995906053),(1140,9003056068993060610221),(1142,76473560916982666328572052),(1143,9445872507300859060397),(1144,9445881511203122577584),(1145,486445941273698372),(1146,9076770979996407218326),(1147,9445872513898264404125),(1148,139103053660317),(1149,468430992873545735),(1150,1139538264174731440),(1151,563000535318634528),(1152,141295700901952),(1153,572025877991931983),(1154,1153061707843354814),(1155,9003002018649834406021),(1157,9187469459386929922181),(1158,29139205857302),(1159,9187491980684071469264),(1160,1153061707239112879),(1161,9408852909568585629841),(1163,9445881514501254799550),(1164,1153061707440578750),(1165,9445872506201683009693),(1167,9335178530960543547549),(1168,9335065929974743187604),(1169,1121518367436087446),(1170,35738288988177),(1171,1153058410180960472),(1173,5839003656),(1174,9076798002144061571207),(1175,53330676531248),(1176,1121518367436087431),(1177,1121530463204942039),(1179,139104127328388),(1180,1130525566757953671),(1182,77380661308244735987212496),(1183,9003002018649833898131),(1184,9445804952206936891567),(1185,74357129233564152391417988),(1187,9076798003793396162695),(1188,1139536614907093149),(1190,1062977070777794597),(1191,139104127500494),(1192,1117020816129425449),(1193,436884902144081949),(1194,9445881511201579065520),(1196,609136020754362200886062203014),(1197,53330676531260),(1200,1148557008301646017),(1201,125907236135081),(1202,1139536614907412668),(1203,968378385436033174),(1204,140204712960220),(1207,77078356129417375983075356),(1209,47834460635158),(1215,77380587570790436877090848),(1217,8523358268),(1219,53329065574417),(1220,9445881522748867059900),(1221,9335097462319832539309),(1222,140204712976574),(1224,130306356584580),(1225,131406002446470),(1228,9261364524271848161428),(1231,572010485164728352),(1232,69825498456124),(1233,6510329936),(1237,138001461330070),(1238,9445881522749001154735),(1239,544996034964398118),(1240,544992186538844167),(1241,544994935452770340),(1242,68725181423645),(1243,126455112474729),(1245,468430988847120391),(1247,572010483352510493),(1249,121510263562405),(1250,5839044627),(1251,110016861721360227189096492),(1254,139103322218702),(1255,1324083581899038729),(1257,563017029469773901),(1260,77378373754336014173970577),(1261,9408852905719624155286),(1262,9445746397714998100125),(1263,1139534415213011140),(1264,1153061709118423233),(1265,69826371084375),(1266,8523726935),(1267,745559),(1268,3763487110841554223108),(1269,46733271195701),(1270,454892702778335252),(1271,116558701961237),(1272,5839003668),(1273,218254601764868),(1275,47830903455763),(1276,8523538514),(1280,79167588827153),(1282,46732801130504),(1283,9445881521099197178046),(1285,69827377856604),(1286,8523358256),(1287,140204712632477),(1288,4362584112),(1289,468429893160902701),(1290,1842007985816510510),(1291,31131795439656287464644612),(1292,563003285440045109),(1293,69827377872961),(1296,68726725238869),(1298,53330676514864),(1300,69827377856572),(1301,572025878662881333),(1302,46733808074805),(1303,454896551270432809),(1304,9445881521099197178049),(1306,572024229798355023),(1307,69827377504309),(1309,12684615745),(1312,1787951593262489606),(1313,563003284097843253),(1314,1819524072808636460),(1316,9445804952208077619345),(1317,554003234286264358),(1318,33551012273072582468943916),(1319,53332622876701),(1320,240187571441019951737509085201),(1322,1099008066954502340),(1323,103907406004244),(1324,626471413061253009550160543838),(1327,74357498236005666696560806),(1329,123709689569425),(1331,140754602934444),(1332,563009333223759925),(1334,67623992074276),(1335,1819489987679658030),(1336,1139548160047980764),(1337,1008905279020638229),(1340,2398360480549229871108),(1341,4362256404),(1342,46733606690838),(1343,722987208486467894123423760388),(1347,123709689569486),(1348,15101280465),(1351,1071984270166769855),(1352,9445881522749001294014),(1353,76473745677187062392684628),(1356,103912372445249),(1361,3726625141846561857565),(1362,29139474219027),(1363,9076843046387410485420),(1364,9335183040059004477612),(1365,436900846203306001),(1366,35736879530001),(1369,14905261979071758606377),(1371,4464598510126361813012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c1ce82df069d 0xe1e1b6890e869f 0xe8e0d181a10445 0x1e221e8c5fd11e1) (w 0x47c2aa8559019e 0x102401d847a819f 0x13dc27285428077 0x1de0ec8076823f)) (q (w 0x2f20ecc1d70339 0xebc33740bd8012 0x105e09d848687ef 0x1204243845b1511) (w 0x15040dc81d88833 0xbba0ecc24f0a86 0xf4c20c848506b2 0x160c42d808c85df))) (q (q (w 0x19ac27b8a54811b 0x22644a383068833 0x1de1b080768867 0xd8627980490609) (w 0x2172234c58f0ccd 0x15843bc44818bfe 0x17421a9c35706a6 0x19521abc5d50a5a)) (q (w 0x112c4d144858896 0x11ae189846a8923 0x276224cc58d1199 0x119c24c44a1840a) (w 0xc3c2f044998a3a 0x150c2ff8528861f 0x184c52444a38a7a 0x11ac17944b5840a)))) (q (q (q (w 0x248c045800e88d7 0x112c46844c39262 0x2f600680bc89d3 0x2412279c1a305a5) (w 0x13dc19d45018bfe 0x17cc40345038cd6 0xb062d882c08a0f 0xf5448584c30d1d)) (q (w 0x17cc16044c38712 0x3ac3f345098af2 0xbc2292c48911c6 0x742199c0270666) (w 0x8d20d6c24f035a 0x5cc25784cd078a 0xb920e8c59309c2 0x32453c424f802e))) (q (q (w 0x3144f942e5818a 0xaa4152861e878b 0x84e1188212895f 0x5dc42981d70469) (w 0x264c35e41d78b26 0x8c61c8800d0916 0x8942558991094d 0x2c2bf848b0126)) (q (w 0x2e1c8838d0aca 0x2c11682310991 0xc12005c48b0b26 0x132411a835b01a2) (w 0x15bc12c800d0d7a 0x164c24582110016 0x89c01540938afe 0x9740498213016a))))) (q (q (q (q (w 0x15fc24585930016 0x5dc474819c8017 0x24e005857f0916 0x75c0ce822701cd) (w 0x2c2bf82110116 0x6e411440b58916 0x39e2bf8159094e 0x2c04980b514be)) (q (w 0x2e108848b0b26 0x1b843a3884f1105 0xdec1dd86f70e72 0x67414385bb0ade) (w 0x14c4114807d0632 0xbac01084f90a5e 0x12ac253802b0666 0x5e4021800f02ba))) (q (q (w 0x164c26584c7036a 0x1864005857f0422 0x218a021c2390916 0xc5c114819d0726) (w 0x129c182802b09f2 0x24e2bf800902ba 0x2d63a189730e9d 0xdec1dd88730ea1)) (q (w 0xa8c16182590ade 0x3c0238179046a 0x8442c980430126 0x122c30c800b0afe) (w 0xcbc2524043816a 0xa2427a8aa906ae 0x1af4264804703ae 0x15fc108859302f2)))) (q (q (q (w 0x2c007848b1316 0xac0eb88ec816b 0x122c05a815d01aa 0x1caa05ac57f0422) (w 0x219436e41b58196 0x10a0dcc7170e6e 0x1d42021c0b5036a 0x6d63a7871b1436)) (q (w 0x103a0dcc1b90e89 0x115c38c871d089a 0x1c920dcc1b910d2 0x1f40dc876b0f92) (w 0x6d414385310a5e 0xac01080270452 0x3c0ae84ab094e 0x131c0bb817900ee))) (q (q (w 0x164c02182f70996 0x2c2bf82110916 0x3a021c237016a 0x131c42981790126) (w 0x84424585930992 0x24e28b80778016 0x122c0ac802b01cd 0x11fa05ac57f0422)) (q (w 0xbc4252852d0a5e 0xe4c1f983f1062a 0xf7402182590ade 0x1af4023823b046a) (w 0x844245859302f2 0x1dc285800b0afe 0x24c0ce800b001e 0xfc423f40e7816a)))))) (q (q (q (q (q (w 0x14bc2b7831907e6 0xf7412a85190a5a 0x8ec17582290086 0x57425584a70056) (w 0x164c0ce809301ce 0x142c2bf82110916 0xc12015c0b500ee 0x149c0eb86bd008e)) (q (w 0x844245802b02ee 0x15fc474402b80ee 0x19ac40083188087 0x8d412c856f0716) (w 0x8442628305008e 0x1864021819d0afe 0x14642c9802b0916 0x1de0ae800e8087))) (q (q (w 0xb34007409382f2 0x24e0bc809301cf 0x122c00580430996 0x39a021c5930056) (w 0x1322073c00f02ba 0xac005848b0126 0x39a015c0430b26 0x92a021c48b0016)) (q (w 0xc62049c5930606 0x39e00782eb0a32 0xfd407380770955 0x131c0bb80b5033a) (w 0x15fc10885930996 0xac04980430016 0xfd455340778916 0x57425582eb0632)))) (q (q (q (w 0x8442c980b5001e 0x24c021800b0afe 0xac03b83010916 0x19ac252400b89b6) (w 0x17bc23e85e68057 0x15f401540439356 0xdfc20283ec8057 0x70c19087a280ef)) (q (w 0x16a416a82d10b8e 0x1a9430d409391fe 0x270c09940b582d6 0x1e52073c4f514aa) (w 0x1e342e18713064e 0x16942e283e30b4a 0x4ce439876d069a 0x94a0bcc13b1225))) (q (q (w 0x73435d41b58b1a 0x17cc0c941b98eda 0x1ae2db806a8327 0xd4a0e6c38f0541) (w 0x17cc22741d788ce 0x2862c780a08427 0x2a4a0ecc1ad03b1 0x18241af42258b2e)) (q (w 0x48626a8120844f 0x1fa118c09b1549 0x95c18440498092 0x3ae26980ea80ff) (w 0x253211ac4d30a49 0xe64534839b09d6 0xce2125c27105be 0x2254326425388ae))))) (q (q (q (q (w 0xc3420284731442 0x16dc1fd425586fa 0x107c14242578bfa 0x9762758a2884b3) (w 0xa1622b86fb0d75 0x288412a84950c99 0x132212ac0d9080a 0x162c2b18809039e)) (q (w 0x95c5448804839f 0xa1e2fe84d10a2e 0x63c11682330bd1 0xc6401085b708ba) (w 0x150c1b6837305e2 0x7e427c896302aa 0x134414389b70f5a 0x9c414640218bfa))) (q (q (w 0x7ba0c7c12705aa 0x12628b81d10092 0x80c38b818f0d9d 0xdcc08f81dd0402) (w 0x26dc3d687350632 0x1eec231845d0092 0x17f410783b314ce 0x861ca80d90042)) (q (w 0x94a005c00b0e09 0x16944e984b104aa 0x1cd401087371206 0x1cc2024c37d041e) (w 0x12439b8735050a 0x364107837d0042 0x1d4c3f987548043 0x169c1f185c48093)))) (q (q (q (w 0x63e107873c823f 0x74603384ff0675 0x165400680d103f5 0x7ee13e83ce801b) (w 0x8b62c684611259 0x24fa119c6090f51 0x138c49942538166 0x1c1453e871684ab)) (q (w 0x1ccc065823b047e 0x439f42858042 0xdb418c4287841e 0xb0e22f83868543) (w 0xb3618c845f0f55 0x1aea178c3470a29 0x259a180c3430682 0xf5c067430381a6))) (q (q (w 0xf0c02d40cf8bf6 0xc262ff88f0860b 0x23ca186c4490d19 0x284c514432f89a6) (w 0x19ec34e433389de 0xd0e15d82dc8673 0x7da1a9c0cb0779 0x15cc12a41f783fe)) (q (w 0x9562ac830483ff 0x196a182c59b097d 0xd7e00283578cf6 0xdee2b984e30fb1) (w 0x196a1bec60100d5 0x292c2e0438d83be 0xb4c27881c1038e 0x23fc3d182a90392))))))) (q (q (q (q (q (q (w 0xe3e34486ad08e2 0x9dc049c09308f5 0x4c3f243938822 0x11d419085c08787) (w 0x6ec1e14321881a 0x111409285d70196 0xe4e09883928787 0x2932022c35d0089)) (q (w 0x124c18f84790346 0x1b0c24288ad0f7e 0x68e156812b05a6 0xdb42f581ad0a7d) (w 0x10b418c84630a3a 0x29c427a8857083a 0x118c3c3435d8b62 0x15e44cc88f6879f))) (q (q (w 0xf8e191881e87bb 0xfb622e84630631 0xa760e6829d0631 0x1f0a1f8c05f0ce1) (w 0x40c743f38c12 0xfd616f87f2831f 0xfee379814b06c5 0x97a202c3251109)) (q (w 0x97e0ce82bb1012 0x104421140f381e6 0x27a20fdc1fb04fa 0xc7c19f80370786) (w 0x111421e85d708f2 0xcfe092801301c2 0x103c01d844901d1 0x3a609280ab0812)))) (q (q (q (w 0x28a2211c46114cd 0x2ac3f4427d84fa 0x113e15d8918889b 0x118e379884f01c1) (w 0x1b2c121c2430e09 0x4fc36e80cb08c6 0x295a231c119027a 0x1f941028343014e)) (q (w 0x1df40dd83bd0d9e 0x32c379802913ce 0x1c1421d846d047a 0x1cc423182370906) (w 0xc6c189872b0c26 0xd0e2138373062a 0x21ac2b286170d35 0x20e429f8a0709d6))) (q (q (w 0x19a4379872f0d56 0xaec11e83610a2e 0x8dc241870508da 0xdcc18a83130c26) (w 0x1cac1a18463084e 0x976130825c86c3 0x16e40bb84ff0339 0x19a450380430a7e)) (q (w 0x11b406a82bb0a2e 0xdcc18a83130c26 0x184c1ac84830b26 0xd0c1b0842706e6) (w 0x1cda021c72b08c6 0x35615182bb0bda 0xef406082f1010d 0x124c4f281b90efa))))) (q (q (q (q (w 0x12c439b80cb08ae 0x8dc382823d0de6 0x5de01187350e56 0x184c03589190631) (w 0x196c520818880d7 0x1bcc01480c1118a 0xef425984b7047a 0x6e40dd877d0322)) (q (w 0x32c22b849313ca 0x1cc40118735058a 0x354035873702ee 0x1c1439580230e6a) (w 0xfea021c043046e 0x15f4382872f047a 0xf2c00789070176 0x1cd41a8831908b6))) (q (q (w 0x165414e86dd0046 0x1b206ac38907a6 0x79c13581dd0132 0x282c275853f01b6) (w 0x1b3c37989b7109e 0x9f2036c5a50e62 0x8e429f870509d6 0x4439b806d0402)) (q (w 0x3c03f835b07fa 0xf2c0b6847f0186 0xdb422f83cd05b6 0x8c39a829d01aa) (w 0x4641c483d30b2a 0xbbc09e86dd027e 0xfec04840118c26 0xc54052872f047a)))) (q (q (q (w 0x4f436e80110626 0x10c1e9838905de 0x4601187350c26 0xe841f1837f00dd) (w 0x1fa40d5814b073a 0x10e2d288210b8a 0xff4021844f0e6d 0xcf41b6845f0906)) (q (w 0x8439580230e6a 0x8dc38280110e52 0x277403540438c26 0x4f430982bb08c2) (w 0x1b650086ce80d7 0x277418c825906ee 0x1bcc09e8613014b 0x12d412e82dc81ab))) (q (q (w 0x1aec285806d040a 0x4f430980d50876 0x10ec05240d58de6 0x1cdc06a82a30eda) (w 0x1c14055804300d6 0x4f411e82370de6 0x1cac01187350c26 0x10e00887290042)) (q (w 0x1ca401189b50e69 0x4402186dd0122 0xaec1df87368023 0x13f4148897e8087) (w 0x112c02187350c16 0xad415d8737024a 0x1ae274872c8087 0x1e7c2bc844d0e51)))))) (q (q (q (q (q (w 0x1c140a589b309d6 0x1bcc42b82370e5e 0x202c11e85b10e62 0x1ac39b858f131a) (w 0x1ae305872d0086 0x1e5c2e9802f0e5d 0x9e436e402f8de6 0xbc130829310de)) (q (w 0xcc11e860b0de6 0xbe09280dd01c6 0x13d443580270389 0xa4c1ee85b50b66) (w 0x1ca436e88f71236 0xbc04b80ab0146 0x1ac1fe82370e0a 0x782017c72d0c16))) (q (q (w 0x20640c5868b078a 0x1bcc0f7884f0296 0x2aaa035c72f0d9e 0x3841e2868d0892) (w 0x4e4367884f014b 0x1b74200840d0232 0x18e206ac6f30822 0xf7c03581398afa)) (q (w 0x8140fe87750752 0x29c06a82dd020a 0x102439483fd012e 0xbc39a84110dba) (w 0x1ae3968043047a 0x1b3a036c06d0de5 0x1bcc03584a1130e 0x104436e8043047a)))) (q (q (q (w 0x1ae396802f0e6a 0x1bca06ac84f01c5 0x4d406a8105847a 0x1a9a06ac72d0d9e) (w 0x4f6379872f03de 0x100420681350149 0x1bcc42780a70d9e 0xbc39a80d5047a)) (q (w 0x1d43c940a58e5a 0xe2c007866b02ea 0xbb42be83ab04a6 0xdc429082d680eb) (w 0x5d403981da81ab 0x25610b809480e7 0x16945148a3500dd 0x82439887370182))) (q (q (w 0x1cc4b3851b0a3e 0x19ac04a800f02ea 0xf7c1d2884b01aa 0x123c17682e900ea) (w 0xff402182df027a 0x10243948401081a 0xa0c0fa828f04c2 0x29411e86f300d6)) (q (w 0xbc39a84110dba 0x1ce008872d047e 0x13c0c580191189 0x7bc0a5812f0d16) (w 0xf7a00cc6f30e5e 0xff403983a90c72 0x1e411e80190afa 0x1b7414181bf014a))))) (q (q (q (q (w 0x103403582610822 0x1cb42048729058a 0x8fc008802f0e6a 0x51401887e68033) (w 0x3c106820b0292 0x2cc05b821f0446 0x8f43798019012e 0x1ac1308283037e)) (q (w 0x104436e84090e52 0x1cb411f802f0e6a 0x82c33a40198022 0xc6514821f09e2) (w 0x9a43d181250565 0x1aea018c5a50062 0x1242035c4470a22 0x6a41114073916e))) (q (q (w 0x1ca03ac27b1452 0x261c55b803100d6 0x1d42df823d0de6 0x17fc39b840d0802) (w 0x1cb401787350032 0x1ac03740738022 0x412018c0750062 0x28a411180310296)) (q (w 0x1cdc200840d00e6 0xbc39a80190bfe 0x1892018c0110e5a 0x1bcc1598311114e) (w 0x29c04d823d024a 0x17fc39b85a50062 0x1cd420684010032 0x66008872d005e)))) (q (q (q (w 0x11dc39b843b08d1 0xc6092819709d2 0xd9c1b4811108ed 0x384064847b0c4a) (w 0x1b3c036884f0136 0x1bcc02185ff0942 0x17fc250406b824a 0x13a403682830e6e)) (q (w 0x1aa021c0430062 0x10c1418737014e 0x44396803109d2 0x7ec36e823d0032) (w 0x44396802f0e6a 0xc7c0f940198122 0xc6143874a805f 0x1d22021c11b0e8d))) (q (q (w 0xc94127406b831e 0x27aa036c9b30c52 0x29bc2a3406f84c6 0x12a039c623000a) (w 0x22a203ac60507ae 0x9c410e80798a92 0x2961ba8486812b 0x9fa03cc079043d)) (q (w 0x232059c62107fa 0x1c382408d951e 0x2de4df86dc800f 0x1caa060c1710e55) (w 0x183c3cc8729050a 0x356396858509be 0x9c4088c9830e6d 0x33c3e887350e2e)))))))) (q (q (q (q (q (q (q (w 0x8ec38280d507ae 0x35611f84df0e5a 0x4ac20488150e6d 0x1c1411f871701fe) (w 0x155c3f085750476 0x3fe2b8873501aa 0x1ebc30c8a991135 0x1cdc09b831c826b)) (q (w 0x137c11f8717072e 0x4d405b413d81aa 0x1cd41cb8737027a 0x8ec38280d50e2e) (w 0x2de07f823f09be 0x1ca2060c0c10e69 0x1cac1ea87171432 0x3fc11f892701aa))) (q (q (w 0x3fe11d8705016e 0x1bca09ac27104fd 0xbdc1de413d8482 0x111426f8517011a) (w 0x1cdc06a80ff0196 0x2345158716811b 0x8ec382823f016e 0xd24043408d81aa)) (q (w 0x3fe260808c816f 0x35411d8a2b0e09 0x1f3c04640d581fe 0x2342fc873701aa) (w 0x3562188416811b 0x3fe20d82db0759 0x15d41c483d5074d 0x5162918916827f)))) (q (q (q (w 0xb020a4c7ef1151 0x4ec05241718be2 0x16c2098254814b 0x161c424405b8aaa) (w 0x29621780a482eb 0xcfa0bbc66b074d 0x197a0c4c1bb0196 0x15544cc418f913e)) (q (w 0xc0403b87a28323 0xc840d582b1020e 0x1db42e2847708ea 0x124c20485a51416) (w 0x112c0d140778896 0x6262228188820f 0x1c12076c0ed0e09 0xdcc1f940b98172))) (q (q (w 0x147c4a085e68347 0x6ae13883da8353 0x71618b84650865 0x21e20edc40108ed) (w 0x15f420c41e18aaa 0x4b4051883a83cf 0x22a40d08a6c83df 0x68613681a505aa)) (q (w 0x1c120d2c2950e09 0x15ec38241f38452 0x8162c0870483eb 0x1c12104c57f0e09) (w 0x55c38242118422 0x5660ac870482af 0x9120aec15d0e09 0x8640af42178432))))) (q (q (q (q (w 0x59610c816482bf 0x1c12114c219053d 0xa5c38242378532 0x8ee14487048473) (w 0x1c1211ec89d0e09 0xfac38242418c4e 0x93e1408704848b 0x1c1205dc0bb0e09)) (q (w 0x8640cd42539292 0x95610c8a728337 0x1c1212cc2190ff5 0x8641d742138426) (w 0x9ae10c83f684bb 0x30205ec2190179 0x5441640c18432 0x23439f4017802e))) (q (q (w 0x7c11142198e82 0xca4254401f815e 0x5da057c4f70a86 0x5de1e983890afa) (w 0xfe4490808b1285 0x6d4230858d0712 0x107c0bc408b87a6 0x227c4fb417988ba)) (q (w 0x291432d86a50c36 0x1abc002816b054e 0x27da13cc13112a6 0x179213dc0b50132) (w 0x9f62c685b708ca 0x8cc1fc893713bd 0x186c18f868c8467 0x1cd206bc0a701ae)))) (q (q (q (w 0x2c0034281841e 0x20740d6853a850b 0xa1e54c8810835b 0x6ac138824b1049) (w 0x47437041ab8812 0x49e09386d28497 0x1232144c7bb0bcd 0x15743164047808e)) (q (w 0xa4e2ff87c68523 0xf0a03cc27100f1 0x285c110429593ce 0x17f448c429782fe) (w 0x5660ac81f28533 0x1a6214ec44b0925 0x169c23d83930682 0x5c214fc4110b8a))) (q (q (w 0xfc08941718b06 0x44e1318836807f 0x15241308777046d 0x2592158c5dd14b2) (w 0x92422642b39476 0x73418342498156 0x5d62c383d702ea 0xd120e6c4f305a1)) (q (w 0x153c1a742b5815a 0x292a115c0ad0456 0xe3a0e0c8ab0382 0xc5c0ba42d78256) (w 0x9bc1a24175811a 0x110422482d685e3 0xc462df83a085af 0x157a18ac42d0f6d)))))) (q (q (q (q (q (w 0x1ca18bc5790852 0x114c1a5407384a2 0x1bca18ec3010a1a 0x83c3a8428d851a) (w 0x984310420f8e8a 0x14c0714317862e 0xc964dd80728643 0x1d4446385a31079)) (q (w 0x8c38d860906ba 0x92e218824a8653 0x10ec011871b0652 0xcfe0ee87da8653) (w 0x1d4401186c30e35 0xd06130860906ba 0xd041b9832909b9 0x89c0fb81268653))) (q (q (w 0x16cc2da83290632 0x8c38d8609118e 0xd04125834109ea 0x1c6c36c80230e36) (w 0x18241ae87510046 0x14fc28585de824f 0x474156833f044f 0x27342d186e106da)) (q (w 0x49c4b288570862 0x18241ae84f50ea2 0x1bca08ec0230e36 0x55c37941278402) (w 0x1ca420586dc82af 0x92e222873a8403 0x1bca194c4d701b1 0x158c240433f89ce)))) (q (q (q (w 0xd0618c846700d2 0xb720a4c14b0291 0x21a15bc5ff056e 0x70c35842dd869a) (w 0xb5401982d103de 0x28c13780e301ba 0x13b41f1832e83df 0x1f24000820e865f)) (q (w 0x2a441f7894e8687 0x6042f982410f3e 0x163c12283458f76 0xd121a4c1f50686) (w 0xd1612281f50b1e 0x26b21a4c3490e55 0xd2e2c787bb0be6 0xd2c1a181230791))) (q (q (w 0xd2413082390476 0x44613081108687 0x8e4088834b0475 0x8e6232894e8223) (w 0x1eec2f988d70f3e 0x9160fa82450932 0xd26061816712cd 0x91439681070e6d)) (q (w 0xc52088c1110686 0x17f449e43158c12 0xd2e3f980068687 0xf3a08fc11f03b5) (w 0xc4c0f3434f8bfa 0x7162c681c483cf 0xa4a0b8c57102e1 0x15dc0734293857a))))) (q (q (q (q (w 0x361c8800c81cf 0xa2215ec5fd0845 0x154c02d42898b1e 0x7060e381c080b7) (w 0x6b20e3c5990609 0xbe418e41ad8be6 0xc16247834a85f3 0x3aa00bc0a9002d)) (q (w 0x7e437940a98912 0x7e627286f281d7 0x1bca18ec4e10de5 0x80c37942438486) (w 0x7c60f886f28407 0x1bca02cc0590de5 0x5cc379418d831a 0x5560aa86f282e7))) (q (q (w 0x57a0b1c17b02c5 0x5ec0b2415f82f6 0x81e0bd820682cb 0x9ea0bdc17b042d) (w 0x10044454217826e 0xe6c3f5822284f7 0xff42a4880c8697 0x12b427585c70b86)) (q (w 0xd2e2be834b0286 0x28b21acc2c502f5 0x2ac12484970622 0x15342df849a8493) (w 0x5b2110c2210446 0x1fe2c6846100fe 0x874097854f030d 0x61e2a7871e825f)))) (q (q (q (w 0xc461cf832305cd 0xc8e4d880351409 0x7ba1aec20503e5 0x4b4051826f076a) (w 0x2740b086228147 0x3ac0f8819c813b 0x5862f987de825b 0x12a20f7c3d70585)) (q (w 0x1c5a0f8c4f705d2 0x940af40118022 0x96256833b0366 0x5420d9c0010e51) (w 0x82c345821f0036 0x6e322865704d2 0xf601b803d01bd 0x2ce26c82710165))) (q (q (w 0xc6210fc37b0ea5 0x236c47a42c38a0e 0xd86176883e85d3 0x20da174c38905d1) (w 0xd1c1dc426984d2 0x236410e43478776 0x1d4c0058754843b 0x170a1b3c4d909ae)) (q (w 0x163440543698a8a 0x446088875886e3 0x173411d832b0351 0x7d42d884fb1312) (w 0x446088871c8353 0x28bc4d7801d0b5d 0x9bc3aa87530092 0x8ac210873a803b))))))) (q (q (q (q (q (q (w 0x25bc0cf801d12d2 0x224442e850b14ce 0x16c4021846504fa 0x52c1158752803b) (w 0x141c39d80ad0aa2 0x10c24c801d0632 0x1240b086e28093 0x1c74088801d0632)) (q (w 0x763ac80430932 0x8ec18c851f04f9 0x12624c858d0352 0x1084056c2b50e31) (w 0x23e436d826107fa 0x1241b8849912d2 0x141c0564111828e 0x9841fe81110632))) (q (q (w 0x12644b488f90db6 0x2b60a3804906e2 0x44628e81d70a81 0xbdc4ed80c314f5) (w 0x1cbc39880ab0f22 0xe63d680390a16 0x14a447782070a7d 0x7d6011871883af)) (q (w 0x57a103c8cf14cd 0x3ac2a1415f805a 0x2562115c1f909f2 0xad62c68461045a) (w 0x145c1e88805039d 0x56c17581e0839f 0xd6c15a415b8a0a 0xe241e9816d0bd6)))) (q (q (q (w 0xcb415041e188c2 0x95c18e81270612 0x13fc29f42a18a2e 0x11c4ed42eb86e6) (w 0x25440ad800f01a6 0x159c15e84ff0946 0x2134488800d0aca 0xc641b9858f08c2)) (q (w 0x11e1be82bb0532 0xf1a069c87d0f45 0x17ac2b289391162 0x1b720adc58d0bd2) (w 0x12640e2831902c2 0xf843fc80d90e56 0x6a418c42998b2e 0x17cc2c68499038a))) (q (q (w 0x165c1f082990e56 0xb5c398429981b2 0x48c20484770076 0x21d214cc2990e6a) (w 0x8ac0ec88b90876 0xc6421c832b0dba 0x17cc4b481470932 0x16343d684d10b62)) (q (w 0x1cd4140872b038a 0xa343d684d10356 0x6ae2cb83e10532 0x1ca20ecc3e507cd) (w 0x6f20d5c7170356 0x6ac39641bd8452 0x8a60d183188357 0x25a416085590071))))) (q (q (q (q (w 0x163439a8117139a 0x1cac0d585fd08c2 0x101201cc1ab0042 0x28b400f80790492) (w 0x6ac15e819f0156 0x84395803904e2 0x255200fc28d0356 0x55c057831906da)) (q (w 0x1ca201cc5fd03f2 0x7e0828717003e 0xf1408181e30cb5 0x2be00b88970192) (w 0xc642328425040d 0x17cc24c8161141e 0x20ec03780ae8207 0x2ac07180dd0156))) (q (q (w 0x32402b40af8246 0x38c11180dd002a 0x273c01b821c802b 0xf1411a80e102a2) (w 0x5404d80a70c46 0x197c31586470ca2 0x560e182a50d3a 0xde13487c500f1)) (q (w 0x1f1432381510129 0x29c0d084710d3a 0x19940f68697006e 0x289416881c30036) (w 0x6e13881370342 0x122405482fd0395 0x1a2434686530d06 0x15e2068092806f)))) (q (q (q (w 0x1e6092831f0529 0x1e7a049c0e712d1 0x162c2f988a3035a 0x13242ab87350a2e) (w 0xc7428b858b02e6 0x25450c872c812b 0x9f418c4095803e 0x25604a871681cf)) (q (w 0x158c0e78069150d 0x95c2fe846110ba 0xfb407582ea80d3 0x13242b185e50512) (w 0xc7428b858b02e6 0x25600f80950bfa 0x145c2ff827d0681 0x168c21d848081d7))) (q (q (w 0x1cd420485c108ea 0x14ec3b7836509d6 0x145c18e872d0612 0x25400f81270bfe) (w 0x54430082a082a3 0x39a00fc01f012a 0x25624c85f30352 0x3aa00fc01f0519)) (q (w 0x17fc28b831d065a 0x7c39440e7824e 0x3ae0dd8670803f 0x1a741698ab305a1) (w 0x14c30d86231076 0x37407180c50192 0x6940ac40c5824a 0x13c30d41518412)))))) (q (q (q (q (q (w 0x1a7404d878f009f 0x4dc128892f018a 0xb9a0abca2504da 0x8341cf89ed080e) (w 0xc04f838102d2 0x21544c687348007 0x55c396409f803e 0x1cd20abc09f003e)) (q (w 0x9143ac4159828e 0x9840ac80070e8e 0x48c00f828105aa 0x1b920abc2a302ae) (w 0x2b43de81618206 0x11dc1fe8735003e 0xa043958125149e 0x1cb405585d91202))) (q (q (w 0x55c04f80ab0216 0x2b439a410b8546 0x1cac2ec8901000e 0x912056c01f0502) (w 0x1cac05687590092 0x1262ec89010502 0x1c5a056c1570216 0x9ec18640a18142)) (q (w 0x49433d840f0076 0x1cb4056810b803e 0x10244e38824815b 0xdbc164867a82af) (w 0x11a0b4c01f0d3a 0x165c392804783fa 0x420d2c5fd003e 0x21520b4c0ad02d2)))) (q (q (q (w 0x1cac268801f00d2 0x163423088748353 0x67c39581ab8bfa 0xa8c056802102d2) (w 0x293c37240ad9422 0xff43f4814b0ea6 0x202c0a385d304b2 0xc6427d81030e2e)) (q (w 0x235c24c843b08ca 0x176448080490e6a 0x1cb2024c58d003e 0x2b402481698216) (w 0x6b615d8724833f 0x2b40e7c2bb0e2d 0x1d620cfc19f03c7 0x1caa00ec01d0be6))) (q (q (w 0x8a20cfc0d9033e 0x16342fe811701ea 0x145c0d240f588c2 0x17f446b81ab0bd6) (w 0x258438b411788c2 0x6940d68116834b 0x165c0238716822f 0x17ac28b81ab003e)) (q (w 0x36439584610bfa 0x11e0f1819f015a 0x7c35580930e69 0x244074809e8127) (w 0x1cb405087210576 0x27e00f84d709a2 0x6a2050c047015a 0x11e05080470042))))) (q (q (q (q (w 0x452050c1e50671 0x562056c4490306 0x48c050895b04c2 0x7c162801d008e) (w 0xb2c01d836a8143 0x187c34986a902ae 0xee20485a90cbe 0x794074c47106ad)) (q (w 0x48c023801f03be 0x122050c0a1022b 0x2840858049839e 0x5843af40a18e5a) (w 0x82c17087d28217 0x52c51786a70a9a 0x2b405f868882af 0xc320889301ca))) (q (q (w 0x98c16387f90256 0x55c50a868114de 0x42c023801f03be 0x7c00e80070ff2) (w 0x45416280a101b2 0xc0b480488007 0x2154001c0d90e56 0x147c11d401d803e)) (q (w 0x1262c68147012a 0x1ec0f581df0075 0x24c00e403b8812 0x136401d401d8006) (w 0x7400f80470006 0xe3968003013e 0xd1200ec2410e69 0x196c168806f04c2)))) (q (q (q (w 0x1cd4091867b0672 0x7c02381df03ca 0x8408b872a8077 0x3a201dc03b0006) (w 0x7940ef803b0246 0xc0088047003e 0x1a7402780e08007 0xb9200fc09b05ca)) (q (w 0x14c172403b87d2 0xc0a023c0e301ba 0x2040c2800f02ce 0x7cc058815302ba) (w 0x82416a826107d2 0x13e04b848f0422 0x1e8c3e2836910f9 0x1ec185805680f7))) (q (q (w 0x190c023804f058e 0x1c24784af0c6e 0x4dc13d82a50766 0x14c1e2404f8552) (w 0x1c2029c0e301ba 0x20c042810f0892 0x4a02bc0b1078a 0x26ec02b805f0692)) (q (w 0x14c04b81f30286 0x8441d980070412 0x14e32d86350c7a 0x11c00fc251003d) (w 0x4ac04782a3009e 0xe0018728808f 0xa2027c14b025d 0x7ac4928aad0076))))))))) (q (q (q (q (q (q (q (q (w 0x126409485088053 0xa7a01dc58d0a0e 0xc6202bc13104ee 0xa0c031405f867a) (w 0x14741bc81fb0dba 0x554115853b03e2 0x1cd426887ad09f2 0x49c001872d0076)) (q (w 0x163433381970bfe 0xc01d873480c7 0x1ee247801a80e3 0x11c4244869701a5) (w 0x1ec398872f002a 0xb440e181a1023e 0x1c4091827105aa 0x1ee0828716802b))) (q (q (w 0x1c5a00ac72d002a 0xa8c39a872d1486 0x39c0b984c90522 0x5428b831d0103) (w 0x56001803b0b1a 0x173c031801b0e2d 0xc01d87350e5a 0x145c040401b802a)) (q (w 0x163400a84d10036 0x5614680030076 0x1f200dc31d00d1 0x504135806100b2) (w 0x1eec15d812d0456 0x16c17781b5057e 0x85402285fd03c2 0x10ac2c6816d045a)))) (q (q (q (w 0xe2400d82b5108a 0x9c03e403b87a6 0xe4088818d05e6 0x1e94096883f0282) (w 0x10ac01d82430b72 0xc4c28e88450bca 0x6bc02d8045042a 0x5b4177801b056a)) (q (w 0x542fe83d3045a 0x5600183890b1a 0x256a00dc57d06c1 0xe5442a8731008e) (w 0x3140f2801e804f 0x7e09b8a2512b6 0x1c400a871704e2 0x3bc42788b48073))) (q (q (w 0xa3c21a80670942 0x340fd81250dba 0x17ac2db851d0632 0xaec4f081990a02) (w 0x1c401c85ff0cce 0x1cb400180150b1a 0x127a00ec01d001b 0x98449781df00a6)) (q (w 0x11c40148027008e 0x23c42a8057072a 0xecc14287310246 0x1b7405c81510f76) (w 0xecc003821100ae 0x741e08003002a 0x1dc2006c72d001a 0x155422a401d92a2))))) (q (q (q (q (w 0xe2416d8351120e 0xa441a5402787a6 0xb4439782a305da 0x9c15a835b0166) (w 0x5b400a82710246 0x6d4068800f0b1a 0x1cd41e98389045a 0x9e001800d0116)) (q (w 0x5142aa8351120d 0x180442682bb00fe 0x8b40da80d1001e 0x72014c3d30712) (w 0x2ec00d835101fe 0x1c5c01382050f4a 0x22c068800f0052 0x340da83d3045a))) (q (q (w 0xc1c48597002a 0x3e3358138801b 0x38404d80c901ad 0x1cd200ac12501c6) (w 0x119418c801b8a0e 0x76001800d08ce 0xb4415484af0cc5 0x11c40d08a5105aa)) (q (w 0x1aaa013c27b04e2 0x6a014c85503ce 0xc6c21d8479004e 0xc23384650632) (w 0x6a013c717001a 0x1c5c001801f04e2 0x3423384650632 0x7e4464401f804e)))) (q (q (q (w 0x122443e8036804f 0x1cc413d80270e5e 0x17fc09380e70e6a 0xecc23c83650a0e) (w 0x119418c831b0876 0x3400f800308ce 0x15ac0798568806f 0xac0aa832b056e)) (q (w 0x7c401386dd0506 0x7ec28f866b09ee 0x39c39a832d0f5a 0x134428385ff024e) (w 0x119418c8003006e 0x9e00f800d08ce 0x3f407b829304bd 0x9419d85630ad6))) (q (q (w 0x19ac27b800f03a2 0xc642c680030afa 0x3e006846708ca 0x9618280a90fe9) (w 0x14fc19881911461 0x25c39885170cd2 0x52c1108231004a 0x7ec36e800f0e5e)) (q (w 0xff41b285ff003a 0x10ec1d9847708f2 0x3423384650632 0xa4013801f0006) (w 0x119c23283190006 0xa34007c027001a 0x20d400d401d824a 0x11dc1fe824f0dba)))))) (q (q (q (q (q (w 0x1c33583190876 0x49400783b3003a 0x34233800308ca 0x3600684610e5a) (w 0x1c5a007c1070e2d 0x7a43d1401b8032 0x64007401d8a1e 0x1ee402f87a2803f)) (q (w 0x98c3d9826104da 0x26843d781bf04c2 0x9e09e8732804b 0xa6223850d0bc5) (w 0x12643c1823902e1 0xde19f87d08057 0xe612e80bd05d1 0x119c33587f30e5d))) (q (q (w 0x28ac3988737038a 0x4fc16f83d5011a 0x10241ac87290986 0xba01dc3fd004e) (w 0x4dc15680290f7e 0x138c23540298896 0x4fc1ea890b03a6 0xac30183890986)) (q (w 0x102c01286e6808b 0x180c2b8840707fe 0x2341fe802b0eca 0xff43b180450432) (w 0x1ccc046803b08de 0x38c14b87f6804b 0x22fc34d404591ca 0x9b4131804503be)))) (q (q (q (w 0x13540a581370446 0x1d0c0158744808b 0x1fcc0858760808f 0x4fc0e982df09c6) (w 0x11e0788827008e 0xff402380f10051 0x20ac0af84a48053 0x4fa023c8c70ac6)) (q (w 0xa4399405387ea 0xa601280270076 0xf54347890b0071 0x161c04680398712) (w 0x16d40d8819c80b3 0x138c463819b0ac6 0x180c02c873d1022 0x16c01c874280b7))) (q (q (w 0x80201cc587011a 0x1ccc01483fd00b2 0x138c27a80468053 0x1cbc023c6030ae2) (w 0x15c430187af032e 0x1fca02dc73507fa 0x16c20380450732 0x9401483950402)) (q (w 0x96013803b0e66 0x21b417780f90465 0x1ca2014c7530e7a 0x65c023802900a6) (w 0xa630185710f5e 0xcfc0e989330e75 0x1cc42b886030052 0xa601283fd011a))))) (q (q (q (q (w 0x1d8201dc21f0eb5 0x28dc01d81ff08c2 0x1a3c04b877f07aa 0x62a01dc2710986) (w 0x29436881eb00aa 0x52c26a81750632 0xf5c0f7860f0e7a 0xec10c873b03fe)) (q (w 0x1160ba8a868077 0xee39a803b0279 0xa601283fd0052 0x17406180ab01b5) (w 0xcec17a8009060e 0x121c427811901f6 0x1ee41b980a50b9a 0x1d401b831909f6))) (q (q (w 0x1cb40ff83d703de 0x2342b883950c06 0xde014802507fa 0x2ab2029c0250e59) (w 0x46417d86d50156 0xdcc0528343090e 0x7bc30781750632 0xdc39a83d707fa)) (q (w 0xa609e80530052 0x66c19d85b5036d 0xdcc18a82df117a 0xe418c87f309f6) (w 0xb1403a857103de 0x7fc2d7873c806f 0x1cec36f89ef027a 0x7dc175403980b2)))) (q (q (q (w 0x75c2da819d0a52 0xdcc18a88bd0336 0x2340f7831909f6 0x1d4302802b0ae2) (w 0x1cb416283fd0e6a 0x9c40ff83348057 0xe1c0224053882a 0xf5c2fd846108fe)) (q (w 0x964029802a808b 0xff401c813d0e5a 0xbba012c029004a 0x21b4119860901f2) (w 0x9601287328053 0x18240d1804b0599 0x1ccc01288128057 0x116c22f8176804b))) (q (q (w 0x12e01284e88073 0xf4c21480390055 0xe610181408057 0x2a8a029c0ab05e1) (w 0x1264161405984de 0x2864143873480b7 0x1cd202ec7370e52 0x28ac39a405f8fae)) (q (w 0x138c1ea87d10e6e 0x18e3fe873480c3 0xf543e880610eb6 0x174030c4e303fe) (w 0x1cec1aa881080bb 0x1cec12a805f03fe 0x7fc030805d00bf 0x1ca450c873480bb))))))) (q (q (q (q (q (q (w 0x12e025873680c3 0x16f40148429006d 0x1cb40318037872a 0x1ccc09e808d0e62) (w 0x19e0258041004a 0xe54399842b0075 0xec1b186ec8077 0x1d8401b814b0e6a)) (q (w 0x23403387650eb6 0x94399813d00ba 0x1b7201bc04b0082 0x180c1bb80d500b2) (w 0x1b3a01dc3d70e5e 0x135401d884f099e 0x1cb439787290296 0x4f402e808d0e62))) (q (q (w 0x12c01b873700c6 0xde02080250e66 0x16c39781350e69 0x1a441bd81c5067e) (w 0x1b7201dc08d07aa 0xec081872900a6 0x943998041006e 0x10401b803b00c2)) (q (w 0x17a025c0250e66 0x6f201dc03b03fe 0xc640b2842f066e 0x14ac28e85330012) (w 0x217c2b28561038e 0x3d415e822f0f12 0x11423080cf02b6 0x4f439683d702ea)))) (q (q (q (w 0x234012804b0076 0xdc2fc8041058a 0x15541d840098e66 0xde09b890c804b) (w 0x60201dc13701b9 0x13541924045941e 0x12e09b809b0296 0x1e84022c4370089)) (q (w 0xbc23b4053872a 0x26004872a805f 0x1f941de405990d2 0x76c01d80a70136) (w 0xee221899f081a 0x1ccc02dc08d0e61 0x21ec14d804680bb 0x13d43998603086e))) (q (q (w 0x31c0668072808f 0x186137827880bf 0x9c39780470db9 0x4dc02f803a808f) (w 0x12c21b87bc8077 0x180c02386dd09aa 0x104030805d0e66 0xec39a8009004e)) (q (w 0x104004805d004e 0x10a418b872e8077 0x1cb426884e30b3e 0x16240138603044a) (w 0xee01d83950e66 0x1cbc27182d90e59 0x1cd402c8040808f 0x216438c403b8076))))) (q (q (q (q (w 0xec0048733047e 0xee01d87288097 0x2401d88690501 0x140c18c403b8096) (w 0x16621586208097 0x175a02ec03b0e6d 0x10f402fc40d0fca 0x14c39a847704a2)) (q (w 0x111401b82b90dba 0x2402d80270196 0x1ccc02e8041026e 0x64c46588f8806f) (w 0x1b2c36f8a0f0302 0x1742fc80090ae2 0x11da029c0370e66 0x94412582b900be))) (q (q (w 0xdc0298735087a 0x104013846f026e 0xde004873300b6 0x9c436580590db9) (w 0xf643cc85350e6a 0x135439b85f90e5a 0x1040138009008e 0x1ccc2c4803b00b6)) (q (w 0x241718729006e 0xc43b140098082 0x1bac00086e0804f 0xde0fa87428063) (w 0xee25c803f0975 0xfe35a843f061d 0x106393800d0e35 0x11e3a3800d0eb5)))) (q (q (q (w 0x38a029c11b0eb1 0x53202cc0dd0066 0x2bc394405b8246 0x1cd439686dd0052) (w 0x1ec083872b0146 0x17e006873680bb 0x17602e872b0012 0x22030ca3b0465)) (q (w 0xe447e40638032 0x754304802905de 0x9a014c38909a2 0x1741d980278182) (w 0x18439640398012 0x164039405d820e 0x1ca40558123112e 0xe4031871700ba))) (q (q (w 0x176091835e80b3 0x2400680190e4d 0xe42cb805906b2 0x2401387350012) (w 0x6e00d80088033 0x3439b8027820e 0xa04394400d8012 0x1143a840398e56)) (q (w 0x28c00085790062 0xc10740318012 0x2400680270062 0x8c396400d8036) (w 0x69c417401b8e2e 0xc42011c0ab030e 0x185433f809d0112 0x2ac01186430c92)))))) (q (q (q (q (q (w 0xf419188668047 0x2832013c0090156 0xc6071805103da 0xec0e5850d05f9) (w 0x199409180308077 0x12f2018c1130cae 0x188c01e88e104b6 0xc453f854d041a)) (q (w 0x44c32f861f0c86 0xc41d18a0c8063 0x197c342803a8063 0x6a01dc6570c9e) (w 0xacc39e40458062 0x25c39685f710da 0x11600d86c5008a 0xf406f803510cd))) (q (q (w 0x44c084803b11f6 0x1224004801b0766 0x18a42fa849a806b 0x1224537821b0cfe) (w 0x11401a80a71306 0xd600c800d0036 0xea01ec1c11419 0xc424480270212)) (q (w 0xf401a80ab00de 0x64006801b0766 0x6c3e4872a804f 0xa2013c00d004e) (w 0x1cb439483d30056 0x9c006801b058a 0x5c01980228053 0x48c05580dd01c6)))) (q (q (q (w 0x134c006801b0052 0x5e00c8009004e 0x1ac08e80010071 0x9c26980170086) (w 0x5e00c800d0012 0x66394802b0e5d 0x5a011c1b30e55 0x6c162859702f6)) (q (w 0x8a006c009001a 0x1cda00bc00900be 0x5c1ca801b8006 0x1e2006c009001a) (w 0x3439a4017888a 0x9e02f872a801b 0x1cb2014c0030e89 0x44004402b8022))) (q (q (w 0x11c40d0804c8063 0x26c05382710246 0x1ec4f8800d00f6 0x1ec51b800c8067) (w 0xce0198009004e 0xc60068a370061 0xc0445b80550029 0x112c248840d0802)) (q (w 0x34018872d09d2 0x2401380158066 0x9fc193804e8063 0x136400882710292) (w 0xcc01880090042 0x1940254035801a 0x5e4215834f0632 0x1b3c36e83770276))))) (q (q (q (q (w 0x4413881010146 0x3439b80350e5e 0xc401080290066 0x1cb2004c009002a) (w 0xc4004800d0312 0x2411b891e8013 0x56004828c801b 0x8dc11e856d06b9)) (q (w 0x9a018c0090172 0x643968001003e 0x6639a8395091e 0x3200fc0090121) (w 0x8a006c437004a 0x1ccc00c8735072a 0x2405c800c8033 0x8e0048816801b))) (q (q (w 0x960c480198032 0x1b7439680ed0e55 0x241f840338012 0x9c0078032806b) (w 0x3e004809101e2 0x9c09188770d85 0x15c00c85bd0056 0x6404886dd0e2e)) (q (w 0x94007c00f0012 0x27c400980ea804b 0x17f453380cb0876 0xe5439687c90e6e) (w 0x2e4108815101e2 0x9400481230d4a 0x24438b800f002a 0x11c40c740258012)))) (q (q (q (w 0xce42081df13e2 0x6404786a50dba 0xf0200cc0150246 0x3c01280190012) (w 0x3e00488170e66 0x82200cc0090171 0x2432c40258012 0xee00481948073)) (q (w 0x1a01ec0090ce1 0x2412940078012 0x11600482128087 0x122005c0090015) (w 0x241b340498012 0x99c13a82dc8013 0x12e099876d10e6 0x1d02026c0230e65))) (q (q (w 0xc3a840298052 0x104391404f8e9a 0x14600787288083 0x112c14e88b90075) (w 0x1b0c50681e50e5a 0x540918051000a 0x1561d980270077 0x1263b380490ed1)) (q (w 0x1b1a01dc03b00aa 0x99420e822714c6 0x98432d89650b5a 0x19ec0e6892503ba) (w 0x14415687db0d86 0x1427a86090086 0xec39a80150246 0xec007801a8077)))))))) (q (q (q (q (q (q (w 0xd7a00dc03b0092 0x48c0288403011e 0xe34169403b802a 0x23c19c867b08e2) (w 0x6c00a812300a2 0xca43b4401b8046 0xa400a800b0eca 0x41c3a34043801e)) (q (w 0x6c39a87c9023a 0xc399403b8076 0xec02780430093 0x6e011801b001e) (w 0x1b6c346850d0561 0x20cc18f83fd0cf6 0x13a4092888f09ea 0x9438e87250896))) (q (q (w 0x2c39080150036 0x1c72005c01f0036 0x6c005801f00ee 0x9600f87228017) (w 0x42005c00b00a1 0xabc086403b8036 0x2c01d8024809f 0x7c020400b8036)) (q (w 0x9201dc00b0036 0x2c01d80430006 0xe011801b001e 0x1cb400180070029) (w 0xab40e6805c8017 0x6e09188d5001f 0x5f434382fd10cd 0x1224054849d0c4a)))) (q (q (q (w 0x1a34027851305c2 0x3c22c84510d6a 0x239450688970cf6 0x58a007c01b000a) (w 0xc41d484fd005a 0x360018437001a 0xedc25b81210071 0xe0c3df89e303b2)) (q (w 0x1a3200dc4890886 0xc7c140802f016a 0x9cc30d4025826e 0x278c00d803f010e) (w 0x1f5418f80250b56 0x1a940dd88d5059e 0x1d9c3af84d9000a 0x6e00181370886))) (q (q (w 0x196a012c1370d5d 0x196a016c2ab054e 0x9409b863f000a 0x1610b8025005a) (w 0x1ba400c83df0019 0xecc00d8001000a 0x439240058016 0x2c002800d8e46)) (q (w 0x41c38c4005802a 0x160058281000a 0x8c00281890015 0x16005828b003e) (w 0xe144e2834705fd 0x12005c6a5018e 0xc3974005803e 0x12c19787a28033))))) (q (q (q (q (w 0x1db4455834d08a2 0x100c15687db10e6 0x6e00c85a5029e 0x8cc3948123001d) (w 0x144c182610e6a 0x52007c0150032 0x3e00c800f09b2 0x3e00781230035)) (q (w 0x1cac00780110009 0x7c006400f809a 0x72008c021006e 0x3c22b89e70926) (w 0x122419782f90666 0x6e00780190b4a 0xd4c24981b9016d 0x76007845713ca))) (q (q (w 0x27e400e854b0665 0x6e00c800f0036 0xc8200ec7c9001d 0x1a1c005861b006a) (w 0x1a94330865b02de 0x3c00880048017 0x136400d4005803a 0x1600a80050032)) (q (w 0x1400f87c90e45 0x26ba002c023001e 0x1cda007c005049a 0x6240064011800a) (w 0x5c12385d6801b 0x1a1c00a86a5088a 0xf200bc0990c4a 0x11144f880130376)))) (q (q (q (w 0x5409b86a50196 0xc07880070027 0x7240074019802a 0x1a007c01509b2) (w 0x6e00180150196 0x1364007817f00d9 0x5c06e400f802a 0x1a94375816b0036)) (q (w 0x640038001026e 0x4a000c003002a 0xc00a800700ae 0x7c2cb800d0002) (w 0x60018015000e 0x19843598681001d 0x16a003c1c90cae 0x11c4003800b03be))) (q (q (w 0x1e00a808f1256 0x1d4c004805301e2 0x11c00f871d0246 0xc00280150002) (w 0x2401986e28013 0x1c74091808f0d4a 0x7c000804700a6 0x60268015000a)) (q (w 0x1e00a84d9000d 0x1a9401980030dca 0x1a004c015011e 0xac091800901e2) (w 0x1143998735004e 0x4237872f0046 0x600280030022 0x1400080230051)))))) (q (w 0x9a003c3950003 0x143b084d901b2 0x1da400180150002 0x8c0038049000a) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h58 h59 h64 h91 h92 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1226 120),Z2332,Z3300⟩,⟨Z406,Z1525,Z2484,Z3641⟩,⟨Z721,Z1808,Z2796,Z4033⟩,⟨Z995,(R u57 Z2074 57),(R u121 Z2982 121),Z995⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2361,Z3324⟩,⟨(R u12 Z470 12),Z1552,Z2579,Z3746⟩,⟨(R u15 (R u12 Z782 12) 15),(R u37 Z1908 37),(R u120 Z2842 120),Z4072⟩,⟨(R u21 Z1077 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3099,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u91 Z1429 91) 92),(R u15 Z2386 15),Z3447⟩,⟨(R Z511 u76 76),(R u91 Z1597 91),Z2630,Z3868⟩,⟨(R (R Z824 u76 76) u79 79),(R u37 Z1960 37),(R u120 Z2910 120),Z4121⟩,⟨(R u21 Z1130 21),Z2201,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩⟩,⟨⟨Z285,Z1500,Z2414,Z3525⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1729,(R u120 Z2680 120),Z3951⟩,⟨(R Z931 u81 81),(R u101 Z2000 101),(R u121 Z2938 121),Z4147⟩,⟨Z1188,(R (R Z2275 u76 76) u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1235,Z2341,(R u120 Z3304 120)⟩,⟨(R u1 Z421 1),Z1533,(R u57 Z2490 57),Z3661⟩,⟨(R u15 Z731 15),(R (R Z1815 u97 97) u100 100),(R Z2804 u117 117),Z4040⟩,⟨(R (R Z1014 u28 28) u148 148),(R u121 Z2093 121),(R u121 (R u91 Z3029 91) 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),Z1339,Z2367,Z3351⟩,⟨(R u12 Z474 12),(R u15 Z1561 15),Z2590,Z3810⟩,⟨(R u15 Z786 15),(R u101 Z1932 101),(R Z2858 u117 117),(R (R Z4103 u36 36) u100 100)⟩,⟨(R u21 Z1083 21),Z2165,(R u57 Z3112 57),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1452 21),(R u15 Z2391 15),Z3495⟩,⟨(R u15 (R u12 Z517 12) 15),Z1609,Z2642,Z3900⟩,⟨Z897,(R u37 Z1970 37),(R u57 Z2925 57),Z4125⟩,⟨(R u21 Z1140 21),Z2218,Z3193,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1507,(R Z2430 u79 79),Z3548⟩,⟨Z654,Z1755,(R Z2697 u100 100),Z3958⟩,⟨Z943,Z2026,(R u121 Z2942 121),Z4166⟩,⟨Z1196,(R u37 Z2287 37),Z3260,Z1196⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u91 Z1265 91) 121),Z2345,(R u120 Z3308 120)⟩,⟨(R u65 Z449 65),Z1541,Z2547,Z3668⟩,⟨(R (R u15 Z746 15) u143 143),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2826,Z4047⟩,⟨(R u21 Z1046 21),(R u121 Z2106 121),(R u121 Z3039 121),(R u21 Z1046 21)⟩⟩,⟨⟨Z88,(R u92 (R u91 Z1375 91) 92),Z2371,Z3385⟩,⟨Z484,(R u15 Z1573 15),Z2594,Z3818⟩,⟨Z793,(R u101 Z1937 101),(R u120 Z2889 120),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u85 Z1107 85),Z2169,(R u121 Z3132 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1478 85),(R u15 Z2398 15),Z3501⟩,⟨(R u91 Z554 91),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2647,Z3907⟩,⟨(R Z906 u17 17),(R Z1983 u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4132⟩,⟨(R u85 Z1157 85),Z2222,Z3207,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1513,Z2437,Z3602⟩,⟨Z671,(R (R Z1760 u97 97) u100 100),(R (R Z2776 u53 53) u56 56),Z4019⟩,⟨Z969,(R u120 Z2047 120),(R u121 Z2973 121),Z969⟩,⟨(R u120 Z1215 120),(R u101 Z2307 101),Z3291,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1288,Z2354,Z3319⟩,⟨(R u12 Z460 12),Z1545,(R (R Z2562 u58 58) u178 178),Z3694⟩,⟨Z777,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2838 120),Z4068⟩,⟨(R u85 Z1062 85),Z2135,(R u92 Z3087 92),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u92 (R u91 Z1422 91) 92),Z2375,Z3413⟩,⟨Z504,(R u91 Z1584 91),(R (R Z2615 u59 59) u179 179),Z3824⟩,⟨Z817,(R u101 Z1941 101),(R u120 Z2906 120),Z4114⟩,⟨(R u85 Z1111 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3144 121),(R u85 Z1111 85)⟩⟩,⟨⟨Z179,(R u85 Z1488 85),(R u15 Z2402 15),Z3519⟩,⟨(R u12 Z576 12),(R u92 Z1643 92),Z2662,Z3944⟩,⟨Z927,(R u101 Z1995 101),(R u121 Z2933 121),Z4139⟩,⟨(R u85 Z1171 85),Z2261,Z3211,(R u85 Z1171 85)⟩⟩,⟨⟨Z353,Z1517,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨Z709,Z1782,(R u120 Z2792 120),Z4025⟩,⟨(R u91 Z982 91),(R Z2059 u100 100),(R u121 Z2978 121),(R u91 Z982 91)⟩,⟨(R u120 Z1221 120),(R u101 Z2320 101),(R u120 Z3295 120),(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1227 120),Z2333,(R u120 Z3301 120)⟩,⟨(R u1 Z408 1),Z1529,Z2485,Z3645⟩,⟨Z722,Z1811,Z2797,Z4035⟩,⟨Z1001,(R u57 Z2076 57),(R u121 Z3026 121),Z1001⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2362,Z3325⟩,⟨(R u12 Z471 12),Z1553,Z2586,Z3747⟩,⟨(R u15 (R u12 Z783 12) 15),(R u37 Z1910 37),Z2849,Z4076⟩,⟨(R u21 Z1078 21),Z2144,Z3105,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1431 92),Z2388,Z3488⟩,⟨Z512,(R Z1603 u79 79),Z2636,Z3871⟩,⟨Z883,(R u37 Z1961 37),(R u120 Z2911 120),Z4122⟩,⟨(R u21 Z1131 21),Z2205,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1131 21)⟩⟩,⟨⟨Z287,Z1501,Z2416,Z3545⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1732,(R u120 Z2684 120),Z3952⟩,⟨(R Z932 u81 81),Z2009,(R u121 Z2939 121),Z4152⟩,⟨Z1190,(R u37 Z2278 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),Z2342,(R u120 Z3305 120)⟩,⟨(R u65 Z434 65),Z1536,(R u121 Z2516 121),Z3663⟩,⟨(R u15 Z734 15),(R u37 Z1873 37),Z2806,Z4041⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z2096 121),(R u121 Z3036 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R u91 Z1369 91) 92),Z2368,Z3353⟩,⟨(R u12 Z475 12),Z1562,Z2591,Z3811⟩,⟨(R u15 Z787 15),(R u101 Z1933 101),(R u120 Z2886 120),(R (R Z4104 u36 36) u100 100)⟩,⟨(R u21 Z1085 21),Z2166,(R u57 Z3117 57),(R u21 Z1085 21)⟩⟩,⟨⟨Z141,(R u21 Z1455 21),(R u15 Z2392 15),Z3496⟩,⟨(R u15 (R u12 Z519 12) 15),Z1620,Z2644,Z3901⟩,⟨Z898,(R u37 Z1971 37),(R u57 Z2926 57),Z4126⟩,⟨(R u21 Z1142 21),Z2219,Z3204,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z297 u69 69),Z1510,(R Z2432 u79 79),Z3557⟩,⟨Z663,Z1757,Z2753,Z3959⟩,⟨Z946,(R (R Z2034 u36 36) u56 56),(R u121 Z2943 121),Z4167⟩,⟨Z1199,(R u37 Z2290 37),Z3261,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1271 121),Z2346,(R u120 Z3310 120)⟩,⟨(R u65 Z450 65),Z1542,Z2548,Z3670⟩,⟨(R (R u15 Z747 15) u143 143),(R u101 Z1889 101),(R (R Z2829 u53 53) u56 56),Z4048⟩,⟨(R u21 Z1050 21),(R Z2112 u97 97),(R u121 (R u91 Z3040 91) 121),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u91 Z1376 91) 92),Z2372,Z3386⟩,⟨Z492,(R Z1575 u27 27),Z2600,Z3820⟩,⟨(R u12 Z794 12),(R u101 Z1938 101),(R u120 Z2892 120),(R (R Z4111 u36 36) u100 100)⟩,⟨(R u85 Z1108 85),Z2170,(R u121 Z3137 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1481 85),Z2399,Z3505⟩,⟨(R u91 Z558 91),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2649,Z3908⟩,⟨(R Z908 u17 17),(R u101 Z1985 101),(R u121 Z2930 121),Z4133⟩,⟨(R u85 Z1167 85),Z2250,Z3208,(R u85 Z1167 85)⟩⟩,⟨⟨Z332,Z1514,Z2439,Z3609⟩,⟨Z698,(R (R Z1761 u97 97) u100 100),(R (R Z2777 u53 53) u56 56),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u91 Z971 91),(R u120 Z2051 120),(R u121 Z2974 121),(R u91 Z971 91)⟩,⟨Z1216,(R u101 Z2313 101),(R u120 Z3292 120),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1305,Z2356,Z3321⟩,⟨(R u12 Z462 12),Z1546,(R (R Z2563 u58 58) u178 178),Z3697⟩,⟨(R u15 (R u12 Z778 12) 15),Z1905,(R u120 Z2839 120),Z4069⟩,⟨(R u85 Z1066 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u92 Z3096 92),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u91 Z1424 91) 92),Z2382,Z3417⟩,⟨Z505,(R u91 Z1586 91),(R (R Z2616 u59 59) u179 179),Z3825⟩,⟨Z818,Z1957,(R u120 Z2907 120),Z4115⟩,⟨(R u85 Z1112 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3150 121),(R u85 Z1112 85)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u85 Z1490 85),Z2409,Z3521⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u92 Z1644 92),(R u120 Z2674 120),Z3946⟩,⟨Z928,(R u101 Z1996 101),(R u121 Z2935 121),Z4140⟩,⟨Z1180,(R (R Z2271 u76 76) u100 100),Z3231,Z1180⟩⟩,⟨⟨(R Z375 u136 136),Z1518,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3633⟩,⟨Z711,Z1785,(R u120 Z2793 120),Z4026⟩,⟨Z989,Z2064,(R u121 Z2979 121),Z989⟩,⟨Z1222,Z2325,Z3296,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1228 120),Z2335,Z3302⟩,⟨(R u1 Z411 1),Z1530,Z2486,Z3649⟩,⟨Z723,(R (R Z1813 u97 97) u100 100),Z2798,(R (R Z4038 u36 36) u100 100)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 Z2080 57),(R u121 Z3027 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1325 92),Z2365,Z3327⟩,⟨(R u12 Z472 12),(R u15 Z1556 15),Z2588,Z3749⟩,⟨(R u15 (R u12 Z784 12) 15),(R u37 Z1911 37),Z2850,Z4077⟩,⟨(R u21 Z1080 21),Z2145,(R u57 Z3106 57),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R Z1446 u76 76) 92),(R u15 Z2389 15),Z3489⟩,⟨(R u15 (R u12 Z513 12) 15),Z1606,Z2639,Z3872⟩,⟨Z894,(R u37 Z1962 37),(R u57 Z2923 57),Z4123⟩,⟨(R u21 Z1132 21),Z2214,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1132 21)⟩⟩,⟨⟨Z288,Z1503,Z2420,Z3546⟩,⟨(R Z643 u5 5),(R (R Z1734 u33 33) u36 36),(R u120 Z2686 120),Z3953⟩,⟨(R Z933 u81 81),Z2011,(R u121 Z2940 121),Z4153⟩,⟨Z1193,(R u37 Z2281 37),Z3258,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),Z2343,Z3306⟩,⟨(R u65 Z440 65),Z1539,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3665⟩,⟨(R u15 Z743 15),(R u37 Z1875 37),Z2823,Z4042⟩,⟨(R u92 Z1035 92),(R u121 Z2100 121),(R u121 Z3037 121),(R u92 Z1035 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u91 Z1372 91) 92),Z2369,Z3376⟩,⟨Z478,(R u15 Z1563 15),Z2592,Z3816⟩,⟨(R u12 Z789 12),(R u101 Z1934 101),(R u120 Z2887 120),(R (R Z4105 u36 36) u100 100)⟩,⟨(R u85 Z1104 85),Z2167,(R u57 Z3118 57),(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z146 12),(R u21 Z1458 21),Z2394,Z3498⟩,⟨(R u12 Z521 12),(R (R Z1627 u28 28) u160 160),Z2645,Z3903⟩,⟨Z899,(R u37 Z1972 37),(R u57 Z2927 57),Z4130⟩,⟨(R u21 Z1144 21),Z2220,Z3205,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1511,(R Z2434 u79 79),Z3560⟩,⟨(R (R Z665 u69 69) u79 79),Z1758,Z2770,Z3960⟩,⟨(R (R Z957 u17 17) u27 27),(R u120 Z2045 120),(R u121 Z2944 121),(R (R Z957 u17 17) u27 27)⟩,⟨(R Z1205 u56 56),(R Z2299 u173 173),Z3262,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 (R u91 Z1274 91) 121),Z2348,Z3317⟩,⟨Z455,Z1543,Z2553,Z3690⟩,⟨(R (R u15 Z748 15) u143 143),(R u101 Z1891 101),(R (R Z2830 u53 53) u56 56),Z4049⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2117,(R u121 (R u91 Z3041 91) 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1393 91),Z2373,Z3388⟩,⟨Z495,(R u91 Z1580 91),Z2610,Z3821⟩,⟨(R u12 Z795 12),(R u101 Z1939 101),(R u120 Z2896 120),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u85 Z1109 85),Z2188,(R u121 Z3138 121),(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1482 85),(R u15 Z2400 15),Z3506⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2651,Z3917⟩,⟨Z922,(R u101 Z1986 101),(R u121 Z2931 121),Z4134⟩,⟨(R u85 Z1169 85),Z2252,Z3209,(R u85 Z1169 85)⟩⟩,⟨⟨Z333,Z1515,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩,⟨Z700,(R (R Z1762 u97 97) u100 100),(R u120 Z2790 120),Z4023⟩,⟨(R u91 Z979 91),Z2052,(R u121 Z2975 121),(R u91 Z979 91)⟩,⟨(R u120 Z1217 120),(R u101 Z2316 101),Z3293,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2358,Z3322⟩,⟨(R u12 Z463 12),Z1547,(R (R Z2565 u58 58) u178 178),Z3742⟩,⟨(R u15 Z780 15),(R u37 Z1906 37),(R u120 Z2840 120),Z4070⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u92 Z3097 92),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 (R u91 Z1425 91) 92),Z2383,Z3418⟩,⟨(R Z506 u76 76),Z1588,(R (R Z2618 u59 59) u179 179),Z3854⟩,⟨Z819,Z1958,(R u120 Z2908 120),Z4116⟩,⟨Z1128,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3158,Z1128⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u85 Z1493 85),Z2411,Z3522⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1656,Z2677,(R (R Z3949 u36 36) u100 100)⟩,⟨Z929,(R u101 Z1997 101),(R u121 Z2936 121),Z4141⟩,⟨Z1182,(R (R Z2273 u76 76) u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1182⟩⟩,⟨⟨Z402,Z1519,Z2467,Z3635⟩,⟨Z714,(R (R Z1787 u33 33) u36 36),(R u120 Z2794 120),Z4027⟩,⟨Z990,(R u57 Z2067 57),(R u121 Z2980 121),Z990⟩,⟨(R u120 Z1223 120),Z2329,(R u120 Z3298 120),(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1229,Z2340,Z3303⟩,⟨(R u1 Z415 1),Z1532,Z2487,Z3651⟩,⟨(R u15 Z727 15),(R (R Z1814 u97 97) u100 100),Z2799,Z4039⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2086 u33 33),(R u121 Z3028 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1328 92),Z2366,Z3328⟩,⟨(R u12 Z473 12),Z1557,Z2589,Z3756⟩,⟨(R u15 Z785 15),(R u37 Z1913 37),Z2851,Z4078⟩,⟨(R u21 Z1081 21),Z2164,(R u57 Z3111 57),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),Z2390,Z3491⟩,⟨(R u12 Z516 12),Z1608,Z2641,Z3896⟩,⟨Z896,(R u37 Z1969 37),(R u57 Z2924 57),Z4124⟩,⟨(R u21 Z1133 21),Z2217,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1133 21)⟩⟩,⟨⟨Z293,Z1504,Z2425,Z3547⟩,⟨Z651,(R (R Z1735 u33 33) u36 36),(R u120 Z2691 120),Z3954⟩,⟨Z936,Z2020,(R u121 Z2941 121),Z4165⟩,⟨Z1194,(R u37 Z2284 37),Z3259,Z1194⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1256 u17 17) u27 27),Z2344,(R u120 Z3307 120)⟩,⟨(R u65 Z443 65),Z1540,Z2541,Z3666⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 Z1879 37),Z2824,Z4043⟩,⟨Z1038,(R u121 Z2102 121),(R u121 (R u91 Z3038 91) 121),Z1038⟩⟩,⟨⟨Z87,(R u92 (R u91 Z1373 91) 92),Z2370,Z3382⟩,⟨Z479,(R u15 Z1569 15),Z2593,Z3817⟩,⟨(R u12 Z790 12),(R u101 Z1936 101),(R u120 Z2888 120),(R (R Z4106 u36 36) u100 100)⟩,⟨(R u85 Z1106 85),Z2168,(R Z3129 u53 53),(R u85 Z1106 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1475 85),(R u15 Z2395 15),Z3500⟩,⟨(R u15 Z530 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2646,(R (R Z3906 u36 36) u100 100)⟩,⟨Z901,(R u37 Z1974 37),(R u57 Z2928 57),Z4131⟩,⟨(R u85 Z1156 85),Z2221,Z3206,(R u85 Z1156 85)⟩⟩,⟨⟨(R u15 Z309 15),Z1512,Z2435,Z3598⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1759 u97 97) u100 100),Z2771,Z4017⟩,⟨(R (R Z962 u17 17) u27 27),Z2046,(R u121 Z2945 121),(R (R Z962 u17 17) u27 27)⟩,⟨(R Z1206 u56 56),(R u101 Z2304 101),Z3263,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 (R u91 Z1277 91) 121),Z2353,Z3318⟩,⟨Z459,Z1544,Z2560,Z3691⟩,⟨(R (R u15 Z749 15) u143 143),(R u101 Z1895 101),(R u120 Z2837 120),(R (R Z4067 u36 36) u100 100)⟩,⟨(R u85 Z1060 85),Z2124,Z3052,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R u91 Z1421 91) 92),Z2374,Z3412⟩,⟨Z503,Z1583,Z2613,Z3823⟩,⟨(R u12 Z796 12),(R u101 Z1940 101),(R u120 Z2897 120),(R (R Z4113 u36 36) u100 100)⟩,⟨(R u85 Z1110 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3143 121),(R u85 Z1110 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1487 85),(R u15 Z2401 15),Z3517⟩,⟨(R u12 Z566 12),(R u92 Z1637 92),Z2656,Z3943⟩,⟨Z924,(R u101 Z1987 101),(R u121 Z2932 121),Z4138⟩,⟨(R u85 Z1170 85),Z2255,Z3210,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1516,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩,⟨Z702,Z1765,(R u120 Z2791 120),Z4024⟩,⟨(R u91 Z980 91),(R u120 Z2057 120),(R u121 Z2977 121),(R u91 Z980 91)⟩,⟨(R u120 Z1218 120),(R u101 Z2317 101),Z3294,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2359,Z3323⟩,⟨Z469,Z1549,(R (R Z2567 u58 58) u178 178),Z3745⟩,⟨(R u15 Z781 15),(R u37 Z1907 37),(R u120 Z2841 120),Z4071⟩,⟨Z1076,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u92 Z3098 92),Z1076⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R u91 Z1427 91) 92),Z2385,Z3446⟩,⟨(R Z508 u76 76),(R u91 Z1592 91),Z2626,Z3866⟩,⟨Z823,(R u37 Z1959 37),(R u120 Z2909 120),Z4117⟩,⟨Z1129,Z2198,Z3178,Z1129⟩⟩,⟨⟨(R Z272 u5 5),Z1496,Z2413,Z3524⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1712,(R u120 Z2678 120),Z3950⟩,⟨(R Z930 u81 81),(R u101 Z1998 101),(R u121 Z2937 121),Z4146⟩,⟨Z1187,(R (R Z2274 u76 76) u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1187⟩⟩,⟨⟨Z404,Z1520,Z2482,Z3639⟩,⟨Z720,(R (R Z1788 u33 33) u36 36),(R u120 Z2795 120),Z4032⟩,⟨Z992,(R u57 Z2070 57),(R u121 Z2981 121),Z992⟩,⟨(R u120 Z1224 120),Z2330,(R u120 Z3299 120),(R u120 Z1224 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
