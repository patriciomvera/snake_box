import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2746915 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (lf 88521223381137) (lf 1468220762757849094) (lf 1135037413527748780)) (node (lf 10268844169) (lf 97318121808009) (lf 1513262256791076940) (lf 1720444884832075838)) (node (lf 46732801122309) (lf 11879702697) (lf 14832853147) (lf 3408169)) (node (lf 1270046982634954770) (lf 4094124061) (lf 1843297) (lf 3539285))) (node (node (node (lf 11074084997) (lf 1376296) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 118760544960648) (lf 17248936113)) (node (lf 918828891648401540) (lf 3288703013) (lf 5839167571) (lf 3293443)) (node (lf 117108525670533) (lf 33538661720085) (lf 51132995575837) (lf 3227955)) (node (lf 51131384569869) (lf 139100906021021) (lf 9445746396616225063072) (lf 3490145))) (node (node (lf 11208302727) (lf 56627600613383) (lf 7315497029) (lf 1666398938913718322)) (node (lf 82209907429036952849055752) (lf 12684992653) (lf 120960776315028) (lf 3457297)) (node (lf 10268893331) (lf 1396149973036711974) (lf 139103322218653) (lf 3277119)) (node (lf 10805797007) (lf 69823216672815) (lf 15839568068) (lf 3539303))) (node (node (lf 9739988966106397196292) (lf 1035927981531652230) (lf 7449747535) (lf 68726792364093)) (node (lf 1220629) (lf 12819226791) (lf 123709622509721) (lf 3244315)) (node (lf 18143619768341) (lf 101717040758936) (lf 69825364451415) (lf 3293511)) (node (lf 1318945) (lf 55531042086981) (lf 197919140266084) (lf 3391859)))) (node (node (node (node (lf 9798992004) (lf 3441023) (lf 9798992004) (lf 9798992004)) (lf 1351717) (lf 13893165191) (lf 69826438094895)) (node (lf 15944059559941) (lf 792726454291169416) (lf 14027448465) (lf 1153061708313116862)) (node (lf 99516071190675) (lf 11879686289) (lf 68725987057755) (lf 3522857)) (node (lf 10537361555) (lf 4094074925) (lf 1585320401457348640) (lf 3473751))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 745549) (lf 140753462198480)) (node (lf 1216014783430647814) (lf 4094009381) (lf 5839151123) (lf 3449251)) (node (lf 7822122132367603810436) (lf 1387141674136010772) (lf 105181121517887267174711324) (lf 3473717)) (node (lf 85837127663781805736230924) (lf 139100905906333) (lf 59930162520133) (lf 3309923))) (node (node (lf 11208417415) (lf 10846928735012546469894) (lf 14027432133) (lf 1892567)) (node (lf 7674638256168252850316) (lf 1433647) (lf 1761367) (lf 3522835)) (node (lf 12282175639) (lf 11437260579116744491030) (lf 139103053652125) (lf 3440961)) (node (lf 12819112079) (lf 12819292335) (lf 1892455) (lf 3309929))) (node (node (lf 92918464454791) (lf 26940786663433) (lf 7449862223) (lf 14020088513050138345532)) (node (lf 29139004465171) (lf 16040452239) (lf 14564368537) (lf 3391773)) (node (lf 1261021641035644936) (lf 4094124059) (lf 123710025195735) (lf 3244363)) (node (lf 53328528777233) (lf 14295867589) (lf 68726792429645) (lf 3449251)))) (node (node (node (node (lf 2483101701) (lf 123154966773776) (lf 2483101701) (lf 2483101701)) (lf 55528894308389) (lf 127008023109831) (lf 16040911023)) (node (lf 86321394720901) (lf 385069) (lf 1712333) (lf 17249050849)) (node (lf 117110136283283) (lf 3959857203) (lf 68725718605853) (lf 3260715)) (node (lf 12550627475) (lf 8389107757) (lf 141302345490653) (lf 3391835))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 810742502202318980) (lf 1794253) (lf 140753461969072)) (node (lf 11745222791) (lf 7315234829) (lf 1531274456545771588) (lf 3383707)) (node (lf 30238247673863) (lf 103366442524836) (lf 139103053766869) (lf 3408183)) (node (lf 103914386186381) (lf 1135011022027194524) (lf 59930430971941) (lf 3457381))) (node (node (lf 1122313) (lf 127005338443943) (lf 13758931085) (lf 8389615707)) (node (lf 1543675923) (lf 7449468967) (lf 1540278906820018198) (lf 3375385)) (node (lf 118209782161559) (lf 12416639127) (lf 9298167940976811278492) (lf 3547567)) (node (lf 12819062927) (lf 4228358177) (lf 61029808365639) (lf 3342701))) (node (node (lf 11342520455) (lf 10920940888539839889416) (lf 16040714439) (lf 139104127525053)) (node (lf 29139004497941) (lf 26941189333009) (lf 6376104027) (lf 3178789)) (node (lf 119307817394325) (lf 8254873627) (lf 15101321431) (lf 3178833)) (node (lf 6509830169) (lf 14295801989) (lf 16980484325) (lf 3309947)))) (node (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 14564237449) (lf 140203773452495)) (node (lf 112710479126669) (lf 1532077) (lf 1843409) (lf 3195139)) (node (lf 99516071190661) (lf 11289668611578937106450) (lf 68725987057741) (lf 3178801)) (node (lf 1286173) (lf 68723570745373) (lf 8302034753247350751392) (lf 3318163))) (node (node (node (lf 2617434119) (lf 1884262) (lf 2617434119) (lf 2617434119)) (lf 30239724216359) (lf 6241787981) (lf 1007667)) (node (lf 44532435656713) (lf 15906250925) (lf 12544200348022960848916) (lf 3326217)) (node (lf 47832446984199) (lf 846777897163456660) (lf 139103322218709) (lf 3522871)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 13134568226422340206628) (lf 3408231))) (node (node (lf 13745036271621) (lf 127005875298439) (lf 8707854109071898083468) (lf 8255135803)) (node (lf 10134659219) (lf 11879702695) (lf 123709622509781) (lf 3490073)) (node (lf 14429642887) (lf 101717107875993) (lf 69825498701915) (lf 3342661)) (node (lf 999903581619568790) (lf 1441185969645944864) (lf 13208337187768711561254) (lf 3309935))) (node (node (lf 92919001325701) (lf 92919941079177) (lf 8781650092566125265038) (lf 139104060407996)) (node (lf 46732801155093) (lf 3288702993) (lf 8255168603) (lf 3211559)) (node (lf 7969822186296669536392) (lf 12819325083) (lf 14967070935) (lf 3391829)) (node (lf 15100813469) (lf 1026937276964839556) (lf 16980484269) (lf 3416479))))) (node (node (node (node (node (lf 141838207991812) (lf 3359103) (lf 141838207991812) (lf 141838207991812)) (lf 123705863938201) (lf 1468229558850871302) (lf 1957999)) (node (lf 11342585993) (lf 101716168319113) (lf 1513254010252525584) (lf 1720444884831944766)) (node (lf 83417800140907063963435012) (lf 11879702673) (lf 122060556427418) (lf 3424553)) (node (lf 1270064574820999186) (lf 8389107771) (lf 53332690051153) (lf 3359063))) (node (node (node (lf 13221568645) (lf 116560312827956) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 118761216065672) (lf 17248919761)) (node (lf 918828892453732493) (lf 4094042157) (lf 6107603027) (lf 3326211)) (node (lf 117110136348821) (lf 1387141674136125476) (lf 68725718556701) (lf 3375413)) (node (lf 85837127537679366701088780) (lf 103915996946589) (lf 6913040483) (lf 3514795))) (node (node (lf 13355786375) (lf 30239724199943) (lf 5167947789) (lf 2089191)) (node (lf 6493974569610265067656) (lf 15906349229) (lf 118761551593620) (lf 3522833)) (node (lf 100615582834835) (lf 1396149973036711958) (lf 139103053717709) (lf 3350935)) (node (lf 12819112091) (lf 11732696719070832541742) (lf 15839568036) (lf 3178857))) (node (node (lf 9740061023700435124228) (lf 1384489) (lf 6375989319) (lf 1711436586065690716)) (node (lf 15944596496403) (lf 11745419407) (lf 14564384921) (lf 3277083)) (node (lf 13745439023113) (lf 101716906541208) (lf 69825364418639) (lf 3342663)) (node (lf 2214830105) (lf 55531042021381) (lf 197919140266024) (lf 3506547)))) (node (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (lf 29140078370853) (lf 15503909063) (lf 1648378493358686254)) (node (lf 24740957921293) (lf 828755251310133384) (lf 15101206735) (lf 17249067261)) (node (lf 117108257235091) (lf 11879653521) (lf 53332555816989) (lf 3162411)) (node (lf 12550643867) (lf 4094074909) (lf 12986944728738600452128) (lf 3490135))) (node (node (node (lf 13221666949) (lf 1736788) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 745551) (lf 140753462198448)) (node (lf 9731956871) (lf 3020201997) (lf 6107586579) (lf 3457285)) (node (lf 1237015) (lf 103916265447589) (lf 123709890978005) (lf 3506485)) (node (lf 88521223397525) (lf 851282596235411612) (lf 59930162520101) (lf 3375461))) (node (node (lf 13355901063) (lf 10847144907794660253702) (lf 14832771277) (lf 1892535)) (node (lf 7674638256168252850312) (lf 3288719399) (lf 52232641372183) (lf 3178773)) (node (lf 14429659287) (lf 105015777091751) (lf 9298167940976811344076) (lf 3473729)) (node (lf 14966595727) (lf 17114325167) (lf 61029942616135) (lf 3342697))) (node (node (lf 9731907719) (lf 57727649128457) (lf 7449731087) (lf 1711436585126035516)) (node (lf 46731190509587) (lf 8781505959783715618958) (lf 15101272217) (lf 3440925)) (node (lf 1261025489527685128) (lf 8254890043) (lf 140202833862875) (lf 3260747)) (node (lf 6509830173) (lf 15369609413) (lf 68726792429613) (lf 3187075)))) (node (node (node (node (lf 4630585349) (lf 1179664) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 1035945575865442438) (lf 17114718415)) (node (lf 95117487743109) (lf 483373) (lf 14027432081) (lf 141304291885280)) (node (lf 86321931657349) (lf 3557187603) (lf 53332555767885) (lf 3309867)) (node (lf 14698111123) (lf 8389107741) (lf 141302345490649) (lf 3277149))) (node (node (node (lf 1543577607) (lf 1835104) (lf 1543577607) (lf 1543577607)) (lf 1026915284316102788) (lf 14631420108) (lf 140753327751344)) (node (lf 13892706439) (lf 11879686309) (lf 12544200348022960848916) (lf 3178761)) (node (lf 47830433718279) (lf 103366442524820) (lf 121510733455517) (lf 3424567)) (node (lf 121506572230797) (lf 1564735) (lf 57731139018789) (lf 3506533))) (node (node (lf 13745036271623) (lf 100616656707719) (lf 15906611405) (lf 8389615675)) (node (lf 1812127763) (lf 4228243471) (lf 1540282755446259734) (lf 3408153)) (node (lf 12282159251) (lf 855785096552431766) (lf 9298167940976408625308) (lf 3178821)) (node (lf 14966513807) (lf 1441185969645944864) (lf 61029808136231) (lf 3211631))) (node (node (lf 84122371432581) (lf 10920940892388331929608) (lf 13893165199) (lf 140754468831452)) (node (lf 46731190542357) (lf 3288719377) (lf 6241869907) (lf 3227941)) (node (lf 6789122479188201341064) (lf 94905178124558541550665754) (lf 140202833862863) (lf 3211601)) (node (lf 6509830161) (lf 15369543813) (lf 15906676941) (lf 3342715)))) (node (node (node (node (lf 78582687194285503361908741) (lf 116558702215196) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10773132750418941878276) (lf 118761216065732) (lf 131407143362735)) (node (lf 112711552868493) (lf 1532079) (lf 15101206673) (lf 3227907)) (node (lf 117108257235077) (lf 1482805) (lf 53332555702301) (lf 3211569)) (node (lf 33537319477269) (lf 95509714816837451367415836) (lf 9445746397716005191840) (lf 3375457))) (node (node (node (lf 4764917767) (lf 2064508) (lf 4764917767) (lf 4764917767)) (lf 56628003282983) (lf 7315529805) (lf 811091)) (node (lf 44533509398537) (lf 12684992677) (lf 1531274456545656852) (lf 3326221)) (node (lf 10256632912558071889926) (lf 1499191) (lf 123709890928797) (lf 3391803)) (node (lf 8117414157133615939724) (lf 8523341879) (lf 13134550210374361710628) (lf 3424615))) (node (node (lf 22541129293829) (lf 819750800968704134) (lf 1695823) (lf 13946306041455445753914)) (node (lf 10403094675) (lf 12819243183) (lf 14564384981) (lf 3522841)) (node (lf 14429905047) (lf 101716973658265) (lf 53332690001999) (lf 3162439)) (node (lf 999903581619568782) (lf 175926021586976) (lf 13208364209916567142438) (lf 3342703))) (node (node (lf 10268778629) (lf 101716705222823) (lf 1712209) (lf 1153060608667254972)) (node (lf 29139004465157) (lf 3288670225) (lf 8255135771) (lf 3309863)) (node (lf 7969822190145161576584) (lf 104466222637210) (lf 17114587355) (lf 3424597)) (node (lf 10805780625) (lf 1630279) (lf 15906480301) (lf 3441021))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (lf 123705863938193) (lf 14430101703) (lf 69826438291535)) (node (lf 11342651529) (lf 6789194545579406164104) (lf 15101206735) (lf 1720444884026638398)) (node (lf 83418980732527781374738436) (lf 97318390276241) (lf 1810525) (lf 3457321)) (node (lf 1270064576834273307) (lf 68723570860085) (lf 53332690051105) (lf 3408215))) (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 118761216049288) (lf 17248919729)) (node (lf 918828892453707908) (lf 3288702989) (lf 5704933395) (lf 3350935)) (node (lf 117110136283269) (lf 1387141674136125460) (lf 68725718491165) (lf 3391797)) (node (lf 85837127663781805736280084) (lf 139100905971885) (lf 194620404039779) (lf 3539297))) (node (node (lf 11208351879) (lf 56628540203047) (lf 7315628109) (lf 2089175)) (node (lf 7674566190327676371080) (lf 15906218125) (lf 120960574849172) (lf 3358995)) (node (lf 118207768879251) (lf 1396146124410372118) (lf 121510330736797) (lf 3375425)) (node (lf 10805764239) (lf 12819325111) (lf 15369535652) (lf 3211625))) (node (node (lf 9740061028098481635332) (lf 26940786663461) (lf 7449731143) (lf 1711436586065690684)) (node (lf 29138736029715) (lf 16040452263) (lf 15101272277) (lf 3293467)) (node (lf 10330320810210796666888) (lf 1531963) (lf 12913288357932669026382) (lf 3162443)) (node (lf 53328528777241) (lf 1459212463857246212) (lf 197919140249640) (lf 3539315)))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (lf 55528357437477) (lf 14430036103) (lf 1648386740299874350)) (node (lf 42333143965709) (lf 828759099802173576) (lf 14027448465) (lf 141304359002337)) (node (lf 99516339626131) (lf 797232803100295312) (lf 68725718605909) (lf 3195179)) (node (lf 14698127515) (lf 8389107765) (lf 1585320401457250336) (lf 3539287))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 181425459019852) (lf 130857723101360)) (node (lf 11745239183) (lf 7315234853) (lf 1744981) (lf 3514795)) (node (lf 30238247673875) (lf 101716973625493) (lf 139103322218715) (lf 3522869)) (node (lf 103914654638235) (lf 1135011022429913244) (lf 55531981545509) (lf 3391845))) (node (node (lf 13356032135) (lf 100617059377319) (lf 14832738501) (lf 1761463)) (node (lf 7674638256168252833928) (lf 4228259887) (lf 1540282755446358086) (lf 3211543)) (node (lf 100615582834823) (lf 12819308727) (lf 8265136760400524181660) (lf 3506497)) (node (lf 14966841505) (lf 1144019321196298414) (lf 61029942616103) (lf 3178861))) (node (node (lf 92919001325703) (lf 10920688686960707141640) (lf 14027448519) (lf 141304224653533)) (node (lf 46732801122323) (lf 1450033) (lf 1008925627905638552) (lf 3490077)) (node (lf 1261025489527668744) (lf 4228341811) (lf 15101321435) (lf 3293515)) (node (lf 2214797329) (lf 13758931077) (lf 1639370194458083372) (lf 3219847)))) (node (node (node (node (lf 2483200005) (lf 126454038577176) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 14564253893) (lf 17114718383)) (node (lf 112709673787525) (lf 163831125229612) (lf 15101206733) (lf 3162371)) (node (lf 99516339658901) (lf 3959873587) (lf 68725987057749) (lf 3326251)) (node (lf 14698373275) (lf 68723570810925) (lf 141302345474265) (lf 3342685))) (node (node (node (lf 2617319431) (lf 139653010145376) (lf 2617319431) (lf 2617319431)) (lf 1026919682631049348) (lf 1679437) (lf 1007715)) (node (lf 13892968591) (lf 12685025453) (lf 1531274456545771540) (lf 3211529)) (node (lf 47832447000599) (lf 101167217803412) (lf 139103053766813) (lf 3473719)) (node (lf 6936696433977169445004) (lf 4228341815) (lf 59930162274341) (lf 3539301))) (node (node (lf 22541129293831) (lf 127005875314855) (lf 14832738445) (lf 8523833435)) (node (lf 5570224147) (lf 7449600047) (lf 12617996332616565440534) (lf 3424537)) (node (lf 14429642899) (lf 101717107974313) (lf 1826911) (lf 3227973)) (node (lf 855771900466610318) (lf 175926021685296) (lf 13208364209916567371846) (lf 3244399))) (node (node (lf 92918464454789) (lf 10920940892388331913224) (lf 16040845519) (lf 140754468831420)) (node (lf 29138736029701) (lf 3288703017) (lf 8255152219) (lf 3309861)) (node (lf 7969714099905612644488) (lf 12819341499) (lf 15101321423) (lf 3342673)) (node (lf 10805813401) (lf 125908377247941) (lf 15906676909) (lf 3375485)))) (node (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 10773348923201055662084) (lf 972891882010476680) (lf 1144045712428351662)) (node (lf 112710479093893) (lf 12483674284) (lf 1712273) (lf 3252619)) (node (lf 117110136316053) (lf 33538661834789) (lf 68725987057693) (lf 3309873)) (node (lf 51129505521685) (lf 103916399665309) (lf 9445746397716005126304) (lf 3408225))) (node (node (node (lf 4765048839) (lf 2080894) (lf 4765048839) (lf 4765048839)) (lf 30239321546759) (lf 5436448781) (lf 811059)) (node (lf 82209907429036952849072140) (lf 11611185293) (lf 121510330671253) (lf 3293455)) (node (lf 10256777027746147745798) (lf 34638307680295) (lf 139103322218701) (lf 3277117)) (node (lf 8117414155484147122316) (lf 8523341871) (lf 13134568224772871192612) (lf 3457383))) (node (node (lf 22541666164741) (lf 1035923583082487942) (lf 5436465223) (lf 2072701)) (node (lf 10403111059) (lf 11879702671) (lf 119311441764505) (lf 3162395)) (node (lf 7896026202252887867526) (lf 101717040857256) (lf 69825498701911) (lf 3211591)) (node (lf 999903581619536014) (lf 175925887369248) (lf 130857387475110) (lf 3482023))) (node (node (lf 11342520453) (lf 101716168335497) (lf 53331750412305) (lf 2089087)) (node (lf 46731190509573) (lf 11215841098488869093392) (lf 104576584825608357357961242) (lf 3326247)) (node (lf 7969822190145161560200) (lf 1548349) (lf 14967038159) (lf 3473749)) (node (lf 15100813465) (lf 56630687948871) (lf 139104127590605) (lf 3473789))))) (node (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 15503843527) (lf 69826438291503)) (node (lf 1155085) (lf 828759099802173604) (lf 1712335) (lf 14093884496544365527102)) (node (lf 86321931657363) (lf 11879686313) (lf 53332555817045) (lf 3506473)) (node (lf 1270064576834265106) (lf 68723570860061) (lf 1585320401457348688) (lf 3424599))) (node (node (node (lf 13221601413) (lf 1490998) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 647245) (lf 17248690353)) (node (lf 1216014781417381894) (lf 7315267629) (lf 6107619411) (lf 3416479)) (node (lf 6641530511650192507012) (lf 1387137825643986964) (lf 105181121531399715726917660) (lf 3424565)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 1876069) (lf 3195235))) (node (node (lf 13355835527) (lf 56628540137479) (lf 7315496973) (lf 2089143)) (node (lf 7674638247921714299016) (lf 8707709976289488437388) (lf 990910679573102740) (lf 3391763)) (node (lf 10268893319) (lf 1396149973036613654) (lf 139103053717661) (lf 3408193)) (node (lf 12819112087) (lf 17114325179) (lf 129757741613220) (lf 3228009))) (node (node (lf 84122371432583) (lf 22542605918217) (lf 5302181903) (lf 1711436586065559612)) (node (lf 46730922074131) (lf 12819226767) (lf 123709622493337) (lf 3326235)) (node (lf 1261025489527685140) (lf 4228358203) (lf 12913288357382577635406) (lf 3195211)) (node (lf 2214830097) (lf 1459221259950268420) (lf 1941613) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 15503777927) (lf 16040911055)) (node (lf 9887797121270329483268) (lf 828759099802157192) (lf 15101206733) (lf 17249067233)) (node (lf 117108525670547) (lf 3691421747) (lf 51133398294557) (lf 3244331)) (node (lf 120407060603027) (lf 4094009373) (lf 1585320401323032608) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 1753174) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 1695949) (lf 1153052362329948336)) (node (lf 13892722831) (lf 7315365933) (lf 51132995510293) (lf 3547567)) (node (lf 47830433718291) (lf 103915996881045) (lf 123709890977949) (lf 3359031)) (node (lf 121506572230805) (lf 1135011022429847708) (lf 59930430971973) (lf 3424613))) (node (node (lf 7305658333200028598407) (lf 96218610196615) (lf 15906480325) (lf 8523849851)) (node (lf 1204243) (lf 7449485359) (lf 1540282755446358038) (lf 3277079)) (node (lf 118207768879239) (lf 101717107859607) (lf 9298167940976811344028) (lf 3522881)) (node (lf 10403111055) (lf 4228358193) (lf 57731273252903) (lf 3309933))) (node (node (lf 10268778631) (lf 10920940892388331929636) (lf 14966972615) (lf 141304224522429)) (node (lf 15944596496389) (lf 3288719401) (lf 1794139) (lf 3522845)) (node (lf 119309428007063) (lf 8254906427) (lf 123710025162959) (lf 3342667)) (node (lf 53328528744465) (lf 15369674949) (lf 1639378441399271468) (lf 3277179)))) (node (node (node (node (lf 4630683653) (lf 1245208) (lf 4630683653) (lf 4630683653)) (lf 55528357404677) (lf 14027382921) (lf 16040714415)) (node (lf 95118293082253) (lf 1433773) (lf 14027432081) (lf 3187075)) (node (lf 117108525703317) (lf 3691405331) (lf 53332555767837) (lf 3359023)) (node (lf 981886983818403986) (lf 68723570810909) (lf 9445746397716005191888) (lf 3211615))) (node (node (node (lf 4764803079) (lf 1867876) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 5436448837) (lf 1007699)) (node (lf 26939175837705) (lf 11879686285) (lf 1531270608053633044) (lf 3227913)) (node (lf 47832446984211) (lf 103366241058964) (lf 123709890928845) (lf 3506487)) (node (lf 8117288054694580748428) (lf 8523341883) (lf 13134568226422340206660) (lf 3359079))) (node (node (lf 22541666164743) (lf 127004935774343) (lf 15906480269) (lf 8523833403)) (node (lf 82814444134824463330082835) (lf 91277957943850287122137102) (lf 999917878962077846) (lf 3473689)) (node (lf 12282159239) (lf 101717107974297) (lf 53332690034775) (lf 3293509)) (node (lf 999887088542466190) (lf 175926021685280) (lf 13208364209916567371814) (lf 3285391))) (node (node (lf 9731907717) (lf 97318121824421) (lf 16040714383) (lf 140754468700348)) (node (lf 46730922074117) (lf 26941055115281) (lf 6376087635) (lf 3326245)) (node (lf 7969822190145161576596) (lf 12685107355) (lf 17114603743) (lf 3375445)) (node (lf 10805813393) (lf 117111747289221) (lf 16980484301) (lf 3391869)))) (node (node (node (node (lf 10000343173) (lf 1277980) (lf 10000343173) (lf 10000343173)) (lf 10773348927599370608644) (lf 114362498449544) (lf 17248936173)) (node (lf 112711552966797) (lf 1417261) (lf 15101206673) (lf 3260675)) (node (lf 99516339626117) (lf 29140480991253) (lf 68725718556749) (lf 3326257)) (node (lf 51131384569877) (lf 139100906021045) (lf 9445746397715736690848) (lf 3440993))) (node (node (lf 10134560903) (lf 56628540153895) (lf 6241755205) (lf 679987)) (node (lf 82209907429036952849072136) (lf 15906218149) (lf 120960776315076) (lf 3326223)) (node (lf 10256777044238822162438) (lf 34638307581975) (lf 123709890863261) (lf 3211583)) (node (lf 8117414157133615890572) (lf 69823216705591) (lf 13134568226422339960868) (lf 3506535))) (node (node (lf 22541666230281) (lf 1035927981128999046) (lf 6376005711) (lf 68727732019293)) (node (lf 84672462880915) (lf 16040468655) (lf 15101272279) (lf 3195163)) (node (lf 1253401) (lf 101717040857240) (lf 69825498701903) (lf 3227975)) (node (lf 999903581216882830) (lf 1613893) (lf 57731273498665) (lf 3359091))) (node (node (lf 92919001391241) (lf 101716705222821) (lf 53331750395921) (lf 1720444884832075870)) (node (lf 46732801187861) (lf 97318524493969) (lf 14967087323) (lf 3375401)) (node (lf 1269787) (lf 4094124085) (lf 17114587343) (lf 3490133)) (node (lf 15100813457) (lf 56630687883271) (lf 139104127590573) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fe1fe855b0999 0x1e7e36a87e90f3d 0x210608f82270671 0x133a421c64f0d05) (w 0xaf40da48458942 0x18dc25848478576 0x18dc34148498cc6 0x21363fc87ac9097)) (q (w 0x1b44358878309a5 0x3e4192484f82d6 0x1e0a429c30f10a3 0x20143974855900a) (w 0xd0c42cc6d110af 0x216e07c830f02ce 0x1e7442ec7f90fed 0x21862c4866310bf))) (q (q (w 0x59a431c5e90a32 0x21543684865826a 0xd0a434c4cf10cf 0x1cdc435c6830c72) (w 0x1e2c35486ad1012 0x18fc267486d8f0e 0x21c625084b490df 0x1fd4439c8051005)) (q (w 0x15bc20284d690eb 0x21e61f884c290ef 0x7f40bd487b824a 0x21fe2d185d490fb) (w 0x205c440c4e91055 0x221627588329107 0x1fe43744887902e 0x47426046e98f3a)))) (q (q (q (w 0x222e40287769113 0x1fe43a3488d8f06 0x22463f68766911f 0x200c449c8050f35) (w 0x190244bc58d112b 0x20823efc6b10fbe 0x1fa4393489986b6 0x13ac271882c9137)) (q (w 0x227e206804e913b 0x22863de87dd0f11 0x10b437187d70ed5 0x229642b87229147) (w 0x1e74453c7f90ef1 0x22ae2f885c09153 0x224c3c148ad87de 0x1e82457c4cd1127))) (q (q (w 0x22c63a687a18f46 0xf4c459c88f0e49 0x13ec1b88186916b 0x13ee3f4877a86e3) (w 0x22de0d484b90dd6 0x209245cc3e9097d 0x128425948bb9132 0x22f620684d68967)) (q (w 0x1d1245fc3bb0d05 0x1a3433b48c1900a 0x231624c84229187 0x4ea36fc7ed0dbd) (w 0x215c3a2413b8d9a 0x23260fa81d4918f 0x232e3a4889b0651 0x206640c811d1035))))) (q (q (q (q (w 0x131a366c6cd0279 0x7d40eb48cd87d2 0x23463978340919f 0xc9a469c4990b41) (w 0x47441548d5861e 0x17c433d48d7904a 0x1bb635686ec91b3 0x10b438987990ed9)) (q (w 0x44419948db852a 0x237e206800891bb 0x1bac354877b0975 0x19da0d1c5170346) (w 0x1a9438a46eb86fa 0x212c2664715852a 0x238e129835291c3 0x19da472c63d0b75))) (q (q (w 0x45c41148e7874e 0x130240cc819022a 0x112421148238a8e 0xacc14e48e98842) (w 0x23b63fc872491d7 0x19ea477c359104d 0x1caa478c5490bee 0x23d63bf88f38f46)) (q (w 0x23e625b88f7864e 0x138c41748fb861e 0x1ec43ee877c91fb 0x24062dd84b711ff) (w 0xd4a481c3a70665 0x23044014905849a 0xf72483c3db1183 0x1e8c3bf49099166)))) (q (q (q (w 0x24362f3867a9217 0x5d2487c5691179 0x15c426b49118406 0x245640287b69227) (w 0x18a248bc6550d05 0x14f42cb49198be2 0x247631f84b69237 0x167a389c7130529)) (q (w 0xa3248fc1fd0aee 0x1504473492184ae 0x249622786289247 0x11bc27f844d0865) (w 0x140a237c59f0b42 0xc1c147418f831e 0x17e41838632924f 0x24ae42584ce9253))) (q (q (w 0xf5a496c51d0351 0x226c3fd492f918e 0xe5c33383251137 0x1fea498c0f10a3a) (w 0x226c33349338fd2 0x199a49bc329126b 0x151446649398a3a 0x24f604081749277)) (q (w 0x24fe3278875117d 0x199c1a088570fe9 0xd024a0c64f0776 0x1d141eb49438776) (w 0xeec4978340928b 0x223e44787f6925f 0x1fe4380494787ae 0x5f24a4c26f0e4a)))))) (q (q (q (q (q (w 0xfbc2e2494b8226 0x199c3578800929b 0x25462488424929f 0x24d4191495387d2) (w 0x1f4a4aac3970a3a 0x255e305842d1122 0x1ab4404878b11c1 0xd0439987370d52)) (q (w 0x1e1a470c3bb0aba 0x133440489598fd2 0x238431c863f117e 0x1fa439948e18aba) (w 0x1a0c1a087339012 0x25763f3869a92b7 0xa724afc0030e1e 0x1fa43814961874a))) (q (q (w 0x25861cf89608e07 0x10b4001895d0ed1 0x1a9c3fb866692bb 0x259642f866692c7) (w 0x1da24b3c30f0645 0x157426649698fce 0x234635888d092d7 0x25b60c685350a05)) (q (w 0x17024b7c8d10f35 0xeec1ed49718bfa 0x25d631e834092e7 0xa724bbc30f0681) (w 0x16ea4bcc3a10752 0x2254341497b8422 0x75c1bc83cc92fb 0x1a9435143cd83ba)))) (q (q (q (w 0x12c431d85b68d47 0x1a9635387790f5a 0x1fd23d6c7a10b0d 0x1e8c3c5497f90aa) (w 0xcca4c1c7371303 0x8441374985821a 0x199c1e88842930f 0x1e6c3fa88090b12)) (q (w 0x1e0c3c386b10d52 0x145432784a1099a 0x26261dd89768f0f 0x262e28b80ff0969) (w 0xf5a42fc85f0b1d 0x16224c6c5891162 0x1cdc1a348af915e 0x26461c68324931f))) (q (q (w 0x199a4c9c4a10999 0x22cc1eb4995928e 0x16224ccc325132f 0xae4314496592ca) (w 0x224c2c4499b8c62 0x18a44cd8600933b 0x26864478664933f 0xd124d1c38d07ba)) (q (w 0x1abc36d49a59306 0x269e23d858e8db7 0x12ec4d4c4fb0ff5 0x17142f383df0cc6) (w 0x18dc25a49ab8b86 0x1fec3bf89ad8cce 0x1c9c39586a90d5a 0x1a7434d80028d5b))))) (q (q (q (q (w 0x1aa43bd84b48d37 0xc943fd863f0d3b 0x25aa354c6ad0cce 0x1c9e25084b5111a) (w 0x1aa23bdc63f0969 0x62c0ec477f871a 0x26c61be8666935f 0x5aa3c3c55d0f0d)) (q (w 0x3e43bf49b380be 0x26d62f3862c8eff 0x1c224dbc4410cc5 0x1abc39c47098d5e) (w 0x26e6128829c8e73 0x1cb246ac0f911a9 0x257c14a46af8d5e 0x257e2f386628e5b))) (q (q (w 0xc924ddc22d0661 0x26f631c86ad8d5a 0x1dfe3bf838d01f2 0x1c3c14a49bf8a2a) (w 0x27064d484b48e1f 0x10b24e1c6350b6d 0xe7414e47698ed2 0x223c33549c58746)) (q (w 0x272631b8666938f 0x1a9c3bc87f70962 0x27360c685029397 0x1fe436949cf8af6) (w 0x213438049d18e4a 0x275615d833293a7 0x22fa4ebc0f9064d 0x1cbc40189430c72)))) (q (q (q (w 0x1d241ed46b18d62 0x27660c5837a8e5f 0x12da4edc79f0b1d 0x18e434149dd87be) (w 0x5aa4f0c94313bf 0x1b4a42cc34710b2 0x279625b89e3914e 0xa4f3c5130961)) (q (w 0x76234ac6970d2a 0x215439146978312 0x1c163ee870493d3 0x219c26849eb8dae) (w 0x27b6250813510ca 0x13424f7c5170b11 0x278c0b349f1934a 0x5aa4fac4b513e7))) (q (q (w 0x1fa436a49f78262 0x59c4fcc7490dab 0x15744ce896a93f7 0x27f6250896a933b) (w 0x5aa4ffc30f0689 0x18fc2684a0190ce 0xf744fc816a9407 0x253e4a7874e940b)) (q (w 0x281e32783bb1329 0x5b2504c38d0cc9 0x6240dc4a0b81ea 0xc9431c8666941b) (w 0x1a9c39287f7141f 0x1b72392c79d0d4f 0xbb44da46dd8fd6 0x1b6447983248fef))))))) (q (q (q (q (q (q (w 0x224c2c648f382ce 0xc2406449b589a6 0x284e0c480de9423 0x1cac5074a15821e) (w 0x22c42c74a178ffe 0x31250dc3db1433 0x201437f4a1d80e6 0x28860c681b8943f)) (q (w 0x1ab2511c1f502ed 0xc8a356c39701fe 0x22443cb4997932e 0x28722b3c567085a) (w 0x2140be48918122 0x289617d83dc943b 0xd24513c98309a1 0x28a615d83ae8693))) (q (q (w 0xa661d682990761 0x15741d6c64f117d 0x28ae45283248763 0x28b61ed88c7068d) (w 0x131a517c5710b31 0x26a42584a3187be 0x28d6384826e9467 0xf724fdc9fb07b9)) (q (w 0x1ab251bc39303c6 0x148c35446ad8a46 0x18f42dc4a39872e 0x26a43334a3b864e) (w 0xe5c07f852310e2 0x175431a8686947b 0xae615c86748d0f 0x12d251fc0ad0195)))) (q (q (q (w 0x1fa44044a418a46 0x24ce49987ae9487 0x12d23c1ca1f0f05 0x199a446c845111a) (w 0x13424e0c5231382 0x1fe43dc4a459142 0x3640148008948f 0x236a524c3330662)) (q (w 0x1762525c6050c0e 0x1efc2ec4a4d8c76 0xd243c5863d0f46 0x123c2d0478b89a2) (w 0x19a23dfc53d0b43 0xf842f484b91352 0x1ebe3f487ae8cd3 0x1eea527c8ff0b6d))) (q (q (w 0x222c4014a439486 0x1ef63ee87bc9007 0x168c2ec8a470ef1 0x122c2cf4779896a) (w 0x291e2b8859e9117 0x252a3dbca1f0f6d 0x1f743d84a1f80f6 0x5ec00f81768f63)) (q (w 0xccc1ba8a2894a3 0x29342684a29866a 0x294e1ef841c949b 0x23aa52ac5f10ce9) (w 0x290440f48eb85b6 0x130a52bc0e1022a 0x12643184a59823a 0x1a8e351800294b7))))) (q (q (q (q (w 0x135a52ec23f1071 0x2b40ee4a5f8ad2 0x298e05580ca94c3 0xcd2532c29b075d) (w 0x23043424a67845e 0x29ae2d185d694d3 0x1d3a4eac9d50669 0xb8c0ee474f8ea2)) (q (w 0x332536c3c906a6 0x940df4a6f893e 0x29ce327866694e3 0x8ca53ac0af08f1) (w 0x29de19a84c307de 0x13023ddc7e90f75 0xfac2e047e98a72 0x3fc5204a798be6))) (q (q (w 0x2236250888c94f7 0x231253ec64f0d01 0x25a43aa4a7f881e 0x8ca4b4c3e7085a) (w 0x21da540c025057a 0x1c4490487789be 0x224610088909243 0x28e215cc3a50571)) (q (w 0x147c3344a3981fe 0x1a8635080028cd3 0xa34cc6990005 0x1aac00d40038d3e) (w 0x1a7e36280d68037 0x35a355c6c701ad 0x1c2c14a40d78d92 0x1b1e38682948d8b)))) (q (q (q (w 0xb5a14ac7110529 0x1c8418c42d78e2e 0xdce39d83728633 0x10b2364c7650859) (w 0x1dac216470b8ece 0x1c463b6842c8e1b 0x13f2216c76f0859 0x1e4427e47178f1e)) (q (w 0x1c863d385a489fb 0x19022d2c7a90b49 0x1f94320473b8fc2 0x19063f186408ecb) (w 0x196a3b3c7ef0cb5 0x1fc432d476b8fe6 0x1a7e402869e8cb7 0x1c5a16bc80505ad))) (q (q (w 0x1fe43554717900a 0xdce3fc83728d57 0x1cea27ec7f909f9 0x1f74360473b8ff2) (w 0x6e3ee801a8d83 0x1bba36cc7a30db1 0x1d4436146ef8ea2 0x35e3a880d68d87)) (q (w 0x1b123a8c7eb0eb5 0x1fac36446c58fd6 0x1a663f686988d93 0x1c2a363c7ed0d8d) (w 0x1fb4390470b8fda 0x1ade3f386b68e43 0x1d52379c7e70de5 0x1f9c3af47558fce)))))) (q (q (q (q (q (w 0x1d7e3f387c68eb7 0xa18cc7e70631 0x1f5c14a40038fae 0x1c363eb870c852b) (w 0x1b9235ec7990d79 0x1e643ab46e58f32 0x1d863cc87608eaf 0x1c42350c7990d41)) (q (w 0x1d0c35f47118f32 0x1bde3a186f68d7f 0x1bf2373c7430dcd 0x1d0c35c46fd8e86) (w 0x1aee3a186ba8d73 0x28ea38fc7430e3d 0x8442df47438422 0x84447283228edb))) (q (q (w 0x1e3e0378a7e8edf 0x1e4618983110e59 0x83e1948325041e 0x1dbe476884d0edd) (w 0x1e6624c83f30849 0x50e0a681430011 0x20343d1c7390685 0x15ac2b984328f4f)) (q (w 0x1ea616186768ad7 0x248414582b30469 0x8a419a47c784ae 0xa9c22088da8faf) (w 0xcd23eec5b90b76 0x122c2cb47e1844e 0xf8c04488b68fc7 0x1f9643688448113)))) (q (q (q (w 0xcc23f3c9090645 0x1d4c1f247eb8052 0x16e431a86628fdb 0x25723f7c84d10ba) (w 0x12ea3f8c4a50946 0x3cc0b687f393c6 0x8242dd47f98a2e 0x12c4070863b0672)) (q (w 0x2016453884d0976 0x23b4453891d0649 0x1aa64de86a891cb 0x8ee11d82410e59) (w 0x245a484c12d0d35 0x34c0c149178ab2 0x26f6077816c923b 0x4fa51dc23f14d5))) (q (q (w 0x19da09fc0030d9e 0x15e44b64a7f8a0a 0x6240aa80de92db 0x4c43514a83821a) (w 0x2a1e07b80e7150b 0x59a544c16d02d6 0x1a8a545c12d01ce 0x2a24546c05d00ae)) (q (w 0x22542c44a899516 0x141c2ac89171517 0xc540968342951f 0x8f411c87150d46) (w 0x9d41398213041a 0x2a4e18b83429523 0x2a345484a95825a 0x141c2584a8d952a))))) (q (q (q (q (w 0x2a5e2ac85889523 0x14144864a998a0e 0x16b62d6873a9537 0x229c439884b0969) (w 0x212e2c4879d0f36 0x1cf254ec10d0011 0x2a5a1cdc39b052a 0x1144052473d8a16)) (q (w 0x2a7e26d84c0952f 0x38c0b34aa18246 0x8fc2ec4aa3825a 0x2a9e09184c0954b) (w 0x150c45c4aa98a8e 0x15f42bc84329557 0x2abe07186a0955b 0xd12558c6390681))) (q (q (w 0x1dc0664ab3847a 0x1ac5314ab58122 0x2426098890894c7 0x2445ec1591179) (w 0x13041f88111156f 0x2a1255cc4db097e 0x5b4551816b01de 0x21ae439886a950b)) (q (w 0x2a8e3d2879b0e72 0x135a55dc5150b1d 0x194c3334abd8afa 0x221c3c387157f) (w 0x22531cab514c6 0x207a0acc15502b2 0x145428e882b1542 0xb3c3404aa18a0a)))) (q (q (q (w 0x1f342f74ac1859a 0x2b161538ac38d92 0xb341658ab11581 0x2b1e00b85be9563) (w 0x1dc624186c90ee1 0x1d62564c2a70bdd 0x2b2e00b83e50d46 0xc661b683190e1d)) (q (w 0xd1a1b6c71f0859 0x19aa38fc2cd0596 0xf843524acd8546 0xe0c55f4acf8bd2) (w 0x2b4601d85d8957f 0x2b4e16782cb14d5 0x2b5602e80f702d9 0x12d425d83e10fe1))) (q (q (w 0x2b6623485d495af 0xe45684adb88c6 0x2b7631e834295a3 0x16da56fc43707c9) (w 0x84c5634ae18b46 0x10ac2148482958f 0x2b162228ac495c7 0x2b961db86570d05)) (q (w 0x19fa573c4450b6d 0x2ba62af858d08c2 0x1f7a575c3b707ad 0x1992576c65f0b56) (w 0x38419b49c39386 0x27de02b89f695df 0x35607380d50969 0x19da566c2a71599)))))))) (q (q (q (q (q (q (q (w 0x1b640b34af18d16 0x5b44f5827495e7 0x107c22883f893d7 0x10dc21d86a495eb) (w 0x120c35d87748d4b 0x1a02047c43d011e 0x17e433a46bb8cae 0x32257cc3a515ef)) (q (w 0x11e257dc0af091a 0x2bc246860f0822 0x1f3c2f64afd8afa 0x1f6c3054aff8e22) (w 0x2c0e23d84229603 0x2baa582c43b11b5 0xbd43894aeb8706 0x1a2c57c4b0785de))) (q (q (w 0x2c260fb881295f3 0x2c2e3a288730d05 0x2a0c531c1f714c5 0x204c176849d161b) (w 0x19344174b0f85f6 0x1d041e14b11904e 0x2c4e587881e8e83 0x2c5655f888f15d5)) (q (w 0x20f258bc64d104d 0x2c6e4178b198c8a 0x84c02e8ac70035 0x163c34d8437087a) (w 0x1ebc3d08a9513ee 0x1ff43ff87390db6 0x17a433188010ff6 0xbbc17a870f11b6)))) (q (q (q (w 0x2a342f4842c8037 0x215c42e87030cc6 0xf6c3a287470e92 0x193c2af85590036) (w 0x22fa00dcb150776 0x193c550801b1516 0x20bc41b8b111636 0x1ff632488388037)) (q (w 0x6c41b8a8d8bbe 0x275453b401b905e 0xd8455b887b0222 0x29de43d85550c9a) (w 0xf5a550c74f07ad 0x2b9446d4ac79616 0x1b543a483d695cb 0x236c54283811617))) (q (q (w 0x27e40b64a85885a 0x2c764398684962b 0x10ca534ca6907b5 0x29da58fc5490a6a) (w 0x2c3c1ed4a7789b6 0x207c54486d50e92 0x2c3e2898517085a 0x2a541c086a1160d)) (q (w 0x1e043a7873907ae 0x3cc02e805715ae 0x1fe41f08a849643 0x1274586881f1642) (w 0xbec17782f51026 0x10ca542cb0f05da 0x207c41c896d15fa 0x1a9407988130bbe))))) (q (q (q (q (w 0x10b456b843508fe 0x27dc5448ad50b1e 0x1d3445386d50f42 0x2a141ed87470e92) (w 0x156453b882b161e 0xeec131815f0abe 0x14145568ab8886b 0x192452e89428d4b)) (q (w 0x1ce443988bf0c72 0x1a942c487a50f36 0x2c4a352c4db1556 0x20ec352882b0a2e) (w 0x1634230842c94bb 0x1d3436a87a11512 0x29741ed8a690e92 0x1a944158a8f0a26))) (q (q (w 0xe6a52ec3bb1076 0x22fc17782f50cae 0x1d3c43983db07ae 0x212c3d2879b01e6) (w 0x1a944158a5d0b12 0xc6c58883bb086a 0x191441e883b106e 0x135a00dc82f0036)) (q (w 0x21aa21ac159155a 0xf6c3a286a590ae 0x29763db827290d7 0x8fc2dd89d304e1) (w 0x1f6430549d38b46 0x28ec23285d894ef 0x2a1611f85a30bbe 0x2a2606681c5018d)))) (q (q (q (w 0x2ae624384910865 0x29ca00dc1f10035 0x2a2c4214947928e 0x2bf622f85889517) (w 0xf6a586cb0b02d5 0x258457b4b0f962a 0x193c4b24b11853a 0x2c8639c87c09627)) (q (w 0x265628e83931329 0x1c42591c9a107ad 0x1da2592c55f0ab2 0x256a593c55f0ab2) (w 0x212a594c657062a 0x12da595c51701e6 0x128c5484b2d914e 0x2cbe46886fe9523))) (q (q (w 0x1dda58ecb1d0f35 0x21cc4f04b318fbe 0x203434249e190ae 0x22c645885889667) (w 0x168c11f8a5d0bb1 0x14542c44a5d8bbe 0x2cde23f858e966b 0x14742c44b398a26)) (q (w 0x5b43cf858c9677 0x20141be89ca967b 0x2cfe0928008900b 0x3225a0c4050865) (w 0x215c1a14b438606 0xf5c31c8b458e8a 0xf725a3c393132a 0x223c1ee4b49938e)))))) (q (q (q (q (q (w 0x23a41fc84209697 0x2cfe0888b3e969b 0x1cba352c3bb0d49 0x1274211472f8daa) (w 0x8c20d4b4f80d6 0xfe420d40238846 0x21ae1dd886a96a3 0x130a5a9c857068d)) (q (w 0x22a425a4b558222 0xcca5abc5891153 0x229c4f347eb8fd6 0x162444a867e93cf) (w 0x2d66327867e912b 0x19ca5adc613133d 0x3225aec5f70a86 0xcca5afc303015a))) (q (q (w 0x2d8e0918b61938a 0xf5c0b3837d15dd 0x2d9610d85ba95df 0x1f3a56dcadb0b19) (w 0x2d9e2f683e70eae 0x2da63d9890b0961 0x229c2f483e11091 0x2bf42c7484990ba)) (q (w 0xee4122834095fb 0x2db6123834496d7 0x1c4c38786a11212 0x118422e85d496df) (w 0x32256dcadb16e3 0xf7200ec0cb003a 0x3dc25d40c985f2 0x10c42a74b7387c6)))) (q (q (q (w 0x7ac4f7454f8aa6 0x27be08a83328aa7 0x201a445c5751115 0x4640be4b758e76) (w 0x14e42634b7780f6 0x2dee2f8867296f3 0x65a5bec5050b35 0x18dc267419786ee)) (q (w 0x162444984ce96ff 0x193c4b188069127 0x258e28e83971086 0x7ec5c0c14702f5) (w 0x18dc4494b8380ce 0x11ec20f4b8592ca 0x1a543a983e6970f 0x217e42f866a8ea7))) (q (q (w 0x170a5c4c0970199 0xd4a5c5c5f5045a 0x25f42c44b8d846e 0x134c45085d492fb) (w 0x2e4645085d8971f 0x12fa5c9c17f0349 0x2e5e2728b9587de 0x1a025ccc4990c65)) (q (w 0x293c25b4a439486 0x26ee1d189ba9737 0x224a5cec11f14cd 0x2e7e2848557094e) (w 0xe44566cacd07b9 0x167e24c859e9743 0x13de27884f70969 0xc925d1c13509a1))))) (q (q (q (q (w 0x2bcc3954ba5861e 0x12fc01584c095e7 0x1fe60f287f8974f 0x79428b87f302cd) (w 0x1e44a547f381e6 0x2ea60f2858e9297 0x12ea5d5c1f102cd 0x21b25d6c0f30a2e)) (q (w 0x29ca5d7c55d0776 0x28ce29183931466 0xc922a9c55d0aa5 0x18543444bb191ea) (w 0x1a2417481dc9767 0x2ed642a896a85d3 0x165a444c4e71111 0x131a5dbc49909be))) (q (q (w 0xcda5dcc12107e2 0x7fc2cc49b19362 0x2ef624d85989777 0x1a225dfc49f0b39) (w 0x247a5e0c6130ae6 0xfbc261491f8d1e 0x2f1607f83249787 0x2f1e309857f0d11)) (q (w 0x2d425e4c5470cf1 0x12642cc4b518046 0x1e325e5c57103f2 0x28d43da47a38f46) (w 0x2f3603d8174946b 0x24f25e7c6af0f69 0x3cc4f64bd183f6 0x1f7c391832497a7)))) (q (q (q (w 0x7ec03f817297ab 0x1d1c4538bac97af 0x2f665a283d6975b 0xbec1ed4bdb871a) (w 0x260440583ac97bb 0x2f861dd868097bf 0xa220cbc1ad032d 0x17c42e141ad8616)) (q (w 0x2f960fc859a97c7 0xd0a5f3c5550759 0x2fae1878be98776 0x2fb633a832b0b85) (w 0x2fbe3e087391285 0x2aaa470c23f11c1 0x45c4114bf189b6 0x15f445e482389ba))) (q (q (w 0x2fd6037817497e7 0x2fde1c981e307ad 0x22f62b884df1179 0x10725fcc4950b31) (w 0x16725fdc48f07d6 0x243c2194bfd8932 0x1ec3cc490f90ee 0x10345fd890e8f33)) (q (w 0x59a487c06f029e 0x2ec425b4bfb83c6 0x14fc0fc85989763 0x300609a8bea97ff) (w 0x1ffc601c38d0cd5 0x2cce39c8b32980b 0x33244bc8970d09 0x5a2603c4970132))))))) (q (q (q (q (q (q (w 0xe9c52a4c0993c6 0x303624386309817 0x101424383ef0835 0x304630b862a981f) (w 0x1092609c1eb07ad 0x9541454c158932 0x305e0858bc284ab 0x53460cc06f02f5)) (q (w 0x236634888d89837 0x30762f8868b0ce5 0x5da60fc11d0669 0x10640b94c2183fa) (w 0x42419a4c2382ee 0xd541994c258452 0x30a61aa87d6984f 0x2192615c38d07ad))) (q (q (w 0x122c5ad4c2d81f2 0xd125adc68f085e 0xf1c4ec4c2f90de 0x30ce14e89c51863) (w 0x6da61ac3090606 0x1cb261bc53f0132 0x2dac1a283b501a2 0x8a41984c398682)) (q (w 0x30f61fe89fc9877 0x25e430883010c55 0xc0414646118cf6 0x12f41fc4c3f84a2) (w 0x13c42164c418056 0x193c4304c43888a 0xb41184c458a2a 0x170c2e082bb188f)))) (q (q (q (w 0xa3c16c828a8577 0x176416882489893 0x122453a42498baa 0x1454327889494eb) (w 0x3b408086a2912b 0x313628a89ca9897 0xd0a627c11101bd 0x215442b813510de)) (q (w 0x314e1ba829c98a3 0xb0e33b86730586 0x24e23c8c7910649 0x5ca49cc64f072e) (w 0x14dc45c4c558102 0x4e4559821c9173 0x1c4c38786a10de6 0xc8c156866a98af))) (q (q (w 0x316642e88ed072a 0x24aa62dc45d0805 0x196a62ec3bb0aba 0xe4c4b24c5f8e22) (w 0x2c2c0b34c618a3a 0x318e15a82849617 0x2c3a522ca450bb1 0x21ea587c05f05f6)) (q (w 0xf241a94c6589b6 0x127c10380ca98cf 0x31ae02f816c98d3 0xdea1b0c26306c1) (w 0x1ccc3404c6d81b6 0x26aa638c3bb18df 0x157433f49ab81c2 0x14544384c738c9e))))) (q (q (q (q (w 0x31d61f784c490e3 0x234a606c6131819 0x13ac50e48d389d6 0x31de0428172943b) (w 0x11441fc85f10cf1 0x12c428281bf004e 0x106a63cc4ad07be 0x28c263dc3fb08f6)) (q (w 0xbfc51f4a3181c2 0x31fe042817498fb 0x2ba422e863712d5 0x320e47a84b49903) (w 0x321632788010ccd 0x18ca643c3fb0841 0x3102644c5f7092a 0x13a460b4c41889a))) (q (q (w 0x322e1aa87e0982f 0x1e623c7c4eb0f1d 0x1a2c605479989d6 0x30de1028c369817) (w 0x3092607c4db181d 0x13943f44c2586b6 0x212628f88488fd3 0x1f1a487c4e3121d)) (q (w 0x7ac4ca47c7800a 0x2c3e0f68b0e932b 0x274a044c0fd0111 0x79459549d38bbe) (w 0x28ee2ef8a3a9657 0x2b3a3e3c0710f8d 0xac5a64acf8a3e 0x20c4094c8d8842)))) (q (q (q (w 0x1c40044c8f9042 0x11440dd4c919042 0x144c2164451889a 0x168c4bd4c938a0e) (w 0x3be0778aae92f7 0xd9c0688ad10e59 0x9bc1938323059a 0x1c243578977068a)) (q (w 0x2abe11f830f0e72 0x2abc13782a30645 0x8fc18787090d5e 0xb54597826e955f) (w 0x28ec11f85df15a6 0x2b4406886a095a7 0xc9c2dd8345002e 0x1bfc476884d10ae))) (q (q (w 0x8442d1830f0e02 0xc9a597c23f0bbe 0xc3c3578aaf001e 0x19442528764955f) (w 0x110456486a107ca 0x16ec2dc87dd0026 0x9bc01b8aaf0f6a 0x1d5c3e68b2f04e2)) (q (w 0x176454287130d8a 0x2b4c2d1823f0bbe 0x1d923eec211061e 0x1d92255c6590956) (w 0x1d5432983e50fe2 0x2b4e22087691586 0x1d9434a84a30fd9 0x1f7456986590956)))))) (q (q (q (q (q (w 0x16ec2dc8441054e 0x9bc5428aaf0f6a 0x177c2ec8271006e 0x1832251c5a3047e) (w 0x86419344ab8faa 0x90402b82708fab 0x17e418486328483 0x1fb647a83288fbb)) (q (w 0x30ba542c53511cd 0x1342557c85710aa 0x16ea569c4a9025e 0x2112597c327179e) (w 0x30be0b3886790ce 0x18fc33389a91481 0x25d42eb49a98c72 0x1264272859692eb))) (q (q (w 0x325e1ad89ee992b 0x5b40b580d11595 0x326e09784ce9933 0x327603682530515) (w 0x4bc64fc3fd12b9 0x1592650c845099a 0x12c22b2c70b0f2e 0x1a8c3a9842d0a1a)) (q (w 0x4dc18b83448f2f 0x147c4db84b09947 0x40a4dbc85d114e 0x31da081c6950d96) (w 0xa8410f4ca586b6 0x5140848176843f 0x32a61278284994f 0x4d409b81390205)))) (q (q (q (w 0x125429f859c9957 0x12142b9859c995b 0x32be1c886668ae7 0xf52064c1ed0191) (w 0x2d161dd830f168a 0x6e417382c118a5 0xb060ec88cf036e 0xd0c1a080390279)) (q (w 0xfc02184d6827b 0x19542b0867e919f 0x32c60ff81d698a7 0x236a659c7630805) (w 0x214265ac5610ac6 0x10e42c44cb78622 0x137441744398b1a 0x94c14644dd902e))) (q (q (w 0x44c0044cb980da 0x10e42164cbb820e 0x1a8437d824a997b 0x1e4a660c5cd197f) (w 0xbe446d4cc38e1a 0x3e44cc4cc58ee2 0x332630e862c998f 0x17ba550caa11019)) (q (w 0x168c4bd85b90882 0xacc3164ccb8422 0x1a543594ccd857e 0x87435086f48d67) (w 0x2b5c27a8c5e8deb 0x2d5a62fc8a70e76 0x5ea667c5570a0e 0x252c0a1800900da))))) (q (q (q (q (w 0x334e09a8c2e99a3 0x12443144cd581e6 0x11744ae4cd78bee 0x5c1f080d10076) (w 0x12c426688450b0e 0x229c4ac87a1096a 0x128440388091016 0xed45834cd98aba)) (q (w 0x2cea66dc3d707ba 0x18f42eb4b3b83d6 0x1ce466ec915068a 0xf04637897699bf) (w 0xc9a637c2450c0e 0x841434ce18422 0x26e42ee4ce3851a 0xc9400a86f49373))) (q (q (w 0xc842df4ce58646 0x4ee34c813a8643 0x339e14b829b0755 0xcc214ac2950e81) (w 0x138c49e474186aa 0x33a60688102927b 0x33ae2ad85570ed1 0x283a676c2cf0c15)) (q (w 0x2174476852301fe 0x4641ab8a66941f 0x2f161c58bc494cf 0xfc408d84e9098d) (w 0x33c609284c499df 0x33ce18781350685 0x33d63b4875b0805 0x33de0bd80d902f9)))) (q (q (q (w 0x1a0267cc23f12ed 0x1b6c0b44cfb9496 0x2e1e1fd8b8699fb 0x1a6a51aca350b71) (w 0x46c0be4cff807a 0x340e1fd85dc9a03 0x170a659c6a31965 0x18fc5d14d058412)) (q (w 0x311c2e04d07868a 0x44c0b94c478b86 0x342e1be83369a13 0x343625880171955) (w 0x343e02580470799 0x344601580db0011 0x15740f8813510d5 0x15745d784d290d7))) (q (q (w 0x34560a4887c9a27 0x86a68bc08509d6 0xabc2dc4d19802a 0xe2438a4d1b8552) (w 0x22cc1ea4d1d86fe 0x18146258c429a3f 0xc943328a73048e 0x21744bb8681117e)) (q (w 0x1d1c42b887311da 0xeec18783d50e8a 0x2cc245fc38d0c9e 0xe4c52085231352) (w 0xc44189823a9663 0x348e303870e9a43 0x182366c6990d99 0x4e452646b38d66))))))))) (q (q (q (q (q (q (q (q (w 0x7c41ed4a4d87fe 0x349e076813a9a4b 0x1ede4c387b714d5 0x2ebc43787a70d09) (w 0x261e2ae81350776 0x12dc694c3e31941 0x34b611b89889a57 0x344c43785d312b5)) (q (w 0xeec4c3855d175e 0x14245254d13826a 0x34c625084b09a5f 0x1a82458c8b107b9) (w 0x21bc3d34d3393ee 0x4d43d3c3ad10da 0xdf41ea4d358776 0x34e610883229a6f))) (q (q (w 0xa32590cb210bb5 0xc441914d3b80a2 0x34fe18a83409a7b 0x14ec2b884d90b31) (w 0x350e36287cc9a83 0x351610682f504e9 0x16ea50ac1531429 0x10b26a3c21307c6)) (q (w 0x137c5174d498ac6 0x352e06a813e945f 0x1a6a6a6c51f0cc5 0x1a8a6a7c70f047a) (w 0x30aa6a8c12f0266 0x4d44464d5383e2 0x355e27285989aab 0x4d401b80351a0d)))) (q (q (q (w 0x16fe10d85be9a0f 0x35661de83b70e25 0x32924dbc4a1136d 0x18d42eb4d5b822a) (w 0x342603c8d088baf 0x1a6a59bc519166d 0x9944bb4d5d8272 0x91c526426587aa)) (q (w 0x357e08d8178949b 0xe09e80030d9d 0x2f4209ec47d11b5 0x7cc5ee46cf8226) (w 0x35862718c7e97bb 0x358e02b813302d1 0x13420cdc19b07a9 0x35966a886a307fe))) (q (q (w 0x12c2491c6911245 0x1f7a573c3e115ce 0xff456c4d6789ea 0x11945ac4ad99942) (w 0x18a6b4c563099a 0x2b643b4406383da 0x245442a84a10d36 0x1c343c9852695b3)) (q (w 0x11cc05584128f27 0x13b26b5c41f0196 0x35b6210841f0932 0x1e54293842b0805) (w 0x4cc6a881e30ec6 0x35b4028816902da 0x149e0af84c907f6 0x1a223cacc5b0999))))) (q (q (q (q (w 0x17ac3324d6f8d1e 0x35ce6a88c929ae3 0x1c3a6bac03d04e1 0x194c3324d7785ea) (w 0x9c410f82729af3 0x35ee21f8752843f 0x25a26bec0130ea5 0x13440b484630026)) (q (w 0x12dc21f884509ee 0x2ff227bc4a1096a 0xca26bfc68f0aee 0x10b26c0c2110716) (w 0x15842b1864f136e 0xe2410a83289b07 0x18e01b80629b0b 0x35c23b0c76114ed))) (q (q (w 0x1a444694a778722 0x1a3c5fe4d7183fa 0x35fe0fc8d7e9b0f 0x18ca6c4c06f0011) (w 0xd5c4814d8b8be2 0xe0c6bc4d8d822a 0x363e2758bd09af3 0xca2178c2f10e1d)) (q (w 0x349a6c8c20b0712 0x19542164d278202 0x364e342868308ca 0x1d0c19482af0bdd) (w 0xec09d42af8422 0x365e055804e9b2b 0xd9e32b83670d05 0xf9a6ccc45d0b19)))) (q (q (q (w 0x80c4694d9b8eaa 0x367e27581769b3b 0x368628f850d0ed1 0x171a178c2f705e1) (w 0x1acc13842f78be2 0x1a6c38782f10596 0x1ace1c28d3c85e3 0xbc611d82f104dd)) (q (w 0xec69ec0d10275 0x1c3c32c87de9b47 0x12d46bd84b68cb3 0x13d41b5876a9af7) (w 0x2a616980a886d7 0xb4e1a0836f0fbd 0xaba106c20d0e1d 0x15046ce436f8fa2))) (q (q (w 0x1dae01b8d7489eb 0x13d26bac03304e1 0xe46ba4d9d8d22 0x2ff23b5c76b09a2) (w 0x15042cd4d7583f2 0x5240fe8d9e9b4b 0x2a4e09b8a929b3f 0x100a2ffc5ff0461)) (q (w 0x6741eb4da7847e 0xc543ef419d833e 0xb4e18a82d2833f 0x7ac21684370b1d) (w 0x36a600b81030d46 0xd4a0cfc653033d 0xee43894dab82ae 0x165e24c85969b5b)))))) (q (q (q (q (q (w 0x36960fe84eb1b49 0x17126d7c0851829 0x185452d4db18452 0x36ce62c8ce494b7) (w 0x36d611285f50b8d 0x25845d9c3cb1765 0x16e26dcc3331b6f 0xf2c14e4dbb8b46)) (q (w 0x36fe5d087129b7b 0x36fa6e0c44112d1 0x2440174dbf957e 0x371631c83229b87) (w 0x31fa6e3c1fd1439 0xa841ea4c7f89d6 0x1c4a672c32319ca 0x28726e4c37f0712))) (q (q (w 0x37143334dcb8406 0x13ac04288c49b8b 0x37363458db8918b 0x16ea6d7c4eb1b5d) (w 0xf2c1744dcf8b46 0x37461e5868885d3 0x4ac0b78c8709a1 0x7d40fe881c82df)) (q (w 0x374e0fa8c76990f 0x36de3458db715e1 0x21f26eac1f91b0d 0xc2c146487d89d6) (w 0x21427581789baf 0x376e029816a9bb3 0xa72471c14d11c5 0xa246eec301060e)))) (q (q (q (w 0x25c0c5829c9bbf 0x37864bc81bf0372 0xa726f1c2290e81 0xf4a6f2c3c9078a) (w 0x37746064de785da 0x18cc16f89609bd3 0x17dc2488cd70cea 0x377430a862e9bd7)) (q (w 0x19d4225839f12c2 0xdea6f6c5f70ce6 0x8843a04def878e 0x356e0fa8d5a9be3) (w 0x37ce12780b1009d 0x3340df82ff12f1 0x35aa6fac4930132 0xb026b5cab507f2))) (q (q (w 0x15dc6ba42c18312 0x37e61f1869a9bef 0xc8a6fdc5771b6d 0x1c4a6fec389042a) (w 0x3e46934dff86fe 0xbcc05f4e018076 0x354422e842c9c07 0x3dc2c68a990872)) (q (w 0x36aa702c55d02c2 0x23fc2dc4e0784a6 0x38261bd829c91ff 0x2584705cde51209) (w 0x34ea707c3a51c1b 0x5960b2824d0602 0x34ee036814702e5 0x92a160c1410581))))) (q (q (q (q (w 0x13ac60d424b85a2 0x2fd62758bf49c23 0x384e07380f70d45 0xe7c4b0824d1bbd) (w 0x3856113801f0fd6 0x2b9a43ec08510f9 0x385e42688a70b46 0x8d270cc1491bb1)) (q (w 0x386e55a80cd057a 0xf5270ec2ad0645 0x1672676c68119da 0xa7270fc6910916) (w 0x345a710cde5135e 0x2b041ea4e2386b2 0x6246f281d89c4b 0xb7c66b4e279b6a))) (q (q (w 0x23aa714c9791912 0x238c64e8cb9078a 0x32e61018c7e91d7 0x92e4bb824b0d09) (w 0x1a6c38783c11b25 0xd9c00c82a90d46 0x12dc1938325087e 0x4546e542a9861e)) (q (w 0x30860a48c209b97 0x22715c833110a 0x2d82716c15702a6 0x20943f08e2d14da) (w 0x2d86070855503f2 0x38be40f80f3102d 0x3842ae8e2b16c2 0x20f25b0c55d1066)))) (q (q (q (w 0xf7c20f4e2b8c8e 0x2d865b08e2a9c63 0xccc4ea8e0b1389 0x3843f0c7e11c5a) (w 0x224c6d188ae9c17 0x329441981e10a2e 0x3cc07e81491c32 0x1284705881f1c5e)) (q (w 0x2d860708b610676 0x1e844228e050999 0x2092652c4a11302 0x10fc3c94b6196c2) (w 0x37944e28df09b47 0x94c71683530792 0x1f84086811f0012 0x154c28b88a88fc3))) (q (q (w 0x193c59848a98942 0xccc4ea8e0c9663 0x20e42d18b311076 0x30a441b8e2d0c96) (w 0x2cc640f84a11916 0x37941108c630661 0x2403688e304a6 0x2702614c1190212)) (q (w 0x22da4e0c64f0726 0x22de29083e1011a 0x270441d8e151c59 0x24147044c638942) (w 0x4a411080db1bca 0x318c70787eb0e82 0x270441d8c29095a 0x1f8459884a1103e))))))) (q (q (q (q (q (q (w 0x28a23a0ce2b16c2 0x163a3f0c33312c2 0x21543ce84d1170e 0x1d063a088249663) (w 0x1d045b0c3551049 0x36401f815c8e83 0xa325c3c3390516 0x374614cddd1922)) (q (w 0x375a631c2630316 0x6e422a80a10106 0x76a050cc63036a 0x38ba22ac2e305c2) (w 0x207c4e080e11b8e 0x5040a380089917 0x15745ef88449b8f 0x323c0f68b0c97bf))) (q (q (w 0x2714180828d00a2 0xfe2586c26306fa 0x12c20f845188a2 0x28406c815d1922) (w 0x21045c38c630442 0x4ac1318499161a 0x12b46e5881703f2 0x209c1dd85a70992)) (q (w 0xccc22a89c4970f 0x1240ae80d901ba 0x205c69a8555170e 0x209c2648dcb03f2) (w 0x2f7c41984a11916 0x1263a088270256 0x77206ec52f0865 0x271458682e305c2)))) (q (q (q (w 0x62c0c48c2882bb 0x434648445584c6 0x98c19c828b170f 0x11446b64c299082) (w 0x43464880091a1e 0x75c0ec82e70666 0x372c0fc826308aa 0x169c26484ad1082)) (q (w 0x34d42aa815d0cfa 0x7e46e58817026a 0x12da173c8270776 0x1cec70983171bf2) (w 0x229c25085a307fe 0x95c4c2800888ab 0x1da426884551072 0x1cdc5678d831302))) (q (q (w 0xb9c11b83470e62 0x15842b1815d1082 0x205c09a8d350aaa 0x193c25081f91b96) (w 0x374a0aec8270776 0x2f7c09a8817022a 0x1d04413815d1066 0x154c419415d8092)) (q (w 0x38bc3ff8dd90f42 0x148c4e0866701c2 0x12840ae881f0726 0x372024c0490c9e) (w 0x1a3c6c38cad16b6 0xb9e618829c82bb 0x11560fc857702b9 0x12441e865d0b4e))))) (q (q (q (q (w 0x278e4f1886497bf 0x22618c4a1096e 0x7640ee81890162 0x1341ef8d6c98c7) (w 0x4341308c311922 0x12b419c8c2901c2 0x205c41382630992 0x31244e24c299082)) (q (w 0x2146e382271082 0x1d345d088da9917 0x1b641da885d159e 0x5ac42c8d0f8da6) (w 0x31241438051046e 0x2e8a6e9c3010592 0x2d3411b83fb1722 0x343c5864b4d851a))) (q (q (w 0x2d34028827902d6 0x12b41808dd3044e 0x271416485a70942 0x2e7c32188390b46) (w 0x12840f888930ab6 0x3646484b0d8a2a 0x8841838339051e 0x7140504d0f84c6)) (q (w 0x324413c80d905d6 0x374c41c85a3169a 0xf2c32186150602 0x12842568d0f05ce) (w 0x210409585a704c6 0x224c5cf855b161a 0x322c40b84ed03e2 0x145425084c9095a)))) (q (q (q (w 0x286413812b1066 0xce461489211539 0x21041738221060e 0xc04127828c838b) (w 0x2464881c504f3 0x7c45868841130a 0x356c40b84ed026a 0x13244138263095a)) (q (w 0x1d045ef80a11066 0x371a050c049107a 0x205c44381fd16ee 0x27cc52041c58b02) (w 0x714079892183c6 0x278a4f9c4a10256 0x38bc40b8a4103c6 0x21f24f1c81f0942))) (q (q (w 0x209c40f89e313e6 0x38c24f9c0a10e82 0x13442588a9d87f6 0x1fec23d885509f6) (w 0xe4c335885f0fea 0x2c360f585230942 0x199c044863516c9 0x163c3d887ff0ee2)) (q (w 0x12c43ce877d1216 0xe4c0f58523100a 0xf6617983d8969b 0x1d3c0cf88db0772) (w 0x163c40987a50f36 0x236a5b2c47b093a 0x1ef41c385d9048a 0x13443c2878910ba)))))) (q (q (q (q (q (w 0x190c20f883907f6 0x2d341ef85a916ca 0x17ac2f48ceb0de6 0x224c5cf855b161a) (w 0x7ac29182630942 0x27cc41980850726 0x278c024883d103e 0x1263a088270142)) (q (w 0x1bcc34d83e31699 0x12842f585e919d6 0x12c22d4c55b0aae 0x13ec3d08a411b52) (w 0x16a433587fb0ffe 0x148c25085570ab6 0x19470145a98726 0x2d9435a871308ce))) (q (q (w 0x1a64350881308f6 0xf8c5eb85eb083e 0x201452b866b07be 0x1b0c453885d159e) (w 0x18d4328865307f6 0x259445787a50f3a 0x98c25085a9166a 0x57c1c981eb0a46)) (q (w 0x207c4f98833010a 0x4dc09580a113c6 0x1d0441380490272 0x196491883a8093) (w 0x205c050c1c510f9 0x19440f81e3038b 0x15d421944679066 0x1ad603288328b53)))) (q (q (q (w 0x282402c5751c3d 0x27ce41980a182be 0xeec5498cff068d 0x1b442b2876910ae) (w 0x30c40b3846307c6 0x38bc40b8bd319aa 0x207c290850f13e6 0x22233c4670d6a)) (q (w 0x42408c832f1952 0x21f440b456582e6 0x209c233812b026a 0x78c4fa44679066) (w 0x205c40f8e2f0d6b 0x4d4549c0651483 0x20cc23389f3102e 0x371a233c8270942))) (q (q (w 0x27ce1d38d5b1082 0x1ddc453806d1661 0x46462084b50012 0x36dc6dc80e10212) (w 0x157441e85550d16 0x207c28b84a11126 0x207c0f585a713e6 0x1b40044b0d93e6)) (q (w 0x31dc2b281090232 0x1e7470b8d928acb 0x2a3c2ae8cd9133a 0x145c25083bb0aa6) (w 0x15ec2194b3183d6 0x36dc6f68c0d169b 0x20e4598883d0d16 0x2243518085187e))))) (q (q (q (q (w 0xc042b281fb1026 0x145c250837d12c2 0x15964f9881f03d6 0x229c4268ae71b25) (w 0x3f43ce86350d46 0x157466c899d0d06 0xeec4548553151e 0x2cc60f585170942)) (q (w 0x18542a6857b0d11 0x37b44b085650796 0x207c598883d0d16 0x1596256858113e6) (w 0x82425a85a311fd 0x190c19880e11072 0x159433a85e70666 0x4ac28b84a10d16))) (q (q (w 0x4dc09c8b31107a 0x15964f9881f161a 0x23fe2ae8baf1089 0x141428b88e7103d) (w 0xb9c2aa8bb293e7 0x27cc5208893074e 0x7c4250868b15f2 0x23fc41e82e7902e)) (q (w 0x119c2b28817026a 0x1d04024883b104e 0x21640f68c8e8093 0x15dc6b7446780a2) (w 0xb8423383bb107a 0xa3c143823705ca 0x30ec13189c50602 0xb961148dcb102e)))) (q (q (q (w 0x229c36c898109ed 0x278a233c7310e6e 0x20dc41380a105ca 0x1e400442e59066) (w 0x7122b2cd3b02e6 0x209c41982e5026a 0x8a408a8334838b 0xa3c1dc8de685cb)) (q (w 0x19ac22382b111b6 0x1bbc3ff892d070e 0x1e04485806d0e9e 0x38408c8a570012) (w 0x2e7c449855b0fae 0xb9440f839303d6 0x128428a8229184a 0x27d407083348563))) (q (q (w 0x1284158881703e2 0x228a158c5150452 0x19ac22383710ab6 0x24b40d28b3b0cce) (w 0x242c377879d0ffe 0x295c6678781114e 0xe4c0f587d701c2 0x4dc40b8d5b103e)) (q (w 0x1454158812b026a 0x1d0441384a1038a 0x2dea0e2c049106e 0x258461d42b18d22) (w 0x207c28b8a4085cb 0x20ec1148be286e3 0x12441b81c5088f 0x71642a84d48093)))))))) (q (q (q (q (q (q (q (w 0xa2c14782d905c9 0x2c2a172c229010a 0x207c71781e30776 0x135640b837d074e) (w 0x20fc2168a4d0d45 0x228e4e28c9690b3 0x24b608a89c50671 0x16ea586c69b19d5)) (q (w 0xf46594b6596d2 0x21541a38ba316d3 0x4d43da87ab0e72 0x2f7e398834297af) (w 0x59c0b480631745 0x18e09a86d91302 0x30c2612ccfd0f19 0x1e2a614c0f303c6))) (q (q (w 0x1aea3c5c3ff048e 0x1aee32b831516ea 0x7ac59881391125 0x1574250851701d6) (w 0x2dd61de88429663 0x1a8c03187371529 0x215448a88589877 0x3106683816a987f)) (q (w 0x35941ff82471721 0x322e1fe89b49723 0x23fa64bc51513e9 0xfec1244ca9826a) (w 0x11ec649841f0dfa 0x12dc2c68adb07be 0x215445387bd0f36 0x2b0a124c7850f12)))) (q (q (q (w 0xf8c4808b9b042e 0x144c1248c3d1942 0x7c42508ccf0aba 0x17ac65a42178b46) (w 0x1bf652784b08493 0x2e42024c0491049 0x446044a4f8b46 0x30ec1f18901096e)) (q (w 0x368421686b71c26 0x4d43c585a30a3e 0x67c67d4b918942 0x1ddc2f585e910e6) (w 0x193c2d184b10dfa 0x1ae47098c3a9813 0x30241f083e3085a 0x1f942b085631722))) (q (q (w 0x205c1dd81350f16 0x1a4433b4b918942 0x14142a08a409813 0x2e4441d84d51812) (w 0x22ec40b81350942 0x1243a0882704c6 0xe4433085be9723 0x1d141218b528b7f)) (q (w 0xeec3408ced0c16 0xd1c01e8ba296a7 0x2034404873912b2 0x2f5c2df8b53187b) (w 0x128407380f71c26 0x4d41dd87e50ac6 0x341c20145bf8c9e 0x1b6c42a81691746))))) (q (q (q (q (w 0x12dc3c087770e72 0x1f942b184a10b7e 0x182a2dfc1350776 0x202c1a3868105a2) (w 0xf8c25780630e6e 0x1bcc3ad87d90b7e 0x368421687110d6e 0x158c250864f0a3e)) (q (w 0x4d41dd87e50ac2 0x20ec26a8c088b7f 0x205c09a85050b7e 0x98c45d88271722) (w 0x32d226ac7410092 0x2afc65782d10bd2 0x1ffc1a386810cc6 0x1ddc485873910e6))) (q (q (w 0x16fe32783bb0f02 0x18b41fd827b0bb9 0x1fbc4c085e71746 0x86c1a387310e6e) (w 0x180c30583910486 0x4d4131868116a6 0x1f6461e864f0776 0x10b438886f71c26)) (q (w 0x12c425a8b7307c2 0x15842b184a10b7e 0x209c09a83bb0fca 0x98c45d88170e82) (w 0x290403280491072 0x12845c8849909aa 0x98c45d8817026a 0x86e0248741104e)))) (q (q (q (w 0x18c61d803d131d 0x1e4c35c81e317a6 0xf841f184af085a 0x20da031c1350942) (w 0x278a10dc8330436 0x20f4419865d08aa 0x25846ee8a5a84f7 0x9ec41d88c3073e)) (q (w 0x20f4419868f0a0a 0x290413d806488ab 0x205c09a84a108aa 0x98c45d821b1066) (w 0x86e0248741104e 0x293c13dc6431071 0x20dc675842d0d36 0x39c5cf88ff107a))) (q (q (w 0x224c2ad8c9701ee 0x209c09a84a10a2a 0x98c45d881703e2 0x115610d87410092) (w 0xf843988add0df9 0x128422a8acf0bd2 0x98c45d8817026a 0x12441b8741104e)) (q (w 0x32222ac21b0a2a 0x19ac3b888010e9e 0x236c1c885eb10be 0x1454449855b173e) (w 0x13560f881350942 0x242c31a87ff0cc5 0x17a41f084b10dfa 0xed41dc84d48b7f)))))) (q (q (q (q (q (w 0x16fc3a0882708aa 0x205c41b821b0a2a 0x128413180491176 0x1154173883a88ab) (w 0x4d410d88ff107a 0x209c13188bb102e 0x20f210dc7410092 0xe7419b42e79baa)) (q (w 0x105430f85f51372 0x1e2c41c8db10b86 0x7e434d8bfd0b32 0x4d425085631b42) (w 0x155428289e30452 0x205c07b80e701c2 0x14144f182e70932 0x6b222ac8330aaa))) (q (q (w 0x13561318813191e 0x35b419b807d170d 0x2c2c1ef83fb06fa 0x13540f68c3113da) (w 0x4d413184c9095a 0x187e40b89e30452 0x187a35bc5dd1071 0x11542338347046e)) (q (w 0x209c40b85a7026a 0x11541dd82e688ab 0x20cc41389e30aaa 0x7b457742e78a0a) (w 0x1d3c1a3823709aa 0xa2222ac6db0e72 0xf540f682ed191e 0x20f230fc26307ae)))) (q (q (q (w 0x14141738d351afe 0x20cc413881713c6 0x1bce397816a85cf 0x198a37bc6391361) (w 0x1e0440084b11b82 0x8dc685861e8e5f 0x187e3a78739068e 0x1e4e25883df0b89)) (q (w 0x187e114861f0f02 0x38425a84550f01 0x8a409a84a10c3e 0x184c2194455902e) (w 0x361c65686890a5e 0x271419b48c38d1e 0x204c647849b18fa 0x230a4c7c1f904c6))) (q (q (w 0x7e441e83b30aaa 0xd435049b19066 0x7b41a28dbf02d6 0x1b6c42e898f0dee) (w 0x39c07b874f0e72 0x22343c6878501c2 0xeec1dc89b1108a 0x4d441982e708aa)) (q (w 0x209c40b89e30452 0x325c070861e85cf 0x145409a84a103e2 0x341c5b78cb288ab) (w 0x5ac5d186f71742 0x1ce436d88550ffe 0x1e043bb890b0e9e 0xed41dc8793026a))))) (q (q (q (q (w 0x39c07b855b08aa 0x145464b889301c2 0x4d425082e703e2 0xb9e1148827102e) (w 0x11563018d031071 0x1d0410d82e7088d 0x12613180491176 0x209210dc54117c9)) (q (w 0x202c34340498092 0x13343c489810f7a 0xb9e1fe85630c0a 0x111e1aa812b1c1d) (w 0x18a30fc1090011 0x3354614850f0ac6 0x20cc032881f03c6 0x128454983bb102e))) (q (q (w 0x18e40b81351066 0x37a206ec53f01b9 0x361c46180dd078e 0x171a343c57703f2) (w 0x2d3237bc5f307d6 0xc0431847418afe 0x2a144518ab90c2a 0xa3417086888f27)) (q (w 0xe7c4b08ddd0c2a 0x1d04170c35b0666 0x228e0428ded01c2 0x5c458883c703b1) (w 0xfec2808c8d1be6 0x13446e380090a9a 0x215408c81091b6e 0x12d42aa877705c2)))) (q (q (q (w 0x128425688a3111a 0x2144f98ded0b02 0x228e1e38ddc82e3 0x261455c8c910849) (w 0x230e1318a851082 0x1cec25b831f0b75 0x23ea2ddc8a7109a 0x3594621498f8432)) (q (w 0x2bb442283130ac6 0x2e6c3c287770432 0x12842dd84b71202 0x26c607c85a30c9e) (w 0x33c6b6807d1921 0x13242688d6507f6 0x28224dcc81704c6 0x21744f1c3290b6a))) (q (q (w 0xe343c687850d5e 0x21144dc8d48949f 0x26c41ef83e3149e 0x3e43bf86690a1a) (w 0xe3425084ad102e 0x371a4d8c64f0092 0x36bc43e817d0056 0x26c4442808503fa)) (q (w 0x352465049b98b02 0x143410c8d5114b7 0x3e43bf86691202 0x1ee4568887d102e) (w 0xe3425085bb0f0a 0x168c41e864f0092 0x143452d45bb8256 0x1dfc0998d51149e))))))) (q (q (q (q (q (q (w 0xf846d7881701f2 0x26e42dd83df07c6 0x20f432780490942 0x33dc01580088b77) (w 0x2140fe8daf02fa 0x33d2015c581110a 0x21142688563006e 0x1284369878502d2)) (q (w 0x21744f188e4806f 0x19a4286803711da 0x205c01bc0f90efe 0x193c1c684a10056) (w 0x26e632588268057 0x4ac43e8817026a 0x16ec41c87c70056 0x20f441b80490636))) (q (q (w 0x38922ddc68f0057 0x8643c887c7877a 0x1e0435783291b0a 0xd0a4f1c747100e) (w 0xc3c1dd83fb144e 0xda52dc8ef118a 0x128452d88171362 0xde3278049071a)) (q (w 0xc3c1ef80e11761 0x23bc6d7820318fe 0x12dc47289e29363 0x296e325883893c7) (w 0x10b42b18a859942 0x278c1f18a4f1aa2 0x1dfc09986690a1a 0x26c440b835f01f2)))) (q (q (q (w 0x28e440f80370256 0x193c1c6831b0942 0x16ec024868f107a 0x371c0bd45bb906e) (w 0x221404282031296 0x242c60246698b02 0x252e3238826910b 0x13322ddc5bb1075)) (q (w 0x11b42094a3987f6 0x1772236c421084a 0xff45c74a938c06 0xb042b24acf8ac6) (w 0x32741128de48583 0x41c089800911c6 0x16542c981490582 0x41c61042c18406))) (q (q (w 0x207c10182c119a2 0x171a160c64f147a 0x8ac1f9828f0c4a 0x7b4409456580fa) (w 0xbb418589fb0b2b 0x89420c892691c7 0x164c5368e211b6a 0x192c209492783f2)) (q (w 0xfac60a841b00e2 0x16642b685750866 0x12642b28e2d124e 0x2704282881f03f2) (w 0xb0440b80f90efe 0x16ec02484a10992 0xfcc2e342c19076 0x1a3c41e49278456))))) (q (q (q (q (w 0xa22160c2c113f7 0x38b4471807d0456 0xd6440b812b069e 0xd2c34b8008869f) (w 0xc1c7104a3d84a6 0x389c6484a6d8602 0x98c51e82890832 0x9347104a3d94da)) (q (w 0x1f41f982891b6a 0x2251eca6d147a 0x318c7104a6d8312 0x28f411582251bca) (w 0x3052112c1f90b26 0x10cc1f586f70506 0x8942cc856d0aea 0x89624c81f9069e))) (q (q (w 0x2cc21983eb083d 0xa0e0048c91008e 0x207a1a7c86f0649 0x1dfc2828523044a) (w 0xb041ac881701f2 0x12441d838d0b76 0xb064768db2844b 0xc8c55f83b918ad)) (q (w 0x1abc42e8c590686 0xe343c687850e72 0x1abc6724593861e 0x1abc6d94a3d8e9e) (w 0x312a56ec78d0f0a 0x1c4419285a5149a 0x1cec4db87bd1302 0x158c2b088ed1b06)))) (q (q (q (w 0x1f9439887350e6e 0x128432783bb0686 0x27ec2d2c30f071a 0x12441385a70256) (w 0x2bb62dd883b044a 0x205c334c9b10cd1 0x169c25085a5026a 0xc3c356881f071a)) (q (w 0x20ec1128049104e 0x13da112caed0b76 0x1cac42a86d91216 0x8944fd44f78e46) (w 0x23943698168844b 0x11b22ddc0190022 0x53411583f304aa 0x95604283590286))) (q (q (w 0x38407f8cb9103d 0x27ee1f985c49363 0x313419185b51805 0x14541c688ed10ba) (w 0xf45864aed861e 0x1e141a284d1108a 0x3b40808aed0e62 0x524413830f0d52)) (q (w 0x14541c684a10256 0x120a577c9bf102e 0x16242c3877503e6 0x293441f85571896) (w 0x40407684a110b2 0xd142318b6890b3 0x2c3625084d1108a 0x33ac4c98c5b0b0d)))))) (q (q (q (q (q (w 0x312c34d8763169b 0x40442c8b0d0272 0x1e143ce87b901da 0xc3c57686a90e62) (w 0x20dc2df8647104e 0x14541c686930942 0x89441980491076 0xfcc0b7856496a7)) (q (w 0x4046e3859300f2 0x52441386a901da 0x14541c684a10256 0x2da62d389bf102e) (w 0x377c55c822b0505 0x7740c5818d0312 0xd141d9823703b2 0xffc16087310686))) (q (q (w 0x164c42284d10aaa 0x3b42d382630942 0x207c1c686a90202 0x12c2141c30f0d5a) (w 0x221621b843b110a 0x18d419f8a3d0e5d 0x161c26585d50bb6 0x21643068429110a)) (q (w 0x1cc43ce87b916d6 0x2b7416087db107e 0x98c14181391896 0x1aa408080ed0b4e) (w 0x14540fa8085071a 0x207c4df88170942 0x9ec024830f0d5a 0x2da432388270507)))) (q (q (q (w 0x20cc349867d16a6 0x89611280491076 0x1574539897f1089 0x2c3219fc5150583) (w 0x349c34e4429861e 0x1e1c539803b0ff6 0x176e28a838d0942 0x1cec19185ab0cc9)) (q (w 0x176a2d5c8ed10ba 0x157419f8a73127e 0x176e5218a6a867f 0x2f1234ec0ff1151) (w 0xc3c4c5872f91ea 0x229c42a8d2a910b 0x1440b686d30da2 0x333c1318513042e))) (q (q (w 0x157461781330942 0x2d5c0f8804901f2 0x98616c8260842f 0x25a247ac28f0516) (w 0x11cc20e493f8032 0x147c28688da88e7 0x262e6a185ec92ff 0x28f61ac8d171065)) (q (w 0x16941a185ab0e61 0xc3c327838d0942 0x4ac33445a58776 0xc3c356881f0b4a) (w 0xe342508a3d104e 0x38ac41980491076 0x1cbc53d45ab902e 0x11bc6d74669861e))))) (q (q (q (q (w 0x8944438499118a 0x209c334881f0406 0x1284024883b0b56 0x26ba2d5c8171066) (w 0x122c2194669878e 0x12842df8aee8e5f 0x23d2462c5150092 0xfcc115864302de)) (q (w 0x21446288370b26 0x20f46e3800b028e 0x209c35480ed0b4a 0x1454250812b0292) (w 0x5be41d8049071a 0x164e53988750761 0x14541c6833f1079 0x1a6c3ae8b4c867f))) (q (q (w 0x216421481390d32 0x1cc43c2879d0f72 0x3b42508aed0b7e 0xe3428a86a90202) (w 0x169414188368b4b 0x20ec0248647104e 0x161a0b7c67d02de 0x5bc19f42838f2a)) (q (w 0x12441d88170b56 0x238c00e859482df 0x4ac0e98e2d185e 0xf8c542433f8aaa) (w 0xdc09989e3149e 0x147c32785a70056 0x155469a88270a1a 0x7e43bf850517fa)))) (q (q (q (w 0x20f425089c1103e 0xae024838d01f2 0x379413f827706a5 0x1bdc2f98db51732) (w 0xcfc015883707d6 0x15d469a8433104e 0x12645fe85550ada 0x14144e0881f03f2)) (q (w 0x3e441e84a10efe 0x207a015c049071a 0x3e425089210d0e 0x4d44a540379066) (w 0xac024803704ef 0x5bc41d82251066 0x20ec024816f137e 0xde58a83d68057))) (q (q (w 0x2f120b7c3fb083d 0x221c2cd422591da 0x6de0c681b684ff 0x3e4250855d042d) (w 0x327a10bc1f10092 0xfec549433f87fe 0x89611287308b2b 0x371c0898343103e)) (q (w 0x7f443e8a1d0256 0x345c413830f0776 0x23ac00445a58092 0x7d463b8d09020e) (w 0x1a7440f85ab8292 0x169402485bf9066 0x107c0c584508d0f 0x25e43138ddd009a)))))))))) (q (q (q (q (w 0x1146624828f0516 0x1c8c14688571a59 0x82411a8327060e 0x384083800908a2) (w 0x4ac0fa8c771a12 0x1a1c413830f11fe 0xc6c256869d103e 0x169c042802b0092)) (q (w 0x207a228c5a51066 0x371c5e28a1d0226 0xd0c39888ed03fa 0x954413830f0776) (w 0x21f427584c90256 0x50c47f882684ab 0x95409588330aca 0x12c455c8e308acb))) (q (q (w 0x12da2d2c5050a6a 0x229c1938d7b0032 0x174c35b462791da 0x1a1411b83fb0c06) (w 0x201c1a0868793fa 0x38431387310f0a 0x4e409b81f518ee 0x209c18783bb11fe)) (q (w 0x128434e881f0b7e 0x20dc12a88330aba 0x12422888370aca 0x1e2c625832484ab) (w 0x1c343b383b506fe 0x23b470b873b085a 0xc3c015865d0942 0xc3c5ef85a30092)))) (q (q (w 0x9141a444518092 0x1c541fe81370772 0xdfc1b58c5f0d46 0x37f419287d5096a) (w 0x23b4453873b1c2e 0xc3c015865d0942 0x1bc21a4c5a30092 0x87428381850dba)) (w 0x4dc355838906fe 0xc9419384b50002 0xc3c47688a70c4e 0xc4a1110a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69288037761435769936287948907093327878),(1,6287759921559154487898967522721796),(13,8412530502476195242009),(14,7674638256168252850309),(17,118761216065669),(21,1135000021809946709),(27,2287666498711490560008),(36,761165517469425716),(49,30076866645367727083922414337849221160),(50,123707206115452),(68,2048751176628746425861783922286597),(71,2988723844902211919876),(80,1013411083376205977),(84,1216014784571498502),(100,1441184869127495697),(106,12544200348019135275027),(107,130869245464505973024653331),(110,123709890871453),(119,1823973793681547270),(129,15717068780756244143063044),(157,1992356458997280194564),(158,240187571441019947888413081617),(159,3173083187703512612868),(161,100615582834820),(172,14429642884),(174,77078319186390184499609757),(178,5679530306271738107567407213232148),(183,114362363740231),(184,2854842515467639323622278735697761599635496982),(199,999920078253432979),(203,981888633421389970),(205,11806195456741503901717),(206,1441203012210237461),(207,15237573608719084118071),(209,240186059803931909357631078412),(214,761199607497760904),(219,8117553768722064375948),(226,15237433991083321770006),(262,14610276201829253849125),(263,762589200042650530363560067078),(267,230051984048263800355268608504184332271641),(269,9445872500154973225117),(271,6004316231099598000573751083728900),(274,1400666216913584157),(285,31131979875570177766735876),(288,89464348038143194538647559),(292,2576175537620538743601358491303982),(293,520002970203373528736757681221962320642054),(298,636356797016076351722970865749),(304,1035927981732978822),(306,792375319181330021054232731685),(315,140193571217431),(316,828758550046113927),(317,2089062),(319,77379554490089510772932632),(321,58492969205788484080612352138458841094),(330,4648863265240792809516),(332,138551150149788),(340,285877396580008237677388548201110116890268877482770438),(343,60487095108641116949374121985440030740),(344,139103590686940),(348,1153060604975915181),(349,1062975418825867432),(352,314474552489432276285918773270),(353,1153060607593275566),(361,124833028297934009629335590),(363,124825649438156246720233486),(368,5192928284427612432709168779133064),(370,9335083926778918805657),(371,38387232159450403762200638),(372,9445881505701805949078),(376,402911604487568148167359253387199425593348),(379,139103590449316),(396,19042574141505591390339090),(400,881445952805698018997334089749),(415,31133160660864922755940356),(420,567619070521377446126572259874361573539846),(423,846844077627690166491336065044),(432,101717040627753),(435,1720444882952626235),(437,15053110685878018875453),(438,167681563672652),(439,67797849085458154250345060816981925908),(440,5756068751472759291926),(441,126035017979635242799349786),(451,1711436584052023325),(461,37478951172067865758367772),(470,1720444885033271351),(472,14093884498192760496183),(486,76774980719648480066453646),(492,11806195463339513217041),(532,56830784619348350871457589387518427140),(534,224306412503116),(538,972895730703843460),(540,1585320401457225760),(547,9334903782244068171799),(552,1884584488870819091929528181348552873917997078),(554,91266915024967),(563,93997672215712058747043860),(566,8486475169086804394118),(567,77379554463061318557016224),(569,7969930302377627345032),(593,59488956659663841706005026728650768388),(597,1783494729120989230),(601,12544200349122673803284),(618,92919873962000),(622,119311306506264),(634,1153060607928541337),(635,93393209305904744159690772),(637,3449173),(638,126035018123768025208995866),(659,25578642799083826083611401080736112883199134302212),(679,1135030266232471708),(681,12987079838376353505309),(691,4649007398023202455628),(693,140202833862860),(697,9445881507354093674656),(713,38388006895682650913603639),(714,127004733988935),(715,1153045214564942040),(719,1153045214564909216),(720,9445746396616225038496),(722,841875699426501891853336092754),(724,123710025187532),(725,828762948092797081),(726,126035018155287723565793317),(733,210467942521330384915268796421),(747,13208422760010325221414),(749,314473646274736963223181312038),(767,76473302878739515617616004),(776,77380587570814084632092829),(783,815235655193903236),(787,8458012418423302814398211323740166),(800,1927607717301207090),(812,1022658159721837666451467911212),(813,14905536733288342437946),(820,9408839379524223475862),(835,7748727257968783166556856375558183),(842,213856219611140),(843,8191210140627708854419),(844,216055242866692),(845,218254266122244),(846,4685909891720541544477),(847,124824616366432827151122451),(848,222652312633348),(849,224851335888900),(850,1860056471401062422),(851,15385147558008749203476),(852,4612100396326377136148),(854,562996686222671901),(855,3547445),(856,1860056471401062438),(857,1387177408666705956),(858,27808430166940115682902036),(860,3350793),(861,38387453497858540018556983),(862,3318031),(863,3350799),(864,3481873),(865,3547409),(866,213858904293420),(867,216057927548972),(868,213861052039244),(870,3172948079714691497988),(871,7969700589106730508421),(874,3449113),(876,3514649),(877,3547417),(879,3219739),(882,3318043),(883,3350811),(884,2892061),(885,140754468700221),(886,3514653),(887,3547421),(889,2287612455515962130440),(890,30224768984008543076139012),(891,15369609380),(894,267426484283635825972804730948),(897,3449129),(898,3481897),(900,3547433),(901,216060075294796),(902,220458121805900),(903,217707194990636),(904,222657145061452),(905,222105241501740),(906,224854020571180),(907,124826092304153396034289690),(911,1396146124343336982),(912,216060880781411),(914,13023964316573926596628),(915,38386973855493776128655380),(918,2140029502323630850052),(919,123709689569484),(921,3137847),(924,3547447),(925,1878068121400131634),(926,12987079838376621506589),(928,17114587340),(929,881506399244266231986032812052),(935,3547457),(936,3187015),(937,3689691126247949647876),(938,3252549),(939,3318085),(941,3252551),(943,3252585),(944,1472738107891236910),(946,1945622115810689074),(948,217709342736460),(949,846840451219166216171825692679),(950,107598382910851808959569961),(951,126034354072493372836585513),(952,405368501919383568),(956,2109625644956638041457145573326868),(957,1531274456545517588),(959,563000536660877337),(961,2810153),(963,4686035998007800537158),(967,127008693756039),(968,762589200042650530362150666244),(969,77380661434324081922252953),(971,56494725369673081613575009960063975428),(972,125909182128261),(975,2892057),(976,3514721),(977,1544768760739938326),(979,38388006882169101574660118),(980,1153060608734363821),(982,1932097572764876880),(983,3449189),(984,3481957),(987,272378244514577812723161440294),(989,3449191),(990,3481959),(991,9445872500154570481824),(995,14094753694022032130095),(1002,11363649242107861958661),(1003,1031425481885687956),(1006,1153060606787821713),(1007,1860053722890649650),(1008,7047484998005965422740),(1009,9445746397716005191887),(1010,38386863152510234679238678),(1011,2213848007116409045024),(1012,139103322153108),(1013,103366442524805),(1014,1535760461839237140),(1015,126035128867289459990429732),(1016,3136320334185749331972),(1017,3579051193653321211926),(1019,130855843242033),(1020,3579051193653321211912),(1022,1761382),(1025,3137877),(1026,1139534415548506272),(1036,689132662241525788),(1041,1139528917520195737),(1055,12618036870511105556559),(1056,6936804533563372576901),(1057,1720444885033271358),(1058,1540282755446382614),(1059,6383316631413488566420),(1060,1878069770868924493),(1061,314466089898014508338383159316),(1062,3416421),(1063,28412966809682178847457288),(1064,11363577188362316300313),(1065,11363577188362450542617),(1066,3383639),(1067,3383607),(1069,25691961310803128658108438),(1070,3416445),(1071,37782916796576829731733536),(1072,37783433354953239219109920),(1073,37783433323428041827393568),(1074,10330568524683647590420),(1075,1265563178176782358),(1076,1265563178176757782),(1077,4685909891718528237593),(1078,12655038443398636167190),(1079,1540282755446104086),(1080,12544348973408069525524),(1081,3383679),(1083,123709488226454),(1084,118761551200389),(1085,118761551470725),(1087,13208364209916567396422),(1088,14563876948),(1089,14563311640),(1090,3579051201351647666205),(1091,14563409944),(1092,1013430876733087897),(1093,1153045214162182304),(1094,3468402264857574031380),(1095,3121473),(1096,7674552683927042113669),(1097,29319919527919614859411478),(1098,38388006954232195318456352),(1099,38387453493361538668937248),(1100,101716973527080),(1101,3121461),(1102,119307280056406),(1103,7932847631706153353351),(1104,2941271),(1105,140200551784617),(1106,2548021),(1107,3416405),(1108,4685909891720541347860),(1109,16980418756),(1110,16980418773),(1111,29319919527919614859722784),(1112,3579091739246187642912),(1113,2629941),(1114,1391646373744869408),(1115,2048733844561317598386226358026257),(1116,123709555384525),(1117,101715093651496),(1118,15101255815),(1119,38388006922700398239588400),(1120,3137857),(1121,5192923321483932260594362027942045),(1123,2629943),(1124,7010469897823791005838),(1125,1445688469291827220),(1126,990910679573176468),(1127,999917878961578119),(1128,1860020734655873062),(1129,1153045214430232729),(1130,11363577185613537116185),(1131,84122639433780),(1132,1139536614907412668),(1133,3320765255823988736044),(1134,959370087072440467),(1135,118210855846020),(1136,38387195238940657773371433),(1138,15384967400829514850324),(1139,1153060607593193629),(1140,118761014739080),(1142,3416373),(1143,101716168220726),(1144,1153060606586618013),(1145,18135842874288826065534996),(1147,1535756613347213332),(1148,25692699239112873404039188),(1149,25692699239113973116993556),(1150,14563876950),(1151,4685909891720541560854),(1152,257522057164249056065618214932),(1153,1139511872942481556),(1154,7010591510958125162646),(1155,210560637861920),(1156,1787959290313760772),(1157,3514709),(1158,1153060607593250925),(1159,1031448024155627655),(1160,68010047053911997807755400),(1161,1013428677844189334),(1162,3383655),(1163,1720444883154198590),(1164,1153060608801546448),(1165,77380587521269540660576461),(1166,1270064574820999191),(1167,1148541614534819993),(1169,139103321890973),(1170,1153052360450875589),(1171,129757741392005),(1172,1153060606787821737),(1173,115465033918152339079282710),(1174,6789217066326187810969),(1175,4685743240939793858592),(1176,37783433305389451108917273),(1177,3121509),(1178,1391681012522254396),(1179,37783433282875301464145940),(1180,14020097521897922011165),(1181,972894631258988692),(1182,7932820611758193541265),(1183,3689754181594427990053),(1184,38388006873147058443141158),(1185,1396185707164614694),(1186,226503556562976),(1187,4686035995257343541280),(1188,11400556238304780271652),(1189,2089014),(1190,15369674916),(1191,1445724208050700348),(1192,118761014722696),(1193,118761551667336),(1194,37783433305389451108974621),(1195,4095636601008770613294),(1196,3449175),(1197,38387896201690914952200230),(1198,3320765255821304053764),(1199,1711498158918287452),(1200,139100905971886),(1201,38388006895683748747452445),(1202,37783433305411993916112928),(1203,1387141674270367780),(1204,3689754181594427990020),(1205,12618144956902162448454),(1206,139102919516317),(1207,1589804757013643302),(1208,139103590523076),(1209,1441221703438303264),(1210,886458763938104537795170590758),(1211,1396149973036736550),(1212,139100905914525),(1213,107598235332395619655786537),(1214,38387896215219308503482400),(1215,37782363340203724858834988),(1216,3514711),(1217,2810167),(1218,846777897163399315),(1219,4685968444013389733913),(1220,1396185707164639270),(1221,4021840609816753848364),(1222,3579091739246321958944),(1223,250089580634885929502739955717),(1224,1387177408264028180),(1225,1540282755446382662),(1226,563017030140674077),(1227,2287666510258040504352),(1228,2287666510258040471572),(1229,140753461969069),(1230,38386973855493775927328800),(1231,9445868003702574022860),(1232,1445724208050831420),(1233,4612235516959112167456),(1234,1544764912113598486),(1235,1585381974309830688),(1236,37782326446705681365180436),(1237,69217054376098769127833685),(1238,114860497212360430753120276),(1240,68008313041953016970125333),(1241,10330361346455935041553),(1242,29319919505397767626555414),(1243,15385147574503235821645),(1244,1892406),(1245,1031425481885720733),(1246,10330320812410021150725),(1247,563003285439946777),(1248,4686035991410394767380),(1249,940942028867007175288410374204),(1250,103915996954781),(1251,1445724207111176252),(1252,1711436584052219964),(1253,15385147558010427047996),(1254,122060556427421),(1255,140202498285725),(1256,2531609),(1257,31133566403654604560826376),(1258,101167217877140),(1259,11363577184513824161817),(1260,104466222637213),(1261,1265564827779727392),(1262,1531332180906229780),(1263,1720444882952634419),(1264,15237582613717973393446),(1265,21103969137146765621025590898126389254),(1266,1265558230038773780),(1267,15385021453372368724036),(1268,2810165),(1269,257506036793989633953746812936),(1270,26297272838392927807021076),(1271,846777897163399321),(1272,26297162157928486757777430),(1273,9445872475957327798357),(1274,27808430166941764950343700),(1275,10330424401798990340103),(1276,2629913),(1277,15369273477),(1278,12618144956902162473030),(1279,1396146124611698710),(1280,1544752266052026376),(1281,1540278906014556182),(1282,2213825479221123923976),(1283,4686035995257209282592),(1284,1711436586065690677),(1285,10330415389651463372805),(1286,8117414157133615890579),(1287,15385147554160458506269),(1288,7674624745369370738828),(1289,86321730322579),(1290,117110270566547),(1291,15790975927630359339028),(1292,1445708812874547232),(1293,3579082725449997352992),(1295,7969822190145430036613),(1296,8117553784115428565140),(1297,7969822188495894134932),(1298,1441184868859117585),(1299,1400667318371532822),(1300,9298019301845659517076),(1301,1400652473018236948),(1302,2287643989510319243286),(1303,1013430876867526816),(1304,990910679572062229),(1305,4686035991410395086877),(1306,267426484283635801780595769380),(1307,1441220603456757785),(1308,1540340480276619346),(1309,13208364209366676987945),(1311,7674638264415596716168),(1312,5756068748723980222486),(1314,257522661627167870579594543126),(1315,9445746394417134698656),(1316,846777897163350150),(1317,38387490413869084560539692),(1318,108211478896886720403791879),(1320,7969822190145161576581),(1321,972891882009985093),(1322,140754468774076),(1323,102765373077730827700969554),(1324,972894630655205529),(1325,1499238),(1326,31133566412661804285370376),(1327,8302021240249378193558),(1328,8191210148874247389329),(1329,936845490053595281),(1330,1135011021691650204),(1331,1031424932129742981),(1332,4685968442362444513312),(1333,13208364209916567396390),(1334,86322065752196),(1335,8301827554674377588872),(1336,66497856797758229383905413),(1337,1711437685778513980),(1338,1071978770998018193),(1339,1711436586065633325),(1340,1876173),(1342,1720444885033402430),(1343,140754468438109),(1344,125355601207437),(1345,118209647976595),(1347,15089819488500987387925),(1348,7674638251220450508936),(1349,38388006895683750760792096),(1350,118204547244073),(1351,4685909893919564873760),(1352,1531277205727518788),(1353,127006881923183),(1354,1396149973036507155),(1355,887303695062114436),(1356,12987079838376621940768),(1357,1153060605445120093),(1358,114358336675909),(1359,120960709206164),(1360,210560637960224),(1361,13023973324872827199510),(1362,108202698242201285109932073),(1363,990910679572979869),(1364,1139529467276206237),(1365,139102718173389),(1366,14967038156),(1367,15237433991081509568534),(1368,14094708658021262041135),(1369,11437229051169969717255),(1370,7674638256169058181253),(1371,999917878961651844),(1372,1786065),(1373,12987070831176964505632),(1374,972895730905170070),(1375,208915598639163),(1376,1720444884831576111),(1377,4575283472122610548780),(1378,4575283473772683313201),(1379,4686022485557973057568),(1380,1639378441399271473),(1381,3099395315889445421062),(1382,114859759342597480693211168),(1383,314470019275912684101796749334),(1384,13208337187768711176199),(1385,1540278906014343187),(1386,10330559509787811454981),(1387,841829755485587614731245502468),(1388,4605245458077011133855380658710488512095895556),(1389,886471457437845056170932953120),(1391,1459212464192790532),(1392,13134568226422474448964),(1393,184724061036560),(1394,945824576877196547209141010476),(1395,881516070503235683983752314957),(1396,115465402853049207104331808),(1397,1441221708136013856),(1400,140204712886460),(1401,1391629878721429524),(1402,68916594074378699415814276),(1403,140754468438189),(1404,140204712566957),(1405,932341890627543180),(1406,1585320401323024416),(1407,4021840617514677665836),(1408,1837529677708247086),(1409,118760544469073),(1410,32946549363266367393218604),(1411,222105241526313),(1412,10805813264),(1413,2287666498711490576404),(1415,279245718563225617),(1416,1153060605311492270),(1417,38388006895683750760775712),(1418,1445673074249859080),(1419,1761334),(1420,1761406),(1421,1032278),(1422,1589840494832894014),(1423,139103053660317),(1424,11474370266987869290534),(1425,4612235516959716245536),(1426,1824027674583752780),(1427,1783495277937418316),(1428,4685896367176019271718),(1429,38386973864499874327928857),(1430,1878047779361161236),(1431,257522057164172478927826354196),(1432,2576123541720889508418066762145813),(1433,1400689310483333182),(1434,12987070831177568526368),(1435,12987070831176427241489),(1436,12986944723789791100945),(1437,1585335794821480477),(1438,29319919473846178935898120),(1439,117110136283270),(1440,119861197504711),(1441,7674633752568625479820),(1442,4685743240939995267094),(1443,37782510810560876977037334),(1444,4612172457768705720352),(1445,209460992016416),(1447,118760544542855),(1448,8412688191693260423366),(1450,972894630655205523),(1451,29319919527918515347783700),(1452,1720444885033402462),(1453,1148556458747240655),(1454,140754468643021),(1455,936844940499099788),(1456,101717107875892),(1457,959367887847800989),(1458,257522057164280582913217036324),(1459,4021840609817492029444),(1461,1396172513025081391),(1462,11437445226701466550279),(1463,51509674068472335329081600336944316420),(1464,13208337187768711651407),(1465,12544240884268098854917),(1466,1720444885033271343),(1467,7969822201690503454853),(1468,9335065929974743072916),(1469,140754468774108),(1470,9445746397715736297565),(1471,1540298698834763798),(1472,7969822190145161461895),(1473,972878684850626695),(1474,309514329740872988338164072470),(1476,62870636653085369849487496),(1477,15369412781),(1478,855785096552300583),(1481,85839452097665674579779604),(1482,125908847100117),(1483,125909182677205),(1486,1031425481885589637),(1487,4612122917624860639254),(1488,14020966716625668907040),(1489,12617964804669589348377),(1490,1387141674270367764),(1491,120960776315013),(1492,12986944727638283100185),(1493,1261061223655587860),(1494,11843246591219194896409),(1495,12655038445049581330454),(1496,25692699239116721896177684),(1497,140754602934447),(1498,15237582615368918777926),(1499,1153045214564942039),(1500,990910679572783237),(1501,8302034753247350751377),(1502,8302034753247350358161),(1503,9445746397716004733073),(1504,1153061707440578750),(1505,125908578640020),(1506,1387155418031472669),(1507,140754602811582),(1508,1139540462392541341),(1509,1013430876934693021),(1510,7969714099905612644485),(1511,2924853),(1512,972861642219094161),(1514,36875853429412795251048468),(1516,2287666511357552099350),(1517,37781219506949421613187094),(1518,1441205211233591313),(1520,1720444884832075831),(1521,16980418724),(1523,1720497661725876279),(1524,1396185707164614678),(1525,1396185707164639254),(1526,9445872506202756686005),(1527,1616862088905768998),(1528,139102651064525),(1529,118761685901447),(1530,8301755493232384573575),(1531,1441220604396281881),(1532,8302034753247350726816),(1533,1261023840260243476),(1534,1153045214564941984),(1535,8302034751047790600349),(1536,11437553330685045284889),(1537,1711436585126035509),(1539,7563957791726800871560),(1540,139103322210492),(1541,1148557008569802909),(1542,140754602811568),(1543,125908511531215),(1544,1153051260871901359),(1545,1441205211233746973),(1546,123709555245192),(1547,125908376821907),(1548,7969822190145161576583),(1549,7969822202790015082631),(1550,140204712960220),(1551,959367887847719065),(1552,8302007711856162185364),(1553,7268845915344198615188),(1554,1544748417559986184),(1555,846777347407683732),(1557,1441220604396478496),(1558,84628017489329076144701465),(1559,28412966877236173258014740),(1560,26297272829385728552280084),(1561,1148517422460141725),(1562,1148517422661345425),(1563,8301958157414907936913),(1564,6287802009404685512048074960191492),(1567,562163752206663922295627062543898512605188),(1568,6937351691901245574968838457573383),(1569,1837528577726980174),(1570,38388006945224996063715360),(1571,1062975418221822120),(1573,1842018980395655174),(1574,15385147560759206117436),(1575,959366236768223379),(1576,15237433991081979469849),(1577,1720444884026613847),(1578,6789122479188201341073),(1580,15385147558008279416877),(1581,1468229559052197894),(1582,115465033918153988346667030),(1584,4612235510914549547037),(1586,118211795656837),(1587,828762948495523990),(1588,8301827550826086908040),(1589,10330361346455935025169),(1590,855787295843983507),(1591,4686022490505305563183),(1592,1400689311288770615),(1593,14093884498193632993367),(1594,125908847075476),(1595,6789163015433339715732),(1596,6896645722447979659015628014657618),(1597,118760409800775),(1600,7748752081750438496603893685411872),(1601,1391662868097286164),(1602,1945624866401779772),(1603,88520954478620),(1604,1153060607928934576),(1605,255044968012293734397450125334),(1606,8412688191692588884104),(1607,9194242064),(1608,80273543823400),(1609,1837521980522930254),(1610,1153045214564942037),(1611,309514329408786528776199782420),(1612,693271812246240726328182636550),(1613,12617996332616565071891),(1616,465523393665058907057361380230751223595012),(1617,1396163716931960851),(1618,1062190940680720776838831611925),(1619,65289927187903518518485139),(1620,4685909891720541560857),(1621,26296165952668867930267652),(1622,9445746397714998100125),(1623,1711436586065559597),(1624,8302034716959037333646),(1625,3763487110841554223108),(1626,38386900045993434027507756),(1627,11363577188362718978073),(1629,86321931657350),(1630,123323420545420914286247968),(1631,30829305680793252013326340),(1632,274854424721399925251499933700),(1633,191870819483724),(1634,27203819665191653647720494),(1635,25691961333321128002977817),(1636,76775497444674020832575662),(1637,7383678546517717019819654160678953),(1638,130855843766437),(1639,29319808824936074953621524),(1641,28412966877248818111520788),(1643,140754468847821),(1644,948300457214053257685785829461),(1645,14906410396427116421152),(1646,1022632168259496368033604354070),(1647,1072180899670766655730818007062),(1648,11363649242107862130708),(1649,828759099802173573),(1650,53175367061161308051770947012514693126),(1651,103915929854108),(1652,15717068780757343856017412),(1653,1783478785128718412),(1655,120960574496901),(1656,990909029164687493),(1657,11437373172956055117849),(1658,3763541157889266212870),(1659,7969822190145161552008),(1660,11437445230550093045801),(1664,65289853400915678338285701),(1666,15839567909),(1670,56494056017969720086927536568496480277),(1672,108312298430598),(1673,38387896242242555199545369),(1674,8302007711856162185352),(1675,1013411083510423705),(1676,10773132750418941878293),(1677,13134550210374361653293),(1678,224854221955118),(1679,169878707732528),(1680,31131795439656287464644612),(1681,14610393324560448962604),(1682,1441205211233648665),(1684,3813567642067318199992365231652444036218953734),(1687,2576175538225075449395465706487852),(1688,1531274456680013892),(1689,1002816058657857559997156835332),(1690,4686035996358532849689),(1691,175934544527408),(1692,11363649245956354228265),(1694,1992356458997481521156),(1695,1396149973305188390),(1696,8302003224201131196573),(1698,10920940921525658525704),(1699,107598235323386772274356229),(1701,6896247072203837765527830072967172),(1702,14020088513050138288205),(1703,143617668984422448746939432964),(1704,1842020078028251140),(1705,11806479210458009477145),(1706,28413151353713248679698452),(1707,8302034753247149424800),(1708,222109872152620),(1710,14647106637931078631428),(1711,65289853400911829846261893),(1712,7932861148003331915924),(1713,10330568516986596392967),(1714,1012738319093439253095324467204),(1715,15237452008780970213426),(1716,115465033918169381509677135),(1717,313097664906103861118466553564010214727816),(1718,7896161335533496369288),(1720,139103322210457),(1721,240188478356786131135161884676),(1722,1153045214564941981),(1723,1783457341564633129),(1724,208915598770235),(1726,3689691126247949672454),(1728,11363649242107258052628),(1730,1387164214124453908),(1732,84122438541444),(1733,1153060608197394608),(1734,1139511323186667673),(1735,1013394038865428625),(1736,1387137825308483604),(1737,123324527485173324740878398),(1738,2619680866042317520900),(1739,7305658333200229924999),(1740,12986944728737727963168),(1741,1787984032748314628),(1742,139103321694361),(1743,1013411083510292628),(1744,1783494178157273166),(1745,37480242601799905253564444),(1746,9445872500154972741785),(1747,98530332310453589293457414),(1749,855785096552431751),(1750,1819488887966720044),(1755,1148557008100360373),(1757,13134568226422474448932),(1758,140200551858348),(1761,59243416400319521383055493),(1762,114859316620739711664037924),(1763,10268893316),(1764,222105442885678),(1766,9408979010355736256660),(1767,13134550211474074664996),(1768,1153061708313116847),(1773,10330320810210796642311),(1774,12483698857),(1775,837762450564874376),(1776,76472675441732034132869265),(1777,1031427681043259561),(1778,12819292332),(1781,140754468577461),(1782,9445881522746249617577),(1783,140200350539930),(1786,5131994385304842159988531197517960),(1787,1153061707440685213),(1789,1148557008301686965),(1790,1387164214124494893),(1791,1819487788119474220),(1792,3136266277794537988117),(1795,855785096552456327),(1796,855787294971756698),(1799,76471531788648106408878230),(1800,8301863596116787011719),(1801,1842018978516606982),(1805,4624904427097079454608499936469128),(1806,11363685274753373192237),(1808,67102135280663800793243798),(1809,123707340431513),(1812,9445872500153832153245),(1813,1499262),(1814,12282159236),(1815,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2746915,get4 s2746915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2746915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95410ec68b1079 0x32a12ac8170056 0x2a4c41c4565815e 0x1a1411b84548b7f) (w 0xac348883288ab 0x1ade1f1898e8d57 0x87236ecc4b0d46 0x1d9e355802b0aba)) (q (w 0x92c3bb85d31769 0x128466c84b10d0a 0x17bc19083d48f17 0xa44165874f109a) (w 0x92c65f880d100e 0x1e2c2898c9305ce 0x197413184a11312 0x312c3e883bb0056))) (q (q (w 0x23fc09c86990df2 0xc8602480ed0202 0x12c44fe85131b25 0x1ce44538981101a) (w 0x1e2e25087310e6e 0xc8448b88031521 0x4e462583bb0f16 0x25aa190c04911fe)) (q (w 0xb9c6c9824b1306 0x98c250842d19b2 0xc2c70d47958092 0x7cc11b881309aa) (w 0x19545478ab912b6 0xf84257879509de 0x312c34c86f90642 0x20f447f83bb0272)))) (q (q (q (w 0x214015831b0d16 0x221440f830f03ea 0x95440b88ef0d56 0x40407687670942) (w 0x211242cc5a70092 0x91432c47a38f46 0xd046fe82830b46 0x1ce435788550f3a)) (q (w 0xc3c3c08777114e 0x1a142e9824a8507 0x92e42a887313fa 0xdf432cc5050cf1) (w 0x1c8c3bb8ce50962 0x1e2c4c4824b0e8a 0xc3c3d181390942 0x1e2e41e88370be2))) (q (q (w 0x1e6c39c824b1311 0x1d4c21b85870f4a 0x1a2c41e878b095e 0x1a6437c8c4b04c6) (w 0x40418787a30272 0xeec10e475381da 0xac02488590ea6 0x1aac40b825511de)) (q (w 0x1be4125421d8ece 0x86439c86991312 0x12dc47d87810eee 0x4dc09c83bb0942) (w 0x7cc26a475391fe 0xb2c1938a690412 0x92c65f87230c12 0xc3c1318989046e))))) (q (q (q (q (w 0x92e34c86f90776 0x260440682a913f9 0x1cdc39c88ed114e 0x1e54173824b0e62) (w 0xf841dd84a1085a 0xf8c34c86f90d46 0x4e413180490ea6 0x12d2125c8ff026e)) (q (w 0x92c28382838506 0xf8c351869b0ec6 0x12413184a10ea6 0x23fc09b81390776) (w 0x201c34389888497 0x92c00087310f0a 0x20f447f83bb0272 0x124355802b0d16))) (q (q (w 0x98c12a881711de 0x1cb210ec21d0ece 0x2ec447d83890432 0x1a846ac4255861e) (w 0xf8c6b942a980b2 0xb9e25084b7096a 0x1e743ea8d730b11 0xb9c3c088a70d5e)) (q (w 0x29a226ac1f101f2 0x85c52d468785e6 0x1974345883d042f 0x7c466988270056) (w 0x87407c87670d56 0x7c461746f98092 0xfec581478b81f2 0x5b44fe858d00a2)))) (q (q (q (w 0x229c36d88550f3a 0x160427687810eee 0x2166256815f0992 0x14423d8a390845) (w 0x21543ce816d0b1a 0x1e043bb88a70db6 0x57c264858109da 0x21d607c84a1095a)) (q (w 0x21f6099812f1af9 0x1e942668c7b0b19 0x5b436886db10aa 0x160427684a110fa) (w 0xf7c256815f0992 0x21d425b84b5087e 0x1e2c25080f903e2 0x1d9c35586f9087f))) (q (q (w 0x9fa10ec049043a 0x207c13fc5410406 0xac02480ff0d57 0x20cc2aa8817043a) (w 0x20cc71188168df3 0x221c5be84b48ecf 0x1cac0fe878b9216 0xc3c13f881f178a)) (q (w 0x128437c8767104e 0x205c10e802b0092 0x10ca13fc8330aaa 0x10ca37cc52d0a7a) (w 0x1efc2cd888b0a5a 0x27c23b3c1fd110e 0x9ec43ac24707fe 0x12846498c4b10fb)))))) (q (q (q (q (q (w 0x23163238827061e 0x29341da83b90e59 0x24541a18dfd0852 0x1ddc39c86af10aa) (w 0xc3c46284b10f02 0x3b42508647104e 0x1a6a214c0490202 0x10a41f08ceb10fa)) (q (w 0xc3c2ad80ed0202 0x157441e8647104e 0xdea214c4a10092 0x95406b8ddf02fe) (w 0xecc1dc8237007a 0x21541a1834509a2 0x8241be837f0e72 0x23ec5d887810eee))) (q (q (w 0x209c18784a1096e 0x1242ae883d0c8e 0x61406b8764807b 0x21d41da869b0cb6) (w 0x197425085a308a2 0x9ec024830f0056 0x33ac388870d0dc6 0x21401e83e107c6)) (q (w 0x156c25088850852 0x20f432388270aae 0x183201ec0490aba 0x190c41c887f16d6) (w 0x1ddc39c8915107a 0x10b41f084b10f02 0x1b7418787db1926 0xf42658139026e)))) (q (q (q (w 0x155c41e8647104e 0x128413f855d0ab6 0x345a01ec8170092 0x1ce45f5882711de) (w 0x12441e88450f1a 0x205c01e864701af 0x221c3df42559066 0x15dc355427f9066)) (q (w 0x21143c686af178a 0x35c12a8827061e 0x205c10e802b0092 0x26c206bc833007a) (w 0x205c41980d70256 0x15b421942558092 0x9fc10d84299116 0x20cc40b81fd110e))) (q (q (w 0x1a8c6c989928437 0xf8c228c85510e6 0x2f145d8872307c2 0x4dc10d881f0716) (w 0x209c18783bb0272 0x124250883d1c46 0xf440b821d0056 0x35e12a80d71066)) (q (w 0x15dc6d2421b8c8e 0x2f143c5872a8cb7 0x7f42bb865b103e 0x35c10d8827061e) (w 0x87401580490942 0x35e12a8833102e 0x20f434e81f5103d 0x209c47785aa8437))))) (q (q (q (q (w 0x207c39c8beb04ab 0x20f4422869d0f1a 0x1aae323865b8092 0x3b4080887d0d41) (w 0x16b236ec30f0942 0xc9419384b706d6 0x1c4c38a86dd111a 0xee435788a71bfa)) (q (w 0x1e8c3c68785076a 0x1aac413830f108a 0x124250865b0cfa 0xf440b802b0cba) (w 0x2b8c3d6436b81ae 0x2a3c48b81f31016 0xc841f084af0f2a 0x1bec62587750776))) (q (q (w 0x12407681010d42 0x16b62a48df48643 0x31dc47781390641 0x20f409580e10436) (w 0x92c41343218092 0x20f434e881f0b56 0x92c477465b8092 0xc8432d8321107a)) (q (w 0x37f42f785b68497 0x168c61f87230f56 0x335c3a04321861e 0x141c25783208b6f) (w 0xac32e84a10a26 0xc86024810101da 0x1e742f7843b0b0d 0x1bf45b288a7042a)))) (q (q (q (w 0x1ef45b8465b8962 0x20fc3cd87890b0e 0x161a355c42d187e 0x21540f9879b15c6) (w 0x107c1fd8993115e 0xf8435584ef1572 0x168c190865b07be 0x197425086431072)) (q (w 0x12408080ed0056 0x36b2190c7d10eea 0x214190465b876a 0x23bc09c8c4b0496) (w 0x124070812b18ee 0x12407f881f03ea 0xc946c28dfe8643 0x324c25a87810d5e))) (q (q (w 0x1cc43c28b6b107e 0x1a8c32188390692 0x4e409b86b70d42 0x124250894b061e) (w 0xdac190824b0cfa 0xf640b803d01ae 0x35e4198767102d 0x221c06b827f0851)) (q (w 0x35e419881703fa 0x2f12125c02b043a 0x150440f80ff1906 0x86c63b427f8a0a) (w 0x1a7412a881e8437 0x38ac40b824b0092 0x2dec0154255904e 0xc8601e8837043a))))))) (q (q (q (q (q (q (w 0xe844bc8ddd1821 0x14d421985f114aa 0xac19083498a92 0x207c01e8837043a) (w 0x1241258255110a 0x38a4478403d8942 0x20145fe856d0866 0xac125c1f90a82)) (q (w 0x1c5212ac833043a 0x361465b8d5907b2 0x1b4c36c88ed0e9a 0xc860f1838b01f2) (w 0x59c0b680591aa1 0x22dc21687110642 0x78c1c580f90942 0x32c21b5c5610ac6))) (q (q (w 0x1e0405786ef1726 0x290425a84330256 0x2efc282852d0a7a 0x15541b5881303fe) (w 0xe2c07c815f0942 0x18721b5c81f03c6 0x339c66b83a18c96 0x15b421985f70cf6)) (q (w 0xf663238bfd100a 0x5fc0ec89291bc9 0x15d424586ef034a 0x14f425a84330f02) (w 0x12841ec85050a5a 0x16450543d9903e 0x10b43888d510642 0x3e40f1838b116e)))) (q (q (q (w 0xddc28143218942 0xeae33b83ab0853 0x335c64483010741 0x10cc2b683aa8743) (w 0x126449486470742 0xeae6ac83d28743 0x5b46c281a9016e 0x1d3c36d86af0dde)) (q (w 0x12d404487810d42 0x1aae0f1838b01f2 0x143c1d0845b0641 0x7fc40986ab0a0a) (w 0x4ac097813307b2 0x191c41e836b185e 0x874015831b0942 0x1241c5883301f2))) (q (q (w 0xf412a881f03c6 0xac32e82168743 0x38ac01e88270742 0x1a747154217904e) (w 0x16ec6cd43a1903e 0x1b4c194876911ca 0x29040b384f70a42 0xe2c07c815f0942)) (q (w 0x20da27bc81f03c6 0x20cc01585bb8562 0x1a6c37046dd842e 0x6a40d2800d030e) (w 0x1e0436d86ef02da 0x141413f84b50622 0x13dc09781330dba 0x3e425085630ac2))))) (q (q (q (q (w 0x78c024838b042e 0x20f401e8255103e 0x209c419802b0c8e 0x13de2dd8832834b) (w 0x6a400882ab0de9 0x1abc377816d0652 0x141425a87810db6 0x30bc097813309ee)) (q (w 0xac13184a1034a 0x1241c5821701f2 0xf412a881f03c6 0x10fc2ae8e2a834b) (w 0xf44138217034a 0x118c6d141a58092 0x30c44f689f509de 0x123c24281ed0866))) (q (q (w 0x15545df859d1026 0x66409a865d0942 0x214a10bc83303f2 0x1e8c1e8878d0d5e) (w 0xc3c07c8cd3108a 0x27446164255826a 0xf4618781e3178a 0x1284419827f042d)) (q (w 0x207c12a830f01f2 0xe24429421787a2 0xed41dc88ed0e2a 0x216c4fa86d31926) (w 0x12160f88bab0ab6 0x69409a8255042e 0x3e410e802b0942 0x2cb2015c049007a)))) (q (q (q (w 0x59c4fa86d31b46 0xdfc5b58712807b 0x1ef42ea40498712 0x324c141842c834b) (w 0x1a8c34d83e10eba 0x128435b87530d32 0x4dc09c83bb0aba 0x33646c9421d91fe)) (q (w 0x123e4bc86768507 0x95407c84a10909 0x26942674255826a 0x13de09c8874890b) (w 0x1db22ddc8f70969 0x1414257867b0bce 0x11d423b83cc8dbb 0x215c16943cd8c36))) (q (q (w 0x186e0f789b285a7 0xabe476884d055d 0x235237ac1ef18d5 0x1cc423388ed0422) (w 0x1d9661288448df7 0x4d418786fb0689 0x21342f38742868b 0x1e343c2867b0d5e)) (q (w 0x128444684cf0a0a 0x1d9e0c488468df7 0xdf43c686af0651 0x1bee10886fb108a) (w 0xd123b6c5610859 0x183c2ee434581f2 0x1e2e2d984b68eeb 0x18a23cac9d102d1)))))) (q (q (q (q (q (w 0x1e8e2198ab90c1e 0x1eb60808c830fa9 0x6fa3dfc0b10539 0x17142e080250cda) (w 0x4e411e8484804b 0x109c2158282847b 0xa0e0808c4b1966 0x961f981130049)) (q (w 0x1712215c06f02e5 0x204a242c5c10bfe 0x17122ffc0e118aa 0x128a336c3f3045e) (w 0x213438287bd1a8e 0x8442d187310e6a 0x2a6c3a14805861e 0x23b4453884d096a))) (q (q (w 0x10cc2448a6290a7 0x6fc0c681890132 0x8fc1a248758372 0x1e0466f8776868b) (w 0x12646c5487d896a 0x22de4e8832890ff 0xca23bac4070ee9 0x1e1435788e50b66)) (q (w 0xfac4b848c58f1a 0x23ae6c9896a91c7 0x1e8e33d85350f45 0x183c21985350ced) (w 0x2bc44848f591e2 0xc34040841f07f2 0x18c43ba840705b2 0x19dc29a8ab90866)))) (q (q (q (w 0x23c425685f911ea 0x1a7440f88f10f46 0xc36412881701ae 0xc343d1c6431079) (w 0x7c453f8b56861b 0x23d607c84a10aba 0x23d447bc2171371 0xc3618687a3104a)) (q (w 0x1c4a47ac3c70539 0xc8c6fe823906ce 0x1ce4357880b1312 0xa0c4b5878d1302) (w 0x8443d686a10b76 0xc3c2ae823d0776 0xa0e47f81370942 0x1e844b58d9905cd))) (q (q (w 0x1c8c39588551216 0x84407c8329185e 0x1eb60f8855d0942 0x13342aa8d7506d5) (w 0x20f43d688330a4e 0xf8c1f085050c86 0x242c25b84b507be 0x1c8c39588550db2)) (q (w 0x128425680f90652 0x149e10885c90cba 0x1274490c303147d 0x265c0f988130102) (w 0x25e40fa830f0776 0x1a74325881f104e 0x205c321883d01ae 0xdf441282110a4e))))) (q (q (q (q (w 0x29a2186c30d106e 0x2c1c6ac87130c12 0xb9c25b83e30d42 0xdfc42c8133025e) (w 0x1eb40f88c2f0712 0x149e2ae84a101f2 0x6fc0c6809f0865 0x23aa4adcb1f0372)) (q (w 0x1a8c391885510e6 0xc3c25086b7064e 0x15741dd87e5026e 0x25c603d8d8891d7) (w 0x3840dc81730312 0x141428981f511d6 0x1f94141823d0256 0x209c1ae830f0776))) (q (q (w 0x8442e484a10c96 0x205c34e881f0aba 0x20cc345883d0a4e 0xc3441288370d22) (w 0x7cc2ff88ea9307 0x8f44cb812b0a26 0xeec3f2828303ea 0x192c413835d061e)) (q (w 0x149c40b898306fa 0x8442ae869d103e 0x209441b8833107a 0x128418686910d16) (w 0x7c45ab42838b92 0x34f425a430d81f2 0x2154485876b108a 0x1ed43d587b30e12)))) (q (q (q (w 0x149e250855d061a 0x1abc3d88d6506dd 0x16ec3c0877d0626 0x24041f083e3096a) (w 0x3e425082110b46 0x229467c436f8bbe 0x17fe18783bb178a 0x25aa3bec5df1b75)) (q (w 0x21542898507067e 0x40425087ab0a4e 0x185c314452781da 0x1c143b5813a8c2f) (w 0x1ca41f1831310aa 0x1bec4808bd50e46 0x8442ae84a10652 0x1ef456d47b38f5a))) (q (q (w 0x32843b4879b0f12 0x2296250869b15b2 0x229410983e31201 0x2d5c099812f0a26) (w 0x177c2508c2f199e 0x23044ef48a58b46 0xeec49783d71307 0x144c3c28d28931f)) (q (w 0x214c4808ccf0266 0x3e40f88c2f061a 0x168c2ef82110942 0x1ec4561877c9327) (w 0xc9c2dd87290a0e 0xe241bf82f10626 0x84448083e107c6 0x1df2178c5df0b46)))))))) (q (q (q (q (q (q (q (w 0x16ec3d88505121a 0x1ecc19486390e52 0x1ee4568883f05e2 0x214c37d87010f0a) (w 0x177c108865d0942 0x1bee2ae89930b46 0xec56888a112d5 0x379446447b39a7a)) (q (w 0x2bc06280970366 0x224c0f988130102 0x14d455c84330f66 0x179c0a481f50cf6) (w 0x40429386dd0efa 0x23c44c988170df6 0x12842ae869d103e 0xcec2d185df0422))) (q (q (w 0x8ec5838a348367 0x275c1bf83130d42 0x1ed435783291b22 0x141433d85e70efa) (w 0x24041f1865d06de 0x8443c2876b0b46 0x177c25088530e02 0x13d440f436f81ae)) (q (w 0x13d607c80ff102e 0x6ce0d9883306de 0x8ec3508b070f6d 0xdfc099812f1496) (w 0x1eb46178ccf0712 0xf841f1855d03e2 0x168c25082111202 0x141c561423b8bbe)))) (q (q (q (w 0x229c4268743096a 0xec178870111da 0xf8432e896b107e 0x168c25082111202) (w 0x1a52178c3890bbe 0xc9c3e68ad10626 0x1e2435782af0f7a 0x177c108878d0f0a)) (q (w 0x7cc03042af8b46 0x2b1435c8d4507ba 0x1df432a8c931586 0x1ec43a38bd50b76) (w 0x1ca447683130e0a 0xbc401d83290276 0x1974157896b107e 0x84448083e107c6))) (q (q (w 0x8ec2ef85a30942 0x292c5678ac280c3 0xca46c8874306fe 0x1e1428386af109a) (w 0x184422888d0f1a 0x1974250890107c2 0x15742d185df0422 0xedc36f818080c3)) (q (w 0x195427e89170ee6 0x161c5b887710906 0x7cc3de879b1016 0x1e143c488551302) (w 0xf8425788451126 0x3b4293897b0f66 0x1a7403080f90202 0x128434888330aba))))) (q (q (q (q (w 0x4ee2d185df0422 0x204c23d80811241 0x224c3cd81f30b0e 0x7d442284af10aa) (w 0x1ecc40b897912f6 0x1eb440f81010a4e 0x12842ae869d00c2 0xdf42d185df0422)) (q (w 0x9bc6f28b8c80c3 0x1f446658ac9053e 0x177c108812b1aa2 0x15540f08bfc8477) (w 0xd8c11d884502ce 0xf841f1865d02be 0x177c2d184a11202 0x35c41282110efa))) (q (q (w 0x1b6448584b50a0a 0x1cac42a87050f62 0x128419487230e52 0x184419837d0422) (w 0xcec715813b0366 0x209441b82831072 0x6cc030883309ea 0x209419d8e2b0276)) (q (w 0x1861418839106e 0xf843918507187d 0x1adc47d83270b76 0x37f209dc30f0942) (w 0x40461c82f51292 0x20f434580d70276 0x201427b8ca31312 0x209c1a2830f047e)))) (q (q (q (w 0x20e410885df00c2 0x12841418825106e 0x4ee1d48c4680c3 0x1a7440f81b394aa) (w 0x20942f88647107a 0x311c15985c28477 0x17c4419887f0507 0x6ca11dc0610476)) (q (w 0xf4406b41b38be2 0x209c0d9881f110a 0x209403084a10476 0x8ee29a86788367) (w 0x2bc04082830195 0x7840f988171026 0x15245ab830d0866 0x1a4441988250a0a))) (q (q (w 0x19e42f8823b1572 0x17c4250813b0be2 0x20f434e881f0aba 0x209434888330d16) (w 0xd2c037804e8507 0x11d40c481dd0012 0x3334423847108ee 0x170c012895b1846)) (q (w 0x7d40a48c470b82 0x3842f8823b1572 0x1a7440f80f9102e 0x20cc345883d0506) (w 0x17c409d88250d22 0x1a2c41e869d103e 0x9641286911066 0x25aa09dc2370b29)))))) (q (q (q (q (q (w 0x201c67c897708aa 0xeec2ae87310f0a 0x243b382308507 0x308c03d806f05ee) (w 0x189c07081f502e6 0x205c09581370506 0xc3c12a88ff047a 0x207c012882706ba)) (q (w 0x20cc41e855d0d3a 0x20940d986910d16 0x9625080610b4e 0x135419289e9107d) (w 0x2082030c0f90942 0xf1c6de4025804a 0x180c11b85dc8367 0x277c34283fb1286))) (q (q (w 0x1ce442a887312d6 0xeec2ae87810eee 0xa0e6f281dc847b 0x27aa14fc47d0b19) (w 0x1d92157c05f03da 0x9b2159c13300ae 0x15c0b542f18f06 0xd1618888da85ef)) (q (w 0x1524249809908b1 0x209a1a5c5fd07d6 0x1a3406b8647042e 0x21cc4ef436f9066) (w 0xf464c18998878f 0x21cc47689df0649 0x11561ea87450e8e 0x25ea241c027152d)))) (q (q (q (w 0x7e46a044af8bbe 0x13d6348887e89ab 0xb9227ec68b1bd9 0x148c4d442e586b6) (w 0x2861ad80a08a4f 0x333a1e6c6190799 0xefc35d4535894e 0x16b604185ac8b2b)) (q (w 0x21d2251c2110945 0x1fc43cb45fd83ee 0x19561d389848c33 0x19ee1d381230665) (w 0x3282346c397141d 0x14144fa46b98942 0x1ad609a86b48d77 0x1b761ef83fb0835))) (q (q (w 0x2d5a37dc3a713dd 0x78c35d47018942 0x1d0e2f88bec8d77 0x11423b2c1fd1115) (w 0x1f943a28139026e 0x278a228c3bb07aa 0x18435c863907c6 0xc342898535118a)) (q (w 0x7c461781330942 0x109c47540618aba 0x157410e87530b66 0xc9a10ec8ff0272) (w 0x1abc45386270f16 0x128a186c78d0f0a 0xf4a29ac9150e0a 0xcfc2ec43d38e8a))))) (q (q (q (q (w 0x95612a894a8c4f 0xc346ac880b13bd 0x18441f83891302 0x354435087cb0bc6) (w 0x12dc21f82e707c6 0x30bc42c812f0266 0x128412a883d0aba 0x20cc0f8802b04c6)) (q (w 0x1a4447b4061902e 0x9560308581102e 0x204c355850f0641 0x4cc1fe83d903fe) (w 0x30bc266812b025e 0xac250836b118a 0x20e42c08217104e 0x92c40f838b03c6))) (q (q (w 0x209440b80250d22 0x29541bb81de8497 0x10cc716847708ea 0x14f449386291bba) (w 0xac42f884f50a5a 0x24a46f2824b106e 0x1a4410b88270932 0x205c01280610b02)) (q (w 0xdbc41e4217904a 0x1842c08255042e 0x16a2030c825004a 0x16ac1d042178ada) (w 0x941ac88251066 0x940308e2300c2 0x98c10e87a28497 0xac1258827104a)))) (q (q (q (w 0x2ec212ac833004a 0x1e042d987390092 0x20fc64984b50b76 0x1adc35186a1061a) (w 0x126250830f09ee 0x133c28286eb1189 0x2bda158c4a1111a 0x19a4174829d12f2)) (q (w 0x228c34442e78d16 0x123a174c613181a 0xba458f83219766 0x1a2c01582b10aaa) (w 0x87441e8049026e 0xac13182551072 0x20cc442881f004a 0x1284412824b104e))) (q (q (w 0x8dc2e785be8093 0x25ac4c4868507f6 0x41868731100e 0x15741dd830f0942) (w 0x98c47f81370272 0x1a2c1a440018056 0x94000883d183a 0x221440f8049106e)) (q (w 0x92c41388330942 0x35c40304001904a 0x2094187800104fe 0x612588270942) (w 0x157441388a514b5 0x19645ab404983e2 0x12cc36e899c80c3 0x2ae432c821d8942))))))) (q (q (q (q (q (q (w 0x17c400083a70476 0x1b6c37a88128497 0x154c10e87a5093a 0x2164125881f0a2e) (w 0x7c42ae8049106e 0x12b4264881709da 0x207a024c83d1066 0x46c6821d9152)) (q (w 0x1894247424b907a 0x94c13c8679051a 0x21044c28c910012 0x2d5c40f8505074e) (w 0xd542ae84a11152 0x1240f888210002 0x20f4419824b102e 0x2b5456c4049904e))) (q (q (w 0x92e3c087770db6 0x2d7c2f389610ce9 0x1f741ef84830dfa 0xfec4098d6d03fe) (w 0x5b4266805100be 0x1e043bb86db10aa 0x126434884a1096a 0x12b40008923102e)) (q (w 0x18140d242558992 0x1ae419f842d0f12 0x92c25b83e30d46 0x177c12a85210a1e) (w 0x128432588390b46 0x4bc41082b3104e 0x20f4491881f185e 0x6960008049102e)))) (q (q (q (w 0x1fac5888c6d0251 0x4ac2238905184e 0x5944b0424b86aa 0x14143c68c090db6) (w 0xd54250888d099e 0x379412541658002 0x694032892902ca 0x209c00084ad0cba)) (q (w 0x205c02484990d22 0x78c491881e80cb 0x99c5b24165902e 0x177c56c85d907c2) (w 0x20e456a816d0b46 0x1ddc32586db122a 0x4bc09984cb0f02 0x209c25089f5096a))) (q (q (w 0x22c1d541a59042 0x1b043a680c10342 0xbec0b686d70db2 0x1dcc409848100be) (w 0x1674385871103fe 0x6862c085050a42 0x126434881a51042 0x15842b18555102e)) (q (w 0x5940328923103e 0x1960008049107a 0x9341808ce31c59 0x6961aa89611c1e) (w 0x241406d837b1621 0x309c3f58a490252 0x24a46f28e07034a 0x12b4491806506aa))))) (q (q (q (q (w 0x12643488001104e 0x1bc21140658092 0x1940af80d681b7 0x19602486910b02) (w 0x18a416f896114a9 0x20dc094c4f50be2 0x1a44000849900ca 0x2a7426640498092)) (q (w 0x12843c0878d096e 0x37945308e2080cb 0x294460d861e834b 0xd5c0a481fd1842) (w 0xeec3f2424b89d6 0x12440b883d026a 0xf40d089f484ab 0x1a4424c816500c6))) (q (q (w 0x20cc00084a10cba 0x12440b813511fe 0x9542b085630aaa 0x1264094403d907a) (w 0x23fc41980010d22 0x12440b883d026a 0xcda01ec03d106e 0xe9c28281bf1502)) (q (w 0x174c3b08c5a80c7 0x161c1a0846505a2 0x21cc3ce89df0d0a 0x1e043bb88a70e72) (w 0x7d40318727096a 0x22a409c881f022a 0x4250855d11fe 0x169c01e883d0776)))) (q (q (q (w 0x1a4406b41298092 0x57c09481659066 0x1bec40f4129807a 0xd6c05088331152) (w 0xf441e80010252 0x8f44ee85c08253 0x128403041a18942 0x200c4ef40618aba)) (q (w 0x1ce41ef8341096e 0x204c0408065083e 0x23841fd806103e6 0x12840d08839047e) (w 0xf417288210776 0x2ae441e855d0092 0x4a441b85f10476 0x20f410e8001074e))) (q (q (w 0xf601e815f02ca 0x1d0c2e1832f1b99 0x177c41b85f114aa 0x37ac3a086431072) (w 0x126000803d0d16 0xe9c478874105cd 0x1a2c0f081eb103e 0x25846f78b1080c3)) (q (w 0x4a63e885ee80cb 0x18434589f30e01 0x186000803d0256 0x37ac4b087411765) (w 0x22320b2c68b14aa 0xf434589f300c2 0x4d406b40618002 0x22342828dfa8343)))))) (q (q (q (q (q (w 0x1a2c41381a11066 0x184000803d0c8e 0x5943bc883680c3 0x12840d084cb13e6) (w 0x20e40008647104e 0x68601e868b0c86 0x21f430181b30d11 0x209c57c84a113e6)) (q (w 0x190c41c80010c8e 0x87601e868b0aaa 0x1a2c06b86bb1b6d 0x9564198923103e) (w 0x20e411f81a1043a 0x12403085550c86 0xf432388270942 0x9e403240498002))) (q (q (w 0x46421980090a02 0xb841748db70212 0x205c3a08899010a 0x191c413868b026a) (w 0xdc2032c82109fa 0xba46db8b1f02e2 0x1a2c250816504aa 0xf4024882100ca)) (q (w 0x603085550002 0xf5a01ec0310011 0x109c6c9404987a2 0x1e6c4ce88731966) (w 0x7ac28b86a30bbe 0x18607e8b310aa6 0x59602f81ed0de5 0xe6a0cdc19b07b5)))) (q (q (q (w 0xf5c17782f506ce 0x2c220d0c1f11a4a 0x141436d81bf0c36 0x87626788930f1a) (w 0x1c3c41c85df1a89 0x58c099869b0c96 0x38441b8a81043a 0x267210ec82103e2)) (q (w 0x19e413685050b9e 0x58c09986a1160e 0x1964449425583e2 0x9e60f8855d0942) (w 0x9543508b0704e9 0x20e413c81630266 0x39c07b84a10c96 0xeec41383b70e0e))) (q (q (w 0x32943a6880b0342 0x3e432e855d01e6 0x209c10e80010be2 0x6841dd83b7077a) (w 0x202c1d383370412 0x3294412874d0e0e 0x3dc07c80f301ce 0x128432e88171c5e)) (q (w 0x1574410800101c2 0x26746ca889282c7 0x3f407581eb0a2e 0x128419d8d8d103e) (w 0x6860af855d0002 0x12c44e9823d1071 0x18c1f18213001e 0x12840cc81f519d2))))) (q (q (q (q (w 0xc6c0af882101c2 0x1f9409c8001004a 0x18e41b855d0776 0x12840318061103d) (w 0x1f9409c800101a2 0x684413855d0776 0x20dc4108163004a 0xbc2030c833107a)) (q (w 0x18b411b896b05da 0x116c1e687750806 0x238c3e184330ea2 0x17c42d385c90bc2) (w 0x16942fe40639572 0x9b440982ed0102 0x1d3c38488a717ba 0xfec342880d100e))) (q (q (w 0x20e411f88e10b96 0x407084a100c6 0xeec3f281390256 0x8ec41381f50aba) (w 0x31e42e040638be2 0x407084a1047a 0x278437f421d8be2 0x87441c823f04e2)) (q (w 0x33a400a800f00c6 0x40cc83a703ea 0x1f9409c831b02be 0x684413855d0776) (w 0xe04583819a80c7 0x1a843d2898d0e9e 0x3f42a981eb0a2e 0x18c40f419b8aba)))) (q (q (q (w 0x409c80d10336 0x157441383bb0fca 0x58c01280610342 0x1864108833107a) (w 0x18e0b58051083d 0x58e61987411ba1 0x2bc40cdcb1f0c26 0xe9c3458af911e2)) (q (w 0xcda0d0c061004a 0x30fc3d585b90412 0x177c2d186fd07c2 0x153427786431072) (w 0x2bc433a85e708a6 0x3f407084a1095a 0x207c28b800101d6 0x12ac51d421d8d16))) (q (q (w 0x1bfc42a8915107e 0x8f62ef823f04de 0x95616983b507a5 0x2972106c20d0479) (w 0x83434d83ff00aa 0xbb4181881304aa 0x1d0424885f70c5e 0x20e4344823f0b46)) (q (w 0x19f425086430796 0x258430a82c90d16 0x3ac07e821d06fa 0x68440f81eb0002) (w 0x9441b8647104e 0x1a220d0c82100c2 0x18ac2a682db09fe 0x302c5bd85f11bd6))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c52a89610c2a 0x18401281a1095a 0x160406b40259066 0x85c2ce4061804a) (w 0x239c41240d783f2 0x205c71780f90a82 0x1820d0c0250002 0x9434881a102be)) (q (w 0x215436a8c40804b 0x1863a2874910ae 0x11443a383e113cd 0xeec2ae84a107aa) (w 0x181c5998b6a8343 0x195c1b9420d8776 0xf5c38781830e8e 0x1b840f982f9151e))) (q (q (w 0x20c2d68d6a843b 0x23fa11ec49d03ee 0x1f1441e86990272 0x98c41c85e30c86) (w 0x23bc08080ed0056 0x407c8817004a 0x2c7c3a082e884ab 0x1a2c4bc848f11e2)) (q (w 0xf2c2db868884e3 0x9c6138868b0c2a 0xbb410e823d1025 0x3b425688370342) (w 0x20f41dd84c90202 0x3fc40f830f04e2 0x205c01288ef01c2 0x17920d0c00101f2)))) (q (q (q (w 0x8346e481a10b4e 0x1f2c138883d0aba 0x13dc625869b0d42 0x98c25082550b92) (w 0xc3c08080ed0056 0x3fc40f802511de 0x20cc00080f9102e 0x9c4012402b904a)) (q (w 0x68600080ff103e 0x205c070812b0435 0x209a10dc83301f2 0x1e342d5873917d6) (w 0x20f42ae821b099e 0x20cc01284a10342 0x3e440b80ff103e 0xae0158001104a))) (q (q (w 0x2be434584fd0335 0x32a41d3883d15e2 0xd5440b8e2f104e 0x9413180011132) (w 0xfe20cdc02b1066 0x13b41d388c31082 0x13f434584ad1c5e 0x6843c981708343)) (q (w 0x98c26480650d16 0xac0cd87d71066 0x19600080e1004a 0x407089031c5d) (w 0x3774126828c82e3 0x686613839f12c2 0x12c435183e11b25 0x224c45388730272))))) (q (q (q (q (w 0x145c3ce879b133a 0x3f4075855303d6 0x209c1dd8903103e 0x15740b880850342) (w 0x1f5c41b8065107a 0x407084a10336 0xae0158833004a 0xac07f8d9d103d)) (q (w 0x209400080f9102e 0x38bc491802a80cb 0x9413180651132 0x38448141718002) (w 0x5c60b880650002 0x38bc01280a10055 0x6032800102e2 0x1842012c1950a05))) (q (q (w 0xae34885f10a82 0x59a032c9610ced 0x2bcc19340a190d2 0x2820b8c313025e) (w 0x1e42050c4a9025e 0x66e6c283290432 0x2de20d0cd5907ad 0x253427284850052)) (q (w 0xaec46c421b87de 0x1ac6cb421d8be2 0x8f612c840f02ae 0x19ca12ac79f02cd) (w 0x4840df42598f52 0x2bc0ee41218122 0x8d213ac57504e3 0x9e61438ce3057e)))) (q (q (q (w 0x9fe29885430865 0x2c52158c2db0539 0x150440d42b380a2 0xe3c38942bb8a72) (w 0xbcc69242bf8702 0xb6e188832485a7 0x6b2170c10f1419 0x484170800904ae)) (q (w 0xc94193837d0412 0x204440e88ed0a8e 0x2fac5d58bfb0e62 0x7840b48051061e) (w 0xf72090c13502ce 0x6b61c483290542 0x166421283e9042d 0x20ac40984e50936))) (q (q (w 0x48441442bb8576 0x2eac5fd80010576 0x7b40f0816900a2 0x1e8c4dc813502ce) (w 0xaee5f587a28243 0x484170c6d110ae 0x48641289b9026a 0x23b410d8ce1106d)) (q (w 0x4415830f0e62 0x86e09a82bb1042 0x86c41982e11755 0x209409089b9026a) (w 0xfd42194121902e 0x9e618082788437 0xbda15dcd591a49 0x151c4e642e18266)))))) (q (q (q (q (q (w 0x1844128827885cb 0xae348802b091e 0xc8a13cc13518b9 0x87441b82110dd6) (w 0x20cc348802b1042 0x23b44c0880d04f2 0x2fac39887370e72 0x3c4415881f0a8e)) (q (w 0x209409a8001061e 0x26e419d812106be 0x2ebc399892a8057 0x4862ae83bb17d6) (w 0xf741eb83b7160d 0x63e0c78432843b 0x133a015c02b0f45 0xb9e2b08279894e))) (q (q (w 0x41634a86cb0209 0x205a174c1f71bc1 0x146c46d42f18056 0xc3605580c485ef) (w 0x234a197c1391565 0x7f41a4c6910a72 0x1dbc518832886ab 0xd7e38a8b0086b7)) (q (w 0x1f521b5cd1f1a71 0x14c425f436f81f6 0xdee281843286e3 0xe6e0b389d11749) (w 0x4d40f280f111e5 0x21541a743a1861e 0x59c36986d111da 0xeae09a861a869f)))) (q (q (q (w 0x5b21e6c0f1069d 0x2f3c19443d1916e 0xf662bf8bb287a7 0x2aaa1fac1350735) (w 0x364093440f89d2 0x10fe5158cf2884f 0xf665e383d911e9 0xf6a223c2bf19b5)) (q (w 0x114e1dc845185de 0x13a42604447888e 0x36e27480da88cb 0x11d608b854708c9) (w 0x114223bc3f119e1 0xc0c14e4451877a 0x13a404084248903 0xfbc27484be8907))) (q (q (w 0x123e2748bc2890b 0x12ae109805b13a5 0x3542259ccc30a51 0x1744de44fd80ba) (w 0x148602e8a0a8a1f 0x21cc42a8c810b19 0xe3c17a83dc8a53 0x133c01d8cf48a87)) (q (w 0x132c031454d899a 0x4dc6ae406387f6 0x15fe01a869a8aa7 0x169607a80e50d45) (w 0xc822b2c4890ac9 0x173c26943218d16 0x2aaa2d4c855155e 0x10c20d45ab89ca))))) (q (q (q (q (w 0x154c5b64043884a 0xed432d870f0d42 0x4cc1ff84d28b5b 0x16ce2548c9a89a7) (w 0x4122dbc2051779 0x7ac4cb45bb81a2 0x1b1438c45bf8716 0x2ebc5bf45cf85fa)) (q (w 0x17662ae81351a26 0x17960f581f3101d 0xe2c1ee88b31a71 0x1ec6af45ef83d6) (w 0x18460ad88768bfb 0x259230fc0f902cd 0x3332314c51d072e 0xa5c21784910c3a))) (q (q (w 0x18ae11c8d4e8c3b 0x412317c5e71411 0x1a6c3b48da10a22 0xde4184829c820b) (w 0x9d405781d718d2 0xde6103848b1242 0xf061e082450bb5 0x2faa2cbc52d0b2d)) (q (w 0x896413830f044a 0x165a2edc56f0fc5 0x4c25d45978ad2 0x1e9436d80f702da) (w 0x273a32cc79d114e 0x3c0b346738a66 0xe0c65a400f82d6 0x2ec2c646758722)))) (q (q (q (w 0x3144368879b02d6 0x15fc0b54689826a 0x1b6c54a8347001e 0x10b459b87a50e72) (w 0x1c3c38a86890ab6 0xf6c1c8838305e6 0x15fe09a8b9f07ae 0x5ac59b803512b9)) (q (w 0x2a541a3855b001e 0x215c62886d50f42 0x15fc3a287490e9a 0x33201ac135173e) (w 0x2b5a2bfc49d0612 0x2dcc0b3816d0066 0xebe0c883ae8d13 0x1fc234ac5090859))) (q (q (w 0x12ec25a80330026 0x1dc2019c16702da 0x2064199469985e6 0x1aae18d837d0726) (w 0x332235bc1ed1449 0x10fa217c42f0892 0x14fc5fc443f861e 0x3b408080028893)) (q (w 0x35841ae46b9861e 0x129425a46bb82ee 0x1b5e44d89388d97 0x1ca22d0c5370b41) (w 0x14d618787230a6a 0x166a36ec53b098d 0x7b4635459b8a56 0x1bce0ad81a48dd7))))))) (q (q (q (q (q (q (w 0x1bee270814b1225 0x2f6a37ec3910cb5 0x3dc3504707861e 0x25c0da472781ce) (w 0x141459f84c48e87 0x1b7627386dc8ea3 0x130a3a9c63709a1 0x47419947618236)) (q (w 0x1dae035830c8ecf 0x1abc3b7c85d1b89 0x28923b9c7a50f3a 0x23b43b7477983e6) (w 0xf0e16683c28edf 0x1e0e2d185df15b5 0x27fa3c4c52511b5 0x27440b5478b847e))) (q (q (w 0x265a3c8c13512ce 0x2ae42124793871a 0x1e7e17c865a8f2f 0xca23d4c5a3165d) (w 0xbf23d6c0f1072e 0x1a8438d81331bb6 0xf5c16687130d8e 0xb3414a47b387ba)) (q (w 0xf723dbc3dd07ae 0x1ea23e1c39303ce 0xfc43b047a98422 0x1f3629984c08ec3) (w 0x355a36ec1170db9 0x44426047d18a76 0x78c07889988fab 0x11a434047d7861e)))) (q (q (q (w 0xe44398105075a 0x14943a2801501d2 0xf5c3c9899917b2 0x193c187892f140e) (w 0x4161c983bb0fae 0x30523ebc0e11b01 0x34923eec4eb0102 0x157458947e385de)) (q (w 0x200e0898bcc8fcb 0x2242402c9c70f85 0x11ce03d848908e6 0x49a244c49716bd) (w 0x1eec4ba4127800a 0x1454380480f8e72 0x206618a862a8e03 0x1a04406880f1011))) (q (q (w 0x161e23e8586901f 0xd212ac2550b1d 0x113420f403583e2 0x20fe0a58bd09037) (w 0x11620c2c1850d3d 0x1bca04ec3ed013a 0x45c488469f83ee 0x210616887128de7)) (q (w 0x140a093c007024d 0x6da423c4bf1a22 0x1a2c5ae41b78a66 0x21661dd8bdc90a7) (w 0x1302314c64f0c51 0x21744e1486989ba 0x15742944875909a 0xdd415a82b08a53))))) (q (q (q (q (w 0xad6249876a8563 0xf921bac1eb18c1 0xe9419b43e58026 0x3fc293476b845a) (w 0x86c2e045278d5a 0x20ec356881e8437 0x20ba356c82b104a 0x1f0a43ec82b0002)) (q (w 0x13a42fe487f85f6 0x19ac1668b048bfb 0x2e8455f83dd07ae 0x143c170869a910b) (w 0xf5415386649117 0x1fb425b488d8722 0x14ac29b8432896f 0xf544478a728fdb))) (q (q (w 0xd1a447c3bb0726 0x22462508135144e 0x1d9244cc18b03b5 0x7fc13a476589d6) (w 0x228627288b884eb 0x149a379c4e70de5 0xc3c2514527872e 0x6960fb81a48947)) (q (w 0x1ea2217c44f085d 0xbec157444f8bbe 0x59617d8164855f 0xde20b8c0e502e1) (w 0xe4c40243798aea 0x1aee27186ba8aeb 0x108a34cc6991989 0x321c2cc47a989d6)))) (q (q (q (w 0x322402c58109d6 0x24944cf48a38722 0x22a62458478914b 0x199a459c29714c9) (w 0x116245bc65109e2 0x224a04fc09f0bf6 0xad22fdc1f1026a 0x2a845f042b58132)) (q (w 0x130245cc1e30776 0x1bf41ed48c3821e 0x21943938b0719b6 0x1bf636d874f05c2) (w 0x219602e80f702d1 0x18e419e888d0c55 0x2d0a19ec317062a 0xcf41a3462b893e))) (q (q (w 0x166a19ec3bb0686 0x11345a8459b8ada 0x3d4251444d8836 0x1c1439888ed19c2) (w 0x3052251c7350f7a 0x14ec5dc446f88de 0x23262248b40918b 0x140e0c6852f0a05)) (q (w 0x992469c52b172d 0x20fa132c7390e9e 0x1e94294483f89c6 0x25a246cc6d10db6) (w 0x14d207ec0fd086e 0x2dac2d6453587c6 0xffc09c8a448b5b 0x2226295888891c3)))))) (q (q (q (q (q (w 0x238e0a784e31831 0x13f60b384fd02d9 0xbd41c885eb1691 0x23ae24c891e91cf) (w 0xb1616284570c01 0x1c9a22bc68f1929 0x7c455d46018266 0x23c62ae8d3491df)) (q (w 0x23ce1c1831517b1 0xd0a030c13500c1 0x23d642b88551406 0x178a1fbc3f7098d) (w 0x1202263c7110f92 0x11c44cf44818612 0x23ee291888e91ef 0x281a481c7270e25))) (q (q (w 0x1d3c42c49058a46 0x2d2c53b490d901a 0x1142488c39105ea 0x1e8429449139182) (w 0x34c2491c7450e9a 0x24341d849258a2a 0x249e1dd8c12921b 0x2842494c93315c1)) (q (w 0x14745d4492b812e 0xe4c442858e9267 0x2e843db49398a3a 0xee436247b7957e) (w 0x24e60f589389293 0x256e2bb81f90fa1 0x25a651b82ed0039 0x2462464c4df1191)))) (q (q (q (w 0x22d419249198d22 0xdca45ac30f0716 0xefe32b8315077e 0x7dc0ed81b116bd) (w 0x1a4448d4975815a 0x5dc03f835c9237 0x21bc5ec497b82ea 0x21be0f88baf0aba)) (q (w 0x259a4c1c5331441 0xad2132c6af04ca 0x14dc1fb42b583ee 0x206618b881887ef) (w 0x2e024c9c357183d 0x14d4227499780de 0x12d2227c30f19c2 0x128c67c45358a2a))) (q (q (w 0x242459344a3861e 0x2696525835e933f 0x1cb2380c55d0e01 0xe541c282d50076) (w 0x224c076810112fa 0x267432787e5112a 0x1454250855d0e02 0x224c31b897c8077)) (q (w 0x1b5c3d640ed8aba 0x140e2b6850285ab 0x24d2220c44116cd 0x233236bc3970a46) (w 0x13ac08e88cd8a6e 0x26a6204841a933b 0x3052344cafd0d11 0xfb61f684eb00f6))))) (q (q (q (q (w 0xfe020803f06a5 0xca2466c4e51199 0x141463a49af855a 0x26ce00f80089363) (w 0x32da4dcc5191a5d 0x372410e49bd86fe 0x1dcc2c4421d88a2 0x270e31c8a088ee7)) (q (w 0x222a4e7c0011059 0xe4438a49d18b66 0x270e4e1832493a7 0xd6a4eec5050efd) (w 0x20921adc21111da 0xedc1b5401b8036 0x18a24f0c31106fe 0x232c35b41e983d2))) (q (q (w 0x180c3fb462981f2 0x11ba3fbca371412 0x2304421446f8932 0x20043db48c19aa6) (w 0x232e18789908f6f 0x264600088711075 0x278e1878211165d 0x2b3213cc55704f1)) (q (w 0x1b4c36c885d0e9a 0xed447949e78722 0x1ae601c86b891e7 0x229c47f8d0d10e1) (w 0xec42c98807071a 0xd02438c5150942 0x1ae618783430d72 0xd1a47fc9cf1051)))) (q (q (q (w 0x17b21a1c3431032 0x1f3c14882ef06d6 0x1114234871112ae 0x19941d6868109e2) (w 0x994400880d14e6 0xa461c6830f0c9e 0xa421b5c14b1579 0x10441b542918776)) (q (w 0x2b41e581da875b 0x30cc4e2874283b7 0xf2e086818903b6 0x76c0da80971865) (w 0x1ce4432833c836b 0x1e343a287f50da2 0xeec09a8ba311ea 0x21941a1433d8942))) (q (q (w 0x3b61dd80ec8823 0x32c06282b70149 0x4d40f880ec814b 0x27dc56a872c818b) (w 0x1b6c5758451152a 0x3b61dd874f0e72 0xeec15bc64f1329 0x6760ce816688d3)) (q (w 0x13c607380f70c31 0x17b638983b90fc5 0x1622096c12d1755 0x145c3444619963a) (w 0xdfc4cc468983ca 0x193c6388bea8e5b 0xe5470e86648e87 0x1f8e32789a28f9f)))))))) (q (q (q (q (q (q (w 0x1c1a40cc53b1185 0xeec4cc48658776 0xed44a449a3861e 0x273e2a38bb89293) (w 0x13024f4c3fb14a5 0x724f5c531108e 0x15e401249ed8902 0x15e639c8976804b)) (q (w 0x209249dc1171275 0x1fac41247518ea2 0x25de12283468fd7 0x240e12282471205) (w 0x10b21b5c40506d5 0x55426b49ef950e 0x22de45b888493e3 0x246a091c1231049))) (q (q (w 0x4544124495892a 0x1aa61c686a8822b 0x6ae0ef81ab03b9 0xb340d683450649) (w 0x2592166c3d707ba 0x217a1a2c6510a12 0x266248dc5e908fe 0xe2c4ca81eb0c72)) (q (w 0x139c08d83f69333 0x78c07881ac87ef 0x1e0440089ac93e7 0x26b437781a8935b) (w 0xe8c41249fd8a46 0x88611088248747 0x2092198c3311049 0xccc4124335866a)))) (q (q (q (w 0x47608e88248667 0x209219bc3371049 0x47c41243398672 0x4360868824823f) (w 0x2092084c1091049 0x46441241118222 0x49609288248233 0x2092196c32d1049)) (q (w 0xd5c4124227844e 0xe761ce882486af 0x20921cfc39f1049 0x8b441242298452) (w 0x8be1178824845b 0xd721b1c31b06c5 0xc6c118435d8636 0x8d618d82348463))) (q (q (w 0x209214cc31b0531 0xe9c412432b8656 0xe961d28824874f 0x20924e2c9c51049) (w 0xae441249ff94b2 0x27564ea88248573 0x2092501ca291049 0x295c412496192c2)) (q (w 0x283655488249417 0x2092507ca831049 0x21ec4124a1195f2 0x28765b1882490f7) (w 0x2092510cb771049 0x2e7441249bb9376 0x289e6278824944b 0x2092514cc651049))))) (q (q (q (q (w 0x329c4124a2b986a 0x28d653388249463 0x209251ccdb71049 0x1f844124a3d9866) (w 0x26164c288248fc3 0x2092520cde31049 0x19ec412492d925a 0x92e12588248cf7)) (q (w 0x209232ac6551049 0x19b4412416382c6 0xae18d802a8cdb 0x2092032c0651049) (w 0xc6c17846ab8d56 0x109e18d842685e3 0x209235dc31b0d75 0x1f5441247678ece))) (q (q (w 0x290e5aa88248fab 0x1ab246ec8dd1049 0x2e2c41246ad8636 0x1dae3b58824948b) (w 0x2092093c31b024d 0x264c41248899112 0xc6e18d897a9327 0x209223bc4771049)) (q (w 0xf2c412497b933a 0x6d60da88248797 0x332412caa71049 0x212446d4497892e) (w 0x2641f58458933b 0x82e105832888b3 0x1f0a498c64f1261 0xe7419b47c38e8e)))) (q (q (q (w 0x274e1c189d29493 0x6d60da81db1389 0x2742498c30f1261 0x1d143a488550daa) (w 0x304c2a18d5893a3 0x7ac388876913a2 0x293628d850b0aba 0xb8434d80ef0141)) (q (w 0x143c1db8d590e1e 0x2364609854308a2 0x15740f58a4d1246 0x1cf421c8ae481df) (w 0x1b6c46c88730f4a 0x143e22885430da2 0x9ea526c0e30141 0xdf435b87710f06))) (q (q (w 0x142c60e8af1106e 0x16242c684390a0a 0x1e9441e8b3b1076 0x1b4436d850f122a) (w 0x143e52689d11116 0x252a4e8c63706e9 0x270a526c9d10bf6 0x10ca4e1c8ed10ba)) (q (w 0x2e9c2138877108e 0x10ca423c8a109be 0x103426f887714be 0x10cc2b48846949f) (w 0x1c3ea80d910ee 0x22003c8a109be 0x1c45e84df174e 0x240a78a4e800f)))))) (q (q (q (q (q (w 0x3664508cef0216 0x364003849909a9 0x21da003c4df0982 0x14dc295843302aa) (w 0x233c4d940d9800e 0x220aac4bd083a 0x22f4202815510f2 0x126406c800709be)) (q (w 0x1e00387ed0ade 0x366296853d1681 0x2a920aac1f91959 0xd0648a83410c7a) (w 0x58434d84390ed1 0x441d416181ea 0x138c0a78174883b 0xe2c5ec44bd80de))) (q (q (w 0x2fbc2eb44d5861e 0x14ae1dd880f0c72 0x14b639a87bd0bad 0xbda247c117091d) (w 0x362421242f78a16 0x1d8460b80088a6f 0xecc4cc453d89d2 0x207c41980e103be)) (q (w 0x14c402580471076 0x10cc21084ff0a02 0x123c4ff853d00de 0x1264242844b1786) (w 0x13a43b08537090e 0x86a025c3ef182e 0x209a037c5510be2 0xe5c3c887e51c56)))) (q (q (q (w 0x20cc40f882f03ca 0x253410488171076 0x135c24c80510096 0x14c45e1801f084e) (w 0x1264243806f09fe 0xfbc210841b0896 0x1ba10dc5050096 0x303c1f78bf106e2)) (q (w 0x7e00f8bc280df 0x20f220dc2810461 0x20cc40f88271262 0x193432288171076) (w 0x1c03780070096 0x20042f38c0280df 0x1eb414086af0c5a 0x7c2388ccd0462))) (q (q (w 0xfbc2368413082e 0x205c037821b0a0a 0x20ec104881f0096 0x7943f287a28503) (w 0xa0420387ed1066 0x86c282883b072e 0x20bc40f804b102e 0x106c316428180de)) (q (w 0xa4238846d199a 0x17c413f802b1572 0xfbc14083711786 0x20bc02588170436) (w 0xa61f785c500de 0x12c01481271785 0x26a2014c3ef097e 0x22015c433090e))))) (q (q (q (q (w 0x14cc0158bc3021e 0xfbc0148b950a8a 0x1bc00f879680df 0xfbc0148b950a66) (w 0x7c0918bc2803f 0x7c52180088053 0x1244021406f87de 0x19b41f7806f0056)) (q (w 0x276c37a402b803e 0x204c41081e5102e 0x8a440f88171066 0x10c23d849d129a) (w 0x2f0c25f80e10a0a 0x19b401588d30012 0xfbc00f8a430052 0x3844d8401f8096))) (q (q (w 0x21fa014c3290ede 0x8b42e3402b8e9e 0x6cc41e40438bea 0x1574430404b91e2) (w 0x1be71581f10c9e 0x12b44418505105e 0x49e26d84e51066 0x179c256806f1105)) (q (w 0xfbc26d882f0b82 0x1be00f84e51066 0x147440f812318e9 0x1394419806f0437) (w 0x7c2e085e7024e 0x12c441406f87de 0x49e282821a8097 0x86e00f84e51066)))) (q (q (q (w 0xbac23c840904bd 0x58c32180b50c4a 0x170453c87410866 0x28f430a86730096) (w 0xfbc021894d0452 0x1bc41388f1107a 0x12b444184db105e 0x10e00f84e51066)) (q (w 0x3c0318ad30d41 0x1b6c42a844713ee 0x19ac40087f50e9e 0x29341c985c10bce) (w 0x20f410d8043103e 0x220c09a81f111e2 0x209c4a682291042 0x136c41783ef00de))) (w 0x12b400f84e51066 0x87 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,6287759921559154487898967522721796),(3,15101255893),(7,1261025489527685125),(13,8412152194057900466201),(14,7674638256168252850309),(15,15369699541),(17,118761216065669),(18,120960977658043),(20,1032535088501685596915430236196),(21,1950127360879861777),(25,6896712539471997906047565113270292),(26,37782510923154717495468049),(27,2287666498711490560008),(29,38388006895679902000259104),(30,9798975495),(31,855785096552194183),(33,1031441426615869492),(36,38386863039906499495460884),(48,11843201538727830822919),(50,1153060607593136180),(55,1031441424938147892),(68,2048751176628746425861783922286597),(71,2988723844902211919876),(78,8707854109071897763973),(79,8117504253867792375965),(80,3468379716618840866835),(82,515044717463179285298995593348),(84,1216014784571498502),(98,4685909894469454848025),(100,1441184869127495697),(106,12544200348019135275027),(107,9445746396615688159389),(108,1139534415615680711),(109,959381083128012935),(110,123709890871453),(118,8782597832933219837330848030654489),(119,314466089861098488447522545689),(126,247615211824328711122280751125),(129,15717068780756244143063044),(130,4686035974915774218269),(132,84122639949876),(134,86321663205428),(136,117107988783156),(138,86321931657268),(140,84122639835188),(142,117108257234996),(143,86321663090740),(144,4685909891718528278550),(145,117108525670452),(146,117107988668468),(147,8449568121205591613492),(148,1837536825003573292),(150,10330613560679451492371),(157,127001042673703),(158,240187571441019947888413081617),(159,3173083187703512612868),(161,100615582834820),(170,1153045214564819101),(172,14429642884),(174,77078319186390184499609757),(176,479133691420899604187727744184777600811014),(178,279245718563242001),(183,114362363740231),(184,3209972179399069605907),(194,68627115144758503900436649918075142163),(199,8191345273908451582099),(203,981888633421389970),(205,93091014622874453569339398),(206,792366253381390038458674913302),(207,15237573608719084118071),(208,14906410433261091520544),(209,240186059803931909357631078412),(210,8191178622027387027601),(213,8191210138977971642510),(214,11807303344999421444116),(217,17114325164),(218,631416521322197805518631870516),(219,8080633258976881049740),(226,15237433991083321770006),(237,9408839372927153684625),(244,38388006895683748143276049),(261,11363464594522804396052),(262,4685936917164583174191),(263,762589200042650530363560067078),(267,15101321420),(270,14906410433260621733920),(271,6004316231099598000573751083728900),(272,95119098552372),(274,6715186846715754029078),(275,92919806599220),(276,125905424130100),(278,125905692565556),(279,125905155432500),(280,774711505958502453),(282,1026915284114505781),(285,1139540462795194525),(286,127005875118215),(288,89464348038143194538647559),(292,2576175537620538743601358491303982),(293,123707340300340),(298,29319845686869884097708052),(300,140754468700333),(304,1035927981732978822),(306,15975159623998408925225),(312,8191286718314249896081),(314,1013423728363749521),(315,140193571217431),(316,1540284404982276118),(317,2089062),(319,139103053717710),(321,8191178622027588354190),(328,4686036000754431860777),(330,4648863265240792809516),(332,138551149953077),(335,12986944728737727643665),(340,314455812183571598607749554182),(343,3837107434709196111889),(344,12819341489),(345,1445730799080120340),(346,112710479126663),(347,572025878662856733),(348,1153060604707446836),(349,122113314269295202969944089),(351,222105442828317),(352,314474552489432276285918773270),(353,1153060607593275566),(354,138554371768461),(358,6491133671436443305623673979011092),(361,11806353090425982754833),(362,38388006895661207014055961),(363,124825649438156246720233486),(365,1387141674538803220),(368,10330568516987066195975),(370,1139532766214004893),(371,1540300897656692758),(372,9335043388883103547537),(376,1139537709519003701),(379,29319882571365127322697757),(390,7674566190327542120583),(396,19042574141505591390339090),(397,534845108999723981187220381749),(400,1148557008100360349),(405,103916265316404),(406,101715899752500),(407,11437373169107428777991),(408,103366442385460),(409,103366442254388),(410,101166076821556),(411,103365100077108),(412,846777896022474804),(414,314474552120465860266473889817),(415,31133160660864922755940356),(416,8377402720568368475406257415856166),(417,93694038664121072536961028),(418,4612122919274396745760),(420,1139534415078359193),(421,1139536613564719249),(423,232759023736076107084845989908),(426,139103322153113),(427,101717107744820),(429,8458309563629885174702225714749481),(430,101717040758837),(431,4095636594410358423596),(432,101717040627753),(433,101716101103669),(435,1720444882952626235),(437,118761685901465),(438,167681563672652),(439,11363649242107862032389),(441,126035017979635242799349786),(442,563017030140936221),(444,8301967162414870962312),(445,999920077381402778),(451,1711436584052023325),(461,18135916674775919785852948),(462,103916399468596),(463,139100906020916),(464,29319661129369800717606937),(465,103915459944500),(466,139100905906228),(467,139100905775156),(469,84628386433217748785111057),(470,1040450275608486041),(471,9298010288047657279635),(472,14093884498192760496183),(479,15385156547615750807578),(480,314473646274736963223181254703),(481,11732696719070832541745),(483,1860056471401119795),(485,77077212075463598836686900),(486,232759023736076107085114449942),(488,18135842811238431282331656),(489,1607818055877165076),(492,140754602811564),(498,1459212463857246217),(502,123708816695429),(506,26296350433634148407255060),(507,1013427027905290373),(519,139102516781209),(520,6288240249245978955175772867993622),(526,8322211925),(532,999920078253695163),(533,6789122479188201341063),(534,224306412503116),(535,9371981930071911170222),(538,972895730703843460),(540,1585320401457225760),(543,26296424243129542303227924),(544,490947339595644932),(547,14906410393677397753885),(548,8302034751047588905117),(550,8412710711890688999622),(551,31133566480215799031472148),(552,1441221702901375008),(553,1441182120482775072),(554,38386863039906499495591956),(555,1148541614937571541),(556,71335072956955161271705745),(562,120960574496916),(563,93997672215712058747043860),(564,572025878662799389),(567,9445746394416060563592),(569,65289632094028340084744325),(570,139102516387993),(571,120960574332980),(576,12483698833),(577,959381082993795217),(580,923334141616988300),(586,1139534415682797773),(587,7563957791725995524232),(593,31133566376633007601950745),(597,31133566403654604560670725),(599,13134545706772720951337),(601,37480131907821365579317276),(603,25692699239116721896062996),(606,968361891083747463),(611,3874275672124255993896),(617,12618036868861837647879),(618,2287643992258695634966),(622,119311306506264),(632,6896328780477671077391604264378374),(634,139103590686896),(635,3800421137435417001991),(637,3449173),(638,123622995624112820179902484),(641,15101288605),(647,982953711112097314594504286233),(656,10330415394599735599109),(659,68725181423645),(660,124834577955048838641868832),(661,4685968447862754172966),(662,11474428817081627369510),(666,12544348973407935283220),(673,1441176622521909277),(678,846781817947993538733074399308),(679,1135030266232471708),(681,1787976884513071108),(690,932341890627543176),(691,4649007398023202455628),(693,140202833862860),(697,9445881507354093674656),(698,4612172457767900258321),(700,1950092727203307558),(703,779210706197250184),(707,12986944728738600443921),(713,38388006895682650913603639),(714,4685968444562810036279),(715,9445872500154771898583),(717,9445746396066469290144),(719,1153045214564909216),(720,9445746394417000456352),(722,1842001386330562566),(724,124825465155388385798840342),(725,139103322153165),(726,6287802019076571733857219320627204),(729,1540282755445891091),(731,8302034753247350333585),(733,25388475337674377253666820),(735,3578947602616963858461),(743,2140043014223769698320),(748,4685936918815998140441),(749,9445746396616225120463),(754,85771571437601),(758,1000352269387086021770032259097),(759,30528955852337957577236509),(765,29319919527919614859599897),(766,959367885968556165),(767,38387195184879868917915677),(768,14942254559603240132629),(776,123709488226487),(779,1153051260939264175),(780,38387453493361539474243616),(781,10330613552982870114321),(782,1144040762948034725),(783,10330559516384881221654),(787,59485062437019035182344139724971720708),(788,25691887514813037763829777),(789,8301823051074750234764),(791,1711498158918287413),(800,1927607717301207090),(810,1139511871331786804),(812,13023815693936053395461),(813,222105577119788),(820,9408839379524223475862),(822,15369019444),(825,140202431127709),(826,38388006886672702141603886),(829,1139527816062410804),(835,38387453479833145385943057),(836,7140250064340636100039190461489172),(838,1878069769794920477),(842,15053106167432971141196),(843,8191210140627708854419),(844,3320778767723590533169),(845,218254266122244),(846,4685909891720541544477),(847,8191322743263783526545),(848,222652312633348),(849,224851335888900),(850,1860056471401062422),(851,15385147558008749203476),(852,563000536660877332),(853,6789090938593217060916),(854,1135023664799326258),(855,3547445),(856,1860056471401062438),(857,1387177408666705956),(858,227807264501402406704572997652),(859,1441184868859060241),(860,767548819398283230912360677397),(861,64986478139789211503591477),(862,3318031),(863,3350799),(864,3481873),(865,3547409),(866,213858904293420),(867,216057927548972),(868,213861052039244),(869,1531274456545263635),(870,3172948079714691497988),(871,7969700589106730508421),(874,3449113),(875,11400650854581838192669),(876,3514649),(877,3547417),(878,1013427027301343385),(879,3219739),(882,3318043),(883,3350811),(884,2892061),(885,1261030437329993745),(886,3514653),(887,3547421),(889,8301994186211859808392),(890,10330613552982870097937),(891,15369609380),(892,139103322218702),(893,123709488152729),(894,8782592869688267422987617470513177),(896,38388006895679902000087060),(897,3449129),(898,3481897),(899,4611965271844411670550),(900,3547433),(901,216060075294796),(902,220458121805900),(903,217707194990636),(904,222657145061452),(905,222105241501740),(906,224854020571180),(907,124826092304153396034289690),(911,1396146124343336982),(912,216060880781411),(914,13023964316573926596628),(915,1824004580007124998),(918,2287662006658413101076),(919,123709689569484),(921,3137847),(924,3547447),(925,1878068121400131634),(926,12987079838376621506589),(928,17114587340),(929,4686036005152478371862),(935,3547457),(936,959374481762787380),(937,1540298698364862486),(938,3252549),(939,3318085),(941,3252551),(943,3252585),(944,118761551241349),(946,140752589545625),(947,959370087072210996),(948,217709342736460),(949,1139536611417161780),(950,15053115173532311601228),(951,15385147558008749203492),(952,405368501919383568),(953,309514329740872973494287368224),(954,15503843494),(956,1441205211099373585),(957,1531274456545517588),(958,13134568225872583925796),(959,563000536660877337),(961,886471457400942560273295024160),(963,4686035998007800537158),(964,309513120667416354780671737885),(965,11437445226701668032534),(967,127008693756039),(968,215419702752330945951726510088),(969,4611965270744698748960),(970,1391626030229389320),(972,125909182128261),(975,1819488887765344273),(976,3514721),(979,38388006882169101574660118),(980,1013424278656458888),(982,11363757328497979400217),(983,3449189),(984,3481957),(985,435607954403371911142128581328360312029188),(987,1069676912657280234956609994784),(989,3449191),(991,102266125279367),(993,1873566167684325393),(995,14094753694022032130095),(998,986407079945412756),(999,114859316620756203868667949),(1000,8302034749398522790045),(1002,990910679572701236),(1003,11363865441278456307741),(1006,123708212715665),(1007,1860053722890649650),(1008,7047484994156466700340),(1009,4686036004052832485408),(1010,38388006895682650913603616),(1011,2213848007116409045024),(1012,139103322153108),(1013,103366442131508),(1014,123709890928846),(1015,126035128867289459990429732),(1016,3136320334185749331972),(1017,3579051193653321211926),(1019,7708107993881532259955216392364057),(1020,3579051193653321211912),(1022,1761382),(1025,7969714102104837243013),(1026,8302034753246813429788),(1036,1013428677709635731),(1037,995409880617107592),(1041,1139528917520195737),(1042,990910679572783156),(1055,118207768854673),(1056,1819515276245696551),(1057,1720444885033271358),(1058,1540282755446382614),(1060,1878069770868924493),(1061,314466089898014508338383159316),(1062,3416421),(1063,28412966809682178847457288),(1064,11363577188362316300313),(1065,140204712829133),(1066,3383639),(1067,3383607),(1068,11806488217656794357777),(1069,25691961310803128658108438),(1070,3416445),(1071,37782916796576829731733536),(1073,37783433323428041827393568),(1074,4686035974915774218262),(1075,1265563178176782358),(1076,990909025942683672),(1077,4685909891718528237593),(1078,12655038443398636167190),(1079,314466089639624969573263155222),(1080,38388006895679902000275484),(1081,3383679),(1082,126035128867289459990233148),(1083,123709488226454),(1085,118761551077428),(1086,16980295892),(1087,1441220602986995729),(1088,14563876948),(1089,14563311640),(1090,7708107968795103873711117114507296),(1091,14563409944),(1092,1013430326977044532),(1093,983009019209883096316450643986),(1094,14020966716627682312237),(1095,4686035995256873680925),(1096,26297272838396777641328665),(1097,29319919527919614859411478),(1098,38388006954232195318456352),(1099,38387453493361538668937248),(1100,8191210155471317213326),(1101,3121461),(1102,119307280056406),(1103,7932847631706153353351),(1104,15101239501),(1105,1441220603255398417),(1106,9445868003702574022853),(1107,3416405),(1108,8781663611061588770958),(1109,16980418756),(1110,16980418773),(1111,29319919527919614859722784),(1112,3579091739246187642912),(1113,138551150108828),(1114,18740379584592030936047636),(1115,7708107968795214563182758626557984),(1116,38387896273747409478328345),(1117,101715093651496),(1118,15101255815),(1119,38388006922700398239588400),(1120,38388006895683748747452441),(1121,990910679572783251),(1122,1013428677709635717),(1123,2629943),(1124,68010268689594547740868765),(1125,1387177408398270484),(1126,123709353992340),(1128,1860020734655873062),(1130,11363577185613537116185),(1131,84122639433780),(1132,10367642179909597126688),(1133,3320765255823988736044),(1134,959370087072161844),(1135,118210855846020),(1136,257522661627167870578587910151),(1137,968375085693083783),(1138,15384967400829514850324),(1139,4612140932570307436576),(1140,118761014739080),(1141,140202833805465),(1142,3416373),(1143,12987070831176964505625),(1144,4686035998007800291353),(1145,562982392705581078),(1146,15237402456538739040278),(1147,77380550641284494938177735),(1148,25692699239112873404039188),(1149,4686035991408582983709),(1150,14563876950),(1151,1139533865390080096),(1152,257522057164249056065618214932),(1153,255041339906525182220868722709),(1154,38388006841621861051400221),(1155,210560637861920),(1156,1787959290313760772),(1157,3514709),(1158,38388006895679899986894865),(1159,1031448024155627655),(1160,4612235513110284541984),(1161,1724948479425716256),(1162,3383655),(1163,1720444883154198590),(1164,1139541562978214096),(1165,309515538777373061912037949457),(1166,1270064574820999191),(1167,1148541614534819993),(1168,936844940499099784),(1169,11843381705806361255968),(1170,12544348973408069525572),(1171,11806488217657130016797),(1172,14056905430107952029764),(1173,7674624745370176069774),(1174,6789185535630768283700),(1175,4685743240939793858592),(1177,12987070831176628543513),(1178,1391681012522254396),(1179,37783433282875301464145940),(1180,940940827135494306750597283869),(1181,972894631258988697),(1182,7932820611758193541265),(1183,3689754181594427990053),(1184,38388006873147058443141158),(1185,1396185707164614694),(1186,226503556562976),(1187,4686035995257343541280),(1188,213859239911468),(1189,2089014),(1190,15369674916),(1191,1445724208050700348),(1192,118761014722696),(1193,118761551667336),(1194,37783433305389451108974621),(1195,4095636601008770613294),(1196,3449175),(1197,1148541614333493405),(1198,3320765255821304053764),(1199,1711498158918287452),(1200,139100905914420),(1201,38388006895683748747452445),(1202,37783433305411993916112928),(1203,1387141674270367780),(1204,6490886104587260233808294204121113),(1205,12618144956902162448454),(1206,139102919516317),(1207,1589804757013643302),(1208,10268852361),(1209,1441221703438303264),(1210,67103057689934427164221585),(1211,11437445230550092996630),(1212,139100905914525),(1213,1013427027905290292),(1214,38387896215219308503482400),(1215,37782363340203724858834988),(1216,3514711),(1217,8080633274370245238932),(1218,846777895552704564),(1219,4685968444013389733913),(1220,1396185707164639270),(1221,4021840609816753848364),(1222,3579091739246321958944),(1223,4685896366076239069216),(1224,1531277205459083284),(1225,959367336950964276),(1226,563017030140674077),(1227,972878685320454279),(1229,140753461969069),(1230,8458074320261265653906236120612908),(1231,314466089934835922396606816260),(1232,1445724208050831420),(1233,4685743240939995136020),(1234,314470320990746151607964385324),(1235,1585381974309830688),(1237,69217054376098769127833685),(1238,15938549880221713530900),(1239,11363685274753373151252),(1242,29319919505397767626555414),(1243,15385147574503235821645),(1244,314474553005990655443782287404),(1245,1031425481348718644),(1246,1387155418434150425),(1247,563003285439946777),(1248,4686035991410394767380),(1249,15385147566804842225684),(1250,103915527053364),(1251,1445724207111176252),(1252,1711436584052219964),(1253,15385147558010427047996),(1254,122060556427421),(1255,1139529467276009605),(1256,563003286044172317),(1257,224858516987950),(1258,101166680801332),(1259,11363577184513824161817),(1260,104466222637213),(1262,995364242830303257),(1263,1720444882952634419),(1264,4685927890723740713001),(1265,257522057164172480027539349524),(1266,1265558230038773780),(1267,1265580220942229536),(1268,972891877848703045),(1269,9335052420825329868934),(1270,7674683292164526555269),(1271,222854899623069639660422750229),(1272,999917878962077843),(1273,11807303344999421419545),(1274,27808430166941764950343700),(1275,10330424401798990340103),(1276,2629913),(1277,15369273477),(1278,37782068079683264107937804),(1280,1544752266052026376),(1281,9298019301843981729844),(1282,2213825479221123923976),(1283,4686035995257209282592),(1284,1711436586065690677),(1285,102764340042035104632684596),(1286,1139529467276009524),(1287,118208037281844),(1288,140204712501300),(1289,86321730322579),(1290,117110270566547),(1291,15790975927630359339028),(1292,1445708812874547232),(1293,3579082725449997352992),(1294,959367887377899572),(1295,7969822190145430036613),(1296,7969822190145161437236),(1297,7969822188495894134932),(1298,1031425480274780212),(1299,959351393092788276),(1300,118211795263540),(1301,1148515222295814196),(1302,2287643989510319243286),(1303,1013430876867526816),(1304,65289927187891973176582196),(1305,4686035991410395086877),(1306,1031424930250530868),(1307,1441220603456757785),(1308,1148557008100360244),(1309,13208364209366676987945),(1310,1148513574035103796),(1311,7674638264415596716168),(1312,1031427681043161140),(1314,15369347124),(1315,9445746394417134698656),(1316,842263300809064500),(1317,38387490413869084560539692),(1320,7969822190145161576581),(1322,140754468774076),(1325,1499238),(1326,31133566412661804285370376),(1329,936845490053595281),(1332,4685968442362444513312),(1333,13208364209916567396390),(1334,86322065752196),(1335,8301827554674377588872),(1336,66497856797758229383905413),(1337,1711437685778513980),(1338,1071978770998018193),(1339,1711436586065633325),(1340,1876173),(1342,1720444885033402430),(1348,7674638251220450508936),(1349,38388006895683750760792096),(1350,118204547244073),(1351,4685909893919564873760),(1354,1396149973036507155),(1356,12987079838376621940768),(1359,120960709206164),(1361,13023973324872827199510),(1366,14967038156),(1368,14094708658021262041135),(1370,7674638256169058181253),(1371,999917878961651844),(1372,1786065),(1373,12987070831176964505632),(1375,208915598639163),(1376,1720444884831576111),(1379,4686022485557973057568),(1381,3099395315889445421062),(1385,1540278906014343187),(1386,10330559509787811454981),(1391,1459212464192790532),(1395,881516070503235683983752314957),(1396,115465402853049207104331808),(1397,1441221708136013856),(1400,140204712886460),(1402,68916594074378699415814276),(1405,932341890627543180),(1407,4021840617514677665836),(1411,222105241526313),(1413,2287666498711490576404),(1415,279245718563225617),(1419,1761334),(1420,1761406),(1421,1032278),(1423,139103053660317),(1424,11474370266987869290534),(1425,4612235516959716245536),(1426,1824027674583752780),(1427,1783495277937418316),(1428,4685896367176019271718),(1429,38386973864499874327928857),(1434,12987070831177568526368),(1435,12987070831176427241489),(1436,12986944723789791100945),(1437,1585335794821480477),(1438,29319919473846178935898120),(1440,119861197504711),(1442,4685743240939995267094),(1443,37782510810560876977037334),(1447,118760544542855),(1448,8412688191693260423366),(1451,29319919527918515347783700),(1452,1720444885033402462),(1453,1148556458747240655),(1455,936844940499099788),(1456,101717107875892),(1461,1396172513025081391),(1463,51509674068472335329081600336944316420),(1466,1720444885033271343),(1473,972878684850626695),(1474,309514329740872988338164072470),(1476,62870636653085369849487496),(1487,4612122917624860639254),(1488,14020966716625668907040),(1489,12617964804669589348377),(1490,1387141674270367764),(1491,120960776315013),(1494,11843246591219194896409),(1497,140754602934447),(1499,1153045214564942039),(1500,990910679572783237),(1501,8302034753247350751377),(1504,1153061707440578750),(1506,1387155418031472669),(1507,140754602811582),(1508,1139540462392541341),(1509,1013430876934693021),(1512,972861642219094161),(1514,36875853429412795251048468),(1516,2287666511357552099350),(1520,1720444884832075831),(1521,16980418724),(1523,1720497661725876279),(1524,1396185707164614678),(1528,139102651064525),(1529,118761685901447),(1530,8301755493232384573575),(1531,1441220604396281881),(1532,8302034753247350726816),(1533,1261023840260243476),(1534,1153045214564941984),(1535,8302034751047790600349),(1536,11437553330685045284889),(1537,1711436585126035509),(1539,7563957791726800871560),(1545,1441205211233746973),(1546,123709555245192),(1557,1441220604396478496),(1559,28412966877236173258014740),(1563,8301958157414907936913),(1569,1837528577726980174),(1570,38388006945224996063715360),(1573,1842018980395655174),(1574,15385147560759206117436),(1577,1720444884026613847),(1578,6789122479188201341073),(1580,15385147558008279416877),(1587,828762948495523990),(1588,8301827550826086908040),(1591,4686022490505305563183),(1593,14093884498193632993367),(1594,125908847075476),(1602,1945624866401779772),(1605,255044968012293734397450125334),(1606,8412688191692588884104),(1607,9194242064),(1608,80273543823400),(1609,1837521980522930254),(1610,1153045214564942037),(1611,309514329408786528776199782420),(1612,693271812246240726328182636550),(1617,1396163716931960851),(1618,1062190940680720776838831611925),(1621,26296165952668867930267652),(1623,1711436586065559597),(1626,38386900045993434027507756),(1627,11363577188362718978073),(1629,86321931657350),(1630,123323420545420914286247968),(1631,30829305680793252013326340),(1632,274854424721399925251499933700),(1635,25691961333321128002977817),(1646,1022632168259496368033604354070),(1648,11363649242107862130708),(1653,1783478785128718412),(1658,3763541157889266212870),(1659,7969822190145161552008),(1664,65289853400915678338285701),(1666,15839567909),(1674,8302007711856162185352),(1676,10773132750418941878293),(1677,13134550210374361653293),(1678,224854221955118),(1680,31131795439656287464644612),(1681,14610393324560448962604),(1682,1441205211233648665),(1689,1002816058657857559997156835332),(1690,4686035996358532849689),(1691,175934544527408),(1695,1396149973305188390),(1699,107598235323386772274356229),(1701,6896247072203837765527830072967172),(1702,14020088513050138288205),(1704,1842020078028251140),(1705,11806479210458009477145),(1706,28413151353713248679698452),(1708,222109872152620),(1713,10330568516986596392967),(1715,15237452008780970213426),(1716,115465033918169381509677135),(1720,139103322210457),(1723,1783457341564633129),(1724,208915598770235),(1730,1387164214124453908),(1735,1013394038865428625),(1736,1387137825308483604),(1742,139103321694361),(1743,1013411083510292628),(1744,1783494178157273166),(1747,98530332310453589293457414),(1749,855785096552431751),(1761,59243416400319521383055493),(1763,10268893316),(1764,222105442885678),(1767,13134550211474074664996),(1778,12819292332),(1787,1153061707440685213),(1792,3136266277794537988117),(1796,855787294971756698),(1800,8301863596116787011719),(1801,1842018978516606982),(1813,1499262),(1814,12282159236),(1815,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2746915 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269a025c23f04f5 0x186c36d87a503de 0x2084021849d1026 0x209c09a894d0452) (w 0x20cc26d882f00de 0x7c256888309ca 0x7c2728833024e 0x19bc30b89608087)) (q (w 0x1be455883a80c7 0x204a021c3ef0086 0x209c59b8a1514c6 0x1acc4b3881f0d32) (w 0x221440086af0f5a 0xf742c782ed08f6 0x1d1c3ce855b0aae 0xe340f8876f0ee6))) (q (q (w 0x22b441d894d0412 0x20cc25688830a0a 0x7c26d882f09ca 0x2cdc34c40b58086) (w 0x298c35788130d66 0x163c4428a151002 0x1e742ad855707ba 0xe343b787730e8e)) (q (w 0x354c1e183dc824f 0xa20b1c38d03e2 0xe343a3802991da 0x226c35941ef8086) (w 0x3240b18aff1af2 0x2854531881303de 0x156c2ae870b0e7e 0x142419d838d0b4e)))) (q (q (q (w 0x220c0f881270a32 0x136c4178043095a 0x58e00f84e51066 0x16346bc847d15fd) (w 0x1cac35787a11002 0xf720f7c2930d66 0x1d1c2c6821b8d32 0x97e39588ed0f42)) (q (w 0x1a8c26780531401 0xca431f80f51aa2 0xe34216825f0646 0x1eca12fc1f102e2) (w 0x1adc064832901ea 0x1e943a786db0d5e 0x7bc12f847d0b1a 0x7be0f88171071a))) (q (q (w 0x298a12fc0b518e9 0x7bc4098c75021e 0x49c284851902c6 0x2d426d882f0b4e) (w 0x1394419888303e2 0x43e00f84ad0086 0x1a6c2c68b3719d5 0x1cac02980590f42)) (q (w 0x97c070832907a2 0xe3423d849d1026 0x12b444181f102e2 0x136c41784e51066) (w 0x31d2093c043003e 0x209c09a839b01c2 0x7c405a84db105e 0xe3427288331106))))) (q (q (q (q (w 0x2d600f84ad0086 0x1eda014c0290085 0x147416a87ad0d5e 0xf74176810f103e) (w 0x2d419d80290e8e 0x7c4021838d024e 0x139441984ad1106 0x8241f7806f003e)) (q (w 0x38c27e401f929a 0xc9a014c6d51116 0x1f42021c2671a42 0x2f02037c1f90932) (w 0x8b419b40b58d1e 0x28ac0488afa81c7 0x49e2b88bb6821f 0x18e41be8851074d))) (q (q (w 0x49a0b1c67f0cf2 0x47c0df41278d22 0x3e435c41718122 0x97e3488bb683df) (w 0x13a133c38b1345 0x2eb449342818166 0x12ec21b80328527 0xb56438841c8067)) (q (w 0xbae22f838d116d 0x300c62685b50edd 0xdc642e8515071a 0xf72093c541024d) (w 0x1ad205cc0b90176 0x107429184a101e6 0x18dc36b8bc48737 0x285c48584b90c7e)))) (q (q (q (w 0xfbe20586fa8787 0x21f21a4c34910f9 0x1a8410e440b86aa 0x1a400444138a42) (w 0x2082034c82100ea 0x1741e844179482 0x904209441b81ea 0x9063a786db0e12)) (q (w 0x23e45258a6b07cd 0x9ac13487570a26 0x35425283b705ea 0xf7410e8a990626) (w 0x15c20d841307ae 0x242c391891507a2 0x59c47687470f42 0x7c4194872b0db2))) (q (q (w 0xf841f1899e843b 0x3fc1e142699616 0x9ae27588ea81ff 0x35c21e1c6910ec9) (w 0x9c21e1c3c30df2 0x157c2c3427183f6 0xa3e147882087a3 0xcd2114c2291041)) (q (w 0x28c400443e78212 0x2220dc4e311c6 0x22210c145029e 0x8e451644278156) (w 0x11b6492841c8897 0x24845158b891479 0x10ae0a3842a88e3 0x2082242c01f106d)))))) (q (q (q (q (q (w 0x1474335406d80da 0xa2c410448f872e 0x2fc44f58b408517 0xbd438a440d881a) (w 0x34741eb83dd076e 0x2ac536449188a2 0x19da25cc1dd03b2 0x542dd44fd84fe)) (q (w 0x13fe27288c4802b 0x384229bc4a11381 0x2229ec35703c2 0x14f46cf81190212) (w 0x27546f2453d86ae 0x8419a4541807e 0xd5c0f0811902e6 0x284c00440218292))) (q (q (w 0x5cc2a0c5410aa3 0x31522c3c357022a 0x20740f3881106ae 0x7840a480210b0e) (w 0x14dc41d45b58a7a 0x14de41488ff105a 0x2e0c29b84c91139 0x38408e81090012)) (q (w 0x20740f388110b6a 0x191c0f088350b0e 0x840a4853d06ae 0x7ac08a881e8a6f) (w 0x5cc04085e48a7b 0x52429b853d03c2 0x14f40b9854106ae 0x5241ab81e10a6e)))) (q (q (q (w 0x14de40b80218042 0xfc10b80990619 0x2ac4958de5034a 0x78c40b430d893e) (w 0x16cc34d41e3903e 0x8601081e28a7b 0x2bec0e880dd0375 0x271404b83091256)) (q (w 0x74624f83c91bca 0x276404c8b5f0539 0x12e405582171256 0x127c0b880091c5a) (w 0x26410b40ab83a2 0x27144ba80ad0c56 0x22644f644b9893e 0x9d405785419c5a))) (q (q (w 0x127c29f80dd042e 0x62408681b88a7f 0x12e429f80ab0373 0x14dc0f6881303a2) (w 0x7c441981e10042 0x126448c40218a6e 0x746271836a8157 0x15ca1b5c7870839)) (q (w 0x54c50944b98d1e 0x14fe380841c8a6f 0x1d822b9c4e50b41 0x2cd420e458789d2) (w 0x16ee4db841c8b6b 0xf022e0c38d0d55 0x91c47043c18c0e 0x17961dd886e8baf))))) (q (q (q (q (w 0x235a30bc38d1385 0x1574652461b9416 0xee01d841c8c57 0x6d231ec64f0f8d) (w 0x19c403141b583ee 0x3fe1cb80fe80c7 0x2082182c3051041 0x88c4104307860e)) (q (w 0x88611088208447 0x2082185c30b1041 0xbfc41043018602 0x1fe03f882085ff) (w 0x2082041c0831041 0x1e44104085810a 0x1d603a882080f3 0x2082038c0711041))) (q (q (w 0xd644104227844e 0x19be5b0882086b3 0x2082126c24d1041 0x944410424f849e) (w 0x95e12b882084a3 0x2082115c22b1041 0x9f4410407d80fa 0x94e129882084fb)) (q (w 0x2082143c2871041 0xa344104285850a 0xa261448820851b 0x97212dc26304b5) (w 0x98c119425d84c6 0x8c613182308467 0xd721b1c26306c5 0x7c4287426384c6)))) (q (q (q (w 0x3ce079868886bb 0x1d9a287c2290b89 0xe4c2c945c586ae 0x281a338c2d50b27) (w 0x228c0d04677871a 0x2b042e741a183da 0xc2c1028a6e8d13 0x17f2048c0910d57)) (q (w 0xa3235ac3590292 0x1d406646b9810a 0x2203ac093060a 0xc2c24b46d784a6) (w 0x1c9c36586a0892f 0x52c47e84d68d97 0xc1c180829c89af 0x1c2628a8c028e03))) (q (q (w 0x5dc0ba82630109 0x1d5e04284228e7f 0x33dc0bd814d0011 0x1d860368008829b) (w 0x3242251c3bb0945 0x1874118407d80fa 0x1d961f589508c3b 0x5d40bd82630231)) (q (w 0x1dce1c989048ecf 0xa220a6cd010299 0x1a023c3c2370412 0xaf411a4681920e) (w 0x11c0268289018e 0x1424e8b4f0616 0xa3c130828a808f 0x8d6183828e818f))))))) (q (q (q (q (q (q (w 0x6240c587bf0011 0xcd2130c1d903ba 0xe1416d42bd8452 0x134423184ce85b7) (w 0x118e2d7866a870b 0xbd4583865b1a7d 0x16be222898a899f 0x1e5e1de860714f9)) (q (w 0x189a3cac7950651 0x197c5ea83131a42 0x1df425a85eb0a1a 0x1cac48a87b11216) (w 0xf841f187230e52 0x177c10889010652 0x143620e84a10b46 0xa3a269c55d09a5))) (q (q (w 0x93c020829d0442 0x189e1148be28083 0x17d62fa83070c65 0x18ce3cc890f0011) (w 0x167a020c041050d 0x15ce2b9856b09ca 0x1b42cfc0790011 0xe9411083308cbf)) (q (w 0x301c21943a58cde 0x13ce2798d668e53 0xc04020859f051d 0xf9c08a892d1492) (w 0x10ca020c2291176 0xc541b9459f815e 0x1b7c36381830ca6 0x28ba0c1c2fd0e36)))) (q (q (q (w 0x262c30b43738932 0xfcc6e146df85b6 0x8d611082348e37 0x814211852f1191) (w 0x137c24d80830b6e 0x21744e485348b6f 0x31a3bec515114e 0x27ea026c28b009a)) (q (w 0xc14066422b8456 0xcda182c1f7012e 0x38a3d1c11f14e2 0x1dc38d40e38746) (w 0x12943ef471b845e 0x6340da44a5862e 0x110438447ad8af6 0x5c220470998b2))) (q (q (w 0x21743be8c4d0cd6 0x1c9c09640178a2a 0x1cc394412d8d42 0x156c14f4073821e) (w 0x9961c68264821f 0xa22118c09d0461 0x46c00442898452 0x11061008c06853f)) (q (w 0x32a394c08512a5 0x167e0fb8c070b3e 0x123421947b18616 0xc2c603859f0f67) (w 0xd9e1b38cb68f6f 0x15f40d884890865 0xf24056869f03aa 0x7dc0ad89790752))))) (q (q (q (q (w 0x15f414141b192da 0x56c24680af1256 0x1244649415b83ee 0x1cb2141c55f0b0a) (w 0x20fc40943118622 0x29a423e85ce8753 0xeec2af8897041a 0x1d3c35781ac841b)) (q (w 0x23b43a682cc8913 0x7ba166c6d30db2 0x7be1dd83d7118e 0x10cc246c5f70cf1) (w 0xe241be88db08b6 0x2dac1228b208b0b 0x1d7420087fd1496 0x144c28384c90e16))) (q (q (w 0xb2c2bc4401861e 0x18243428a69101a 0x1004165c3bb0abe 0x4c41c4896d0b0a) (w 0x7c442d8cc70622 0x1414283851301f2 0x31ba200c3bb061e 0x292c5b582450a5a)) (q (w 0x25b43db452d861e 0x7840f9881300fe 0x836525820c8af3 0xe2418788db0ffa) (w 0x26243c383268b0b 0x203417687390d5e 0x3724592868514d2 0x192441c8a4b0a5a)))) (q (q (q (w 0xc3c4d183110712 0x20e2193c0850776 0xdfc32485850a5a 0x15e419381ef0712) (w 0x144c2648401102e 0xc9e4138b190a0e 0x10060f88579102d 0x23941948d85127d)) (q (w 0x167c409452d91da 0x19341934579991e 0xbb41798578864f 0x16164b685799572) (w 0x178a0f7c1ef1345 0x347446d87cb041a 0xe2418785130a0e 0x7be26481ef06fe))) (q (q (w 0x215c3a2858507b5 0x1c443e485e316d6 0x20f41dd81ef0596 0x141c4138645061e) (w 0x7be19384010a26 0x2ae464787b11025 0x7be32681ee841b 0x13f2165c2cf06bd)) (q (w 0x2ae4243823b0c46 0x209c4d1842306fa 0x230c0708c9111be 0x136c54f89cf0c9a) (w 0x7c42828645107a 0x7bc4158823102e 0x2ab4206843483df 0xc9e26d8bf1174e)))))) (q (q (q (q (q (w 0x141440f85171056 0x3d44cf41ef83de 0xeec4d188651182 0x1cfa1afc1f1071a) (w 0x136c08b81f50c9a 0x13f650a80088803 0x100440b835f162d 0x2c6426d8bb902b2)) (q (w 0x147440f85190a0a 0x20ec1afc5151056 0xf4c25741ef83de 0x27c11843d38422) (w 0x168c1ef89e28463 0x38441384bf0bbe 0x2a7c32684db106e 0x7bc28287fd003e))) (q (q (w 0x27453681ba8803 0x10cc2fb8099056a 0x26624e896d03ee 0xe2459e83bd0279) (w 0x18a402f8b0f13c2 0x84407c81f105f6 0xdf40ad8098813b 0x27410e88271026)) (q (w 0x20f407c82110946 0x8c437b409d8c8a 0x292c0b1413d87d6 0x21cc47683671b22) (w 0x324c24887450e8e 0x17c409e843308b6 0x7c4282809d106e 0x20f44b68ab901f2)))) (q (q (q (w 0x207c28385130c8a 0x100441587fd0a2e 0x2760f7835f1076 0x15c02180a705ad) (w 0x292c58388db1ab2 0x3644290816d0dd6 0x23b436a86bf137a 0x1d143a387491926)) (q (w 0x274141855f164a 0x7c40f78645107a 0x20ac07c85130a0e 0x1212021c7fd0802) (w 0x207c1c583df07a6 0x192441c883b1046 0x137443484bf01c2 0x7bc28284c91056))) (q (q (w 0x276021881706be 0x29e25e88030011 0x220b1c2011279 0x12f4401873f0a6e) (w 0x38447e81f50296 0x207c02188170992 0x2c5a0ddc09d0a2e 0x17dc09e8837089e)) (q (w 0x25b40e88ab90866 0x20ec0f785050376 0x207c021881706be 0x10e3fe809d0a2e) (w 0x27637589f90d6d 0x20aa09ec2b307ad 0x2f2c41941bb800e 0x20cc26f85050086))))) (q (q (q (q (w 0x7e41b941d18086 0x1a3c0aa843283df 0x20ca0aac1f90972 0x10ca10ec04309be) (w 0x1a4424a85970bb6 0x20ec29181ba8463 0x15c440f821d0462 0x1414021883303a2)) (q (w 0x4ac0a882248087 0x13842b8823082a3 0x82e1ca820a83a3 0x103455c80230869) (w 0x2fc41938aad0a62 0x87649a8ba48047 0x8962a285330865 0x1e7432c88a71a95))) (q (q (w 0x1624175858e8507 0x1b6c42e874d0f4a 0x2c62159c6d30db2 0x7c4078838b1346) (w 0x8c41d42d7962e 0x136c0f880430cee 0x8e322883d162e 0x163c00c84370fe1)) (q (w 0x1e9446a84b50976 0x1b4c36d88ed114e 0x2864692401981f2 0x1c3c3b4857908fe) (w 0x640b680591212 0x25b4098855f041a 0x216c188884b0712 0x10c1dd89a3151e)))) (q (q (q (w 0x26fc41d80f903e2 0x2c9434c82ba8033 0x163c54c83d1086e 0x6b44de84bb0b12) (w 0x23b4453874d0f4a 0x7c436986d90db6 0x2c9415d431181f2 0x11fc05d874f0912)) (q (w 0x3542c4858f0f02 0x14c02c813f0506 0x834188861f02da 0x7c402184c912da) (w 0x644df883b01f2 0x8c4158645107a 0x20cc40b82d7103e 0x229c3bd8ce08033))) (q (q (w 0x268c58b402391da 0x794322883d0716 0x35640b80f11066 0x11f42c5413f903e) (w 0x20ec2a383268507 0x10c32688270cee 0x205c0f88645107a 0x26209fc13f1066)) (q (w 0x6c40ad8099963e 0x268c04e88271026 0x275a04ec645107a 0x229c25a863f1a0a) (w 0x6c607c804311da 0x242404c815b104d 0x187c37a870f1026 0x1d1c369845115aa)))))))) (q (q (q (q (q (q (q (w 0xe241be8645107a 0x26fc41d809d06fe 0x6c204ec0f903e2 0x27401188370be2) (w 0x10c4df883b01f2 0x4fc41580d5103e 0x6600c8833102e 0x21dc011c5030865)) (q (w 0x209c1dd88b4813b 0x3e427a864d05da 0x207c40b80071056 0x64322883d03c6) (w 0x36606c844c81ab 0x126406a857104be 0x35600c84df000e 0x2c640218677162d))) (q (q (w 0x3560f180d51076 0x49e06a81270031 0x209c30880dd03dd 0x20ec1c6864f043a) (w 0x354322883d024e 0x1c41580f90086 0x19e200cc8170032 0x155426b40d58a02)) (q (w 0x7ac13341278992 0x3a407d8002827f 0x215c09f8003861e 0x249c4978745048e) (w 0x1324322883d0776 0xc3c1c5801902be 0x1ab207dc81f03d6 0xc465413f861e)))) (q (q (q (w 0x200412387390d5e 0xe2c1dd8a731282 0x1be40e84003861e 0x1bdc03d861c82b7) (w 0x3ec58b41b18eca 0x3ee32488331072 0x640a8887702b5 0x3ec003882b103e)) (q (w 0x20ec0018b1681f7 0x10c264883d01f6 0x20e440f801902be 0x10d2001c6490c8a) (w 0x200c08388df11d2 0xc0fa814b0d76 0x8ea021c01909c6 0x10143ab40fb8be2))) (q (q (w 0x20da0a8c4e3090e 0x193402140fb81f6 0x237a021c019010a 0x80467b8423143e) (w 0x21644098081093a 0x98c4a188570e8a 0xc19d830f047e 0x20f458b801909c6)) (q (w 0x191441c88330086 0x15c4224809c8087 0x10c10184e10296 0xe32480190006) (w 0x321200ccbf30011 0x10e1dd838d04ca 0x1dda04ec38b124d 0x56e365869b094a))))) (q (q (q (q (w 0x20ca0e8c3090349 0x1be2aa855d00de 0xad40f7c2171775 0x7c41c583cc843b) (w 0x204c24e8a62848f 0x9961e289d884bf 0xad642987410641 0x5ac38885190565)) (q (w 0x209c09a87070cb6 0x205c0f88003105e 0x4d417a8a048577 0x205c0f888270576) (w 0x20bc2ad8557071a 0x27cc3c442bb8006 0x15842b18a730c7a 0x1b44439885d071a))) (q (q (w 0x3c416d86d90e9a 0x6a216bc6d311da 0x1da42928a170dda 0x6a61c685610ac6) (w 0x55629d867302a9 0xf7462182a70e29 0x29cc332879715d6 0x1b6442e88730e9a)) (q (w 0xa9e32786d30da2 0x217407287cf0305 0x1cc421f82cf11da 0x30041dd8b450e86) (w 0x193c1c6830f026a 0xab431e87148307 0x21cc3a682db1886 0x1b6447686a70c2e)))) (q (q (q (w 0x5a43ca86d30da2 0x66c2d74169871a 0x1a9c30b874d035a 0x5b436986d911da) (w 0x1a404841ad871a 0x1b7a034c1531c5a 0xca42228b750422 0x1a9c30b88730416)) (q (w 0xe3436986d111da 0xb6e2b681a4855b 0x21f429c86911929 0x10b404681a88623) (w 0x158402c8d510d36 0x3c416b816d0ac6 0x1fb20d4c12f0266 0x7fc0f780a5015e))) (q (q (w 0x254c1f881a91026 0x2fec41584e5182a 0x5b402884990a4e 0x20cc188883b05ae) (w 0x207c07885550aba 0xc417881703c6 0x6a61fa894a814b 0xe2c00182d7905e)) (q (w 0x20f4193c81701e2 0x29640f81e3014a 0x151c03783211079 0x1554417883b10fa) (w 0x1b4c2968d5880df 0xde07c816d006e 0x12da166c38d0599 0x59c6a880110026)))))) (q (q (q (q (q (w 0x3e41c68037059a 0x147c21687110942 0x27c0c740118efe 0x15fc57d8a630832) (w 0x694009c0970612 0x16640958135104e 0x7b4409877f0a0a 0x7e43e8882b0022)) (q (w 0x157441984990aaa 0x29403785610ac6 0xde40b8003105e 0x209c6f28e2d03b1) (w 0x60c1828091031a 0x7b44098199041a 0x5a402885610022 0x20ac07c8563006e))) (q (q (w 0x12642aa81f90fa2 0x1bc417855d1066 0x24640b8003014a 0x120439183650309) (w 0x33c1898a63064a 0x24402b805d0d36 0x7b4409803702d2 0x368438686e30022)) (q (w 0x3e4250877f0a3e 0x12640fc87d11056 0x15742b085631066 0x6642aa8817105e) (w 0xc052806f071a 0xacc28c82cc8023 0x14643928b36806f 0x24602c869b19d6)))) (q (q (q (w 0x7dc53186690901 0x4cc09780911026 0xdc0b681670256 0x15541fa8827142a) (w 0x156c2ab81f1071a 0x26fc41586731572 0x4441e881700de 0xde001882f014a)) (q (w 0x282435985b10ba9 0x35443a982950c1a 0xcfc179865b0fb2 0xf740648711085a) (w 0x24543a685191aa6 0xacc476885d10aa 0xe3436986d10db2 0x246a048c5a303e2))) (q (q (w 0x27e21680978a32 0x20e4048816b1aa2 0x7c41c6820d0c86 0x20f4339855b0aae) (w 0x7c41b882f0022 0x29403789bf1056 0xdc07280f50006 0x191c15d40cf902e)) (q (w 0x1bc008883d019e 0x27a067c003014a 0x1dba04fc0530b4a 0xf7421687470a32) (w 0x15c10882ed0b4a 0x27c409820d0b3e 0x2ae401b80cf00a2 0x20ac00f8673106e))))) (q (q (q (q (w 0x7c42ab855b137e 0x1bc1c68817105e 0x4441e8003014a 0xe3416b8816806f) (w 0x20f400180a500de 0x20ac40b80f90022 0x20f401b883302aa 0x33e2aa80a50022)) (q (w 0x1bc0f089dd0b39 0x20ac34784990006 0x20f401b883302aa 0x205c2aa80a50022) (w 0x1cf410d4011819e 0x1d1c2c684390a52 0x1c8c39588ed0f42 0x1241de83b70336))) (q (q (w 0x20dc71580378716 0x3c40f1887d003e 0xe2c1d088270266 0x20bc40f8011048e) (w 0x2cea037c8170006 0x1bc41d851d0e4a 0x207c078838b0022 0x16ac10b406f902e)) (q (w 0x33e43e80a58622 0x5a603788330006 0x1d1c40087f716b1 0x1c8c47686af10e6) (w 0x20ac00f88370336 0x193c02483bd0a4e 0x1bc4198499107a 0xd3c09981691076)))) (q (q (q (w 0xe2c00881e301e2 0x205c001882f103e 0x1be0f1881f064e 0x2e425984ef0419) (w 0x10e42c485290826 0x1e843a3816d0b1a 0x1c8c39588ed0db2 0x12409983bd0336)) (q (w 0x10740378199069e 0x28443e801f106e 0x20bc41d881703e2 0x16e205cc0110006) (w 0x181c2e58d1d0252 0x13cc62984cd063a 0x1e942c484b3094e 0x1b6c426885510e6))) (q (q (w 0x11f423f86d30da2 0x168c20e8b3d02da 0x298a078c38903e2 0x11ec40981298616) (w 0x20dc0088b3d01e2 0x285405c81f1003e 0x209c43e806f0332 0x20ec17888390bb2)) (q (w 0x3c640b8003105e 0x13bc48b82a90419 0x134c21c85890966 0x236442a88730f4a) (w 0x10740cc86d10db6 0x181c343416983e2 0x1a6c350870f1ab2 0x1274094418380b2))))))) (q (q (q (q (q (q (w 0x4cc0c188130253 0x284078816902ce 0xdfc1c4801103e2 0x21f40378a150172) (w 0xbc441c85d9104e 0x205c001882f1076 0x298c132848081e3 0x177c1578813093a)) (q (w 0xdf450a80f10422 0x1bc2ec88270172 0x21f400f88371072 0x20bc41d82f1102e) (w 0x4d441340b98006 0x2bc41be8647069e 0x205c0f880b9107a 0x21f42a3882f0022))) (q (q (w 0x2e603780031076 0x126434885ab01ad 0x21f42a380b91066 0x2e603780031076) (w 0x2d642948a771349 0x1abc43987a11002 0x218c0cd87230e56 0x230432783bd076e)) (q (w 0xd3c0998345107a 0x20bc1c6801103e2 0x20ac00f88370006 0x6a440b80b9137e) (w 0x20bc05c838d03e2 0x26ba06bc8170006 0xbe43a387e311da 0x1a6c350870f0342)))) (q (q (q (w 0xb6a02cc38d00b2 0x204c24c820d060a 0xc34325825c81e3 0x2484078836306a6) (w 0x6b402880591026 0xd3c050812b0266 0x7e4001882f0932 0x209c06b883300de)) (q (w 0xedc1de83b31346 0x2e41c688170092 0x3c2024c83d0022 0x1664098c8f00d2) (w 0x1662034c4ff09f9 0x141424c81a50026 0xc34034882b0efe 0x204c02c836303f2))) (q (q (w 0x34d4413804903da 0x20cc0088003105e 0x20f440b806f01ae 0x17cc22c40138172) (w 0x20dc2868a5a8143 0x141400982170142 0xc34034882b0efe 0x204c0fc8499071a)) (q (w 0x34d4413805906c6 0x7b4001882f107a 0x2e400888170092 0x4e03780d71066) (w 0x1e34357820b041d 0x20ac22a8845077a 0x55c531806905da 0x358c009812b02a6))))) (q (q (q (q (w 0x34d44138059055a 0x20cc24c838d00de 0x44001882f01ae 0x7b440980b9107a) (w 0x3552009c8170092 0x191c2ce88270a0a 0x7e44ad85771056 0xc3478499105e)) (q (w 0x20cc0378011102e 0x32f2009c01301ae 0x21543d285a504f2 0x1b4436d88d907fe) (w 0xa02024c16b109e 0x25e44c140598812 0x105402781cb0162 0x16421982e50f9a))) (q (q (w 0xfc40048e2d04a6 0x1442628a1507d2 0x3840088049009f 0x3e4415854703e2) (w 0x1764413806f0026 0xc41782f11072 0x3562034c817107a 0x373a050c3d70192)) (q (w 0x314c4b5831f0b96 0x58456f84a709e6 0x21343d0858d0b12 0x1d34491885510e6) (w 0x39407c87450e8e 0x35443ac81330b46 0xbb412f40b981ea 0x1a8405c83dd0142)))) (q (q (q (w 0x3d400880690266 0x7c400f883701ca 0x1764413806f142a 0xc41782f11072) (w 0x4c07c882b107a 0x151c0274069902e 0xba41798812809f 0x1c3c6ac82c91a4a)) (q (w 0x4cc05c869b0d42 0xe241bf804f0092 0x3d4070801100d2 0x7c400f883701ca) (w 0x4c07c882b0a8e 0x20e42ec882700de 0x20f4001882f05e2 0x2b2c257404f902e))) (q (q (w 0x1e943da84d30872 0x8442ef82410f1a 0x13c0f880e501f2 0x20dc00882f11072) (w 0x4c07c882b003e 0x205c001882f107a 0x23c452d8826809f 0x26d423e809e80d3)) (q (w 0x3d4034833f0092 0x218c1c6834501ca 0xc417883d0c9e 0x7c41b801103e2) (w 0x205c00980f91056 0x682024c04f1076 0x3544350842d1246 0x4a440980490266)))))) (q (q (q (q (q (w 0x218c1a280e501ea 0x20dc00881f10c9e 0x1bc1c68a15003e 0x13c41d88f1104e) (w 0x20ac001882f107a 0x12640b801301f2 0x236c35088d905c1 0xedc02489111ab2)) (q (w 0x23041a28863077a 0x13c41d838d0c9e 0x39407a801103e2 0x3e4415801f106e) (w 0x20bc41e88170026 0x85c3e840498006 0x13e24c88cd03f2 0x38403780491066))) (q (q (w 0x205c00980f91056 0x1bc2a382b48093 0x205c00980f91056 0xff413d40698092) (w 0x9ea050c47d136a 0x28404f816b0122 0xd1433e80e501ea 0xc41781f10022)) (q (w 0x20ec1c6801f106e 0x20ac339820d00d2 0x12440b801301f2 0xc417827700de) (w 0x167a008c049102e 0x1e443f3805105da 0x19cc55c894b061e 0x44108804900de)))) (q (q (q (w 0x3e4415801f106e 0xe34001882f0026 0x205c0f880691076 0x17c3c8894a8123) (w 0x4410880911026 0x3e4415801f106e 0x20bc1c680490026 0x20ec40b81f10006)) (q (w 0x15ac0aa401180d2 0x1240088833119a 0x4c07080f91056 0x20f2008c81700de) (w 0x5ca009c5150582 0x371c13040498cbe 0x42c08d842680d3 0x2465e881dd00df))) (q (q (w 0x21cc35088410d09 0x85407480390cae 0x135456387450432 0x2742df8267131e) (w 0xeec18781eb0716 0xe423a881e8073 0x20ec43e801f106e 0x20bc41e855d0022)) (q (w 0x4e400a40398006 0x1abc09088cb0646 0xec44b1880d05aa 0xc3c1dd8039071a) (w 0x20f42ae801102be 0xa7a00ac003105e 0x285402440398216 0x45c1ac814903ea))))) (q (q (q (q (w 0x70c207837a8093 0x16413f8353039a 0x7a4004883b04a6 0x5340bc881f0216) (w 0x20ac44080490bfa 0x20f42ae81f30076 0x2141ac8003105e 0x5441380110292)) (q (w 0x207c08381288077 0x5cc0bd88810d3a 0x52401d881303f6 0xd6441e8003105e) (w 0x440428015104e 0xd6c2ef854c8077 0x141428d850b10aa 0x1d143a389230c7e))) (q (q (w 0xbec3bc85ef1162 0x1261c581eb0aba 0x42c08d803d006d 0x1244098bd101c2) (w 0x20ac440801f106e 0x20f42ae81eb0d3a 0x52401d8003105e 0xde00a88270022)) (q (w 0x45c01dc97102e9 0x5244158881142a 0x3804354403d83ea 0xdac1c685150026) (w 0xdc40f803d083a 0x20f40088003105e 0x10ca009c015104e 0x9645e3829d0852)))) (q (q (q (w 0x2ecc4298af10586 0x25424b40158d16 0xb1c2f3885e806f 0x1d4049822308f6) (w 0x2b40ca829c807b 0x9c40ee81d90866 0x1ba40d3404983f6 0x30c23d80870b1e)) (q (w 0x760bf81cf003a 0x12400e81db1c11 0x7ec01b803d0366 0xc2c41d851d00fe) (w 0x10cc04d8496803b 0x2b40c88193053a 0x7ec13881dd03b2 0x2744457403780fe))) (q (q (w 0xf7201ec1eb0a3a 0x1261c68c2b0f3e 0x184c243899b07b1 0x56345801504fe) (w 0x236c32d86531329 0x154c26a40758e22 0x23b462c836f0cb6 0x33ac38880490e8e)) (q (w 0x14741c5830f1236 0xc6a024c55b0aae 0x7ec0238dc70072 0x20bc0248813003a) (w 0x7c41b8003104e 0x5441d80850716 0x4427487290e82 0x3a40c3401d8026))))))))) (q (q (q (q (q (q (q (q (w 0x1abc3778325034e 0x234372848f1002 0xc3c03a865b0bd2 0x11e1dc851d0716) (w 0x12662c82f90f85 0x11e28e830f008e 0x2a2424180271b8d 0x7ec185849d0122)) (q (w 0x2dac41c40879026 0x1a8442b86430e26 0x1d1410a82190ca6 0x1e4c4ca81370272) (w 0xc41784d51826 0x7c41b8827061e 0x5441d881f0716 0x4427487290e82))) (q (q (w 0x154c0e2408d8026 0x1d5c10c87f507f6 0x129c55c89550cce 0xc41784ef0ca2) (w 0x442748827061e 0x14741c5801f106e 0xdbc07485ac8123 0x1ce435786a71072)) (q (w 0x162c3d2879d0c86 0x1c3c048804708fa 0xc3c001882f0026 0x14741c5801f106e) (w 0x209c1da83b91076 0x1474413830f0092 0x2341d980871076 0x1d0400a8299003a)))) (q (q (q (w 0x13a400980850e52 0x5f200ac81f0022 0x2040fd8b830072 0x98c2f782fb1026) (w 0x209c187881f002a 0x7c41b801109d2 0x1ec1f88424802b 0x19cc39f8ab91b8e)) (q (w 0x4c00a811703ea 0x11ca00ac01109d2 0x1cfc2198dc707e2 0x207c08b893b0ce6) (w 0x7840f981eb1026 0x4c00884e9002a 0x10dc27d846c802b 0xed417586990ff6))) (q (q (w 0x1e7461583dd0b1e 0x10741c685150e8e 0x1c2200ec55b0aae 0xe3442e89cb06e2) (w 0x11e28a86a90202 0x11c3ce801d0b69 0x20ac20e8827061e 0x76001882f002a)) (q (w 0xc140a081b3006d 0xde24e80810252 0x1d8c268878b0805 0xcbc62a8c4b0256) (w 0x15542ad803704c6 0x1aa407084a10026 0x21f409f851503ea 0x740f988130022))))) (q (q (q (q (w 0x107402387850e62 0x209c18780151056 0xda024c003105e 0x5cc131820d0af6) (w 0x1e1402488450256 0x7cc4098081008e 0x4fc07081f5003a 0x21f420e85150d52)) (q (w 0x209c18780151056 0xc41780130022 0x120a009c0130c8e 0xc6a00ac49d07e2) (w 0xc2c03f8c6900de 0x1cba00ec1fd09ce 0x1a3c48f85a10b36 0x166201bc1fd09ce))) (q (q (w 0x740e980af0fda 0x127c185807f18d2 0x20f408281e71026 0x7f41aa883b006e) (w 0x4c41984e7104e 0x1cbc2cc401d8022 0xfdc0138217036e 0x1b7429d820309ce)) (q (w 0x206432f4027822e 0x139c0138dc70de6 0x207c00880131066 0x148c07f401d803a) (w 0x21cc5f38804804f 0x232c204872301ba 0x20cc00880e11976 0x18b201bc81f0026)))) (q (q (q (w 0xbb4301885d0c5e 0x2fa45a287430e62 0x9c01b873f0256 0xe34327801d1056) (w 0x11bc41e86911076 0x209c18781fd04d6 0x126421283df0eae 0x20cc00884eb010a)) (q (w 0x21468a401d8026 0x4400e835909d6 0x75a00ec0131066 0xde65d81af0166) (w 0x21f2023c60314f9 0x1f5c41b40498a72 0x199c015880080df 0x44c6e380368057))) (q (q (w 0x1664282802a806f 0x2332015c49909d6 0x1a34415801f00de 0x79c1ee874711da) (w 0x193c015821705f6 0x7f41a4883b072e 0x20cc008801d0006 0x207c409883d0026)) (q (w 0x25c41d9869680df 0x5243a7817507aa 0x29cc01b88271002 0x37417d838d0086) (w 0x13ac00e88050a0a 0x20ec10181990932 0x4400988331b3a 0x10e45f8290806f)))))) (q (q (q (q (q (w 0x20e40d8850d106d 0x20bc0708cbb0f1e 0x24ec415801d0006 0x204c01b8217071a) (w 0x367441d84eb107a 0x44009883300de 0x1fe29b897080f7 0x10c413807b02ea)) (q (w 0x24ec6e3882b05f6 0x7401b821707da 0x80c409883d09d6 0x20cc0378d9d1076) (w 0x20aa01bc0110026 0x2e0c0be85ff0072 0x13ac00e82630522 0xd2441d8081107a))) (q (q (w 0x4c4198037040e 0x207c41380030022 0x9c1ef87dc8073 0x5241bc87ed1056) (w 0xc40f83491076 0xdc10380810072 0x9e00880131066 0x24dc29189531055)) (q (w 0x7bc3b288370422 0x5240ba80e1004e 0x7440f83970072 0x193c040849b09d6) (w 0xdc10383491076 0xc00880131066 0x32ec0be4003907a 0x87465d40279706)))) (q (q (q (w 0x5241bc817501ba 0x13ac00e802704c6 0xdc10380810936 0xc00880131066) (w 0xc13580108007 0x22001c0131066 0x155c1a2401182ae 0x7648486e08027)) (q (w 0x9621980250e01 0x8c2013c5690865 0x1eca01bc4d90a72 0xbfc51f40398926) (w 0x1be452841e8087 0x60203dc5190d29 0x129c32887170b66 0x1fb2043c8550aae))) (q (q (w 0x23600f845716b6 0x15bc01340918aee 0x137c04185b70eca 0x2fcc4f88008804f) (w 0x9fc1f88b410afa 0x136c54f84c30a62 0xf0c418408397e2 0x19c00440939066)) (q (w 0xc1d38bc8812b 0x2760018a0c8137 0x27e001839f14a9 0x19c23884410f65) (w 0x1cc6e38a130012 0x19cc0fa811d1456 0x215c1a040678006 0x28647a894480e7))))) (q (q (q (q (w 0x328c56983851b4d 0x4d43ad869b0952 0x2e621d8afe815b 0xa1c14582b1007d) (w 0x30e00182530cde 0x76405981950865 0x6411240b383ba 0x660018825141e)) (q (w 0x205a064c85719b9 0x189a06bc0031176 0x9414740e58006 0x8a40a880850dee) (w 0x1e406340258006 0x153c01240798012 0xc2c0801f0082 0x20bc06b80e5102e))) (q (q (w 0x3a60018336804b 0x283c0fa84bd0011 0x4541be80e9045e 0x3c60018469103e) (w 0x3c450381f30751 0x11a428a881f022a 0x7c4158827107a 0x2d02078c83b0006)) (q (w 0x277c02881270eca 0x21cc381894304da 0xbec3a2874910ae 0x3ec0b1881310b2) (w 0x82427183bb0b4e 0xc5f1822f0842 0x2d0406a80de81eb 0x12743b2842311be)))) (q (q (q (w 0x35627185f10102 0xc5c02a805b0d99 0x215c381894304da 0xbec3a28749145a) (w 0x35402dc81310b2 0x108407a881f03d6 0x824117832d0656 0x192441c823f17c6)) (q (w 0x209c001883d0776 0x234206ac02501e2 0x26541eb87450c72 0x35206fc1eb0726) (w 0x45451140d58c8a 0x3d646f842281e3 0xc0a584e301e1 0xeec3278995103e))) (q (q (w 0x16a078c645107a 0x106c11f81e103f6 0x82411783bb1072 0x19145f1883d0c92) (w 0x209c00180f11076 0x205c417802501aa 0x107428a8670804b 0xcc40ca819680b7)) (q (w 0x1c0402280b303be 0xa2c3a081470366 0x1bdc03c8235051e 0x8a41f38643010a) (w 0x20f440b80d70006 0x7c415882700b6 0xc52240b3804a 0x7d4336806881ab))))))) (q (q (q (q (q (q (w 0x5a034c0030366 0x2cec458879d05ea 0x3c61c981eb0a2a 0x12844c880fd0961) (w 0x24e207cc41d0a2a 0x242c3a780fb8ffe 0x14542c780f90f02 0x7ac20e83930026)) (q (w 0x1d3c2a1801681f3 0x156c07c87a50f3a 0x10740f5839301e2 0x22bc4b8816e802f) (w 0x204c0ea81f30312 0x8bc24082dd1b8e 0x17cc37b83eb0c5a 0x15542bd87411572))) (q (q (w 0x6cc14d861500d2 0x207c0fa80d5147a 0x145425085a7002e 0xc00f882b083a) (w 0x16c41e88170166 0x9400f882b104e 0x8ac12b8008802f 0x163c2ac80b8804b)) (q (w 0x20ea034cae90b12 0x20ac28a80b397c6 0x2e60018229003e 0x3c642e895f0b85) (w 0x2ac4344847f1349 0x201c4b988ef17c2 0x3c43a387310f3a 0xe445458a8f0abe)))) (q (q (q (w 0x7c450383bb0706 0x3e6001864f0452 0x20aa07ec9ab0671 0x3fe05c801f01f2) (w 0x164022861308f1 0x56400488df0866 0x159c1f9807d09de 0x20f4264850f141e)) (q (w 0xc11486f70aaa 0x196c03088a2808b 0x27d4388842d1c26 0x4d42508557006a) (w 0x11ec59b8045105e 0x162441588ef08be 0x3fc05c801f03e2 0xc0fb8470808b))) (q (q (w 0x1144098c8f00b3 0x23bc23d80ff107a 0x14d2022c01f1056 0x18dc5b58b6f01ce) (w 0x190c41c80f10c72 0x217455f88a70452 0x2e84001801f1056 0x19643a7873910ba)) (q (w 0x7c402287a50f3a 0x20f400f882b0172 0xc11480b301fe 0x17c41d38678808b) (w 0x20ac28285151076 0x198a030c003003e 0x1e94400880d00d2 0x193c503839101da))))) (q (q (q (q (w 0xc07e406983e2 0x2c40d583328173 0x28f40d9800902b2 0x13e405c822d045e) (w 0x7c41584c90ace 0xc4c28555107a 0xee447988da8163 0xeac2ab803513ce)) (q (w 0x7c4413882f026a 0x13e44a787788173 0x1324058856706fa 0x162422f8b370172) (w 0x57c1b0806103e2 0x5c00f882b11de 0x7dc1e58a628163 0x155405888131456))) (q (q (w 0x7c4477858908f6 0x20ac0308069107a 0x5c02285a7003e 0x17b2034c003104e) (w 0x27dc0968abf1742 0x19643a786db10ba 0x2c60f887a50f3a 0x18400f882b00d2)) (q (w 0x1a600b8827008a 0x11fc0b289ef161d 0x11e43108a548173 0x2645318b41015e) (w 0x157c05c88130696 0x2a3c2c4858f0aaa 0x20ac322883d0776 0x8ec55c81f1003e)))) (q (q (q (w 0x26600183a70be2 0x25cc4fb812d099d 0x19643a787390db6 0x20e411f80990f4a) (w 0x20f40f8882b0c92 0x20bc32a801f0c8a 0x184034841d1076 0x11400f882b06c2)) (q (w 0xc00b815f104e 0x8a407c80b2808b 0x186001801f1056 0x34c0c3805d0039) (w 0x1fe43f9829306d2 0x1dc421e84370346 0x145c2c4858f0abe 0xeec58781e5151e))) (q (q (w 0x111c54a8d32803b 0x19643a787390db6 0x794030801d0f4a 0x7c41585170776) (w 0x186322882e803b 0x20f400f882b0736 0x11440f8e2f003a 0x7c415801702be)) (q (w 0xe741984017904e 0xc64320401d8006 0x18ac1c885d1077a 0xdac545889501ce) (w 0x193c2ae853f0fca 0x11600184a103e2 0x22034c0030e35 0x18c2035c06b00ee)))))) (q (q (q (q (q (w 0xb8c16c88a90b22 0x1e3c203877504b6 0x20aa03bc60f0916 0xc1d14099803e) (w 0x2e600183348167 0xce2069c0030665 0xc09140ed8006 0x3e6001810881e3)) (q (w 0x46207ec0030221 0xc09240ff8006 0x416001822e8203 0x235a083c003074d) (w 0xc4e241098006 0x44600182b88217 0x280a089c00313a9 0xc4b041178006))) (q (q (w 0x46e001861a8233 0x2842090c003141d 0xc18c41238006 0x4b6001887a824b) (w 0x287200dc0030035 0xc51041378006 0x53600187ea827f 0x28920a8c0031375)) (q (w 0xc51341538006 0x55e0018a2882ab 0x40a0b0c0031455 0xc65541038006) (w 0x5a60018a3082c7 0x28d20b7c0030661 0xc10f417d8006 0x6060018a3882ff)))) (q (q (q (w 0x1f820c1c0031479 0xc12541858006 0x636001866c830f 0x1f52032c00300c9) (w 0xc3a841918006 0x65600188dc8327 0x264a0cbc0030ed5 0xc23b419b8006)) (q (w 0x69e001897a8347 0x22220d4c0030cf5 0xc08641ab8006 0x6b60018356821b) (w 0x4520d7c0030369 0xc08e41158006 0x6c600183ca823b 0x5c208fc003023d))) (q (q (w 0xc52441718006 0x18e00180628367 0x22ea0dac0030451 0xc11341b78006) (w 0x6e600181b8838b 0x19ba010c0030041 0xc11041cb8006 0x73e00183e6839b)) (q (w 0x105a020c0030081 0xc15e41d38006 0x75e00185c483ab 0x8d20ecc0030749) (w 0xc28741db8006 0x77e0018d1883bb 0x1e8a071c00301c5 0xc3d641e58006))))) (q (q (q (q (w 0xe001828883cf 0xb7c07c81970539 0x13d40558633013e 0x24c41981978d22) (w 0x20ec00b8099083a 0x12643d44093902e 0x1e4036804d1066 0x172400b81b7039e)) (q (w 0x20ca026c817036a 0x24f44094017802e 0x23ec50382fb03c2 0x48440f85230726) (w 0x18cc07c8145107a 0x1b3c04a406d8c8a 0x154204ac11502ea 0x371c101811517ea))) (q (q (w 0x46c6c741cf8f32 0xbec3fd881309f6 0x148c1c988fb14e6 0x1e646e381cf103e) (w 0x20f20f4c82f0942 0x8fc039420384d6 0x1b40f4820280e7 0x264049804d002e)) (q (w 0x3e40bb404d902e 0x265c09f8dc70012 0x20540cb883a80db 0x24e20e882f0c92) (w 0x77440f83df1465 0x190c41e84a10082 0x4546e385508083 0x1f4c390819e827f)))) (q (q (q (w 0x29f42b1860b0596 0xbd43fa88731086 0xe4c47d8a7305de 0x1040e7881f0a46) (w 0x20bc25085a70776 0x20f404c80930ffa 0x5c02688390c86 0x39441d4041902e)) (q (w 0x43464880f4809b 0x11c3164093823e 0x2c8c3a285e710e6 0x3a4380837d07ae) (w 0x204c0f680930366 0x6d424c84df004e 0x10402683bb0c9e 0x78c3b94027802e))) (q (q (w 0x20ac0138047903e 0x134020815f003e 0xb7c14e40279632 0x27c05584f50222) (w 0x22026c83b0d22 0x54c0044093823e 0x57c1b088bd0242 0x13400f882b008e)) (q (w 0x1040af8017004e 0x21f441d40279632 0x19d204fc01f009b 0x193c36982a70b76) (w 0x1c0400140ab8ac6 0x5ac07080510366 0x8dc12280ab02ce 0x2ae69a8135036a)))))))) (q (q (q (q (q (q (w 0x119c45385bb09e1 0x22441a383ff0e62 0xc2c00140e5826a 0x2ac0f68813191e) (w 0xeec2d380e5046e 0x158c0af80470c9e 0x2ae00f882b1a6a 0xc06e862517f9)) (q (w 0xe0da85c30eea 0x9414e810d0365 0x1662012c1b504a2 0x1dd400180dd0832) (w 0x20e406a81dd004a 0x34d42aa81f90156 0x1264415882f008e 0x9c04f815f003e))) (q (q (w 0x392001c041002e 0x1dd40114025847e 0x15c2f0817e8047 0x1b2467a87c50de2) (w 0x16ec38280f70e16 0xd1c398873508ce 0x20e453c8023046e 0x34d42b08563004a)) (q (w 0x20bc0238135067a 0x193c1dd815f0b4e 0x27c00f80031056 0xe0208017004e) (w 0x207c011cbb30305 0x15ac347839b0bea 0x1bdc415882f107a 0x960da801f0932)))) (q (q (q (w 0xecc05a80dd1bed 0x1554011409f8d1e 0x1cdc4c0884501aa 0xe6c40f809f068e) (w 0x20f409a868f0096 0x9400f882b105e 0x5c02080270006 0x24745f44003904e)) (q (w 0xc541c183bf0dce 0xa00bc8db085a 0x7c02680238c9a 0x54c0868008803f) (w 0x9600181cb03aa 0x270441e86470005 0x12840618025103e 0x3840e981b5105e))) (q (q (w 0x7c00181cb03aa 0x163a00fc0990046 0x1b443bb879b0066 0x3840718e2e804b) (w 0xce08f80e8804f 0xdf40694041820a 0x8c417404b81c2 0x145402589648047)) (q (w 0x1074327855d0a7e 0x1364e0881e8097 0x22ca055c0e1022a 0xfc1a9825d027e) (w 0x34c08981731bca 0x20cc0a181fd0156 0x8400f864b0096 0x5f42508001083a))))) (q (q (q (q (w 0x205c7158003035a 0x601180030132 0x20e441985150089 0x4001864b0676) (w 0xfe0118099083a 0x132025c1f904c1 0x85c130404d9c5e 0xd440c68a7901aa)) (q (w 0x30e0fc8003069a 0x434409830914c5 0x379401380e3161e 0x57c00f80030766) (w 0x179c4d086b6804f 0x1042e3881306fa 0x4141f9811f00d2 0x12c53c82168083))) (q (q (w 0x7e020801e8097 0x38b406181510095 0x13424c8027003e 0x57c001864f007e) (w 0x264250841d0002 0x60018e2b0046 0xe0ab84db156d 0x660ab84db0031)) (q (w 0x28c0e283f1005d 0x76c0fa81fb1b8e 0x214394806d02f2 0xa00fc11d09d2) (w 0x20c5f880fd155a 0x207c15b883a8007 0x209c1dd80190006 0xe419882f1056)))) (q (q (q (w 0x660ca814d0011 0x22011c14d0465 0x2e2013c0fd0202 0xfe080802f838a) (w 0x62001c64d0005 0xd4c12682530232 0x660e581d91bca 0x29a001c003105d)) (q (w 0x138c0a58121022a 0x3fc46f8c8c8083 0x138c042817901f2 0x14c054404b8002) (w 0x72029c0c1017a 0x1e200ec0010046 0x51421081c50c92 0x8e0db804b029e))) (q (q (w 0x32c3b380f9084d 0x7ec040883f093a 0xf6c42c82ed1026 0x52c27188270776) (w 0xfec09383c68097 0x1d1442b80731286 0x192441c823f0096 0x8c41988270776)) (q (w 0x207a025c4ad102e 0x1060f081eb0082 0x12b40118a8d0095 0x20cc40b8041106e) (w 0x2bd2011c0030002 0x794020c00111be 0x10ba025c121037e 0x704380889f049e)))))) (q (w 0x107c0de83f90316 0x1f446f80090082 0x71432480010242 0x48403e804b01d2) (w 0x419572 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,123153825841236),(3,15101255893),(7,1261025489527685125),(8,100615448576132),(9,4612122917624860868640),(10,117108257202309),(11,567642498185137554424276332338267392671772),(12,1139527815995244584),(13,1026874047126118425),(14,6936818046011723456553),(15,117110337642536),(16,1499169),(17,8265109719005845438488),(18,1020091912216862759688350146580),(19,14295408774),(20,1042469140390452417533277610009),(21,37389040472569828192411127963850088465),(23,101165002956840),(25,103365100150917),(26,37782510923154717495468049),(27,1139534415682789589),(28,14631444625),(29,7969714099905612644498),(30,4612122919274128392221),(31,117110337478696),(32,42207451536090727045685479037868343336),(33,7674633752568625430568),(34,2576175535807002426716026774667289),(35,5756068767968118087735),(36,139103322218710),(38,5756068767968118087762),(39,123709353599124),(41,45199228305374108293393178723526778892),(44,1148532264726044808),(45,572010484829167671),(48,2089046),(49,1139532215719944381),(50,140754468700334),(51,1148535013505179793),(53,9799082121),(54,118759605141657),(55,77380550686331486395220104),(56,9195020328),(57,124825428261887042562482217),(58,2535541388027789142475203299082269),(59,69823768112987333454929961),(60,569508035374330716687237693480),(61,1837537373954220110),(62,9799016488),(63,824245053740449929),(66,10268778536),(67,68627115231418841376800101055399690265),(68,2048751176628746425861783922286597),(70,1148556458545889493),(71,2988723844902211919876),(72,140204645818581),(73,86321663197318),(74,65287897924442826694869137),(75,37782658542151550118395921),(77,139104060350621),(78,139102718173341),(79,140202833322047),(80,26296719400044669824139286),(82,139103322161365),(85,5645374792726978666578),(86,8052963457331545359738197434744836),(88,874023450246424159438797873177),(89,12684992669),(90,140202833731774),(92,12349374612),(98,4685909894469454848025),(99,69520023849405603923410984),(100,124825649627337668176429078),(103,16980386006),(105,12617973908),(107,12415467544),(108,626466576952150700410548158672),(109,959381083128012935),(110,123709890871453),(111,4612122901679794602013),(116,12617810068),(118,103366442385556),(119,314466089861098488447522545689),(120,14295474325),(121,871612556682206555180565241881),(125,1059783070906890813140913209373),(128,14295408773),(129,1033125766064871882756),(131,16980091037),(132,10268876884),(133,12685000861),(134,10537312403),(135,12986944724889436946449),(137,12349448340),(138,10537345173),(139,1135012121807126676),(140,16980091054),(141,1531307995945738322),(142,14295441557),(143,10537312389),(144,14429692051),(145,17114833069),(146,2324532975707915386898),(148,86321461862440),(150,14497259653),(155,117110337814685),(157,127001042673703),(158,5054687132360810635284),(161,100615582834820),(170,117108324352147),(172,14429642884),(173,67300219705311007441710630744751128580),(174,77078319186390184499609757),(176,140199612096657),(177,3209981182199673823236),(178,279245718563242001),(180,7969961814928219381907),(183,12617973924),(184,8117414157133615865989),(192,140204712902876),(193,140199410892957),(194,860288695575740564),(195,15100993689),(199,8191345273908451582099),(200,120960776315027),(201,117111142793309),(202,117110606332051),(205,117110270623897),(206,792366253381390038458674913302),(208,122113314269310596937883665),(209,14765695109),(210,8191178622027387027601),(211,123709353992345),(212,139102516609181),(213,123709756711065),(214,12416639129),(215,9408839363031146332305),(216,9408839364680615092369),(219,12416393256),(220,990895282853224595),(221,15101255764),(226,11074052136),(229,12416639016),(230,11611185192),(232,8191178624776166097041),(235,117110606323865),(239,1315075283132653589),(241,10470228001),(243,1148538312040022161),(247,8302025743848535851153),(262,119857303846928),(267,15101321420),(281,1026915284114505769),(286,127005875118215),(292,2576175537620538743601358491303982),(294,100617059360808),(295,96218475716648),(297,100616522227752),(298,29319845686869884097708052),(301,819750800901324841),(308,1416234810301747116901872117873019427217416212),(309,17114603673),(314,1013423728363749521),(317,2089062),(318,101716033871912),(319,139103053717710),(321,106389051217826614836723729),(322,6789194543930004275240),(326,828759099600601128),(329,314466089565865014876189204505),(351,222105442828317),(354,138554371768461),(361,11806353090425982754833),(368,10330568516987066195975),(371,1540300897656692758),(379,29319882571365127322697757),(383,97318524297256),(384,11879702568),(386,7674624743720103247912),(387,11879686184),(389,11879456808),(414,314474552120465860266473889817),(415,31133160660864922755940356),(417,93694038664121072536961028),(430,119989466688488441722937369),(432,101717040627753),(438,167681563672652),(441,123709823836320),(442,563017030140936221),(451,1711436584052023325),(461,391859900516638745),(469,84628386433217748785111057),(470,1040450275608486041),(471,9298010288047657279635),(480,38387896246749454301323311),(492,140754602811564),(498,1459212463857246217),(502,123708816695429),(503,127008694263961),(517,139103322161305),(520,6288240249245978955175772867993622),(526,8322211925),(533,828750302635262087),(534,224306412503116),(540,1585320401457225760),(549,18740379562073483647385622),(553,1441182120482775072),(555,1148541614937571541),(561,114852565022341691370676284),(562,120960574496916),(566,1531277205459083332),(576,12483698833),(582,139102986543292),(597,31133566403654604560670725),(611,3874275672124255993896),(635,3800421137435417001991),(641,15101288605),(661,4685968447862754172966),(670,119998505593084558329298948),(671,4685909891720541372436),(672,4503209972497742212998773492293774),(681,1787976884513071108),(690,932341890627543176),(693,140202833862860),(697,1153061707440627872),(698,4612172457767900258321),(707,14295441541),(713,38388006895682650913562653),(714,4685968444562810036279),(724,124825465155388385798840342),(729,1540282755445891091),(730,12986944728738264948768),(733,1878068120661958733),(736,828746452464992317),(743,2140043014223769698320),(747,31435871780660140451487751),(754,38386973832960932571193366),(765,29319919527919614859599897),(768,14942254559603240132629),(780,38387453493361539474243616),(812,13023815693936053395461),(813,222105577119788),(825,140202431127709),(826,38388006886672702141603886),(832,4686022494354065981472),(844,3320778767723590533169),(845,218254266122244),(848,222652312633348),(849,224851335888900),(850,1860056471401062422),(853,8301741978034784763944),(856,1860056471401062438),(858,959367336212602920),(860,828759099600740392),(862,3318031),(863,3350799),(864,3481873),(865,3547409),(866,213858904293420),(867,216057927548972),(874,3449113),(875,824250550828695592),(876,3514649),(877,3547417),(882,3318043),(893,123709488152729),(894,8782592869688267422987617470513177),(903,217707194990636),(904,222657145061452),(905,222105241501740),(906,224854020571180),(911,1396146124343336982),(915,1824004580007124998),(916,972894631258955816),(921,3137847),(924,3547447),(925,1878068121400131634),(935,3547457),(938,3252549),(941,3252551),(943,3252585),(944,689131016531509288),(948,217709342736460),(950,15053115173532311601228),(952,405368501919383568),(954,15503843494),(956,1441205211099373585),(958,15385147560759206051860),(961,886471457400942560273295024160),(976,3514721),(979,38388006882169101574660118),(983,3449189),(989,3449191),(998,986407079945412756),(1010,38388006895682650913603616),(1012,139103322153108),(1014,123709890928846),(1015,126035128867289459990429732),(1017,3579051193653321211926),(1022,1761382),(1026,8302034753246813429788),(1037,995409880617107592),(1057,1720444885033271358),(1060,1878069770868924493),(1061,314466089898014508338383159316),(1062,3416421),(1065,140204712829133),(1066,3383639),(1067,3383607),(1070,3416445),(1071,37782916796576829731733536),(1073,37783433323428041827393568),(1075,1265563178176782358),(1077,4685909891718528237593),(1078,12655038443398636167190),(1081,3383679),(1082,126035128867289459990233148),(1086,16980295892),(1087,1441220602986995729),(1088,14563876948),(1089,14563311640),(1091,14563409944),(1094,14020966716627682312237),(1095,4686035995256873680925),(1096,26297272838396777641328665),(1097,29319919527919614859411478),(1098,38388006954232195318456352),(1104,15101239501),(1105,1441220603255398417),(1107,3416405),(1108,8781663611061588770958),(1112,3579091739246187642912),(1116,38387896273747409478328345),(1126,123709353992340),(1133,3320765255823988736044),(1135,118210855846020),(1139,4612140932570307436576),(1143,12987070831176964505625),(1144,4686035998007800291353),(1145,562982392705581078),(1146,15237402456538739040278),(1147,77380550641284494938177735),(1149,4686035991408582983709),(1153,255041339906525182220868722709),(1157,3514709),(1158,38388006895679899986894865),(1160,4612235513110284541984),(1161,1724948479425716256),(1165,309515538777373061912037949457),(1172,14056905430107952029764),(1173,7674624745370176069774),(1177,12987070831176628543513),(1181,972894631258988697),(1187,4686035995257343541280),(1188,213859239911468),(1195,4095636601008770613294),(1196,3449175),(1198,3320765255821304053764),(1204,6490886104587260233808294204121113),(1206,139102919516317),(1207,1589804757013643302),(1208,10268852361),(1209,1441221703438303264),(1210,67103057689934427164221585),(1211,11437445230550092996630),(1214,38387896215219308503482400),(1215,37782363340203724858834988),(1219,4685968444013389733913),(1222,3579091739246321958944),(1223,4685896366076239069216),(1224,1531277205459083284),(1230,8458074320261265653906236120612908),(1238,15938549880221713530900),(1244,314474553005990655443782287404),(1251,1445724207111176252),(1254,122060556427421),(1257,224858516987950),(1266,1265558230038773780),(1268,972891877848703045),(1274,27808430166941764950343700),(1275,10330424401798990340103),(1278,37782068079683264107937804),(1282,2213825479221123923976),(1283,4686035995257209282592),(1289,86321730322579),(1290,117110270566547),(1293,3579082725449997352992),(1302,2287643989510319243286),(1307,1441220603456757785),(1309,13208364209366676987945),(1315,9445746394417134698656),(1317,38387490413869084560539692),(1320,7969822190145161576581),(1325,1499238),(1326,31133566412661804285370376),(1329,936845490053595281),(1332,4685968442362444513312),(1337,1711437685778513980),(1338,1071978770998018193),(1339,1711436586065633325),(1342,1720444885033402430),(1349,38388006895683750760792096),(1351,4685909893919564873760),(1354,1396149973036507155),(1361,13023973324872827199510),(1368,14094708658021262041135),(1370,7674638256169058181253),(1372,1786065),(1373,12987070831176964505632),(1375,208915598639163),(1376,1720444884831576111),(1379,4686022485557973057568),(1386,10330559509787811454981),(1395,881516070503235683983752314957),(1415,279245718563225617),(1419,1761334),(1421,1032278),(1425,4612235516959716245536),(1427,1783495277937418316),(1428,4685896367176019271718),(1429,38386973864499874327928857),(1435,12987070831176427241489),(1436,12986944723789791100945),(1443,37782510810560876977037334),(1448,8412688191693260423366),(1451,29319919527918515347783700),(1466,1720444885033271343),(1474,309514329740872988338164072470),(1487,4612122917624860639254),(1489,12617964804669589348377),(1499,1153045214564942039),(1512,972861642219094161),(1516,2287666511357552099350),(1520,1720444884832075831),(1531,1441220604396281881),(1532,8302034753247350726816),(1535,8302034751047790600349),(1559,28412966877236173258014740),(1563,8301958157414907936913),(1569,1837528577726980174),(1570,38388006945224996063715360),(1574,15385147560759206117436),(1578,6789122479188201341073),(1587,828762948495523990),(1593,14093884498193632993367),(1605,255044968012293734397450125334),(1607,9194242064),(1611,309514329408786528776199782420),(1612,693271812246240726328182636550),(1617,1396163716931960851),(1623,1711436586065559597),(1626,38386900045993434027507756),(1631,30829305680793252013326340),(1632,274854424721399925251499933700),(1677,13134550210374361653293),(1681,14610393324560448962604),(1690,4686035996358532849689),(1691,175934544527408),(1699,107598235323386772274356229),(1702,14020088513050138288205),(1708,222109872152620),(1716,115465033918169381509677135),(1723,1783457341564633129),(1749,855785096552431751),(1763,10268893316),(1778,12819292332),(1813,1499262),(1814,12282159236),(1815,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2746915 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x237c20f848d07f1 0x403e8107023e 0x12c08380408097 0x12e090896d1572) (w 0x16341ed80bb02d5 0x1a9455187450da2 0xca034c1f10776 0x12c0ac8033838a)) (q (w 0x141428a883b020e 0x32fa041c4ad0cfa 0xf6c5588d1b1206 0x1ce442688730d62) (w 0x196407381310e9e 0x195c3d2879d0f36 0x162442580690c6a 0x7c41dd898d12fa))) (q (q (w 0x1064e680408133 0x1c3c389865902b5 0x11ec2d183c111de 0xfe4324841f1072) (w 0xe4432784ad0862 0x20dc0f88a070706 0x152a018c0010062 0x1040188ab91036)) (q (w 0x12b433e88df0012 0x281c1be812100fa 0x10641981f11076 0xdf402081c501d1) (w 0x20cc0f8883b140e 0x2ae4301806e8083 0x24439803117c2 0x38408f802511be)))) (q (q (q (w 0x20ec327812103e2 0xbcc4ce40318002 0x7c44778a1b0f3a 0x1a041688a2c80df) (w 0x1bc23f869911b6 0xe0c01880410256 0x20ec3278a070722 0xeec0f88a8f0d26)) (q (w 0x2642af855500fa 0x20c09081291026 0x20cc41388370cfa 0x15241fc40318002) (w 0x56446f804b083e 0x25b455c812100fa 0xce08380330002 0xc633e84ad0062))) (q (q (w 0x3302019c0331075 0x21cc35883db1562 0x39c098874f0e72 0x1a43d2879b0cb2) (w 0xeec2c486191096 0x292c2f1404183e2 0x2c9c34c875f0d02 0xe441c1806f08fe)) (q (w 0x7c4547864f140e 0xcc020855f0776 0x20c09081291026 0x20cc41b84ad0062) (w 0xc600088270cfa 0x236c35086591671 0x145c0f88381057e 0x7c413482928067))))) (q (q (q (q (w 0x1fca020c3bb1656 0xcc46d813107c2 0x3ca019c38f0702 0x1d3445386d50f42) (w 0xbf2025c7470e92 0x2ac436280330e32 0xe041c7804b07b6 0x215c4398a950082)) (q (w 0x145c595855f004a 0x2a3c018881f1c5e 0x8c0af801b03e2 0x209c41b88330776) (w 0x20bc32680010006 0x4040e280ec8007 0x27f2011c1950012 0x24a012c3990116))) (q (q (w 0xce0698031821a 0x20da020c23f0a55 0x1024004406f8002 0x205c06b801e8107) (w 0xc20e882b003f 0x108c47b84328117 0x404287291572 0x164a049c11d0f9a)) (q (w 0x24a04cc81f0a3a 0xc04c84ad1102 0x24e33e865d0d26 0xc049805b1055) (w 0xdb2045c08b102e 0xbf421c82e708c2 0xb3c551886d0b1a 0x7c42f280690546)))) (q (q (q (w 0x157443589870776 0x1a6001808b026a 0x209c35a81430031 0x20ec20e88171056) (w 0x1ae2045c0690006 0x24e1268301036e 0xddc1a981550dad 0x24c14e8137030a)) (q (w 0x1ad40eb81130286 0x1cea049c1b7023a 0x1e7430385eb024a 0x3114545889301a2) (w 0x145429f85b5112a 0x168c049882b0942 0x20dc40b864f0aba 0x296c00088270042))) (q (q (w 0x1a4001808b104e 0x72c1268c668117 0x72c1298daa8127 0x1c4312828c8133) (w 0x46403280230cf2 0x132400c887c8147 0x106426240198006 0x1c403e80270322)) (q (w 0x1f60518301051a 0x72c01f8e2d0031 0x209c00184c910fa 0x64a00cc0691076) (w 0xa3403884c10832 0x1414180824d0396 0x4dc069837d0fca 0x1c60e5800301e2)))))) (q (q (q (q (q (w 0x20ac28a804514b5 0x7c41ba881f00e2 0x22c00c864f104e 0x66001855d00d2) (w 0x96c07482970465 0x101c24380db00c6 0x1304096827f0eea 0x25ba022c8390002)) (q (w 0xbdc4be85890c72 0x263c3038605071e 0x8fc2ef80411652 0x207c02281eb0776) (w 0xcec41b84e9013a 0x1074084855d0002 0x161c11940418006 0x209c0d6819b0226))) (q (q (w 0x20ec40b81090082 0x4001841d0032 0x1b440ce881e8083 0x7c406283bb0e8a) (w 0xd8441d86a50352 0x57c2ae833b026a 0x18e2fc809a808b 0x18c034c1a30465)) (q (w 0x41c07480010a8e 0x22c41db8d7680c7 0x46407782c9131a 0x1c60f8855d06fa) (w 0xd7403885f90cf1 0x1a600080690aba 0xbd41c780ef1161 0x348a045c1f10aba)))) (q (q (q (w 0x26e4c686190702 0xd740f880690a0a 0x1c3a034c08b0aba 0x1a404ec3bd076e) (w 0xd7403880e90116 0x18e2ae8063103e 0x292c38782ef14d1 0x146c077850b0702)) (q (w 0x157404d81f10aba 0x22c04e808b03e2 0x18c078881f06ba 0x209c0018a5b0aba) (w 0xc02080451076 0xc20e882b0032 0x284c44180948083 0x204c3d382010256))) (q (q (w 0x205c084890d0776 0x15741ba881f095a 0xb40c940458c9e 0x170411987e5000a) (w 0x840d6819b0226 0x205c0848045104e 0x6400084ad0006 0x32642de40058082)) (q (w 0x1a6c266805d0c76 0x16cc2c6845d0412 0x236c074870f05c2 0x1b6c42689590f42) (w 0x14241be83830cc2 0x203440388091016 0x12b44218a8b158e 0x7c4488855d10c6))))) (q (q (q (q (w 0x21c3cd402d8c9e 0x157452589b90b12 0x24444318c7314b6 0xdd4478882703e2) (w 0x4327855d106e 0x2411e8838808b 0x11f400587831026 0x16242c686a100f6)) (q (w 0x1eec3d082e10b66 0x202440586db12b2 0x1b9450a8045101a 0xb41db8d590e2a) (w 0x23c441381f11222 0x20dc1ba881f01e2 0x2e000864f0aba 0x2c016c91316e9))) (q (q (w 0x14001855d03e2 0x5ca002c0410032 0x6b40fa814900fe 0x2ac1ba8827103e) (w 0x20ac40b84a100b6 0x2e32780030aba 0x224c54586011ab1 0x128428a88e70a7e)) (q (w 0x2c41b882b03e2 0xc2ae8041000a 0x8ca001c0010032 0xc41940058226) (w 0x2e29282488007 0x4d44fb800f0159 0x126406c8bb6801f 0x401b869109be)))) (q (q (q (w 0x2d4420280dc8033 0x137c0fc8bff06e6 0x13a01bc0010932 0x44049404181e2) (w 0x4601f8137142a 0x5a40bd8a510ec1 0x13840db81fd0296 0x15c400c40458006)) (q (w 0x12640fe8a468033 0x20e2027c69109c2 0x20ea02dc5df07de 0x10ca027c003009e) (w 0x20e41d680dd17f2 0x14440982fb14ba 0x140c0908175012a 0x7f42b884e1022a))) (q (q (w 0x17637d83fb0296 0x29cc3fa80730ff9 0x207c1c981bb0a46 0x16c37d83fb00ba) (w 0x114037804f0006 0x20bc40b8b170776 0xde2b88036808b 0x20ea027c0270fd1)) (q (w 0x6641780030032 0x1c4158037008d 0x1042003c15f0006 0x1ce436d885d111a) (w 0xde40688070e9e 0x2c5c02280070031 0x662f48d4c800f 0x1b2003c007105d))))))) (q (q (q (q (q (q (w 0x16040fe8817110e 0x11640b81b70006 0x2b1a02dc0410005 0x23cc5038b230016) (w 0x1c40f81e30726 0x2e037864f0776 0x57c00183c10082 0x1bc3278007026a)) (q (w 0xd1c09d8a7c80bb 0x18e42b887311ea 0x1d1402d8bf7103d 0x17402dc83900c6) (w 0x33c41d83bb026a 0x209c00180070992 0x29f202ec0450396 0x21cc47a83470ba6))) (q (q (w 0x68417e406990ae 0x19d438883d50e3a 0x1ddc3d58a7715ce 0xf0403487450fea) (w 0xeec09a806f0b46 0x15842b184a10c9e 0x1aaa036c0071a6a 0xc2c13e862d058a)) (q (w 0xfec40985dd093e 0xb444b9889103da 0x29f430189571582 0x34d42b08563008e) (w 0x18c3fa80190e8a 0x4d41dd806d1072 0x17441581cb104e 0x57c067883b0c9e)))) (q (q (q (w 0xc00384c9008a 0x100a023c00100de 0xd1c00b8ba30486 0x201c404873912b2) (w 0x1da43ad8047101a 0x18c3fa8a770032 0x158c2b0806d1072 0x20ac250839b1a6a)) (q (w 0x193c1dd813500ba 0x1324067883b00de 0x72c4138003000e 0x181c45c4017808a) (w 0x10440f800b0726 0x1c09a815f0006 0xeec09a805b0c9e 0x1324067883b008f))) (q (q (w 0x72c4138003000e 0x172c448405b808a 0x1ce44bb405d8b9a 0x2f842ca880d196a) (w 0x1fd453b801900ba 0xeec09a85a300d2 0x34d4250806f0c9e 0x64263405d800e)) (q (w 0x17441c80630fea 0x20ac69a85630ac2 0x20ec327801700b6 0x209c09a83bb019e) (w 0x132403780030396 0x1f200bc045000e 0x1a44032804f049e 0xc41d804910fa))))) (q (q (q (q (w 0x5c02380498992 0x207a023c007008a 0xdf41c980d301e2 0x44c1d78154809f) (w 0xfc01180270012 0x38409e82848013 0x379408b81cd060e 0x2412980990766)) (q (w 0xfc02780111c5a 0x197402388270042 0x1c02280170092 0x4602e806c8013) (w 0x8e56087330e3d 0x834531852f0371 0x204c18581f90932 0x19d4011897303da))) (q (q (w 0x57c026800306fa 0x643a28d350942 0x4441c80630fea 0x2441581350776) (w 0x11400b80490c9e 0xbf2013c06f000e 0x193c1ea81a10046 0x1c741dd8007026a)) (q (w 0x6453b8711004e 0x20e403187450fea 0x34d42b185610022 0x193c03781350776) (w 0x2441580170092 0xca008c045000e 0xbc71640238132 0x8c018810b0126)))) (q (q (q (w 0x2cc0b740238132 0x209c0118de5039a 0x20ac250804d0022 0x5c024815f0012) (w 0xa004c007008a 0x1592008c4c90816 0xac17688130102 0x207c2828393111e)) (q (w 0x10423282170866 0x6ac08e864f034e 0x4441d800303fa 0x5e40b80070012) (w 0x25c417d8d370371 0x371c5e881751026 0x7f4402821707da 0x8e24c881f022a))) (q (q (w 0x6453b8abf1495 0x132c03440198c9e 0x177c00c87f500e6 0x141406e80771072) (w 0x2f842aa8561100a 0x20ec327806f0d06 0x20ac40b83bb0022 0x1c0048827002e)) (q (w 0x660018499103e 0x12d41f181630685 0x223401185050962 0x1d3c39c88a710ba) (w 0x221c00c880d100e 0x1bc32780030b02 0x205c1dd80111076 0x209c00b882b0942)))))) (q (q (q (q (q (w 0x18b200cc0070012 0x7f404080cd058a 0x180c000849f102e 0x1fd4409887317c2) (w 0x23ec53982ed05f6 0x20ac00c83930a46 0x193c0018827002e 0x1c00480111076)) (q (w 0xc40b8187102e 0x2c177844a8023 0x63a005c3bb03c6 0x298c0868189186e) (w 0x42c00e401781ba 0x5c18184810612 0x204c2aa860314ea 0x59469a83fb17c2))) (q (q (w 0x20ac19e8499006e 0x20ec327800b0082 0xc1dd8361019e 0x4d40af80090992) (w 0x2e0038011104e 0x1600080050171 0x19fc230846b017d 0x1444292842d196a)) (q (w 0x21cc42e86c10cce 0x21fc3a287470e96 0xe4c327805f05f6 0x22840f740178e2a) (w 0x38b43a789688033 0x29cc05782751002 0x7fc00c85050fda 0xef41db80171026)))) (q (q (q (w 0xa43b440178766 0x15842f487491886 0x2c8c4a383d70ac6 0x1bc3278007158e) (w 0xe4c48880170726 0x29440f883b0c9e 0x1bc24c84e50082 0x4400480070992)) (q (w 0x5e00580030042 0x16ec4218d690ed9 0x1d1c351885510e6 0x3dc07381330e8a) (w 0xbec587816507b6 0x6620e864f0942 0x1c3c56a82e10a79 0x20241c186db12b2))) (q (q (w 0xb44218ac7101a 0x298a00ec41d0c9e 0x5c40dc8e2d03a2 0x42c1e489748047) (w 0x37942a081a4804f 0x8c06e80af1256 0x204c00e8555004e 0x1340fc80210032)) (q (w 0x126420e815f0942 0x219c0b540038006 0xf8c4f28ad48033 0x4cc09787270d42) (w 0x15c393401d8942 0x1c9a00cc019185e 0x16ec4fa86d305c2 0x642b18cb512fe))))) (q (q (q (q (w 0xef41db8d59003a 0x107432789110942 0x2444001806f000e 0x5c415841d0c9e) (w 0x24008800b0042 0x602001c00700de 0xf6413f84330af6 0x1e429868b0246)) (q (w 0x2618282ff0305 0x20f2005c0031635 0xc264887d000e 0xf5a008c83b0016) (w 0xb4a00bc383076a 0x2453140198772 0x3422f808e8013 0x24cc2c482a5016e))) (q (q (w 0x1b4c3ce8a3702da 0x78c3be89fd0096 0x148c1c9815f1c5e 0x1e2006c82b103e) (w 0x5cc6e38141038a 0x35c08a81f50856 0x31a00ec817010a 0x35c0a38dc7038a)) (q (w 0x1e7407d4021902e 0x1df4485874f0ab6 0x38408d89ad16ae 0x7ac00985150942) (w 0xff401e40238726 0x9432d40278ab6 0xe4c18b80eb17b2 0x18e442e8cae804b)))) (q (q (q (w 0x28427b87850cb6 0x9419f869b09a2 0x246c38887690aa6 0x4c28a84a10112) (w 0x96013839303d6 0x204c0fd802118a9 0x7440f8023004a 0x172403780111066)) (q (w 0x205c04280d7104e 0x9ac005801f1056 0x760018817107a 0x1e1442e84631899) (w 0x4e41ff85d709a2 0x7e28a84a10b46 0x3c4466856b0119 0x9540ef87ee8043))) (q (q (w 0x17a459b847f0f3a 0x252446d807b0de2 0xee40f8839113a6 0x156c23e8c8a8047) (w 0x28141f28874804b 0x228c17c87550e8e 0x25c46d87690bd6 0x8e1dc81f10046)) (q (w 0x77c02984430b79 0x1e7412a86c3109a 0x17a459b847f0f4a 0x236c03d86bd0de2) (w 0xf3c4e9865b1292 0xa61dc81f10722 0x160c02982ab0b79 0x16a442686c107ca)))))))) (q (q (q (q (q (q (w 0x1d143a3874b140a 0x17ac45182f90eaa 0x1ec46d87690d7e 0xd41dc85a30a32) (w 0xae09a81f1004a 0x236c2f589c71145 0x8c014802b1236 0x168c01a83b9004a)) (q (w 0x60a011c1f1026a 0x7dc01c83050086 0x19cc0118813191e 0x20cc0f88b9f11e6) (w 0x4432e806f0042 0x209c00e8135107a 0x8600184ad0016 0x217c33584371251))) (q (q (w 0x17ac42f402b8bd2 0x14741c980750ee2 0x16f415085ce805b 0x1fec3a787af07ba) (w 0x217c33584371002 0x14741c9802d0bd2 0x23cc0118b470772 0x4d42d18027173e)) (q (w 0x8c04888328047 0x12b4010881f03c6 0x20f4008865d00de 0x2c413801d02be) (w 0x246c4ae40218006 0x168c01a8029003e 0x39c07b88f3173e 0x156c0f88135192e)))) (q (q (q (w 0x7e25085150bf6 0x79c0d880390011 0x7c4098c8f03ee 0x325c2fd80e10aaa) (w 0x4d441e81f10a2a 0x20ac1cd881f0942 0x44413800b0042 0x26001801d00de)) (q (w 0xc000815d1079 0x24419857703f2 0x84415839b103e 0x7441e80110cba) (w 0x38ac001800b104e 0xc41e827b0006 0x46001883c8013 0x7600880071075))) (q (q (w 0x328c10980550d41 0x1bfc39c826f04e6 0x183451d80c90f82 0x239c32d86c70fa6) (w 0x23cc1dc84650a0a 0x8fc2ef80f1145a 0x7e001800905f6 0x4ac0fa8a130075)) (q (w 0x7cc00f402181e2 0x7c0338812803f 0x24ec219845b0042 0x18407888830f9a) (w 0x205c13d882b00de 0x2f4400a8dc6803f 0xee411c80de802b 0x156c14140218012))))) (q (q (q (q (w 0xe1c333865111b6 0x15d442e87a10bd2 0x21fc17d87470e9a 0x14740f588e70726) (w 0x5440940238012 0x220c40f80210046 0x20ac419806f023a 0x7400f88170016)) (q (w 0x209c41980111056 0x12740358058802b 0x443238014803b 0x5640b801104d6) (w 0x7e00480010035 0x5ac409805100b1 0xa600481350756 0x64451810f11b5))) (q (q (w 0x7c45cf88f3166e 0x1e9436c874d026a 0x2ad400240198db6 0x64409816103ee) (w 0x3c43398ab90052 0x24003883b03e2 0x1b6c42a800e800b 0x19ac40087f50e72)) (q (w 0x1c3c2ad802d0bd2 0xe4c4738b850046 0x1440f851d0042 0x1c41d88f3173e) (w 0x20dc0af81f106c2 0x54008801f026a 0x20cc41380010012 0x143238010800b)))) (q (q (q (w 0x5540968082800b 0x71c0e481c31152 0x115c3f680b50c26 0x1a3c2b984e50aee) (w 0x1641580050022 0xeaa003c4530011 0x4004801b0032 0x562568004801f)) (q (w 0x9ea00cc6450021 0x21243dc401b8bbe 0x9430688db1476 0x24002841d173e) (w 0xf8c25540038006 0x1c3c3ed80030aa6 0x239c003801713a6 0x107428a81f30ef2))) (q (q (w 0x162001c0050012 0x40a003c081093a 0x213465189911a8e 0x1d143a38857114e) (w 0x168c11f85d70006 0x9ec00280090942 0x20dc0cc80071026 0x1d2001c001102e)) (q (w 0x239c01080270056 0x10741c980130a2a 0x9ec004800503d6 0x441b8003103e) (w 0x4441388330016 0x2400888370036 0x1ac4f440038002 0x1e340c4846d1746)))))) (q (q (w 0x1bf40d7847b0f02 0x155407088131576 0x3c05884ed11e6 0x4d400685fb192e) (w 0x1454001815f03e2 0x2c264841d0942 0x444138833106e 0x400a8009000a)) (q (w 0x72000c0110c8e 0x204c10285770362 0xe6c40f809f02ca 0x20bc1358817026a) (w 0x191c0028009104e 0x880010032 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h64 h79 h100 h116 h120 h122 h123 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2746915 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,Z814,(R (R Z1787 u33 33) u36 36),(R Z2804 u117 117)⟩,⟨(R u100 Z185 100),Z1027,(R (R Z2032 u36 36) u56 56),(R (R Z3233 u59 59) u64 64)⟩,⟨Z479,(R u120 Z1215 120),(R u101 Z2311 101),Z3509⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1503 32),Z2435,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4031 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,(R (R u100 Z1868 100) u116 116),(R u120 Z2894 120)⟩,⟨(R Z296 u69 69),(R u21 Z1077 21),(R u57 Z2067 57),Z3325⟩,⟨Z503,Z1305,Z2347,Z3557⟩,⟨Z691,Z1536,Z2487,Z3762⟩⟩,⟨⟨(R u65 Z117 65),Z946,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z379,(R u85 Z1110 85),(R (R Z2166 u105 105) u122 122),Z3395⟩,⟨(R u79 Z539 79),(R (R Z1363 u28 28) u59 59),Z2371,Z3610⟩,⟨(R u79 Z752 79),Z1571,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3792⟩⟩,⟨⟨(R Z163 u36 36),(R Z988 u81 81),(R u37 Z1961 37),Z3178⟩,⟨Z459,(R u85 Z1166 85),Z2256,Z3445⟩,⟨Z566,(R (R Z1445 u96 96) u124 124),Z2394,Z3649⟩,⟨Z777,Z1729,(R (R (R Z2668 u36 36) u56 56) u60 60),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3883,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z883,(R u100 Z1798 100),Z2826⟩,⟨Z258,(R Z1038 u116 116),(R u100 Z2044 100),(R Z3261 u125 125)⟩,⟨Z488,(R u120 Z1224 120),Z2332,Z3515⟩,⟨(R u79 Z645 79),(R u32 Z1511 32),(R (R Z2458 u44 44) u64 64),Z3721⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,(R u37 Z1875 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1081 21),(R u57 Z2080 57),Z3333⟩,⟨Z507,(R (R Z1314 u28 28) u58 58),Z2354,Z3568⟩,⟨Z697,Z1546,Z2547,Z3773⟩⟩,⟨⟨(R u65 Z128 65),(R Z957 u17 17),(R u101 Z1932 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z403,Z1129,Z2170,Z3410⟩,⟨(R u79 Z544 79),(R Z1367 u59 59),Z2375,Z3616⟩,⟨(R u79 Z758 79),(R u79 Z1596 79),Z2594,Z3799⟩⟩,⟨⟨Z173,Z995,(R u37 Z1972 37),(R Z3183 u58 58)⟩,⟨Z465,(R u85 Z1171 85),(R u100 Z2264 100),Z3452⟩,⟨(R (R Z589 u28 28) u44 44),(R u21 Z1455 21),Z2409,Z3665⟩,⟨Z792,(R u100 Z1749 100),Z2770,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,Z898,Z1808,(R u120 Z2839 120)⟩,⟨Z284,(R u21 Z1044 21),(R u120 (R u100 Z2049 100) 120),(R u120 Z3304 120)⟩,⟨Z495,(R u57 Z1242 57),Z2339,Z3522⟩,⟨(R u79 Z656 79),(R u32 Z1515 32),Z2464,Z3735⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R Z930 u81 81),(R u101 Z1891 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨(R u79 Z343 79),(R u21 Z1086 21),(R (R Z2138 u44 44) u58 58),Z3341⟩,⟨Z520,(R (R Z1336 u89 89) u122 122),Z2361,Z3574⟩,⟨Z705,(R Z1552 u96 96),Z2554,Z3780⟩⟩,⟨⟨Z141,Z969,(R u101 Z1938 101),(R u57 Z3111 57)⟩,⟨(R u1 Z408 1),(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3432⟩,⟨Z548,(R u123 Z1377 123),Z2379,Z3620⟩,⟨(R u79 Z764 79),(R u32 Z1609 32),Z2606,Z3817⟩⟩,⟨⟨(R u100 Z177 100),(R Z1013 u28 28),(R u101 Z1996 101),Z3204⟩,⟨Z471,Z1188,(R u37 Z2278 37),Z3488⟩,⟨Z604,(R u21 Z1467 21),(R u79 Z2415 79),Z3689⟩,⟨(R u32 Z796 32),(R u100 Z1753 100),(R u120 Z2790 120),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,(R u100 Z1859 100),Z2849⟩,⟨Z288,(R u85 Z1062 85),(R u120 (R u100 Z2054 100) 120),Z3319⟩,⟨Z499,(R Z1256 u17 17),Z2343,Z3545⟩,⟨Z671,Z1520,Z2483,Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4151 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z941,(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨Z371,(R u85 Z1106 85),(R Z2142 u58 58),Z3359⟩,⟨Z532,(R Z1340 u122 122),Z2367,Z3579⟩,⟨Z720,(R u32 Z1558 32),(R Z2563 u58 58),Z3786⟩⟩,⟨⟨Z152,Z982,Z1957,(R u57 Z3124 57)⟩,⟨(R u65 Z434 65),(R u85 Z1156 85),Z2250,Z3437⟩,⟨(R u79 Z556 79),Z1428,Z2385,Z3641⟩,⟨(R u79 Z773 79),(R (R u32 Z1630 32) u64 64),(R Z2618 u59 59),Z3824⟩⟩,⟨⟨Z181,Z1018,Z2009,(R (R Z3209 u122 122) u125 125)⟩,⟨Z475,(R u32 Z1196 32),(R u37 Z2290 37),Z3500⟩,⟨Z615,(R u85 Z1487 85),(R u79 Z2421 79),Z3708⟩,⟨(R u79 Z807 79),(R Z1763 u97 97),(R u120 Z2794 120),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3880,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z816,(R (R Z1788 u33 33) u36 36),Z2806⟩,⟨(R u100 Z186 100),Z1029,(R (R Z2034 u36 36) u56 56),(R (R Z3234 u59 59) u64 64)⟩,⟨Z480,(R u120 Z1218 120),(R (R Z2325 u105 105) u125 125),Z3510⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1504 32),Z2437,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,(R (R u100 Z1869 100) u116 116),(R u120 Z2899 120)⟩,⟨(R Z297 u69 69),(R u21 Z1078 21),(R u57 Z2070 57),Z3327⟩,⟨Z504,(R (R Z1310 u28 28) u58 58),Z2348,Z3563⟩,⟨Z693,Z1543,(R u57 Z2490 57),Z3763⟩⟩,⟨⟨(R u65 Z118 65),Z953,(R u37 Z1912 37),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z400,(R u85 Z1111 85),(R (R Z2167 u105 105) u122 122),Z3399⟩,⟨Z541,(R (R Z1364 u28 28) u59 59),Z2372,Z3613⟩,⟨(R u79 Z753 79),(R Z1579 u15 15),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3793⟩⟩,⟨⟨(R Z164 u36 36),Z989,(R u37 Z1969 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z460,(R u85 Z1167 85),(R u100 Z2258 100),Z3446⟩,⟨Z567,(R (R Z1446 u96 96) u124 124),Z2399,Z3651⟩,⟨(R u32 Z789 32),Z1732,(R (R (R Z2672 u36 36) u56 56) u60 60),Z3840⟩⟩⟩,⟨⟨⟨⟨Z35,Z3885,Z35,Z35⟩,Z894,(R u100 Z1799 100),(R (R Z2829 u53 53) u56 56)⟩,⟨Z261,(R Z1039 u116 116),(R u120 Z2045 120),(R u120 Z3292 120)⟩,⟨Z489,(R u120 Z1227 120),Z2333,Z3517⟩,⟨(R u79 Z647 79),(R u32 Z1512 32),(R Z2459 u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4121 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,Z925,(R u37 Z1879 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨(R u79 Z331 79),(R u21 Z1082 21),(R u57 Z2083 57),Z3334⟩,⟨Z512,Z1325,Z2356,Z3569⟩,⟨Z698,(R Z1547 u96 96),Z2548,Z3775⟩⟩,⟨⟨(R u65 Z129 65),(R Z959 u17 17),(R u101 Z1933 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z404,(R u21 Z1130 21),Z2188,Z3412⟩,⟨(R u79 Z545 79),Z1372,Z2376,Z3617⟩,⟨(R u79 Z759 79),(R u79 Z1599 79),Z2600,Z3800⟩⟩,⟨⟨(R u100 Z174 100),Z1008,(R u37 Z1974 37),(R (R Z3184 u58 58) u64 64)⟩,⟨Z466,Z1180,(R u100 Z2267 100),Z3454⟩,⟨(R (R Z590 u28 28) u44 44),(R u21 Z1456 21),Z2411,Z3666⟩,⟨(R u32 Z793 32),(R u100 Z1750 100),Z2771,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3915 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,(R Z1817 u97 97),(R u120 Z2840 120)⟩,⟨Z285,(R u21 Z1046 21),(R u100 Z2050 100),(R (R Z3313 u96 96) u124 124)⟩,⟨Z496,(R u57 Z1245 57),Z2340,Z3524⟩,⟨(R u79 Z657 79),(R u32 Z1516 32),Z2467,Z3746⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4138 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z932 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 (R Z2911 u116 116) 120)⟩,⟨(R u79 Z344 79),(R u85 Z1103 85),(R Z2139 u44 44),Z3351⟩,⟨Z521,(R (R Z1337 u89 89) u122 122),Z2362,Z3575⟩,⟨Z706,Z1553,Z2557,Z3782⟩⟩,⟨⟨Z146,Z970,(R u101 Z1939 101),(R u57 Z3112 57)⟩,⟨(R u1 Z417 1),(R u21 Z1143 21),(R (R Z2195 u44 44) u59 59),Z3433⟩,⟨(R u79 Z550 79),(R Z1388 u89 89),Z2381,Z3632⟩,⟨(R u79 Z768 79),(R u32 (R Z1627 u28 28) 32),Z2613,Z3820⟩⟩,⟨⟨Z178,(R Z1014 u28 28),(R u101 Z1997 101),(R (R Z3205 u122 122) u125 125)⟩,⟨Z472,(R u32 Z1190 32),(R u37 Z2281 37),Z3491⟩,⟨Z612,Z1470,Z2416,Z3690⟩,⟨(R u32 Z797 32),(R u100 Z1754 100),(R u120 Z2791 120),Z3872⟩⟩⟩,⟨⟨⟨⟨Z61,Z3950,Z61,Z61⟩,(R Z904 u17 17),(R (R u100 Z1865 100) u116 116),Z2851⟩,⟨Z289,(R u85 Z1066 85),(R u100 Z2055 100),Z3321⟩,⟨Z500,Z1288,Z2344,Z3546⟩,⟨Z683,Z1525,Z2484,Z3758⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4165 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z943,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨Z372,(R u85 Z1107 85),(R (R Z2143 u44 44) u58 58),Z3380⟩,⟨(R Z533 u15 15),Z1341,Z2368,Z3591⟩,⟨Z721,(R u32 Z1560 32),(R Z2565 u58 58),Z3787⟩⟩,⟨⟨Z153,(R Z983 u81 81),Z1958,(R Z3129 u53 53)⟩,⟨(R u65 Z437 65),(R u85 Z1157 85),(R u100 Z2251 100),Z3439⟩,⟨(R u79 Z557 79),Z1434,Z2387,Z3642⟩,⟨(R u79 Z774 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2619 u59 59),Z3825⟩⟩,⟨⟨(R u100 Z182 100),Z1020,Z2011,(R Z3210 u122 122)⟩,⟨Z476,(R u32 Z1199 32),(R u37 Z2296 37),Z3505⟩,⟨Z616,(R (R Z1496 u89 89) u125 125),(R u79 Z2424 79),Z3710⟩,⟨(R u79 Z808 79),Z1765,(R u120 Z2795 120),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,Z818,(R u100 Z1796 100),Z2823⟩,⟨(R u100 Z187 100),Z1036,(R u100 Z2042 100),(R (R Z3236 u59 59) u64 64)⟩,⟨Z481,Z1220,Z2329,Z3512⟩,⟨(R (R Z642 u5 5) u15 15),Z1507,Z2439,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4047 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z922,(R (R u100 Z1870 100) u116 116),(R u120 Z2900 120)⟩,⟨(R Z298 u69 69),(R u21 Z1079 21),(R u57 Z2074 57),Z3328⟩,⟨Z505,(R (R Z1311 u28 28) u58 58),Z2349,Z3564⟩,⟨Z694,Z1544,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3764⟩⟩,⟨⟨(R u65 Z126 65),Z954,(R u37 Z1913 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z401,(R u85 Z1112 85),(R (R Z2168 u105 105) u122 122),Z3401⟩,⟨Z542,(R (R Z1365 u28 28) u59 59),Z2373,Z3614⟩,⟨(R u79 Z755 79),(R u79 Z1591 79),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3794⟩⟩,⟨⟨(R Z165 u36 36),Z990,(R u37 Z1970 37),(R (R Z3180 u58 58) u64 64)⟩,⟨Z462,(R u85 Z1168 85),(R u100 Z2260 100),Z3447⟩,⟨(R Z587 u44 44),Z1447,(R Z2406 u15 15),Z3661⟩,⟨Z790,(R (R Z1734 u33 33) u36 36),(R (R (R Z2673 u36 36) u56 56) u60 60),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,Z896,(R u100 Z1800 100),(R (R Z2830 u53 53) u56 56)⟩,⟨Z262,(R Z1040 u116 116),(R u120 Z2047 120),Z3293⟩,⟨Z491,(R Z1229 u96 96),Z2335,Z3519⟩,⟨(R u79 Z648 79),(R u32 Z1513 32),(R (R Z2460 u44 44) u64 64),Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4124,(R u65 Z71 65),(R u65 Z71 65)⟩,Z927,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u79 Z334 79),(R u21 Z1083 21),Z2117,Z3337⟩,⟨Z515,Z1328,Z2358,Z3570⟩,⟨Z700,(R Z1549 u96 96),Z2551,Z3776⟩⟩,⟨⟨(R u65 Z130 65),Z967,(R u101 Z1936 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z405,(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),Z3424⟩,⟨Z546,(R u123 Z1374 123),Z2377,Z3618⟩,⟨(R u79 Z760 79),(R Z1601 u96 96),Z2601,Z3810⟩⟩,⟨⟨Z175,(R Z1010 u28 28),(R u101 Z1985 101),Z3198⟩,⟨Z469,Z1182,(R Z2272 u124 124),Z3456⟩,⟨(R (R Z591 u28 28) u44 44),(R u21 Z1458 21),(R u79 Z2412 79),Z3668⟩,⟨(R u32 Z794 32),(R u100 Z1751 100),(R (R Z2776 u53 53) u56 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3933,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,(R u100 Z1846 100),(R u120 Z2841 120)⟩,⟨Z286,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2051 120),Z3317⟩,⟨Z497,(R u57 Z1248 57),Z2341,Z3525⟩,⟨(R u79 Z660 79),Z1518,Z2473,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z934 u81 81),Z1905,(R u57 Z2923 57)⟩,⟨(R u79 Z346 79),(R u85 Z1104 85),(R (R Z2140 u44 44) u58 58),Z3352⟩,⟨Z522,(R (R Z1338 u89 89) u122 122),Z2365,Z3577⟩,⟨Z718,(R u32 Z1554 32),Z2560,Z3783⟩⟩,⟨⟨Z147,Z971,(R u101 Z1940 101),(R u57 Z3117 57)⟩,⟨(R u1 Z421 1),(R u21 Z1144 21),(R Z2196 u59 59),Z3434⟩,⟨(R u79 Z551 79),Z1422,Z2382,Z3635⟩,⟨(R u79 Z771 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2615 u59 59),Z3821⟩⟩,⟨⟨Z179,(R Z1015 u28 28),(R u101 Z1998 101),(R (R Z3206 u122 122) u125 125)⟩,⟨Z473,(R u32 Z1193 32),(R u37 Z2284 37),Z3495⟩,⟨Z613,(R u85 Z1475 85),(R u79 Z2417 79),Z3696⟩,⟨(R u79 Z804 79),Z1755,(R u120 Z2792 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z906 u17 17),(R u100 Z1866 100),(R Z2858 u117 117)⟩,⟨Z291,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 (R u100 Z2056 100) 120),Z3322⟩,⟨Z501,Z1293,Z2345,Z3550⟩,⟨Z684,Z1532,Z2485,Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4166 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,Z944,(R u37 Z1909 37),(R u57 Z2927 57)⟩,⟨Z377,(R u85 Z1108 85),Z2161,Z3388⟩,⟨(R Z534 u15 15),Z1352,Z2369,Z3602⟩,⟨Z722,(R u32 Z1562 32),(R Z2566 u58 58),Z3789⟩⟩,⟨⟨Z155,(R Z985 u81 81),(R u37 Z1959 37),Z3158⟩,⟨(R u65 Z443 65),(R u85 Z1158 85),Z2253,Z3441⟩,⟨Z562,(R (R Z1442 u96 96) u124 124),Z2388,Z3644⟩,⟨(R u79 Z775 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2643 u113 113) u116 116),Z3830⟩⟩,⟨⟨(R u100 Z183 100),Z1023,Z2020,Z3211⟩,⟨Z477,(R Z1205 u56 56),Z2299,Z3506⟩,⟨Z617,Z1500,(R u79 Z2426 79),Z3712⟩,⟨(R u79 Z810 79),Z1782,Z2796,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,(R u100 Z1797 100),Z2824⟩,⟨Z247,(R Z1037 u116 116),(R u120 (R u100 Z2043 100) 120),(R Z3237 u59 59)⟩,⟨Z486,(R u120 Z1221 120),Z2330,Z3514⟩,⟨(R (R Z644 u5 5) u15 15),Z1510,(R (R Z2456 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4062 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z923,(R u37 Z1873 37),(R u120 Z2905 120)⟩,⟨(R (R Z322 u5 5) u15 15),(R u21 Z1080 21),(R u57 Z2076 57),Z3331⟩,⟨Z506,(R (R Z1312 u28 28) u58 58),Z2353,Z3566⟩,⟨Z695,Z1545,Z2541,Z3767⟩⟩,⟨⟨(R u65 Z127 65),Z956,(R u37 Z1915 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z402,Z1128,(R Z2169 u122 122),Z3403⟩,⟨(R u79 Z543 79),(R (R Z1366 u28 28) u59 59),Z2374,Z3615⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),(R (R Z2593 u116 116) u122 122),Z3795⟩⟩,⟨⟨Z172,Z992,(R u37 Z1971 37),(R (R Z3181 u58 58) u64 64)⟩,⟨Z463,(R u85 Z1169 85),Z2262,Z3449⟩,⟨(R (R Z588 u28 28) u44 44),(R u21 Z1449 21),(R Z2408 u15 15),Z3663⟩,⟨(R u32 Z791 32),(R (R Z1735 u33 33) u36 36),Z2753,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3896,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,(R u100 Z1801 100),(R u120 Z2838 120)⟩,⟨(R Z270 u5 5),(R Z1041 u116 116),(R u100 Z2048 100),(R u120 Z3298 120)⟩,⟨Z492,(R u57 Z1239 57),Z2336,Z3521⟩,⟨Z651,(R u32 Z1514 32),(R (R Z2461 u44 44) u64 64),Z3733⟩⟩,⟨⟨⟨Z87,(R (R Z4130 u60 60) u124 124),Z87,Z87⟩,Z929,(R u101 Z1889 101),(R u120 Z2909 120)⟩,⟨(R u79 Z335 79),(R u21 Z1085 21),Z2135,Z3339⟩,⟨Z516,Z1331,Z2359,Z3572⟩,⟨Z704,(R Z1550 u96 96),Z2553,Z3778⟩⟩,⟨⟨Z139,Z968,(R u101 Z1937 101),(R u57 Z3106 57)⟩,⟨Z406,(R u21 Z1133 21),(R (R Z2193 u44 44) u59 59),Z3427⟩,⟨Z547,Z1375,Z2378,Z3619⟩,⟨(R u79 Z761 79),(R u32 Z1608 32),Z2604,Z3816⟩⟩,⟨⟨(R u100 Z176 100),(R Z1011 u28 28),(R u101 Z1995 101),Z3200⟩,⟨Z470,(R u32 Z1187 32),Z2276,Z3458⟩,⟨Z601,(R u21 Z1462 21),Z2413,Z3670⟩,⟨Z795,(R u100 Z1752 100),(R (R Z2777 u53 53) u56 56),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3937 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,(R u100 Z1851 100),(R u120 Z2842 120)⟩,⟨Z287,(R u85 Z1060 85),(R u120 Z2053 120),Z3318⟩,⟨Z498,(R u57 Z1251 57),Z2342,Z3536⟩,⟨(R Z669 u69 69),Z1519,Z2482,Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4145 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,Z936,(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨Z365,(R u85 Z1105 85),(R (R Z2141 u44 44) u58 58),Z3353⟩,⟨Z528,(R (R Z1339 u89 89) u122 122),Z2366,Z3578⟩,⟨Z719,(R u32 Z1557 32),(R Z2562 u58 58),Z3784⟩⟩,⟨⟨Z149,Z972,(R u101 Z1941 101),(R u57 Z3118 57)⟩,⟨Z429,Z1154,(R Z2218 u105 105),Z3436⟩,⟨(R u79 Z555 79),Z1423,Z2383,Z3639⟩,⟨(R u79 Z772 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2616 u59 59),Z3823⟩⟩,⟨⟨(R u100 Z180 100),Z1016,(R u101 Z2000 101),(R (R Z3207 u122 122) u125 125)⟩,⟨Z474,Z1194,(R u37 Z2287 37),Z3496⟩,⟨Z614,(R u85 Z1481 85),(R u79 Z2418 79),Z3707⟩,⟨(R u79 Z805 79),Z1756,(R u120 Z2793 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3958 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z908 u17 17),(R (R u100 Z1867 100) u116 116),(R u120 Z2887 120)⟩,⟨Z293,Z1076,(R u120 Z2057 120),Z3323⟩,⟨Z502,Z1296,Z2346,Z3551⟩,⟨Z690,Z1533,Z2486,Z3760⟩⟩,⟨⟨(R u65 Z116 65),Z945,(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨Z378,(R u85 Z1109 85),(R (R Z2164 u105 105) u122 122),Z3390⟩,⟨(R Z538 u15 15),Z1358,Z2370,Z3608⟩,⟨Z723,Z1566,(R Z2567 u58 58),Z3791⟩⟩,⟨⟨Z158,(R Z986 u81 81),(R u37 Z1960 37),Z3166⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1159 85),(R u100 Z2254 100),Z3443⟩,⟨Z565,(R (R Z1443 u96 96) u124 124),Z2390,Z3645⟩,⟨(R u79 Z776 79),Z1712,Z2651,Z3833⟩⟩,⟨⟨Z184,Z1026,Z2026,(R (R Z3232 u59 59) u64 64)⟩,⟨Z478,Z1214,(R u101 Z2304 101),Z3508⟩,⟨Z618,(R u32 Z1501 32),(R u79 Z2428 79),Z3713⟩,⟨(R u79 Z812 79),Z1785,Z2797,Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
